module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Brosch, Jan Schwiddessen, Angelika
   Wiegele, "The Augmented Mixing Method: Computing High-Accuracy Primal-Dual Solutions to
   Large-Scale SDPs via Column Updates", arXiv:2507.20386, https://arxiv.org/abs/2507.20386,
   DOI: https://doi.org/10.1080/10556788.2026.2683647. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20386.AugmentedLagrangian
public import Papers.arxiv_2507_20386.DualPenaltyAndScaling
public import Papers.arxiv_2507_20386.StoppingAndMultiBlock

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Column Updates, Mixing Method, Incremental Evaluations, and Algorithm 1

Formalization of columnwise factor operations, the Mixing Method update, single-column augmented
Lagrangian subproblems and partial gradients, incremental constraint evaluations, and the outer
iteration step of Algorithm 1 from Sections 2.2, 3.3, and 3.5 of Brosch–Schwiddessen–Wiegele
(`arXiv:2507.20386`):

1. **Column operations and Mixing Method (Section 2.2)**: `col`, `replaceCol`, `HasUnitCols`
   (`hasUnitCols_iff_bmFactor_diag`), quadratic decomposition (`inner_bmFactor_replaceCol_eq`)
   with `mixingGrad` and `mixingConst`, and the closed-form unit-sphere update `mixingColUpdate`
   achieving global optimality and strict objective increase.
2. **Column subproblem, partial gradient, and stopping test (Section 3.3)**: `augLagCol`,
   `augLagColGrad`, matching identities with `augLagGrad`, clamped `max(·, 0)` form, and
   `dualSlack`, together with `HasGradientAt`, `HasFDerivAt`, `gradient`, `ContDiff ℝ 1`,
   local-extremum criticality, and `meetsSubproblemStop`.
3. **Incremental evaluations and matrix-vector factorization (Section 3.5)**: `eqColMat`,
   `ineqColMat`, `diagA`, `diagB`, rank-2 matrix difference identity
   (`toMatrix_bmFactor_replaceCol_sub_rank_two`), incremental constraint updates
   (`eqOp_bmFactor_replaceCol_incr`, `ineqOp_bmFactor_replaceCol_incr`), and gradient factorization
   (`augLagColGrad_eq_colMat_mulVec`).
4. **Algorithm 1 outer iteration (`AugMixingState`, `augMixingOuterStep`)**: `augMixingInit`,
   `IsSweepUpdate`, `augMixingOuterStep`, preservation of `0 ≤ y_b` and `0 < μ` under
   `AugMixingParams.IsWellFormed`, and KKT fixed-point consistency.
5. **Concrete witness**: `columnUpdates_fin2_witness` on non-degenerate `Fin 2` instances.

## Main declarations

- `Papers.arxiv_2507_20386.col`, `Papers.arxiv_2507_20386.replaceCol`,
  `Papers.arxiv_2507_20386.HasUnitCols`, `Papers.arxiv_2507_20386.IsUnitDiagSdpFeasible`,
  `Papers.arxiv_2507_20386.mixingGrad`, `Papers.arxiv_2507_20386.mixingConst`,
  `Papers.arxiv_2507_20386.mixingColUpdate`,
  `Papers.arxiv_2507_20386.inner_bmFactor_replaceCol_eq`,
  `Papers.arxiv_2507_20386.inner_bmFactor_replaceCol_le_mixingColUpdate`,
  `Papers.arxiv_2507_20386.inner_bmFactor_lt_replaceCol_mixingColUpdate`.
- `Papers.arxiv_2507_20386.augLagCol`, `Papers.arxiv_2507_20386.augLagColGrad`,
  `Papers.arxiv_2507_20386.augLagColGrad_eq_col_augLagGrad`,
  `Papers.arxiv_2507_20386.hasFDerivAt_augLagCol`,
  `Papers.arxiv_2507_20386.hasGradientAt_augLagCol`,
  `Papers.arxiv_2507_20386.gradient_augLagCol`,
  `Papers.arxiv_2507_20386.contDiff_augLagCol`,
  `Papers.arxiv_2507_20386.meetsSubproblemStop`.
- `Papers.arxiv_2507_20386.eqColMat`, `Papers.arxiv_2507_20386.ineqColMat`,
  `Papers.arxiv_2507_20386.diagA`, `Papers.arxiv_2507_20386.diagB`,
  `Papers.arxiv_2507_20386.toMatrix_bmFactor_replaceCol_sub_rank_two`,
  `Papers.arxiv_2507_20386.eqOp_bmFactor_replaceCol_incr`,
  `Papers.arxiv_2507_20386.ineqOp_bmFactor_replaceCol_incr`,
  `Papers.arxiv_2507_20386.augLagColGrad_eq_colMat_mulVec`.
- `Papers.arxiv_2507_20386.AugMixingState`, `Papers.arxiv_2507_20386.augMixingInit`,
  `Papers.arxiv_2507_20386.IsColUpdateValid`, `Papers.arxiv_2507_20386.IsSweepUpdate`,
  `Papers.arxiv_2507_20386.augMixingOuterStep`,
  `Papers.arxiv_2507_20386.IsAugMixingOuterStep`,
  `Papers.arxiv_2507_20386.augMixingOuterStep_kkt_consistency`,
  `Papers.arxiv_2507_20386.columnUpdates_fin2_witness`.

## Source correspondence

- Section 2.2 (Mixing Method): Sections 1–2 (`col`, `replaceCol`, `HasUnitCols`, `mixingGrad`,
  `mixingColUpdate`, global maximizer and strict increase).
- Section 3.3 (Column updates): Section 3 (`augLagCol`, `augLagColGrad`, analytic derivatives,
  `meetsSubproblemStop`).
- Section 3.5 (Incremental updates and Algorithm 1): Sections 4–5 (`eqColMat`, `ineqColMat`,
  incremental rank-2 updates, `AugMixingState`, `IsSweepUpdate`, `augMixingOuterStep`).

## Formalization Notes

None.
-/

public section

open Matrix Set Filter Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius Gradient

namespace Papers.arxiv_2507_20386

/-! ### 1. Column extraction and replacement on `Matrix (Fin k) (Fin n) ℝ` -/

section ColumnOps

variable {k n : ℕ}

/-- Extract column `i` of $V \in \mathbb{R}^{k \times n}$ in `EuclideanSpace ℝ (Fin k)`. -/
@[expose] def col (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun q ↦ V q i

/-- Definitional formula for `col`. -/
lemma col_def (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) :
    col V i = WithLp.toLp 2 fun q ↦ V q i := rfl
/-- Coordinate evaluation of `col`. -/
@[simp, grind =] lemma col_apply (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (q : Fin k) :
    (col V i).ofLp q = V q i := rfl
/-- `col` maps `0` to `0`. -/
@[simp] lemma col_zero (i : Fin n) : col (0 : Matrix (Fin k) (Fin n) ℝ) i = 0 := by ext q; simp
/-- Additivity of `col` in the matrix argument. -/
lemma col_add (V W : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) :
    col (V + W) i = col V i + col W i := by ext q; simp
/-- Subtraction compatibility of `col`. -/
lemma col_sub (V W : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) :
    col (V - W) i = col V i - col W i := by ext q; simp
/-- Scalar homogeneity of `col`. -/
lemma col_smul (c : ℝ) (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) :
    col (c • V) i = c • col V i := by ext q; simp
/-- Two matrices are equal if and only if all corresponding columns agree. -/
theorem ext_col {V W : Matrix (Fin k) (Fin n) ℝ} (h : ∀ i, col V i = col W i) : V = W := by
  ext q i; exact congrArg (fun u : EuclideanSpace ℝ (Fin k) ↦ u.ofLp q) (h i)
/-- Continuity of `V ↦ col V i` on `Matrix (Fin k) (Fin n) ℝ`. -/
theorem continuous_col (i : Fin n) : Continuous (fun V : Matrix (Fin k) (Fin n) ℝ ↦ col V i) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp
    (continuous_pi fun q ↦ (continuous_apply i).comp (continuous_apply q))

/-- Replace column `i` of $V \in \mathbb{R}^{k \times n}$ by $v \in \mathbb{R}^k$, yielding
$\overline{V}(v_i) = (v_1 \mid \cdots \mid v \mid \cdots \mid v_n)$. -/
@[expose] def replaceCol (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (v : EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun q j ↦ if j = i then v.ofLp q else V q j
/-- Definitional formula for `replaceCol`. -/
lemma replaceCol_def (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (v : EuclideanSpace ℝ (Fin k)) :
    replaceCol V i v = Matrix.of fun q j ↦ if j = i then v.ofLp q else V q j := rfl
/-- Entrywise evaluation of `replaceCol`. -/
@[simp, grind =] lemma replaceCol_apply (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n)
    (v : EuclideanSpace ℝ (Fin k)) (q : Fin k) (j : Fin n) :
    replaceCol V i v q j = if j = i then v.ofLp q else V q j := rfl
/-- Extracting column `i` after `replaceCol V i v` recovers `v`. -/
theorem col_replaceCol_same (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n)
    (v : EuclideanSpace ℝ (Fin k)) : col (replaceCol V i v) i = v := by ext q; simp
/-- Extracting column `j ≠ i` after `replaceCol V i v` recovers `col V j`. -/
theorem col_replaceCol_ne (V : Matrix (Fin k) (Fin n) ℝ) {i j : Fin n} (hji : j ≠ i)
    (v : EuclideanSpace ℝ (Fin k)) : col (replaceCol V i v) j = col V j := by ext q; simp [hji]
/-- Replacing column `i` by `col V i` leaves `V` unchanged. -/
theorem replaceCol_col_self (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) :
    replaceCol V i (col V i) = V := by ext q j; by_cases h : j = i <;> simp [h]
/-- Repeated replacement at the same column `i` overwrites the earlier replacement. -/
theorem replaceCol_replaceCol (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n)
    (u v : EuclideanSpace ℝ (Fin k)) :
    replaceCol (replaceCol V i u) i v = replaceCol V i v := by
  ext q j; by_cases h : j = i <;> simp [h]
/-- Column replacements at distinct columns commute. -/
theorem replaceCol_replaceCol_comm (V : Matrix (Fin k) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j)
    (u v : EuclideanSpace ℝ (Fin k)) :
    replaceCol (replaceCol V i u) j v = replaceCol (replaceCol V j v) i u := by
  ext q r; by_cases hr1 : r = j <;> by_cases hr2 : r = i <;> simp_all
/-- Entry `(i, j)` of `(bmFactor V).toMatrix` equals `⟪col V i, col V j⟫_ℝ`. -/
theorem toMatrix_bmFactor_eq_inner_col (V : Matrix (Fin k) (Fin n) ℝ) (i j : Fin n) :
    (bmFactor V).toMatrix i j = ⟪col V i, col V j⟫_ℝ := by
  rw [toMatrix_bmFactor_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun q _ ↦ by simp [mul_comm]
/-- Diagonal entry `(i, i)` of `(bmFactor V).toMatrix` equals `‖col V i‖ ^ 2`. -/
theorem toMatrix_bmFactor_diag (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) :
    (bmFactor V).toMatrix i i = ‖col V i‖ ^ 2 := by
  rw [toMatrix_bmFactor_eq_inner_col, real_inner_self_eq_norm_sq]

/-- Single-column zero-matrix insertion embedding
$h \mapsto (0 \mid \cdots \mid h \mid \cdots \mid 0) \in \mathbb{R}^{k \times n}$. -/
@[expose] def insertCol (i : Fin n) (h : EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun q j ↦ if j = i then h.ofLp q else 0
/-- Definitional formula for `insertCol`. -/
lemma insertCol_def (i : Fin n) (h : EuclideanSpace ℝ (Fin k)) :
    insertCol i h = Matrix.of fun q j ↦ if j = i then h.ofLp q else 0 := rfl
/-- Entrywise evaluation of `insertCol`. -/
@[simp, grind =] lemma insertCol_apply (i : Fin n) (h : EuclideanSpace ℝ (Fin k))
    (q : Fin k) (j : Fin n) : insertCol i h q j = if j = i then h.ofLp q else 0 := rfl
/-- Additive decomposition `replaceCol V i v = replaceCol V i 0 + insertCol i v`. -/
theorem replaceCol_eq_add_insertCol (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n)
    (v : EuclideanSpace ℝ (Fin k)) : replaceCol V i v = replaceCol V i 0 + insertCol i v := by
  ext q j; by_cases h : j = i <;> simp [h]
/-- Difference of two `replaceCol` matrices at column `i` is `insertCol i (v - u)`. -/
theorem replaceCol_sub_replaceCol (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n)
    (v u : EuclideanSpace ℝ (Fin k)) :
    replaceCol V i v - replaceCol V i u = insertCol i (v - u) := by
  ext q j; by_cases h : j = i <;> simp [h]
/-- Under the Frobenius norm, `‖insertCol i h‖ = ‖h‖`. -/
theorem norm_insertCol (i : Fin n) (h : EuclideanSpace ℝ (Fin k)) : ‖insertCol i h‖ = ‖h‖ := by
  refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (norm_nonneg _)
  all_goals
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply]
    have hsum : (∑ q : Fin k, ∑ j : Fin n, insertCol i h q j * insertCol i h q j) =
        ∑ q : Fin k, ⟪h.ofLp q, h.ofLp q⟫_ℝ := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp only [insertCol_apply, ↓reduceIte, RCLike.inner_apply, conj_trivial]
    rw [hsum]
/-- Continuity of `v ↦ replaceCol V i v` in the matrix topology. -/
theorem continuous_replaceCol (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) :
    Continuous (fun v : EuclideanSpace ℝ (Fin k) ↦ replaceCol V i v) := by
  refine continuous_pi fun q ↦ continuous_pi fun j ↦ ?_
  by_cases hj : j = i
  · simp only [replaceCol_apply, hj, ↓reduceIte]
    exact PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) q
  · simp only [replaceCol_apply, hj, ↓reduceIte]; exact continuous_const

end ColumnOps

/-! ### 2. Mixing Method unit-sphere formulation and closed-form column maximizer -/

section MixingMethod

variable {k n : ℕ}

/-- Columnwise unit-norm feasibility $\lVert v_i \rVert_2 = 1$ for all $i \in [n]$. -/
@[expose] def HasUnitCols (V : Matrix (Fin k) (Fin n) ℝ) : Prop := ∀ i : Fin n, ‖col V i‖ = 1
/-- Definitional formula for `HasUnitCols`. -/
lemma hasUnitCols_def (V : Matrix (Fin k) (Fin n) ℝ) :
    HasUnitCols V = (∀ i : Fin n, ‖col V i‖ = 1) := rfl
/-- Characterization of `HasUnitCols`. -/
@[simp, grind =] lemma hasUnitCols_iff (V : Matrix (Fin k) (Fin n) ℝ) :
    HasUnitCols V ↔ ∀ i : Fin n, ‖col V i‖ = 1 := Iff.rfl

/-- Primal feasibility for unit-diagonal SDPs: $X \in \mathcal{S}_+^n$ and $X_{ii} = 1$. -/
@[expose] def IsUnitDiagSdpFeasible (X : Matrix.SymmFrobenius (Fin n)) : Prop :=
  X ∈ ProperCone.psdCone (Fin n) ∧ ∀ i : Fin n, X.toMatrix i i = 1
/-- Definitional formula for `IsUnitDiagSdpFeasible`. -/
lemma isUnitDiagSdpFeasible_def (X : Matrix.SymmFrobenius (Fin n)) : IsUnitDiagSdpFeasible X =
    (X ∈ ProperCone.psdCone (Fin n) ∧ ∀ i : Fin n, X.toMatrix i i = 1) := rfl
/-- Characterization of `IsUnitDiagSdpFeasible`. -/
@[simp, grind =] lemma isUnitDiagSdpFeasible_iff (X : Matrix.SymmFrobenius (Fin n)) :
    IsUnitDiagSdpFeasible X ↔
      X ∈ ProperCone.psdCone (Fin n) ∧ ∀ i : Fin n, X.toMatrix i i = 1 := Iff.rfl

/-- `HasUnitCols V` holds if and only if every diagonal entry of `bmFactor V` equals `1`. -/
theorem hasUnitCols_iff_bmFactor_diag (V : Matrix (Fin k) (Fin n) ℝ) :
    HasUnitCols V ↔ ∀ i : Fin n, (bmFactor V).toMatrix i i = 1 := by
  rw [hasUnitCols_iff]
  refine forall_congr' fun i ↦ ?_
  rw [toMatrix_bmFactor_diag]
  refine ⟨fun h ↦ by rw [h, one_pow], fun h ↦ ?_⟩
  have hn : 0 ≤ ‖col V i‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖col V i‖ - 1)]
/-- `V` has unit columns if and only if `bmFactor V` is feasible for the unit-diagonal SDP. -/
theorem hasUnitCols_iff_isUnitDiagSdpFeasible (V : Matrix (Fin k) (Fin n) ℝ) :
    HasUnitCols V ↔ IsUnitDiagSdpFeasible (bmFactor V) := by
  rw [hasUnitCols_iff_bmFactor_diag, isUnitDiagSdpFeasible_iff]
  exact ⟨fun h ↦ ⟨bmFactor_mem_psdCone V, h⟩, fun h ↦ h.2⟩
/-- Replacing column `i` of a unit-column matrix by a unit vector `v` preserves `HasUnitCols`. -/
theorem hasUnitCols_replaceCol {V : Matrix (Fin k) (Fin n) ℝ} (hV : HasUnitCols V) (i : Fin n)
    {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) : HasUnitCols (replaceCol V i v) := fun j ↦ by
  by_cases hji : j = i
  · subst hji; rwa [col_replaceCol_same]
  · rw [col_replaceCol_ne V hji]; exact hV j
/-- Quadratic Burer–Monteiro objective decomposition $\langle C, V^\top V \rangle =
\sum_{i,j=1}^n C_{ij} \langle v_i, v_j \rangle$. -/
theorem inner_bmFactor_eq_sum (C : Matrix.SymmFrobenius (Fin n)) (V : Matrix (Fin k) (Fin n) ℝ) :
    inner ℝ C (bmFactor V) =
      ∑ i : Fin n, ∑ j : Fin n, C.toMatrix i j * ⟪col V i, col V j⟫_ℝ := by
  rw [Matrix.SymmFrobenius.inner_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [toMatrix_bmFactor_eq_inner_col]

/-- Mixing-method column objective gradient $g = \sum_{j \neq i} C_{ij} v_j \in \mathbb{R}^k$. -/
@[expose] def mixingGrad (C : Matrix.SymmFrobenius (Fin n)) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) : EuclideanSpace ℝ (Fin k) :=
  ∑ j ∈ Finset.univ.erase i, C.toMatrix i j • col V j
/-- Definitional formula for `mixingGrad`. -/
lemma mixingGrad_def (C : Matrix.SymmFrobenius (Fin n)) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) : mixingGrad C V i = ∑ j ∈ Finset.univ.erase i, C.toMatrix i j • col V j := rfl
/-- `mixingGrad C V i` is independent of column `i` of `V`. -/
theorem mixingGrad_replaceCol_self (C : Matrix.SymmFrobenius (Fin n))
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (v : EuclideanSpace ℝ (Fin k)) :
    mixingGrad C (replaceCol V i v) i = mixingGrad C V i := by
  rw [mixingGrad_def, mixingGrad_def]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [col_replaceCol_ne V (Finset.ne_of_mem_erase hj)]

/-- Off-`i` constant part $\sum_{r \neq i, s \neq i} C_{rs} \langle v_r, v_s \rangle$. -/
@[expose]
noncomputable def mixingConst (C : Matrix.SymmFrobenius (Fin n)) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) : ℝ :=
  ∑ r ∈ Finset.univ.erase i, ∑ s ∈ Finset.univ.erase i, C.toMatrix r s * ⟪col V r, col V s⟫_ℝ
/-- Definitional formula for `mixingConst`. -/
lemma mixingConst_def (C : Matrix.SymmFrobenius (Fin n)) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) : mixingConst C V i = ∑ r ∈ Finset.univ.erase i, ∑ s ∈ Finset.univ.erase i,
      C.toMatrix r s * ⟪col V r, col V s⟫_ℝ := rfl
/-- `mixingConst C V i` is independent of column `i` of `V`. -/
theorem mixingConst_replaceCol_self (C : Matrix.SymmFrobenius (Fin n))
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (v : EuclideanSpace ℝ (Fin k)) :
    mixingConst C (replaceCol V i v) i = mixingConst C V i := by
  rw [mixingConst_def, mixingConst_def]
  exact Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ by
    rw [col_replaceCol_ne V (Finset.ne_of_mem_erase hr),
      col_replaceCol_ne V (Finset.ne_of_mem_erase hs)]

/-- Exact quadratic decomposition of $\langle C, \overline{V}(v)^\top \overline{V}(v) \rangle$:
$\langle C, \overline{V}(v)^\top \overline{V}(v) \rangle =
C_{ii} \lVert v \rVert^2 + 2 \langle g, v \rangle + \mathrm{const}$. -/
theorem inner_bmFactor_replaceCol_eq (C : Matrix.SymmFrobenius (Fin n))
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (v : EuclideanSpace ℝ (Fin k)) :
    inner ℝ C (bmFactor (replaceCol V i v)) =
      C.toMatrix i i * ‖v‖ ^ 2 + 2 * ⟪mixingGrad C V i, v⟫_ℝ + mixingConst C V i := by
  rw [inner_bmFactor_eq_sum]
  let W := replaceCol V i v
  have hsplit_outer :
      (∑ r : Fin n, ∑ s : Fin n, C.toMatrix r s * ⟪col W r, col W s⟫_ℝ) =
        (∑ s : Fin n, C.toMatrix i s * ⟪col W i, col W s⟫_ℝ) +
        ∑ r ∈ Finset.univ.erase i, ∑ s : Fin n, C.toMatrix r s * ⟪col W r, col W s⟫_ℝ :=
    (Finset.add_sum_erase Finset.univ
      (fun r ↦ ∑ s : Fin n, C.toMatrix r s * ⟪col W r, col W s⟫_ℝ) (Finset.mem_univ i)).symm
  have hsplit_i :
      (∑ s : Fin n, C.toMatrix i s * ⟪col W i, col W s⟫_ℝ) =
        C.toMatrix i i * ⟪col W i, col W i⟫_ℝ +
        ∑ s ∈ Finset.univ.erase i, C.toMatrix i s * ⟪col W i, col W s⟫_ℝ :=
    (Finset.add_sum_erase Finset.univ
      (fun s ↦ C.toMatrix i s * ⟪col W i, col W s⟫_ℝ) (Finset.mem_univ i)).symm
  have hsplit_rest :
      (∑ r ∈ Finset.univ.erase i, ∑ s : Fin n, C.toMatrix r s * ⟪col W r, col W s⟫_ℝ) =
        (∑ r ∈ Finset.univ.erase i, C.toMatrix r i * ⟪col W r, col W i⟫_ℝ) +
        ∑ r ∈ Finset.univ.erase i, ∑ s ∈ Finset.univ.erase i,
          C.toMatrix r s * ⟪col W r, col W s⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.add_sum_erase Finset.univ
      (fun s ↦ C.toMatrix r s * ⟪col W r, col W s⟫_ℝ) (Finset.mem_univ i)).symm
  have hdiag : C.toMatrix i i * ⟪col W i, col W i⟫_ℝ = C.toMatrix i i * ‖v‖ ^ 2 := by
    rw [show W = replaceCol V i v from rfl, col_replaceCol_same, real_inner_self_eq_norm_sq]
  have hcross1 :
      (∑ s ∈ Finset.univ.erase i, C.toMatrix i s * ⟪col W i, col W s⟫_ℝ) =
        ⟪mixingGrad C V i, v⟫_ℝ := by
    rw [mixingGrad_def, sum_inner]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, show W = replaceCol V i v from rfl,
      col_replaceCol_same, col_replaceCol_ne V (Finset.ne_of_mem_erase hs), real_inner_comm]
  have hcross2 :
      (∑ r ∈ Finset.univ.erase i, C.toMatrix r i * ⟪col W r, col W i⟫_ℝ) =
        ⟪mixingGrad C V i, v⟫_ℝ := by
    rw [mixingGrad_def, sum_inner]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, C.toMatrix_apply_comm r i,
      show W = replaceCol V i v from rfl, col_replaceCol_same,
      col_replaceCol_ne V (Finset.ne_of_mem_erase hr)]
  have hconst :
      (∑ r ∈ Finset.univ.erase i, ∑ s ∈ Finset.univ.erase i,
        C.toMatrix r s * ⟪col W r, col W s⟫_ℝ) = mixingConst C V i := by
    rw [← mixingConst_replaceCol_self C V i v, mixingConst_def]
  rw [hsplit_outer, hsplit_i, hsplit_rest, hdiag, hcross1, hcross2, hconst]; ring

/-- On the unit sphere, comparing $\langle C, \overline{V}(u)^\top \overline{V}(u) \rangle$ and
$\langle C, \overline{V}(v)^\top \overline{V}(v) \rangle$ reduces to
$\langle g, u \rangle \le \langle g, v \rangle$. -/
theorem inner_bmFactor_replaceCol_le_iff_of_unit (C : Matrix.SymmFrobenius (Fin n))
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) {u v : EuclideanSpace ℝ (Fin k)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    inner ℝ C (bmFactor (replaceCol V i u)) ≤ inner ℝ C (bmFactor (replaceCol V i v)) ↔
      ⟪mixingGrad C V i, u⟫_ℝ ≤ ⟪mixingGrad C V i, v⟫_ℝ := by
  rw [inner_bmFactor_replaceCol_eq, inner_bmFactor_replaceCol_eq, hu, hv, one_pow]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strict unit-sphere comparison reduces to $\langle g, u \rangle < \langle g, v \rangle$. -/
theorem inner_bmFactor_replaceCol_lt_iff_of_unit (C : Matrix.SymmFrobenius (Fin n))
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) {u v : EuclideanSpace ℝ (Fin k)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    inner ℝ C (bmFactor (replaceCol V i u)) < inner ℝ C (bmFactor (replaceCol V i v)) ↔
      ⟪mixingGrad C V i, u⟫_ℝ < ⟪mixingGrad C V i, v⟫_ℝ := by
  rw [inner_bmFactor_replaceCol_eq, inner_bmFactor_replaceCol_eq, hu, hv, one_pow]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Closed-form Mixing Method column update $v_i^* = \lVert g \rVert_2^{-1} g$. -/
@[expose] noncomputable def mixingColUpdate (C : Matrix.SymmFrobenius (Fin n))
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin k) :=
  ‖mixingGrad C V i‖⁻¹ • mixingGrad C V i

/-- Definitional formula for `mixingColUpdate`. -/
lemma mixingColUpdate_def (C : Matrix.SymmFrobenius (Fin n)) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) : mixingColUpdate C V i = ‖mixingGrad C V i‖⁻¹ • mixingGrad C V i := rfl

/-- When `mixingGrad C V i ≠ 0`, `mixingColUpdate C V i` has unit Euclidean norm. -/
theorem norm_mixingColUpdate (C : Matrix.SymmFrobenius (Fin n)) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (hg : mixingGrad C V i ≠ 0) : ‖mixingColUpdate C V i‖ = 1 := by
  rw [mixingColUpdate_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]

/-- The closed-form Mixing Method update preserves `HasUnitCols` whenever
`mixingGrad C V i ≠ 0`. -/
theorem hasUnitCols_replaceCol_mixingColUpdate (C : Matrix.SymmFrobenius (Fin n))
    {V : Matrix (Fin k) (Fin n) ℝ} (hV : HasUnitCols V) (i : Fin n)
    (hg : mixingGrad C V i ≠ 0) : HasUnitCols (replaceCol V i (mixingColUpdate C V i)) :=
  hasUnitCols_replaceCol hV i (norm_mixingColUpdate C V i hg)

/-- Inner product of `mixingGrad C V i` with `mixingColUpdate C V i` equals `‖mixingGrad C V i‖`. -/
theorem inner_mixingGrad_mixingColUpdate (C : Matrix.SymmFrobenius (Fin n))
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (hg : mixingGrad C V i ≠ 0) :
    ⟪mixingGrad C V i, mixingColUpdate C V i⟫_ℝ = ‖mixingGrad C V i‖ := by
  rw [mixingColUpdate_def, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]

/-- Unit-sphere Cauchy–Schwarz equality characterization: if `‖u‖ = 1` and `g ≠ 0`, then
`⟪g, u⟫_ℝ = ‖g‖` if and only if `u = ‖g‖⁻¹ • g`. -/
theorem inner_eq_norm_iff_eq_unit_smul {g u : EuclideanSpace ℝ (Fin k)}
    (hg : g ≠ 0) (hu : ‖u‖ = 1) : ⟪g, u⟫_ℝ = ‖g‖ ↔ u = ‖g‖⁻¹ • g := by
  have hg_ne : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  constructor
  · intro heq
    have hu_g : ⟪u, g⟫_ℝ = ‖g‖ := by rw [real_inner_comm, heq]
    have hdiff : ‖u - ‖g‖⁻¹ • g‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu, one_pow, inner_smul_right, hu_g, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g)), inv_mul_cancel₀ hg_ne, one_pow]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  · rintro rfl
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hg_ne, one_mul]

/-- **Global unit-sphere optimality of `mixingColUpdate`**: for any `g = mixingGrad C V i ≠ 0`,
`mixingColUpdate C V i` globally maximizes `v ↦ inner ℝ C (bmFactor (replaceCol V i v))` over
the unit sphere `{v | ‖v‖ = 1}`. -/
theorem inner_bmFactor_replaceCol_le_mixingColUpdate (C : Matrix.SymmFrobenius (Fin n))
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (hg : mixingGrad C V i ≠ 0)
    {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) :
    inner ℝ C (bmFactor (replaceCol V i v)) ≤
      inner ℝ C (bmFactor (replaceCol V i (mixingColUpdate C V i))) := by
  rw [inner_bmFactor_replaceCol_le_iff_of_unit C V i hv (norm_mixingColUpdate C V i hg),
    inner_mixingGrad_mixingColUpdate C V i hg]
  simpa only [hv, mul_one] using real_inner_le_norm (mixingGrad C V i) v

/-- Nondecreasing objective along a Mixing Method column update when `‖col V i‖ = 1` and
`mixingGrad C V i ≠ 0`. -/
theorem inner_bmFactor_le_replaceCol_mixingColUpdate (C : Matrix.SymmFrobenius (Fin n))
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (hg : mixingGrad C V i ≠ 0)
    (hvi : ‖col V i‖ = 1) :
    inner ℝ C (bmFactor V) ≤
      inner ℝ C (bmFactor (replaceCol V i (mixingColUpdate C V i))) := by
  conv_lhs => rw [← replaceCol_col_self V i]
  exact inner_bmFactor_replaceCol_le_mixingColUpdate C V i hg hvi

/-- **Strict objective improvement of the Mixing Method update**: whenever `mixingGrad C V i ≠ 0`,
`‖col V i‖ = 1`, and `col V i ≠ mixingColUpdate C V i`, replacing column `i` by
`mixingColUpdate C V i` strictly increases `inner ℝ C (bmFactor V)`. -/
theorem inner_bmFactor_lt_replaceCol_mixingColUpdate (C : Matrix.SymmFrobenius (Fin n))
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (hg : mixingGrad C V i ≠ 0)
    (hvi : ‖col V i‖ = 1) (hne : col V i ≠ mixingColUpdate C V i) :
    inner ℝ C (bmFactor V) <
      inner ℝ C (bmFactor (replaceCol V i (mixingColUpdate C V i))) := by
  conv_lhs => rw [← replaceCol_col_self V i]
  rw [inner_bmFactor_replaceCol_lt_iff_of_unit C V i hvi (norm_mixingColUpdate C V i hg),
    inner_mixingGrad_mixingColUpdate C V i hg]
  have hle : ⟪mixingGrad C V i, col V i⟫_ℝ ≤ ‖mixingGrad C V i‖ := by
    simpa only [hvi, mul_one] using real_inner_le_norm (mixingGrad C V i) (col V i)
  exact lt_of_le_of_ne hle fun heq ↦ hne ((inner_eq_norm_iff_eq_unit_smul hg hvi).mp heq)

end MixingMethod

/-! ### 3. Single-column Augmented Lagrangian subproblem, gradient, and stopping test -/

section ColumnSubproblem

variable {k n mₐ m_b : ℕ}

/-- Restricted single-column Augmented Lagrangian subproblem objective
$v \mapsto \mathcal{L}(\overline{V}(v), y^a, y^b; \mu)$. -/
@[expose] noncomputable def augLagCol (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    (μ : ℝ) (v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  augLag P (replaceCol V i v) yₐ y_b μ

/-- Definitional formula for `augLagCol`. -/
lemma augLagCol_def (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin k)) :
    augLagCol P V i yₐ y_b μ v = augLag P (replaceCol V i v) yₐ y_b μ := rfl

/-- Evaluation formula for `augLagCol`. -/
@[simp, grind =] lemma augLagCol_apply (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin k)) :
    augLagCol P V i yₐ y_b μ v = augLag P (replaceCol V i v) yₐ y_b μ := rfl

/-- Evaluating `augLagCol` at `col V i` recovers `augLag P V yₐ y_b μ`. -/
theorem augLagCol_col (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    augLagCol P V i yₐ y_b μ (col V i) = augLag P V yₐ y_b μ := by
  rw [augLagCol_apply, replaceCol_col_self]

/-- Explicit partial gradient $\nabla_{v_i} \mathcal{L}(\overline{V}(v), y^a, y^b; \mu) \in
\mathbb{R}^k$ of the column subproblem. -/
@[expose] noncomputable def augLagColGrad (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    (μ : ℝ) (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 ((2 : ℝ) • (replaceCol V i v *ᵥ ((fun s : Fin n ↦ P.C.toMatrix s i) -
    (∑ r : Fin mₐ,
      (yₐ.ofLp r + μ * (P.a r - (P.eqOp (bmFactor (replaceCol V i v))).ofLp r)) •
        (fun s : Fin n ↦ (P.A r).toMatrix s i)) -
    ∑ j ∈ activeIneqFinset P (replaceCol V i v) y_b μ,
      (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor (replaceCol V i v))).ofLp j)) •
        (fun s : Fin n ↦ (P.B j).toMatrix s i))))

/-- Definitional formula for `augLagColGrad`. -/
lemma augLagColGrad_def (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin k)) :
    augLagColGrad P V i yₐ y_b μ v =
      WithLp.toLp 2 ((2 : ℝ) • (replaceCol V i v *ᵥ ((fun s : Fin n ↦ P.C.toMatrix s i) -
        (∑ r : Fin mₐ,
          (yₐ.ofLp r + μ * (P.a r - (P.eqOp (bmFactor (replaceCol V i v))).ofLp r)) •
            (fun s : Fin n ↦ (P.A r).toMatrix s i)) -
        ∑ j ∈ activeIneqFinset P (replaceCol V i v) y_b μ,
          (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor (replaceCol V i v))).ofLp j)) •
            (fun s : Fin n ↦ (P.B j).toMatrix s i)))) := rfl

/-- Coordinate evaluation of `augLagColGrad`. -/
@[simp, grind =] lemma augLagColGrad_apply (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin k)) (q : Fin k) :
    (augLagColGrad P V i yₐ y_b μ v).ofLp q =
      2 * (replaceCol V i v *ᵥ ((fun s : Fin n ↦ P.C.toMatrix s i) -
        (∑ r : Fin mₐ,
          (yₐ.ofLp r + μ * (P.a r - (P.eqOp (bmFactor (replaceCol V i v))).ofLp r)) •
            (fun s : Fin n ↦ (P.A r).toMatrix s i)) -
        ∑ j ∈ activeIneqFinset P (replaceCol V i v) y_b μ,
          (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor (replaceCol V i v))).ofLp j)) •
            (fun s : Fin n ↦ (P.B j).toMatrix s i))) q := rfl

/-- `augLagColGrad` equals column `i` of `augLagGrad P (replaceCol V i v) yₐ y_b μ`. -/
theorem augLagColGrad_eq_col_augLagGrad (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    augLagColGrad P V i yₐ y_b μ v = col (augLagGrad P (replaceCol V i v) yₐ y_b μ) i := by
  ext q; rw [augLagColGrad_apply, col_apply, augLagGrad_apply]; congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Continuous-multiplier form of `augLagColGrad` using clamped multipliers over `Fin m_b`. -/
theorem augLagColGrad_eq_sum_max (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    (μ : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    augLagColGrad P V i yₐ y_b μ v =
      WithLp.toLp 2 ((2 : ℝ) • (replaceCol V i v *ᵥ ((fun s : Fin n ↦ P.C.toMatrix s i) -
        (∑ r : Fin mₐ,
          (yₐ.ofLp r + μ * (P.a r - (P.eqOp (bmFactor (replaceCol V i v))).ofLp r)) •
            (fun s : Fin n ↦ (P.A r).toMatrix s i)) -
        ∑ j : Fin m_b,
          (max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor (replaceCol V i v))).ofLp j)) 0) •
            (fun s : Fin n ↦ (P.B j).toMatrix s i)))) := by
  rw [augLagColGrad_eq_col_augLagGrad, augLagGrad_eq_sum_max]
  ext q
  simp only [col_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.sum_apply, Pi.sub_apply, Finset.sum_apply]

/-- Dual-slack factorization of `augLagColGrad`:
`augLagColGrad` equals $2 \overline{V}(v) Z(y^{a,+}, y^{b,+})_{(i)}$. -/
theorem augLagColGrad_eq_dualSlack (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    (μ : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    augLagColGrad P V i yₐ y_b μ v =
      WithLp.toLp 2 ((2 : ℝ) • (replaceCol V i v *ᵥ fun s : Fin n ↦
        (P.dualSlack
          (yₐ + μ • (WithLp.toLp 2 P.a - P.eqOp (bmFactor (replaceCol V i v))))
          (WithLp.toLp 2 fun j : Fin m_b ↦
            max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor (replaceCol V i v))).ofLp j)) 0)
        ).toMatrix s i)) := by
  rw [augLagColGrad_eq_col_augLagGrad, augLagGrad_eq_dualSlack]
  ext q
  simp only [col_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply]

/-- Continuity of `v ↦ augLagColGrad P V i yₐ y_b μ v`. -/
theorem continuous_augLagColGrad (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin k) ↦ augLagColGrad P V i yₐ y_b μ v) := by
  have heq : (fun v : EuclideanSpace ℝ (Fin k) ↦ augLagColGrad P V i yₐ y_b μ v) =
      fun v ↦ col (augLagGrad P (replaceCol V i v) yₐ y_b μ) i :=
    funext (augLagColGrad_eq_col_augLagGrad P V i yₐ y_b μ)
  rw [heq]
  exact (continuous_col i).comp
    ((continuous_augLagGrad P yₐ y_b μ).comp (continuous_replaceCol V i))

/-- Exact Hilbert gradient `HasGradientAt` for `augLagCol P V i yₐ y_b μ` when `μ ≠ 0`. -/
theorem hasGradientAt_augLagCol_of_ne_zero (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : μ ≠ 0) (v : EuclideanSpace ℝ (Fin k)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin k) ↦ augLagCol P V i yₐ y_b μ w)
      (augLagColGrad P V i yₐ y_b μ v) v := by
  have hlo := (hasFDerivAt_augLag_of_ne_zero P (replaceCol V i v) yₐ y_b hμ).isLittleO
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hε := Asymptotics.isLittleO_iff.mp hlo hc
  rw [Metric.eventually_nhds_iff] at hε ⊢
  obtain ⟨δ, hδ, hball⟩ := hε
  refine ⟨δ, hδ, fun {w} hw ↦ ?_⟩
  have hdist : dist (replaceCol V i w) (replaceCol V i v) < δ := by
    rw [dist_eq_norm, replaceCol_sub_replaceCol, norm_insertCol, ← dist_eq_norm]
    exact hw
  have hbound := hball hdist
  have hclm : augLagGradCLM P (replaceCol V i v) yₐ y_b μ (replaceCol V i w - replaceCol V i v) =
      ⟪augLagColGrad P V i yₐ y_b μ v, w - v⟫_ℝ := by
    rw [replaceCol_sub_replaceCol, augLagGradCLM_apply, augLagColGrad_eq_col_augLagGrad,
      Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp only [insertCol_apply, ↓reduceIte, col_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm : ‖replaceCol V i w - replaceCol V i v‖ = ‖w - v‖ := by
    rw [replaceCol_sub_replaceCol, norm_insertCol]
  rw [augLagCol_apply, augLagCol_apply, ← hclm]
  rwa [← hnorm]

/-- Exact Hilbert gradient `HasGradientAt` for `augLagCol P V i yₐ y_b μ` when `0 < μ`. -/
theorem hasGradientAt_augLagCol (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    {μ : ℝ} (hμ : 0 < μ) (v : EuclideanSpace ℝ (Fin k)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin k) ↦ augLagCol P V i yₐ y_b μ w)
      (augLagColGrad P V i yₐ y_b μ v) v :=
  hasGradientAt_augLagCol_of_ne_zero P V i yₐ y_b hμ.ne' v

/-- Exact Fréchet derivative of `augLagCol P V i yₐ y_b μ` for any `μ ≠ 0`. -/
theorem hasFDerivAt_augLagCol_of_ne_zero (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : μ ≠ 0) (v : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin k) ↦ augLagCol P V i yₐ y_b μ w)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) (augLagColGrad P V i yₐ y_b μ v))
      v :=
  (hasGradientAt_augLagCol_of_ne_zero P V i yₐ y_b hμ v).hasFDerivAt

/-- Exact Fréchet derivative of `augLagCol P V i yₐ y_b μ` for any `0 < μ`. -/
theorem hasFDerivAt_augLagCol (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    {μ : ℝ} (hμ : 0 < μ) (v : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin k) ↦ augLagCol P V i yₐ y_b μ w)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) (augLagColGrad P V i yₐ y_b μ v))
      v :=
  hasFDerivAt_augLagCol_of_ne_zero P V i yₐ y_b hμ.ne' v

/-- Exact `gradient` identity for `augLagCol` when `μ ≠ 0`. -/
theorem gradient_augLagCol_of_ne_zero (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    {μ : ℝ} (hμ : μ ≠ 0) (v : EuclideanSpace ℝ (Fin k)) :
    gradient (fun w : EuclideanSpace ℝ (Fin k) ↦ augLagCol P V i yₐ y_b μ w) v =
      augLagColGrad P V i yₐ y_b μ v :=
  (hasGradientAt_augLagCol_of_ne_zero P V i yₐ y_b hμ v).gradient

/-- Exact `gradient` identity `∇ (augLagCol P V i yₐ y_b μ) v = augLagColGrad P V i yₐ y_b μ v`
for `0 < μ`. -/
theorem gradient_augLagCol (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    {μ : ℝ} (hμ : 0 < μ) (v : EuclideanSpace ℝ (Fin k)) :
    gradient (fun w : EuclideanSpace ℝ (Fin k) ↦ augLagCol P V i yₐ y_b μ w) v =
      augLagColGrad P V i yₐ y_b μ v :=
  gradient_augLagCol_of_ne_zero P V i yₐ y_b hμ.ne' v

/-- Continuous differentiability (`ContDiff ℝ 1`) of `augLagCol P V i yₐ y_b μ` for `μ ≠ 0`. -/
theorem contDiff_augLagCol_of_ne_zero (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    {μ : ℝ} (hμ : μ ≠ 0) :
    ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin k) ↦ augLagCol P V i yₐ y_b μ w) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun v ↦ (hasFDerivAt_augLagCol_of_ne_zero P V i yₐ y_b hμ v).differentiableAt, ?_⟩
  have hf : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin k) ↦ augLagCol P V i yₐ y_b μ w) =
      fun v ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))
        (augLagColGrad P V i yₐ y_b μ v) :=
    funext fun v ↦ (hasFDerivAt_augLagCol_of_ne_zero P V i yₐ y_b hμ v).fderiv
  rw [hf]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).continuous.comp
    (continuous_augLagColGrad P V i yₐ y_b μ)

/-- Continuous differentiability (`ContDiff ℝ 1`) of `augLagCol P V i yₐ y_b μ` for `0 < μ`. -/
theorem contDiff_augLagCol (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin k) ↦ augLagCol P V i yₐ y_b μ w) :=
  contDiff_augLagCol_of_ne_zero P V i yₐ y_b hμ.ne'

/-- First-order criticality at any local minimum of `augLagCol P V i yₐ y_b μ`. -/
theorem augLagColGrad_eq_zero_of_isLocalMin (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    {μ : ℝ} (hμ : 0 < μ) {v : EuclideanSpace ℝ (Fin k)}
    (hmin : IsLocalMin (fun w : EuclideanSpace ℝ (Fin k) ↦ augLagCol P V i yₐ y_b μ w) v) :
    augLagColGrad P V i yₐ y_b μ v = 0 := by
  have hd := hmin.hasFDerivAt_eq_zero (hasFDerivAt_augLagCol P V i yₐ y_b hμ v)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).injective (by simpa using hd)

/-- First-order criticality at any local maximum of `augLagCol P V i yₐ y_b μ`. -/
theorem augLagColGrad_eq_zero_of_isLocalMax (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    {μ : ℝ} (hμ : 0 < μ) {v : EuclideanSpace ℝ (Fin k)}
    (hmax : IsLocalMax (fun w : EuclideanSpace ℝ (Fin k) ↦ augLagCol P V i yₐ y_b μ w) v) :
    augLagColGrad P V i yₐ y_b μ v = 0 := by
  have hd := hmax.hasFDerivAt_eq_zero (hasFDerivAt_augLagCol P V i yₐ y_b hμ v)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).injective (by simpa using hd)

/-- Column stationarity at a KKT triple `(bmFactor V, yₐ, y_b)` for `0 < μ`. -/
theorem augLagColGrad_eq_zero_of_isKktTriple (P : MixedSdp n mₐ m_b)
    {V : Matrix (Fin k) (Fin n) ℝ} {yₐ : EuclideanSpace ℝ (Fin mₐ)}
    {y_b : EuclideanSpace ℝ (Fin m_b)} {μ : ℝ} (hμ : 0 < μ)
    (hkkt : P.IsKktTriple (bmFactor V) yₐ y_b) (i : Fin n) :
    augLagColGrad P V i yₐ y_b μ (col V i) = 0 := by
  rw [augLagColGrad_eq_col_augLagGrad, replaceCol_col_self,
    (augLagGrad_eq_zero_of_isKktTriple P hμ hkkt).2, col_zero]

/-- Subproblem stopping criterion
$\lVert \nabla_{v_i} \mathcal{L}(\overline{V}(v), y^a, y^b; \mu) \rVert_\infty <
\min\{\varepsilon,\, \delta \lVert \nabla_{v_i} \mathcal{L}(\overline{V}(v^{\mathrm{start}}),
y^a, y^b; \mu) \rVert_\infty\}$. -/
@[expose]
noncomputable def meetsSubproblemStop (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    (μ ε δ : ℝ) (vStart v : EuclideanSpace ℝ (Fin k)) : Prop :=
  vecMaxNorm (augLagColGrad P V i yₐ y_b μ v).ofLp <
    min ε (δ * vecMaxNorm (augLagColGrad P V i yₐ y_b μ vStart).ofLp)

/-- Definitional formula for `meetsSubproblemStop`. -/
lemma meetsSubproblemStop_def (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    (μ ε δ : ℝ) (vStart v : EuclideanSpace ℝ (Fin k)) :
    meetsSubproblemStop P V i yₐ y_b μ ε δ vStart v =
      (vecMaxNorm (augLagColGrad P V i yₐ y_b μ v).ofLp <
        min ε (δ * vecMaxNorm (augLagColGrad P V i yₐ y_b μ vStart).ofLp)) := rfl

/-- Characterization of `meetsSubproblemStop` as simultaneous absolute and relative bounds. -/
@[simp, grind =] lemma meetsSubproblemStop_iff (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ ε δ : ℝ) (vStart v : EuclideanSpace ℝ (Fin k)) :
    meetsSubproblemStop P V i yₐ y_b μ ε δ vStart v ↔
      vecMaxNorm (augLagColGrad P V i yₐ y_b μ v).ofLp < ε ∧
        vecMaxNorm (augLagColGrad P V i yₐ y_b μ v).ofLp <
          δ * vecMaxNorm (augLagColGrad P V i yₐ y_b μ vStart).ofLp := by
  rw [meetsSubproblemStop_def, lt_min_iff]

/-- If `vStart` is already stationary (`augLagColGrad ... vStart = 0`), then `meetsSubproblemStop`
never holds at any candidate `v`. -/
theorem not_meetsSubproblemStop_of_grad_start_eq_zero (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ ε δ : ℝ) {vStart : EuclideanSpace ℝ (Fin k)}
    (hvStart : augLagColGrad P V i yₐ y_b μ vStart = 0) (v : EuclideanSpace ℝ (Fin k)) :
    ¬ meetsSubproblemStop P V i yₐ y_b μ ε δ vStart v := by
  rw [meetsSubproblemStop_iff, hvStart]; intro h
  have hnn := vecMaxNorm_nonneg (augLagColGrad P V i yₐ y_b μ v).ofLp
  simp only [WithLp.ofLp_zero, vecMaxNorm_zero, mul_zero] at h; linarith [h.2]

/-- For `δ ≤ 1`, `vStart` never satisfies `meetsSubproblemStop` at itself. -/
theorem not_meetsSubproblemStop_self_of_le_one (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ ε : ℝ) {δ : ℝ} (hδ : δ ≤ 1)
    (vStart : EuclideanSpace ℝ (Fin k)) :
    ¬ meetsSubproblemStop P V i yₐ y_b μ ε δ vStart vStart := by
  rw [meetsSubproblemStop_iff]; intro h
  have hnn := vecMaxNorm_nonneg (augLagColGrad P V i yₐ y_b μ vStart).ofLp; nlinarith [h.2]

/-- Whenever `0 < ε`, `0 < δ`, and `vStart` has nonzero partial gradient, any exact stationary
point `v` satisfies `meetsSubproblemStop`. -/
theorem meetsSubproblemStop_of_grad_eq_zero (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {vStart v : EuclideanSpace ℝ (Fin k)} (hvStart : augLagColGrad P V i yₐ y_b μ vStart ≠ 0)
    (hv : augLagColGrad P V i yₐ y_b μ v = 0) :
    meetsSubproblemStop P V i yₐ y_b μ ε δ vStart v := by
  rw [meetsSubproblemStop_iff, hv, WithLp.ofLp_zero, vecMaxNorm_zero]
  refine ⟨hε, mul_pos hδ (lt_of_le_of_ne (vecMaxNorm_nonneg _) ?_)⟩
  intro h0; rw [eq_comm, vecMaxNorm_eq_zero_iff] at h0
  exact hvStart (WithLp.ofLp_injective 2 h0)

/-- Any local minimizer `v` of `augLagCol` satisfies `meetsSubproblemStop` when `0 < μ, ε, δ` and
`augLagColGrad ... vStart ≠ 0`. -/
theorem meetsSubproblemStop_of_isLocalMin (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    {μ ε δ : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (hδ : 0 < δ) {vStart v : EuclideanSpace ℝ (Fin k)}
    (hvStart : augLagColGrad P V i yₐ y_b μ vStart ≠ 0)
    (hmin : IsLocalMin (fun w : EuclideanSpace ℝ (Fin k) ↦ augLagCol P V i yₐ y_b μ w) v) :
    meetsSubproblemStop P V i yₐ y_b μ ε δ vStart v :=
  meetsSubproblemStop_of_grad_eq_zero P V i yₐ y_b μ hε hδ hvStart
    (augLagColGrad_eq_zero_of_isLocalMin P V i yₐ y_b hμ hmin)

/-- Tolerance monotonicity of `meetsSubproblemStop`. -/
theorem meetsSubproblemStop_mono (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ)
    {ε ε' δ δ' : ℝ} (hε : ε ≤ ε') (hδ : δ ≤ δ') {vStart v : EuclideanSpace ℝ (Fin k)}
    (h : meetsSubproblemStop P V i yₐ y_b μ ε δ vStart v) :
    meetsSubproblemStop P V i yₐ y_b μ ε' δ' vStart v := by
  rw [meetsSubproblemStop_iff] at h ⊢
  exact ⟨h.1.trans_le hε, h.2.trans_le (mul_le_mul_of_nonneg_right hδ (vecMaxNorm_nonneg _))⟩

/-- Coordinatewise bounds implied by `meetsSubproblemStop`. -/
theorem abs_augLagColGrad_lt_of_meetsSubproblemStop (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ ε δ : ℝ) {vStart v : EuclideanSpace ℝ (Fin k)}
    (h : meetsSubproblemStop P V i yₐ y_b μ ε δ vStart v) (q : Fin k) :
    |(augLagColGrad P V i yₐ y_b μ v).ofLp q| < ε ∧
      |(augLagColGrad P V i yₐ y_b μ v).ofLp q| <
        δ * vecMaxNorm (augLagColGrad P V i yₐ y_b μ vStart).ofLp := by
  rw [meetsSubproblemStop_iff] at h
  have hq := abs_le_vecMaxNorm (augLagColGrad P V i yₐ y_b μ v).ofLp q
  exact ⟨hq.trans_lt h.1, hq.trans_lt h.2⟩

end ColumnSubproblem

/-! ### 4. Incremental constraint updates and gradient matrix-vector factorization -/

section IncrementalUpdates

variable {k n mₐ m_b : ℕ}

/-- Column-stacked equality constraint matrix
$\hat{A}_i = ((A_1)_{(i)} \mid \cdots \mid (A_{m_a})_{(i)}) \in \mathbb{R}^{n \times m_a}$. -/
@[expose] def eqColMat (P : MixedSdp n mₐ m_b) (i : Fin n) : Matrix (Fin n) (Fin mₐ) ℝ :=
  Matrix.of fun r j ↦ (P.A j).toMatrix r i
/-- Definitional formula for `eqColMat`. -/
lemma eqColMat_def (P : MixedSdp n mₐ m_b) (i : Fin n) :
    eqColMat P i = Matrix.of fun r j ↦ (P.A j).toMatrix r i := rfl
/-- Entrywise evaluation of `eqColMat`. -/
@[simp, grind =] lemma eqColMat_apply (P : MixedSdp n mₐ m_b) (i : Fin n) (r : Fin n)
    (j : Fin mₐ) : eqColMat P i r j = (P.A j).toMatrix r i := rfl

/-- Column-stacked inequality constraint matrix
$\hat{B}_i = ((B_1)_{(i)} \mid \cdots \mid (B_{m_b})_{(i)}) \in \mathbb{R}^{n \times m_b}$. -/
@[expose] def ineqColMat (P : MixedSdp n mₐ m_b) (i : Fin n) : Matrix (Fin n) (Fin m_b) ℝ :=
  Matrix.of fun r j ↦ (P.B j).toMatrix r i
/-- Definitional formula for `ineqColMat`. -/
lemma ineqColMat_def (P : MixedSdp n mₐ m_b) (i : Fin n) :
    ineqColMat P i = Matrix.of fun r j ↦ (P.B j).toMatrix r i := rfl
/-- Entrywise evaluation of `ineqColMat`. -/
@[simp, grind =] lemma ineqColMat_apply (P : MixedSdp n mₐ m_b) (i : Fin n) (r : Fin n)
    (j : Fin m_b) : ineqColMat P i r j = (P.B j).toMatrix r i := rfl

/-- Vector of $i$-th diagonal entries $((A_j)_{(ii)})_{j=1}^{m_a}$. -/
@[expose] def diagA (P : MixedSdp n mₐ m_b) (i : Fin n) : Fin mₐ → ℝ := fun j ↦ (P.A j).toMatrix i i
/-- Definitional formula for `diagA`. -/
lemma diagA_def (P : MixedSdp n mₐ m_b) (i : Fin n) :
    diagA P i = fun j ↦ (P.A j).toMatrix i i := rfl
/-- Entrywise evaluation of `diagA`. -/
@[simp, grind =] lemma diagA_apply (P : MixedSdp n mₐ m_b) (i : Fin n) (j : Fin mₐ) :
    diagA P i j = (P.A j).toMatrix i i := rfl

/-- Vector of $i$-th diagonal entries $((B_j)_{(ii)})_{j=1}^{m_b}$. -/
@[expose]
def diagB (P : MixedSdp n mₐ m_b) (i : Fin n) : Fin m_b → ℝ := fun j ↦ (P.B j).toMatrix i i
/-- Definitional formula for `diagB`. -/
lemma diagB_def (P : MixedSdp n mₐ m_b) (i : Fin n) :
    diagB P i = fun j ↦ (P.B j).toMatrix i i := rfl
/-- Entrywise evaluation of `diagB`. -/
@[simp, grind =] lemma diagB_apply (P : MixedSdp n mₐ m_b) (i : Fin n) (j : Fin m_b) :
    diagB P i j = (P.B j).toMatrix i i := rfl

private lemma replaceCol_zero_transpose_mulVec (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n)
    (w : EuclideanSpace ℝ (Fin k)) (r : Fin n) :
    ((replaceCol V i 0)ᵀ *ᵥ w.ofLp) r = if r = i then 0 else ⟪col V r, w⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, replaceCol_apply]
  by_cases hri : r = i
  · simp [hri]
  · simp only [hri, ↓reduceIte, PiLp.inner_apply, col_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

/-- **Symmetric three-term update formula** for
`(bmFactor (replaceCol V i v)).toMatrix - (bmFactor (replaceCol V i vStart)).toMatrix`. -/
theorem toMatrix_bmFactor_replaceCol_sub (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n)
    (v vStart : EuclideanSpace ℝ (Fin k)) :
    (bmFactor (replaceCol V i v)).toMatrix - (bmFactor (replaceCol V i vStart)).toMatrix =
      (‖v‖ ^ 2 - ‖vStart‖ ^ 2) • Matrix.single i i (1 : ℝ) +
        Matrix.vecMulVec (Pi.single i (1 : ℝ)) ((replaceCol V i 0)ᵀ *ᵥ (v - vStart).ofLp) +
        Matrix.vecMulVec ((replaceCol V i 0)ᵀ *ᵥ (v - vStart).ofLp) (Pi.single i (1 : ℝ)) := by
  ext r s
  simp only [Matrix.sub_apply, toMatrix_bmFactor_eq_inner_col, Matrix.add_apply, Matrix.smul_apply,
    Matrix.single_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    replaceCol_zero_transpose_mulVec V i (v - vStart)]
  by_cases hri : r = i <;> by_cases hsi : s = i
  · simp [hri, hsi, col_replaceCol_same]
  · simp [hri, hsi, Ne.symm hsi, col_replaceCol_same, col_replaceCol_ne V hsi, inner_sub_right,
      real_inner_comm v (col V s), real_inner_comm vStart (col V s)]
  · simp [hri, hsi, Ne.symm hri, col_replaceCol_same, col_replaceCol_ne V hri, inner_sub_right]
  · simp [hri, hsi, Ne.symm hri, col_replaceCol_ne V hri, col_replaceCol_ne V hsi]

private lemma matrix_rank_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hle : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right ⟨x, rfl⟩)
  have hsub := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  exact (Submodule.finrank_mono hle).trans (by omega)

/-- **Exact rank-2 symmetric factorization** of
`bmFactor (replaceCol V i v) - bmFactor (replaceCol V i vStart)` as $e_i u^\top + u e_i^\top$,
with rank bound $\le 2$. -/
theorem toMatrix_bmFactor_replaceCol_sub_rank_two (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n)
    (v vStart : EuclideanSpace ℝ (Fin k)) :
    let u : Fin n → ℝ :=
      ((‖v‖ ^ 2 - ‖vStart‖ ^ 2) / 2) • Pi.single i (1 : ℝ) +
        (replaceCol V i 0)ᵀ *ᵥ (v - vStart).ofLp
    (bmFactor (replaceCol V i v)).toMatrix - (bmFactor (replaceCol V i vStart)).toMatrix =
      Matrix.vecMulVec (Pi.single i (1 : ℝ)) u + Matrix.vecMulVec u (Pi.single i (1 : ℝ)) ∧
      ((bmFactor (replaceCol V i v)).toMatrix -
        (bmFactor (replaceCol V i vStart)).toMatrix).rank ≤ 2 := by
  intro u
  have heq : (bmFactor (replaceCol V i v)).toMatrix -
      (bmFactor (replaceCol V i vStart)).toMatrix =
      Matrix.vecMulVec (Pi.single i (1 : ℝ)) u + Matrix.vecMulVec u (Pi.single i (1 : ℝ)) := by
    rw [toMatrix_bmFactor_replaceCol_sub]
    ext r s
    simp only [u, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.vecMulVec_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hri : r = i <;> by_cases hsi : s = i
    · simp [hri, hsi]; ring
    · simp [hri, hsi, Ne.symm hsi]
    · simp [hri, hsi, Ne.symm hri]
    · simp [hri, hsi, Ne.symm hri]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (matrix_rank_add_le _ _).trans (Nat.add_le_add (Matrix.rank_vecMulVec_le _ _)
    (Matrix.rank_vecMulVec_le _ _))

/-- General incremental inner-product update for any symmetric matrix $M \in \mathcal{S}^n$:
$\langle M, \overline{V}(v)^\top \overline{V}(v) \rangle =
\langle M, \overline{V}(v^{\mathrm{start}})^\top \overline{V}(v^{\mathrm{start}}) \rangle +
(\lVert v \rVert_2^2 - \lVert v^{\mathrm{start}} \rVert_2^2) M_{ii} +
2 \sum_r M_{ri} (\overline{V}(0)^\top (v - v^{\mathrm{start}}))_r$. -/
theorem inner_bmFactor_replaceCol_incr (M : Matrix.SymmFrobenius (Fin n))
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (v vStart : EuclideanSpace ℝ (Fin k)) :
    inner ℝ M (bmFactor (replaceCol V i v)) =
      inner ℝ M (bmFactor (replaceCol V i vStart)) +
        (‖v‖ ^ 2 - ‖vStart‖ ^ 2) * M.toMatrix i i +
        2 * ∑ r : Fin n, M.toMatrix r i * ((replaceCol V i 0)ᵀ *ᵥ (v - vStart).ofLp) r := by
  have hsub : inner ℝ M (bmFactor (replaceCol V i v) - bmFactor (replaceCol V i vStart)) =
      (‖v‖ ^ 2 - ‖vStart‖ ^ 2) * M.toMatrix i i +
        2 * ∑ r : Fin n, M.toMatrix r i * ((replaceCol V i 0)ᵀ *ᵥ (v - vStart).ofLp) r := by
    rw [Matrix.SymmFrobenius.inner_eq_sum]
    have hmat : (bmFactor (replaceCol V i v) - bmFactor (replaceCol V i vStart)).toMatrix =
        (bmFactor (replaceCol V i v)).toMatrix - (bmFactor (replaceCol V i vStart)).toMatrix :=
      map_sub Matrix.SymmFrobenius.toMatrix _ _
    rw [hmat, toMatrix_bmFactor_replaceCol_sub]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ r : Fin n, ∑ s : Fin n,
        M.toMatrix r s * ((‖v‖ ^ 2 - ‖vStart‖ ^ 2) * if i = r ∧ i = s then 1 else 0)) =
        (‖v‖ ^ 2 - ‖vStart‖ ^ 2) * M.toMatrix i i := by
      rw [Finset.sum_eq_single i
        (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hr.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      rw [Finset.sum_eq_single i (fun s _ hs ↦ by simp [hs.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [mul_comm]
    have h2 : (∑ r : Fin n, ∑ s : Fin n, M.toMatrix r s *
        ((Pi.single i (1 : ℝ) : Fin n → ℝ) r * ((replaceCol V i 0)ᵀ *ᵥ (v - vStart).ofLp) s)) =
        ∑ s : Fin n, M.toMatrix s i * ((replaceCol V i 0)ᵀ *ᵥ (v - vStart).ofLp) s := by
      rw [Finset.sum_eq_single i
        (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by simp [Pi.single_eq_of_ne hr])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [M.toMatrix_apply_comm i s]
    have h3 : (∑ r : Fin n, ∑ s : Fin n, M.toMatrix r s *
        (((replaceCol V i 0)ᵀ *ᵥ (v - vStart).ofLp) r *
          (Pi.single i (1 : ℝ) : Fin n → ℝ) s)) =
        ∑ r : Fin n, M.toMatrix r i * ((replaceCol V i 0)ᵀ *ᵥ (v - vStart).ofLp) r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single i (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp
    rw [h1, h2, h3]; ring
  have hdiff : inner ℝ M (bmFactor (replaceCol V i v)) -
      inner ℝ M (bmFactor (replaceCol V i vStart)) =
      inner ℝ M (bmFactor (replaceCol V i v) - bmFactor (replaceCol V i vStart)) :=
    (inner_sub_right (𝕜 := ℝ) M _ _).symm
  linarith [hdiff, hsub]

/-- Componentwise incremental update formula for the equality constraints:
$\mathcal{A}(\overline{V}(v)^\top \overline{V}(v)) =
\mathcal{A}(\overline{V}(v^{\mathrm{start}})^\top \overline{V}(v^{\mathrm{start}})) +
(\lVert v \rVert_2^2 - \lVert v^{\mathrm{start}} \rVert_2^2)((A_j)_{ii}) +
2 \hat{A}_i^\top \overline{V}(0)^\top (v - v^{\mathrm{start}})$. -/
theorem eqOp_bmFactor_replaceCol_incr_ofLp (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (v vStart : EuclideanSpace ℝ (Fin k)) :
    (P.eqOp (bmFactor (replaceCol V i v))).ofLp =
      (P.eqOp (bmFactor (replaceCol V i vStart))).ofLp +
        (‖v‖ ^ 2 - ‖vStart‖ ^ 2) • diagA P i +
        (2 : ℝ) • ((eqColMat P i)ᵀ *ᵥ ((replaceCol V i 0)ᵀ *ᵥ (v - vStart).ofLp)) := by
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, MixedSdp.eqOp_apply, diagA_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, eqColMat_apply]
  exact inner_bmFactor_replaceCol_incr (P.A j) V i v vStart

/-- Incremental `EuclideanSpace` update formula for
`P.eqOp (bmFactor (replaceCol V i v))`. -/
theorem eqOp_bmFactor_replaceCol_incr (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (v vStart : EuclideanSpace ℝ (Fin k)) :
    P.eqOp (bmFactor (replaceCol V i v)) =
      P.eqOp (bmFactor (replaceCol V i vStart)) +
        (‖v‖ ^ 2 - ‖vStart‖ ^ 2) • WithLp.toLp 2 (diagA P i) +
        (2 : ℝ) • WithLp.toLp 2
          ((eqColMat P i)ᵀ *ᵥ ((replaceCol V i 0)ᵀ *ᵥ (v - vStart).ofLp)) :=
  (WithLp.equiv 2 (Fin mₐ → ℝ)).injective (eqOp_bmFactor_replaceCol_incr_ofLp P V i v vStart)

/-- Componentwise incremental update formula for the inequality constraints:
$\mathcal{B}(\overline{V}(v)^\top \overline{V}(v)) =
\mathcal{B}(\overline{V}(v^{\mathrm{start}})^\top \overline{V}(v^{\mathrm{start}})) +
(\lVert v \rVert_2^2 - \lVert v^{\mathrm{start}} \rVert_2^2) ((B_j)_{ii}) +
2 \hat{B}_i^\top \overline{V}(0)^\top (v - v^{\mathrm{start}})$. -/
theorem ineqOp_bmFactor_replaceCol_incr_ofLp (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (v vStart : EuclideanSpace ℝ (Fin k)) :
    (P.ineqOp (bmFactor (replaceCol V i v))).ofLp =
      (P.ineqOp (bmFactor (replaceCol V i vStart))).ofLp +
        (‖v‖ ^ 2 - ‖vStart‖ ^ 2) • diagB P i +
        (2 : ℝ) • ((ineqColMat P i)ᵀ *ᵥ ((replaceCol V i 0)ᵀ *ᵥ (v - vStart).ofLp)) := by
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, MixedSdp.ineqOp_apply, diagB_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, ineqColMat_apply]
  exact inner_bmFactor_replaceCol_incr (P.B j) V i v vStart

/-- Incremental `EuclideanSpace` update formula for
`P.ineqOp (bmFactor (replaceCol V i v))`. -/
theorem ineqOp_bmFactor_replaceCol_incr (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (v vStart : EuclideanSpace ℝ (Fin k)) :
    P.ineqOp (bmFactor (replaceCol V i v)) =
      P.ineqOp (bmFactor (replaceCol V i vStart)) +
        (‖v‖ ^ 2 - ‖vStart‖ ^ 2) • WithLp.toLp 2 (diagB P i) +
        (2 : ℝ) • WithLp.toLp 2
          ((ineqColMat P i)ᵀ *ᵥ ((replaceCol V i 0)ᵀ *ᵥ (v - vStart).ofLp)) :=
  (WithLp.equiv 2 (Fin m_b → ℝ)).injective (ineqOp_bmFactor_replaceCol_incr_ofLp P V i v vStart)

/-- Gradient matrix-vector factorization for equality constraints:
$-\sum_j [y_j^a + \mu(a_j - \langle A_j, \overline{V}(v)^\top \overline{V}(v)\rangle)]
(A_j)_{(i)} = -\hat{A}_i (y^a + \mu(a - \mathcal{A}(\overline{V}(v)^\top \overline{V}(v))))$.
-/
theorem neg_sum_eq_neg_eqColMat_mulVec (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    -(∑ j : Fin mₐ,
        (yₐ.ofLp j + μ * (P.a j - (P.eqOp (bmFactor (replaceCol V i v))).ofLp j)) •
          fun r : Fin n ↦ (P.A j).toMatrix r i) =
      -(eqColMat P i *ᵥ fun j : Fin mₐ ↦
        yₐ.ofLp j + μ * (P.a j - (P.eqOp (bmFactor (replaceCol V i v))).ofLp j)) := by
  ext r
  simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, eqColMat_apply]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

/-- Gradient matrix-vector factorization for inequality constraints with clamped multipliers
$[y^b + \mu(b - \mathcal{B}(\overline{V}(v)^\top \overline{V}(v)))]_+$. -/
theorem neg_sum_ineq_neg_ineqColMat_mulVec (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    -(∑ j : Fin m_b,
        (max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor (replaceCol V i v))).ofLp j)) 0) •
          fun r : Fin n ↦ (P.B j).toMatrix r i) =
      -(ineqColMat P i *ᵥ fun j : Fin m_b ↦
        max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor (replaceCol V i v))).ofLp j)) 0) := by
  ext r
  simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, ineqColMat_apply]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

/-- Complete matrix-vector factorization of the partial gradient `augLagColGrad`:
$\nabla_{v_i}\mathcal{L}(\overline{V}(v), y^a, y^b; \mu) =
2 \overline{V}(v) (C_{(i)} - \hat{A}_i w^a - \hat{B}_i [w^b]_+)$. -/
theorem augLagColGrad_eq_colMat_mulVec (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin k)) :
    augLagColGrad P V i yₐ y_b μ v =
      WithLp.toLp 2 ((2 : ℝ) • (replaceCol V i v *ᵥ ((fun r : Fin n ↦ P.C.toMatrix r i) -
        eqColMat P i *ᵥ
          (fun j : Fin mₐ ↦
            yₐ.ofLp j + μ * (P.a j - (P.eqOp (bmFactor (replaceCol V i v))).ofLp j)) -
        ineqColMat P i *ᵥ
          (fun j : Fin m_b ↦
            max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor (replaceCol V i v))).ofLp j))
              0)))) := by
  rw [augLagColGrad_eq_sum_max]
  have hA := neg_inj.mp (neg_sum_eq_neg_eqColMat_mulVec P V i yₐ μ v)
  have hB := neg_inj.mp (neg_sum_ineq_neg_ineqColMat_mulVec P V i y_b μ v)
  rw [hA, hB]

end IncrementalUpdates

/-! ### 5. Algorithm 1 state, column sweeps, and outer iteration step -/

section Algorithm1

variable {k n mₐ m_b : ℕ}

/-- Primal-dual-penalty state $(V, y^a, y^b, \mu)$ maintained across outer iterations of the
Augmented Mixing Method (Algorithm 1). -/
@[ext]
structure AugMixingState (k n mₐ m_b : ℕ) where
  /-- Current Burer–Monteiro factor $V \in \mathbb{R}^{k \times n}$. -/
  V : Matrix (Fin k) (Fin n) ℝ
  /-- Current equality dual multipliers $y^a \in \mathbb{R}^{m_a}$. -/
  yₐ : EuclideanSpace ℝ (Fin mₐ)
  /-- Current inequality dual multipliers $y^b \in \mathbb{R}^{m_b}$. -/
  yb : EuclideanSpace ℝ (Fin m_b)
  /-- Current penalty parameter $\mu$. -/
  μ : ℝ

/-- Algorithm 1 initialization from $V_0 \in \mathbb{R}^{k \times n}$:
$y^a = 0$, $y^b = 0$, and $\mu = \sqrt{n}$. -/
@[expose]
noncomputable def augMixingInit (V₀ : Matrix (Fin k) (Fin n) ℝ) : AugMixingState k n mₐ m_b where
  V := V₀; yₐ := 0; yb := 0; μ := Real.sqrt (n : ℝ)

/-- Definitional formula for `augMixingInit`. -/
lemma augMixingInit_def (V₀ : Matrix (Fin k) (Fin n) ℝ) :
    (augMixingInit V₀ : AugMixingState k n mₐ m_b) =
      { V := V₀, yₐ := 0, yb := 0, μ := Real.sqrt (n : ℝ) } := rfl
/-- Initial primal matrix of `augMixingInit`. -/
@[simp, grind =] lemma augMixingInit_V (V₀ : Matrix (Fin k) (Fin n) ℝ) :
    (augMixingInit V₀ : AugMixingState k n mₐ m_b).V = V₀ := rfl
/-- Initial equality multiplier of `augMixingInit`. -/
@[simp, grind =] lemma augMixingInit_yₐ (V₀ : Matrix (Fin k) (Fin n) ℝ) :
    (augMixingInit V₀ : AugMixingState k n mₐ m_b).yₐ = 0 := rfl
/-- Initial inequality multiplier of `augMixingInit`. -/
@[simp, grind =] lemma augMixingInit_y_b (V₀ : Matrix (Fin k) (Fin n) ℝ) :
    (augMixingInit V₀ : AugMixingState k n mₐ m_b).yb = 0 := rfl
/-- Initial penalty parameter of `augMixingInit`. -/
@[simp, grind =] lemma augMixingInit_μ (V₀ : Matrix (Fin k) (Fin n) ℝ) :
    (augMixingInit V₀ : AugMixingState k n mₐ m_b).μ = Real.sqrt (n : ℝ) := rfl
/-- Algorithm 1 initialization maintains dual nonnegativity `0 ≤ yb.ofLp j`. -/
theorem augMixingInit_y_b_nonneg (V₀ : Matrix (Fin k) (Fin n) ℝ) (j : Fin m_b) :
    0 ≤ (augMixingInit V₀ : AugMixingState k n mₐ m_b).yb.ofLp j := by simp
/-- Algorithm 1 initialization has strictly positive penalty parameter `0 < μ` when `1 ≤ n`. -/
theorem augMixingInit_mu_pos (V₀ : Matrix (Fin k) (Fin n) ℝ) (hn : 1 ≤ n) :
    0 < (augMixingInit V₀ : AugMixingState k n mₐ m_b).μ := by
  rw [augMixingInit_μ]; exact Real.sqrt_pos.mpr (by exact_mod_cast hn)

/-- Validity condition for a single column subproblem update at column `i`: either
`meetsSubproblemStop` holds starting from `col V i`, or `v` is an exact stationary point. -/
@[expose] def IsColUpdateValid (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    (μ ε δ : ℝ) (v : EuclideanSpace ℝ (Fin k)) : Prop :=
  meetsSubproblemStop P V i yₐ y_b μ ε δ (col V i) v ∨ augLagColGrad P V i yₐ y_b μ v = 0

/-- Definitional formula for `IsColUpdateValid`. -/
lemma isColUpdateValid_def (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin n)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ ε δ : ℝ)
    (v : EuclideanSpace ℝ (Fin k)) : IsColUpdateValid P V i yₐ y_b μ ε δ v =
      (meetsSubproblemStop P V i yₐ y_b μ ε δ (col V i) v ∨
        augLagColGrad P V i yₐ y_b μ v = 0) := rfl
/-- Characterization of `IsColUpdateValid`. -/
@[simp, grind =] lemma isColUpdateValid_iff (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin n) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ ε δ : ℝ)
    (v : EuclideanSpace ℝ (Fin k)) : IsColUpdateValid P V i yₐ y_b μ ε δ v ↔
      meetsSubproblemStop P V i yₐ y_b μ ε δ (col V i) v ∨
        augLagColGrad P V i yₐ y_b μ v = 0 := Iff.rfl

/-- Sequential sweep relation along `order : List (Fin n)` starting from `V` and ending at
`Vfinal`, where each column update satisfies `IsColUpdateValid`. -/
inductive IsSweepUpdate (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ ε δ : ℝ) :
    List (Fin n) → Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin n) ℝ → Prop
  | nil (V : Matrix (Fin k) (Fin n) ℝ) : IsSweepUpdate P yₐ y_b μ ε δ [] V V
  | cons {i : Fin n} {is : List (Fin n)} {V Vmid Vfinal : Matrix (Fin k) (Fin n) ℝ}
      {v : EuclideanSpace ℝ (Fin k)} : IsColUpdateValid P V i yₐ y_b μ ε δ v →
      Vmid = replaceCol V i v → IsSweepUpdate P yₐ y_b μ ε δ is Vmid Vfinal →
      IsSweepUpdate P yₐ y_b μ ε δ (i :: is) V Vfinal

/-- At any stationary point `augLagGrad P V yₐ y_b μ = 0`, the identity sweep leaving `V`
unchanged satisfies `IsSweepUpdate` for every `order`. -/
theorem isSweepUpdate_refl_of_augLagGrad_eq_zero (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ ε δ : ℝ)
    (hgrad : augLagGrad P V yₐ y_b μ = 0) (order : List (Fin n)) :
    IsSweepUpdate P yₐ y_b μ ε δ order V V := by
  induction order with
  | nil => exact IsSweepUpdate.nil V
  | cons i is ih =>
    refine IsSweepUpdate.cons (Or.inr ?_) (replaceCol_col_self V i).symm ih
    rw [augLagColGrad_eq_col_augLagGrad, replaceCol_col_self, hgrad, col_zero]

/-- One outer iteration update of Algorithm 1 given updated factor `Vnew`: updates dual multipliers
via `dualEqUpdate`/`dualIneqUpdate` and then updates penalty `μ` via `penaltyRatio` and
`params.penaltyStep`. -/
@[expose] noncomputable def augMixingOuterStep (P : MixedSdp n mₐ m_b) (params : AugMixingParams)
    (s : AugMixingState k n mₐ m_b) (Vnew : Matrix (Fin k) (Fin n) ℝ) :
    AugMixingState k n mₐ m_b :=
  let yₐ' := dualEqUpdate P s.yₐ params.p s.μ Vnew
  let y_b' := dualIneqUpdate P s.yb params.p s.μ Vnew
  { V := Vnew, yₐ := yₐ', yb := y_b',
    μ := params.penaltyStep s.μ (penaltyRatio P s.V Vnew y_b' s.μ) }

/-- Definitional formula for `augMixingOuterStep`. -/
lemma augMixingOuterStep_def (P : MixedSdp n mₐ m_b) (params : AugMixingParams)
    (s : AugMixingState k n mₐ m_b) (Vnew : Matrix (Fin k) (Fin n) ℝ) :
    augMixingOuterStep P params s Vnew = let yₐ' := dualEqUpdate P s.yₐ params.p s.μ Vnew
      let y_b' := dualIneqUpdate P s.yb params.p s.μ Vnew
      { V := Vnew, yₐ := yₐ', yb := y_b',
        μ := params.penaltyStep s.μ (penaltyRatio P s.V Vnew y_b' s.μ) } := rfl
/-- Updated primal matrix of `augMixingOuterStep`. -/
@[simp, grind =] lemma augMixingOuterStep_V (P : MixedSdp n mₐ m_b) (params : AugMixingParams)
    (s : AugMixingState k n mₐ m_b) (Vnew : Matrix (Fin k) (Fin n) ℝ) :
    (augMixingOuterStep P params s Vnew).V = Vnew := rfl
/-- Updated equality multiplier of `augMixingOuterStep`. -/
@[simp, grind =] lemma augMixingOuterStep_yₐ (P : MixedSdp n mₐ m_b) (params : AugMixingParams)
    (s : AugMixingState k n mₐ m_b) (Vnew : Matrix (Fin k) (Fin n) ℝ) :
    (augMixingOuterStep P params s Vnew).yₐ = dualEqUpdate P s.yₐ params.p s.μ Vnew := rfl
/-- Updated inequality multiplier of `augMixingOuterStep`. -/
@[simp, grind =] lemma augMixingOuterStep_y_b (P : MixedSdp n mₐ m_b) (params : AugMixingParams)
    (s : AugMixingState k n mₐ m_b) (Vnew : Matrix (Fin k) (Fin n) ℝ) :
    (augMixingOuterStep P params s Vnew).yb = dualIneqUpdate P s.yb params.p s.μ Vnew := rfl
/-- Updated penalty parameter of `augMixingOuterStep`. -/
@[simp, grind =] lemma augMixingOuterStep_μ (P : MixedSdp n mₐ m_b) (params : AugMixingParams)
    (s : AugMixingState k n mₐ m_b) (Vnew : Matrix (Fin k) (Fin n) ℝ) :
    (augMixingOuterStep P params s Vnew).μ = params.penaltyStep s.μ
      (penaltyRatio P s.V Vnew (dualIneqUpdate P s.yb params.p s.μ Vnew) s.μ) := rfl

/-- Full outer iteration step predicate for Algorithm 1 along `order : List (Fin n)`:
`sNext.V` is reached by a valid column sweep from `s.V`, and dual/penalty variables update via
`augMixingOuterStep`. -/
@[expose] def IsAugMixingOuterStep (P : MixedSdp n mₐ m_b) (params : AugMixingParams)
    (order : List (Fin n)) (s sNext : AugMixingState k n mₐ m_b) : Prop :=
  IsSweepUpdate P s.yₐ s.yb s.μ params.epsilon params.delta order s.V sNext.V ∧
    sNext = augMixingOuterStep P params s sNext.V

/-- Definitional formula for `IsAugMixingOuterStep`. -/
lemma isAugMixingOuterStep_def (P : MixedSdp n mₐ m_b) (params : AugMixingParams)
    (order : List (Fin n)) (s sNext : AugMixingState k n mₐ m_b) :
    IsAugMixingOuterStep P params order s sNext =
      (IsSweepUpdate P s.yₐ s.yb s.μ params.epsilon params.delta order s.V sNext.V ∧
        sNext = augMixingOuterStep P params s sNext.V) := rfl
/-- Characterization of `IsAugMixingOuterStep`. -/
@[simp, grind =] lemma isAugMixingOuterStep_iff (P : MixedSdp n mₐ m_b)
    (params : AugMixingParams) (order : List (Fin n)) (s sNext : AugMixingState k n mₐ m_b) :
    IsAugMixingOuterStep P params order s sNext ↔
      IsSweepUpdate P s.yₐ s.yb s.μ params.epsilon params.delta order s.V sNext.V ∧
        sNext = augMixingOuterStep P params s sNext.V := Iff.rfl

/-- Dual nonnegativity `∀ j, 0 ≤ yb.ofLp j` is unconditionally preserved by
`augMixingOuterStep`. -/
theorem augMixingOuterStep_y_b_nonneg (P : MixedSdp n mₐ m_b) (params : AugMixingParams)
    (s : AugMixingState k n mₐ m_b) (Vnew : Matrix (Fin k) (Fin n) ℝ) (j : Fin m_b) :
    0 ≤ (augMixingOuterStep P params s Vnew).yb.ofLp j :=
  dualIneqUpdate_nonneg P s.yb params.p s.μ Vnew j

/-- Strict positivity `0 < μ` is preserved by `augMixingOuterStep` whenever
`params.IsWellFormed` and `0 < s.μ`. -/
theorem augMixingOuterStep_mu_pos (P : MixedSdp n mₐ m_b) {params : AugMixingParams}
    (hp : params.IsWellFormed) {s : AugMixingState k n mₐ m_b} (hμ : 0 < s.μ)
    (Vnew : Matrix (Fin k) (Fin n) ℝ) :
    0 < (augMixingOuterStep P params s Vnew).μ := by
  rw [augMixingOuterStep_μ]; exact params.penaltyStep_pos_of_isWellFormed hp hμ _

private lemma isWellFormed_p_pos {params : AugMixingParams} (hp : params.IsWellFormed) :
    0 < params.p := by
  rw [AugMixingParams.isWellFormed_iff] at hp; exact hp.2.2.2.2.2.1

private lemma isWellFormed_tol_pos {params : AugMixingParams} (hp : params.IsWellFormed) :
    0 < params.tol := by
  rw [AugMixingParams.isWellFormed_iff] at hp; exact hp.1

/-- **KKT fixed-point consistency of Algorithm 1**: if `params.IsWellFormed`, `0 < s.μ`, and
`(bmFactor s.V, s.yₐ, s.yb)` is a KKT triple of `P`, then:
1. the full and column gradients vanish (`augLagGrad = 0` and `augLagColGrad = 0`),
2. keeping `V` unchanged is a valid sweep for any column order `order` (including `cyclicOrder n`),
3. `sNext := augMixingOuterStep P params s s.V` preserves `(V, yₐ, yb)` exactly, satisfies
   `0 < sNext.μ`, remains a KKT triple, and satisfies both `meetsStoppingTol` and
   `triggersZCheck`. -/
theorem augMixingOuterStep_kkt_consistency (P : MixedSdp n mₐ m_b) {params : AugMixingParams}
    (hp : params.IsWellFormed) {s : AugMixingState k n mₐ m_b} (hμ : 0 < s.μ)
    (hkkt : P.IsKktTriple (bmFactor s.V) s.yₐ s.yb) (order : List (Fin n)) :
    let sNext := augMixingOuterStep P params s s.V
    augLagGrad P s.V s.yₐ s.yb s.μ = 0 ∧
      (∀ i : Fin n, augLagColGrad P s.V i s.yₐ s.yb s.μ (col s.V i) = 0) ∧
      IsAugMixingOuterStep P params order s sNext ∧
      sNext.V = s.V ∧ sNext.yₐ = s.yₐ ∧ sNext.yb = s.yb ∧ 0 < sNext.μ ∧
      P.IsKktTriple (bmFactor sNext.V) sNext.yₐ sNext.yb ∧
      P.meetsStoppingTol (bmFactor sNext.V) (P.dualSlackProj sNext.yₐ sNext.yb)
        sNext.yₐ sNext.yb params.tol ∧
      P.triggersZCheck (bmFactor sNext.V) sNext.yₐ sNext.yb params.tol := by
  dsimp only
  set sNext := augMixingOuterStep P params s s.V
  have hgrad0 := (augLagGrad_eq_zero_of_isKktTriple P hμ hkkt).2
  have hcol0 := augLagColGrad_eq_zero_of_isKktTriple P hμ hkkt
  have hdual := ((P.isKktTriple_iff (bmFactor s.V) s.yₐ s.yb).mp hkkt).2.1
  have hcs := ((P.isKktTriple_iff (bmFactor s.V) s.yₐ s.yb).mp hkkt).2.2.1
  have hfix := (dualUpdate_fixed_iff_isKktTriple P (isWellFormed_p_pos hp) hμ s.V
    hdual hcs).mpr hkkt
  have hsweep : IsSweepUpdate P s.yₐ s.yb s.μ params.epsilon params.delta order s.V sNext.V := by
    rw [show sNext.V = s.V from rfl]
    exact isSweepUpdate_refl_of_augLagGrad_eq_zero P s.V s.yₐ s.yb s.μ
      params.epsilon params.delta hgrad0 order
  have hyₐ : sNext.yₐ = s.yₐ := by rw [augMixingOuterStep_yₐ]; exact hfix.1
  have hy_b : sNext.yb = s.yb := by rw [augMixingOuterStep_y_b]; exact hfix.2
  have hkkt_next : P.IsKktTriple (bmFactor sNext.V) sNext.yₐ sNext.yb := by
    rw [show sNext.V = s.V from rfl, hyₐ, hy_b]; exact hkkt
  have hstop := P.meetsStoppingTol_of_isKktTriple hkkt_next (isWellFormed_tol_pos hp)
  exact ⟨hgrad0, hcol0, ⟨hsweep, rfl⟩, rfl, hyₐ, hy_b,
    augMixingOuterStep_mu_pos P hp hμ s.V, hkkt_next, hstop.1, hstop.2⟩

end Algorithm1

/-! ### 6. Concrete non-degenerate `Fin 2` witness -/

section Fin2Witness

/-- Concrete non-degenerate `Fin 2` witness verifying every component of `ColumnUpdates`:
1. **Mixing Method**: on $C_{\mathrm{mix}} = \begin{pmatrix} 1 & 3 \\ 3 & 2 \end{pmatrix}$ and
   $V_0 = I_2$, updating column `0` yields $v_0^* = (0, 1)$, preserves `HasUnitCols`, and strictly
   increases $\langle C_{\mathrm{mix}}, V^\top V \rangle$ from `3` to `9`.
2. **Incremental updates, partial gradient, and column sweep**: on a `MixedSdp 2 1 2` instance with
   $C = \begin{pmatrix} 1 & 3 \\ 3 & 5 \end{pmatrix}$, $A_0 = J_2$ ($a_0 = 5$),
   $B_0 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ ($b_0 = 1$), $B_1 = \mathrm{diag}(1, 0)$
   ($b_1 = 1$), updating column `0` of $V = \begin{pmatrix} 2 & 1 \\ 0 & 1 \end{pmatrix}$
   from $(2, 0)$ to $(1, -1)$ verifies `eqOp`/`ineqOp` incremental updates against direct
   evaluation, matches `augLagColGrad` with `col (augLagGrad ...) 0` and
   `gradient (augLagCol ...)`, strictly decreases `augLagCol` from `38` to `14`, triggers
   `meetsSubproblemStop`, and advances `augMixingOuterStep` while preserving `0 ≤ y_b` and
   `0 < μ`. -/
theorem columnUpdates_fin2_witness :
    let CmixMat : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => 2 | _, _ => 3
    let Cmix := Matrix.SymmFrobenius.ofIsSymm CmixMat
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let V₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let vStar : EuclideanSpace ℝ (Fin 2) := mixingColUpdate Cmix V₀ 0
    let Cmat : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => 5 | _, _ => 3
    let Amat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let B0mat : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
    let B1mat : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | _, _ => 0
    let C := Matrix.SymmFrobenius.ofIsSymm Cmat (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let A0 := Matrix.SymmFrobenius.ofIsSymm Amat (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let B0 := Matrix.SymmFrobenius.ofIsSymm B0mat (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let B1 := Matrix.SymmFrobenius.ofIsSymm B1mat (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let P : MixedSdp 2 1 2 :=
      { C := C, A := fun _ ↦ A0, B := ![B0, B1], a := fun _ ↦ 5, b := ![1, 1] }
    let V : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun q i ↦ match q, i with | 0, 0 => 2 | 0, 1 => 1 | 1, 1 => 1 | _, _ => 0
    let vStart : EuclideanSpace ℝ (Fin 2) := col V 0
    let vNew : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let yₐ : EuclideanSpace ℝ (Fin 1) := 0
    let y_b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let cfg := AugMixingParams.default 2
    let s0 : AugMixingState 2 2 1 2 := { V := V, yₐ := yₐ, yb := y_b, μ := 1 }
    let s1 := augMixingOuterStep P cfg s0 (replaceCol V 0 vNew)
    HasUnitCols V₀ ∧ HasUnitCols (replaceCol V₀ 0 vStar) ∧
      vStar = WithLp.toLp 2 ![0, 1] ∧
      inner ℝ Cmix (bmFactor V₀) = 3 ∧
      inner ℝ Cmix (bmFactor (replaceCol V₀ 0 vStar)) = 9 ∧
      inner ℝ Cmix (bmFactor V₀) < inner ℝ Cmix (bmFactor (replaceCol V₀ 0 vStar)) ∧
      P.eqOp (bmFactor (replaceCol V 0 vNew)) =
        P.eqOp (bmFactor (replaceCol V 0 vStart)) +
          (‖vNew‖ ^ 2 - ‖vStart‖ ^ 2) • WithLp.toLp 2 (diagA P 0) +
          (2 : ℝ) • WithLp.toLp 2
            ((eqColMat P 0)ᵀ *ᵥ ((replaceCol V 0 0)ᵀ *ᵥ (vNew - vStart).ofLp)) ∧
      P.ineqOp (bmFactor (replaceCol V 0 vNew)) =
        P.ineqOp (bmFactor (replaceCol V 0 vStart)) +
          (‖vNew‖ ^ 2 - ‖vStart‖ ^ 2) • WithLp.toLp 2 (diagB P 0) +
          (2 : ℝ) • WithLp.toLp 2
            ((ineqColMat P 0)ᵀ *ᵥ ((replaceCol V 0 0)ᵀ *ᵥ (vNew - vStart).ofLp)) ∧
      (P.eqOp (bmFactor (replaceCol V 0 vNew))).ofLp 0 = 4 ∧
      (P.ineqOp (bmFactor (replaceCol V 0 vNew))).ofLp 0 = 0 ∧
      (P.ineqOp (bmFactor (replaceCol V 0 vNew))).ofLp 1 = 2 ∧
      augLagColGrad P V 0 yₐ y_b 1 vStart = WithLp.toLp 2 ![40, 16] ∧
      augLagColGrad P V 0 yₐ y_b 1 vNew = 0 ∧
      col (augLagGrad P (replaceCol V 0 vNew) yₐ y_b 1) 0 = 0 ∧
      gradient (fun w ↦ augLagCol P V 0 yₐ y_b 1 w) vNew = 0 ∧
      augLagCol P V 0 yₐ y_b 1 vStart = 38 ∧
      augLagCol P V 0 yₐ y_b 1 vNew = 14 ∧
      augLagCol P V 0 yₐ y_b 1 vNew < augLagCol P V 0 yₐ y_b 1 vStart ∧
      meetsSubproblemStop P V 0 yₐ y_b 1 cfg.epsilon cfg.delta vStart vNew ∧
      (∀ j : Fin 2, 0 ≤ s1.yb.ofLp j) ∧ 0 < s1.μ := by
  intro CmixMat Cmix V₀ vStar Cmat Amat B0mat B1mat C A0 B0 B1 P V vStart vNew yₐ y_b cfg s0 s1
  have hV₀_unit : HasUnitCols V₀ := fun i ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [V₀]
  have hmix_grad : mixingGrad Cmix V₀ 0 = WithLp.toLp 2 ![0, 3] := by
    rw [mixingGrad_def]
    have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [he, Finset.sum_singleton]; ext q; fin_cases q <;> simp [Cmix, CmixMat, V₀]
  have hmix_grad_ne : mixingGrad Cmix V₀ 0 ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (congrArg WithLp.ofLp h0) 1; rw [hmix_grad] at h1; norm_num at h1
  have hmix_norm : ‖mixingGrad Cmix V₀ 0‖ = 3 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), hmix_grad, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp
  have hvStar_eq : vStar = WithLp.toLp 2 ![0, 1] := by
    change mixingColUpdate Cmix V₀ 0 = WithLp.toLp 2 ![0, 1]
    rw [mixingColUpdate_def, hmix_norm, hmix_grad]; ext q; fin_cases q <;> simp
  have hmix_obj0 : inner ℝ Cmix (bmFactor V₀) = 3 := by
    rw [Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Cmix, CmixMat, V₀]; norm_num
  have hmix_obj1 : inner ℝ Cmix (bmFactor (replaceCol V₀ 0 vStar)) = 9 := by
    rw [hvStar_eq, Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Cmix, CmixMat, V₀]; norm_num
  have hmix_lt : inner ℝ Cmix (bmFactor V₀) <
      inner ℝ Cmix (bmFactor (replaceCol V₀ 0 vStar)) :=
    inner_bmFactor_lt_replaceCol_mixingColUpdate Cmix V₀ 0 hmix_grad_ne (hV₀_unit 0)
      (fun h ↦ by
        have h0 := congrFun (congrArg WithLp.ofLp h) 0
        change (col V₀ 0).ofLp 0 = vStar.ofLp 0 at h0; rw [hvStar_eq] at h0; simp [V₀] at h0)
  have heq_start : (P.eqOp (bmFactor (replaceCol V 0 vStart))).ofLp 0 = 10 := by
    rw [MixedSdp.eqOp_apply, Matrix.SymmFrobenius.inner_eq_sum]
    simp [vStart, replaceCol_col_self, P, A0, Amat, V, Fin.sum_univ_two]; norm_num
  have hineq0_start : (P.ineqOp (bmFactor (replaceCol V 0 vStart))).ofLp 0 = 4 := by
    rw [MixedSdp.ineqOp_apply, Matrix.SymmFrobenius.inner_eq_sum]
    simp [vStart, replaceCol_col_self, P, B0, B0mat, V, Fin.sum_univ_two]; norm_num
  have hineq1_start : (P.ineqOp (bmFactor (replaceCol V 0 vStart))).ofLp 1 = 4 := by
    rw [MixedSdp.ineqOp_apply, Matrix.SymmFrobenius.inner_eq_sum]
    simp [vStart, replaceCol_col_self, P, B1, B1mat, V, Fin.sum_univ_two]; norm_num
  have heq_new : (P.eqOp (bmFactor (replaceCol V 0 vNew))).ofLp 0 = 4 := by
    rw [MixedSdp.eqOp_apply, Matrix.SymmFrobenius.inner_eq_sum]
    simp [P, A0, Amat, V, vNew, Fin.sum_univ_two]; norm_num
  have hineq0_new : (P.ineqOp (bmFactor (replaceCol V 0 vNew))).ofLp 0 = 0 := by
    rw [MixedSdp.ineqOp_apply, Matrix.SymmFrobenius.inner_eq_sum]
    simp [P, B0, B0mat, V, vNew, Fin.sum_univ_two]
  have hineq1_new : (P.ineqOp (bmFactor (replaceCol V 0 vNew))).ofLp 1 = 2 := by
    rw [MixedSdp.ineqOp_apply, Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [P, B1, B1mat, V, vNew, Fin.sum_univ_two]; norm_num
  have hact_start : activeIneqFinset P (replaceCol V 0 vStart) y_b 1 = ∅ := by
    ext j; rw [mem_activeIneqFinset_iff]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · rw [hineq0_start]; simp only [P, y_b, Matrix.cons_val_zero, Finset.notMem_empty, iff_false,
        not_lt]; norm_num
    · rw [hineq1_start]; simp only [P, y_b, Matrix.cons_val_one, Matrix.cons_val_zero,
        Finset.notMem_empty, iff_false, not_lt]; norm_num
  have hact_new : activeIneqFinset P (replaceCol V 0 vNew) y_b 1 = {0} := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    ext j; rw [mem_activeIneqFinset_iff]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · rw [hineq0_new]; simp only [P, y_b, Matrix.cons_val_zero, Finset.mem_singleton,
        iff_true]; norm_num
    · rw [hineq1_new]; simp only [P, y_b, Matrix.cons_val_one, Matrix.cons_val_zero,
        Finset.mem_singleton, h10, iff_false, not_lt]; norm_num
  have hgrad_start : augLagColGrad P V 0 yₐ y_b 1 vStart = WithLp.toLp 2 ![40, 16] := by
    ext q; rw [augLagColGrad_apply, hact_start, Finset.sum_empty, Fin.sum_univ_one, heq_start]
    fin_cases q <;>
      simp [P, C, Cmat, A0, Amat, V, vStart, yₐ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hgrad_new : augLagColGrad P V 0 yₐ y_b 1 vNew = 0 := by
    ext q
    rw [augLagColGrad_apply, hact_new, Finset.sum_singleton, Fin.sum_univ_one, heq_new, hineq0_new]
    fin_cases q <;>
      simp [P, C, Cmat, A0, Amat, B0, B0mat, V, vNew, yₐ, y_b, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;> norm_num
  have hgrad_col_new : col (augLagGrad P (replaceCol V 0 vNew) yₐ y_b 1) 0 = 0 := by
    rw [← augLagColGrad_eq_col_augLagGrad, hgrad_new]
  have hgrad_calc_new : gradient (fun w ↦ augLagCol P V 0 yₐ y_b 1 w) vNew = 0 := by
    rw [gradient_augLagCol P V 0 yₐ y_b one_pos, hgrad_new]
  have hval_start : augLagCol P V 0 yₐ y_b 1 vStart = 38 := by
    rw [augLagCol_apply, augLag_eq_expanded P (replaceCol V 0 vStart) yₐ y_b one_ne_zero,
      hact_start]
    have hinact : inactiveIneqFinset P (replaceCol V 0 vStart) y_b 1 = Finset.univ := by
      rw [inactiveIneqFinset_def, hact_start]; simp
    rw [hinact, MixedSdp.bmObj_apply, MixedSdp.primalObj_apply, Matrix.SymmFrobenius.inner_eq_sum,
      Fin.sum_univ_one, heq_start, Finset.sum_empty, Fin.sum_univ_two]
    simp [P, C, Cmat, V, vStart, yₐ, y_b, Fin.sum_univ_two]; norm_num
  have hval_new : augLagCol P V 0 yₐ y_b 1 vNew = 14 := by
    rw [augLagCol_apply, augLag_eq_expanded P (replaceCol V 0 vNew) yₐ y_b one_ne_zero,
      hact_new]
    have hinact : inactiveIneqFinset P (replaceCol V 0 vNew) y_b 1 = {1} := by
      rw [inactiveIneqFinset_def, hact_new]; decide
    rw [hinact, MixedSdp.bmObj_apply, MixedSdp.primalObj_apply, Matrix.SymmFrobenius.inner_eq_sum,
      Fin.sum_univ_one, heq_new, Finset.sum_singleton, Finset.sum_singleton, hineq0_new]
    simp [P, C, Cmat, V, vNew, yₐ, y_b, Fin.sum_univ_two]; norm_num
  have hgrad_start_ne : augLagColGrad P V 0 yₐ y_b 1 vStart ≠ 0 := fun h0 ↦ by
    have hq := congrFun (congrArg WithLp.ofLp h0) 0; rw [hgrad_start] at hq; norm_num at hq
  have hstop : meetsSubproblemStop P V 0 yₐ y_b 1 cfg.epsilon cfg.delta vStart vNew :=
    meetsSubproblemStop_of_grad_eq_zero P V 0 yₐ y_b 1 (by simp [cfg]) (by simp [cfg])
      hgrad_start_ne hgrad_new
  refine ⟨hV₀_unit, hasUnitCols_replaceCol_mixingColUpdate Cmix hV₀_unit 0 hmix_grad_ne,
    hvStar_eq, hmix_obj0, hmix_obj1, hmix_lt,
    eqOp_bmFactor_replaceCol_incr P V 0 vNew vStart,
    ineqOp_bmFactor_replaceCol_incr P V 0 vNew vStart,
    heq_new, hineq0_new, hineq1_new, hgrad_start, hgrad_new, hgrad_col_new, hgrad_calc_new,
    hval_start, hval_new, by linarith, hstop,
    augMixingOuterStep_y_b_nonneg P cfg s0 (replaceCol V 0 vNew),
    augMixingOuterStep_mu_pos P (AugMixingParams.isWellFormed_default 2 (by decide)) one_pos _⟩

end Fin2Witness

attribute [nolint defsWithUnderscore] col replaceCol insertCol HasUnitCols IsUnitDiagSdpFeasible
  mixingGrad mixingConst mixingColUpdate augLagCol augLagColGrad meetsSubproblemStop eqColMat
  ineqColMat diagA diagB AugMixingState.V AugMixingState.yₐ AugMixingState.yb AugMixingState.μ
  augMixingInit IsColUpdateValid augMixingOuterStep IsAugMixingOuterStep

end Papers.arxiv_2507_20386

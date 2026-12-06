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

public import PaperLib.Optimization.BurerMonteiro.GlobalOptimality
public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmFrobenius

import Mathlib.Algebra.Order.Star.Real

/-!
# Mixed Semidefinite Programs, Slater Duality, and Burer–Monteiro Equivalence

Formalization of the foundational mixed semidefinite programming model, Lagrangian duality, and
Burer–Monteiro low-rank equivalence from Sections 1, 2.1, and 3.1 of Brosch–Schwiddessen–Wiegele
(`arXiv:2507.20386`), built over `Matrix.SymmFrobenius` and `ProperCone`:

1. **Mixed SDP formulation (`MixedSdp`, Section 1)**: primal problem `(SDP)` (`eqOp`, `ineqOp`,
   `primalObj`, `IsPrimalFeasible`), dual problem `(DSDP)` (`eqAdjoint`, `ineqAdjoint`, `dualObj`,
   `dualSlack`, `IsDualFeasible`), Slater strict feasibility (`IsPrimalSlater`, `IsDualSlater`),
   and KKT optimality (`IsKktTriple`).
2. **Duality and Slater theorem**: exact gap identity (`dualityGap_eq`), weak duality
   (`weak_duality`), KKT characterization (`zero_gap_iff_kkt`, `optimal_of_zero_gap`), canonical
   product-cone embedding `(psdCone (Fin n)).prodLp (nonnegOrthant (Fin m_b))`, and Slater
   strong duality (`slater_strong_duality_kkt`) under standard Lean axioms.
3. **Burer–Monteiro and Barvinok–Pataki rank bound (Sections 2.1 & 3.1)**: factorization
   `bmFactor V = Vᵀ V` (`exists_bmFactor_of_mem_psdCone`), rank threshold `barvinokPatakiRank`,
   equality equivalence `bm_eq_sdp_equiv` via
   `Optimization.exists_bm_global_min_eq_sdp_of_triangle_ge`, mixed extreme-point rank bound
   `extremePoint_rank_triangle_le`, and mixed equivalence
   `bm_mixedSdp_equiv_of_triangle_ge` / `bm_mixedSdp_equiv_barvinokPatakiRank`.
4. **Concrete witness**: non-degenerate `Fin 2` instance (`mixedSdp_slater_kkt_bm_fin2`) with
   primal/dual Slater points, active inequality multiplier, KKT optimality, and rank-1 BM solution.

## Main declarations

- `Papers.arxiv_2507_20386.MixedSdp`, `MixedSdp.eqOp`, `MixedSdp.ineqOp`, `MixedSdp.eqOpCLM`,
  `MixedSdp.ineqOpCLM`, `MixedSdp.eqAdjoint`, `MixedSdp.ineqAdjoint`, `MixedSdp.primalObj`,
  `MixedSdp.dualObj`, `MixedSdp.dualSlack`, `MixedSdp.IsPrimalFeasible`,
  `MixedSdp.IsDualFeasible`, `MixedSdp.IsPrimalSlater`, `MixedSdp.IsDualSlater`,
  `MixedSdp.IsKktTriple`, `MixedSdp.dualityGap_eq`, `MixedSdp.weak_duality`,
  `MixedSdp.zero_gap_iff_kkt`, `MixedSdp.optimal_of_zero_gap`, `MixedSdp.slater_strong_duality_kkt`.
- `Papers.arxiv_2507_20386.bmFactor`,
  `Papers.arxiv_2507_20386.exists_bmFactor_of_mem_psdCone`,
  `Papers.arxiv_2507_20386.barvinokPatakiRank`,
  `Papers.arxiv_2507_20386.barvinokPatakiRank_spec`, `MixedSdp.bm_eq_sdp_equiv`,
  `MixedSdp.extremePoint_rank_triangle_le`, `MixedSdp.bm_mixedSdp_equiv_of_triangle_ge`,
  `MixedSdp.bm_mixedSdp_equiv_barvinokPatakiRank`,
  `Papers.arxiv_2507_20386.mixedSdp_slater_kkt_bm_fin2`.

## Source correspondence

- Section 1 (`(SDP)`, `(DSDP)`): `MixedSdp` through `MixedSdp.slater_strong_duality_kkt`.
- Section 2.1 (`Burer-Monteiro` equality-constrained SDP): `bmFactor`, `MixedSdp.bm_eq_sdp_equiv`.
- Section 3.1 (`(BM-SDP)`, rank choice): `barvinokPatakiRank`, `MixedSdp.IsBmPrimalFeasible`,
  `MixedSdp.bmObj`, `MixedSdp.extremePoint_rank_triangle_le`,
  `MixedSdp.bm_mixedSdp_equiv_of_triangle_ge`, `MixedSdp.bm_mixedSdp_equiv_barvinokPatakiRank`.

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_20386

/-! ### 1. Mixed semidefinite program problem data, operators, adjoints, and KKT conditions -/

/-- A mixed linear semidefinite program in standard symmetric Frobenius form: minimize
$\langle C, X \rangle$ over $X \in \mathcal{S}_+^n$ subject to `mₐ` equality constraints
$\langle A_i, X \rangle = a_i$ and `m_b` inequality constraints
$\langle B_j, X \rangle \ge b_j$. -/
@[ext]
structure MixedSdp (n mₐ m_b : ℕ) where
  /-- Symmetric cost matrix $C \in \mathcal{S}^n$. -/
  C : Matrix.SymmFrobenius (Fin n)
  /-- Symmetric equality constraint matrices $A_1, \dots, A_{m_a} \in \mathcal{S}^n$. -/
  A : Fin mₐ → Matrix.SymmFrobenius (Fin n)
  /-- Symmetric inequality constraint matrices $B_1, \dots, B_{m_b} \in \mathcal{S}^n$. -/
  B : Fin m_b → Matrix.SymmFrobenius (Fin n)
  /-- Right-hand side vector $a \in \mathbb{R}^{m_a}$ for equality constraints. -/
  a : Fin mₐ → ℝ
  /-- Right-hand side vector $b \in \mathbb{R}^{m_b}$ for inequality constraints. -/
  b : Fin m_b → ℝ

namespace MixedSdp

section OperatorsAndFeasibility

variable {n mₐ m_b : ℕ}

/-- Linear equality-constraint operator $\mathcal{A}(X)_i = \langle A_i, X \rangle$. -/
@[expose] noncomputable def eqOp (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) :
    EuclideanSpace ℝ (Fin mₐ) :=
  WithLp.toLp 2 fun i ↦ inner ℝ (P.A i) X

/-- Definitional formula for `MixedSdp.eqOp`. -/
lemma eqOp_def (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) :
    P.eqOp X = WithLp.toLp 2 fun i ↦ inner ℝ (P.A i) X := rfl

/-- Componentwise evaluation of `MixedSdp.eqOp`. -/
@[simp, grind =]
lemma eqOp_apply (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) (i : Fin mₐ) :
    (P.eqOp X).ofLp i = inner ℝ (P.A i) X := rfl

/-- `MixedSdp.eqOp` maps `0` to `0`. -/
@[simp] lemma eqOp_zero (P : MixedSdp n mₐ m_b) : P.eqOp 0 = 0 := by ext i; simp
/-- Additivity of `MixedSdp.eqOp`. -/
lemma eqOp_add (P : MixedSdp n mₐ m_b) (X Y : Matrix.SymmFrobenius (Fin n)) :
    P.eqOp (X + Y) = P.eqOp X + P.eqOp Y := by ext i; simp [inner_add_right]
/-- Subtraction preservation for `MixedSdp.eqOp`. -/
lemma eqOp_sub (P : MixedSdp n mₐ m_b) (X Y : Matrix.SymmFrobenius (Fin n)) :
    P.eqOp (X - Y) = P.eqOp X - P.eqOp Y := by ext i; simp [inner_sub_right]
/-- Scalar homogeneity of `MixedSdp.eqOp`. -/
lemma eqOp_smul (P : MixedSdp n mₐ m_b) (c : ℝ) (X : Matrix.SymmFrobenius (Fin n)) :
    P.eqOp (c • X) = c • P.eqOp X := by ext i; simp [inner_smul_right]

/-- Linear inequality-constraint operator $\mathcal{B}(X)_j = \langle B_j, X \rangle$. -/
@[expose] noncomputable def ineqOp (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) :
    EuclideanSpace ℝ (Fin m_b) :=
  WithLp.toLp 2 fun j ↦ inner ℝ (P.B j) X

/-- Definitional formula for `MixedSdp.ineqOp`. -/
lemma ineqOp_def (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) :
    P.ineqOp X = WithLp.toLp 2 fun j ↦ inner ℝ (P.B j) X := rfl

/-- Componentwise evaluation of `MixedSdp.ineqOp`. -/
@[simp, grind =]
lemma ineqOp_apply (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) (j : Fin m_b) :
    (P.ineqOp X).ofLp j = inner ℝ (P.B j) X := rfl

/-- `MixedSdp.ineqOp` maps `0` to `0`. -/
@[simp] lemma ineqOp_zero (P : MixedSdp n mₐ m_b) : P.ineqOp 0 = 0 := by ext j; simp
/-- Additivity of `MixedSdp.ineqOp`. -/
lemma ineqOp_add (P : MixedSdp n mₐ m_b) (X Y : Matrix.SymmFrobenius (Fin n)) :
    P.ineqOp (X + Y) = P.ineqOp X + P.ineqOp Y := by ext j; simp [inner_add_right]
/-- Subtraction preservation for `MixedSdp.ineqOp`. -/
lemma ineqOp_sub (P : MixedSdp n mₐ m_b) (X Y : Matrix.SymmFrobenius (Fin n)) :
    P.ineqOp (X - Y) = P.ineqOp X - P.ineqOp Y := by ext j; simp [inner_sub_right]
/-- Scalar homogeneity of `MixedSdp.ineqOp`. -/
lemma ineqOp_smul (P : MixedSdp n mₐ m_b) (c : ℝ) (X : Matrix.SymmFrobenius (Fin n)) :
    P.ineqOp (c • X) = c • P.ineqOp X := by ext j; simp [inner_smul_right]

/-- Equality constraint operator `MixedSdp.eqOp` bundled as a continuous linear map. -/
@[expose] noncomputable def eqOpCLM (P : MixedSdp n mₐ m_b) :
    Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin mₐ) :=
  LinearMap.toContinuousLinearMap
    { toFun := P.eqOp, map_add' := P.eqOp_add, map_smul' := P.eqOp_smul }

/-- Definitional formula for `MixedSdp.eqOpCLM`. -/
lemma eqOpCLM_def (P : MixedSdp n mₐ m_b) : ⇑(P.eqOpCLM) = P.eqOp := rfl
/-- Application formula for `MixedSdp.eqOpCLM`. -/
@[simp, grind =] lemma eqOpCLM_apply (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) :
    P.eqOpCLM X = P.eqOp X := rfl

/-- Inequality constraint operator `MixedSdp.ineqOp` bundled as a continuous linear map. -/
@[expose] noncomputable def ineqOpCLM (P : MixedSdp n mₐ m_b) :
    Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m_b) :=
  LinearMap.toContinuousLinearMap
    { toFun := P.ineqOp, map_add' := P.ineqOp_add, map_smul' := P.ineqOp_smul }

/-- Definitional formula for `MixedSdp.ineqOpCLM`. -/
lemma ineqOpCLM_def (P : MixedSdp n mₐ m_b) : ⇑(P.ineqOpCLM) = P.ineqOp := rfl
/-- Application formula for `MixedSdp.ineqOpCLM`. -/
@[simp, grind =] lemma ineqOpCLM_apply (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) :
    P.ineqOpCLM X = P.ineqOp X := rfl

/-- Formal adjoint $\mathcal{A}^\top(y^a) = \sum_{i=1}^{m_a} y_i^a A_i$ of the equality
constraint operator. -/
@[expose] def eqAdjoint (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ)) :
    Matrix.SymmFrobenius (Fin n) :=
  ∑ i : Fin mₐ, yₐ.ofLp i • P.A i

/-- Definitional formula for `MixedSdp.eqAdjoint`. -/
lemma eqAdjoint_def (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ)) :
    P.eqAdjoint yₐ = ∑ i : Fin mₐ, yₐ.ofLp i • P.A i := rfl
/-- Underlying matrix formula for `MixedSdp.eqAdjoint`. -/
lemma toMatrix_eqAdjoint (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ)) :
    (P.eqAdjoint yₐ).toMatrix = ∑ i : Fin mₐ, yₐ.ofLp i • (P.A i).toMatrix := by
  simp [eqAdjoint_def]
/-- Entrywise formula for `(P.eqAdjoint yₐ).toMatrix`. -/
@[simp, grind =]
lemma toMatrix_eqAdjoint_apply (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (r c : Fin n) :
    (P.eqAdjoint yₐ).toMatrix r c = ∑ i : Fin mₐ, yₐ.ofLp i * (P.A i).toMatrix r c := by
  simp [toMatrix_eqAdjoint, Matrix.sum_apply, Matrix.smul_apply]
/-- `MixedSdp.eqAdjoint` maps `0` to `0`. -/
@[simp] lemma eqAdjoint_zero (P : MixedSdp n mₐ m_b) : P.eqAdjoint 0 = 0 := by simp [eqAdjoint_def]
/-- Additivity of `MixedSdp.eqAdjoint`. -/
lemma eqAdjoint_add (P : MixedSdp n mₐ m_b) (y₁ y₂ : EuclideanSpace ℝ (Fin mₐ)) :
    P.eqAdjoint (y₁ + y₂) = P.eqAdjoint y₁ + P.eqAdjoint y₂ := by
  simp [eqAdjoint_def, add_smul, Finset.sum_add_distrib]
/-- Subtraction preservation for `MixedSdp.eqAdjoint`. -/
lemma eqAdjoint_sub (P : MixedSdp n mₐ m_b) (y₁ y₂ : EuclideanSpace ℝ (Fin mₐ)) :
    P.eqAdjoint (y₁ - y₂) = P.eqAdjoint y₁ - P.eqAdjoint y₂ := by
  simp [eqAdjoint_def, sub_smul, Finset.sum_sub_distrib]
/-- Scalar homogeneity of `MixedSdp.eqAdjoint`. -/
lemma eqAdjoint_smul (P : MixedSdp n mₐ m_b) (c : ℝ) (yₐ : EuclideanSpace ℝ (Fin mₐ)) :
    P.eqAdjoint (c • yₐ) = c • P.eqAdjoint yₐ := by
  simp [eqAdjoint_def, mul_smul, Finset.smul_sum]

/-- Formal adjoint $\mathcal{B}^\top(y^b) = \sum_{j=1}^{m_b} y_j^b B_j$ of the inequality
constraint operator. -/
@[expose] def ineqAdjoint (P : MixedSdp n mₐ m_b) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    Matrix.SymmFrobenius (Fin n) :=
  ∑ j : Fin m_b, y_b.ofLp j • P.B j

/-- Definitional formula for `MixedSdp.ineqAdjoint`. -/
lemma ineqAdjoint_def (P : MixedSdp n mₐ m_b) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.ineqAdjoint y_b = ∑ j : Fin m_b, y_b.ofLp j • P.B j := rfl
/-- Underlying matrix formula for `MixedSdp.ineqAdjoint`. -/
lemma toMatrix_ineqAdjoint (P : MixedSdp n mₐ m_b) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    (P.ineqAdjoint y_b).toMatrix = ∑ j : Fin m_b, y_b.ofLp j • (P.B j).toMatrix := by
  simp [ineqAdjoint_def]
/-- Entrywise formula for `(P.ineqAdjoint y_b).toMatrix`. -/
@[simp, grind =]
lemma toMatrix_ineqAdjoint_apply (P : MixedSdp n mₐ m_b) (y_b : EuclideanSpace ℝ (Fin m_b))
    (r c : Fin n) :
    (P.ineqAdjoint y_b).toMatrix r c = ∑ j : Fin m_b, y_b.ofLp j * (P.B j).toMatrix r c := by
  simp [toMatrix_ineqAdjoint, Matrix.sum_apply, Matrix.smul_apply]
/-- `MixedSdp.ineqAdjoint` maps `0` to `0`. -/
@[simp] lemma ineqAdjoint_zero (P : MixedSdp n mₐ m_b) : P.ineqAdjoint 0 = 0 := by
  simp [ineqAdjoint_def]
/-- Additivity of `MixedSdp.ineqAdjoint`. -/
lemma ineqAdjoint_add (P : MixedSdp n mₐ m_b) (y₁ y₂ : EuclideanSpace ℝ (Fin m_b)) :
    P.ineqAdjoint (y₁ + y₂) = P.ineqAdjoint y₁ + P.ineqAdjoint y₂ := by
  simp [ineqAdjoint_def, add_smul, Finset.sum_add_distrib]
/-- Subtraction preservation for `MixedSdp.ineqAdjoint`. -/
lemma ineqAdjoint_sub (P : MixedSdp n mₐ m_b) (y₁ y₂ : EuclideanSpace ℝ (Fin m_b)) :
    P.ineqAdjoint (y₁ - y₂) = P.ineqAdjoint y₁ - P.ineqAdjoint y₂ := by
  simp [ineqAdjoint_def, sub_smul, Finset.sum_sub_distrib]
/-- Scalar homogeneity of `MixedSdp.ineqAdjoint`. -/
lemma ineqAdjoint_smul (P : MixedSdp n mₐ m_b) (c : ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.ineqAdjoint (c • y_b) = c • P.ineqAdjoint y_b := by
  simp [ineqAdjoint_def, mul_smul, Finset.smul_sum]

/-- Adjoint inner-product identity $\langle X, \mathcal{A}^\top(y^a) \rangle =
\langle \mathcal{A}(X), y^a \rangle$. -/
theorem inner_eqAdjoint (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) :
    inner ℝ X (P.eqAdjoint yₐ) = inner ℝ (P.eqOp X) yₐ := by
  rw [eqAdjoint_def, inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, eqOp_apply, RCLike.inner_apply, conj_trivial, real_inner_comm, mul_comm]

/-- Left-handed adjoint identity $\langle \mathcal{A}^\top(y^a), X \rangle =
\langle y^a, \mathcal{A}(X) \rangle$. -/
theorem inner_eqAdjoint_left (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (X : Matrix.SymmFrobenius (Fin n)) :
    inner ℝ (P.eqAdjoint yₐ) X = inner ℝ yₐ (P.eqOp X) := by
  rw [real_inner_comm, inner_eqAdjoint, real_inner_comm]

/-- Hilbert adjoint formula for `MixedSdp.eqOpCLM`. -/
@[simp, grind =]
theorem eqOpCLM_adjoint_apply (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ)) :
    P.eqOpCLM.adjoint yₐ = P.eqAdjoint yₐ := by
  apply ext_inner_left ℝ; intro X
  rw [ContinuousLinearMap.adjoint_inner_right, eqOpCLM_apply, inner_eqAdjoint]

/-- Adjoint inner-product identity $\langle X, \mathcal{B}^\top(y^b) \rangle =
\langle \mathcal{B}(X), y^b \rangle$. -/
theorem inner_ineqAdjoint (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (y_b : EuclideanSpace ℝ (Fin m_b)) :
    inner ℝ X (P.ineqAdjoint y_b) = inner ℝ (P.ineqOp X) y_b := by
  rw [ineqAdjoint_def, inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, ineqOp_apply, RCLike.inner_apply, conj_trivial, real_inner_comm, mul_comm]

/-- Left-handed adjoint identity $\langle \mathcal{B}^\top(y^b), X \rangle =
\langle y^b, \mathcal{B}(X) \rangle$. -/
theorem inner_ineqAdjoint_left (P : MixedSdp n mₐ m_b) (y_b : EuclideanSpace ℝ (Fin m_b))
    (X : Matrix.SymmFrobenius (Fin n)) :
    inner ℝ (P.ineqAdjoint y_b) X = inner ℝ y_b (P.ineqOp X) := by
  rw [real_inner_comm, inner_ineqAdjoint, real_inner_comm]

/-- Hilbert adjoint formula for `MixedSdp.ineqOpCLM`. -/
@[simp, grind =]
theorem ineqOpCLM_adjoint_apply (P : MixedSdp n mₐ m_b) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.ineqOpCLM.adjoint y_b = P.ineqAdjoint y_b := by
  apply ext_inner_left ℝ; intro X
  rw [ContinuousLinearMap.adjoint_inner_right, ineqOpCLM_apply, inner_ineqAdjoint]

/-- Primal objective value $\langle C, X \rangle$ of a mixed SDP. -/
@[expose]
noncomputable def primalObj (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  inner ℝ P.C X

/-- Definitional formula for `MixedSdp.primalObj`. -/
lemma primalObj_def (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) :
    P.primalObj X = inner ℝ P.C X := rfl
/-- Evaluation formula for `MixedSdp.primalObj`. -/
@[simp, grind =] lemma primalObj_apply (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) :
    P.primalObj X = inner ℝ P.C X := rfl

/-- Dual objective value $\langle a, y^a \rangle + \langle b, y^b \rangle$ of a mixed SDP. -/
@[expose] noncomputable def dualObj (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) : ℝ :=
  inner ℝ (WithLp.toLp 2 P.a) yₐ + inner ℝ (WithLp.toLp 2 P.b) y_b

/-- Definitional formula for `MixedSdp.dualObj`. -/
lemma dualObj_def (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.dualObj yₐ y_b = inner ℝ (WithLp.toLp 2 P.a) yₐ + inner ℝ (WithLp.toLp 2 P.b) y_b := rfl
/-- Evaluation formula for `MixedSdp.dualObj`. -/
@[simp, grind =]
lemma dualObj_apply (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.dualObj yₐ y_b = inner ℝ (WithLp.toLp 2 P.a) yₐ + inner ℝ (WithLp.toLp 2 P.b) y_b := rfl

/-- Dual slack matrix $Z = C - \mathcal{A}^\top(y^a) - \mathcal{B}^\top(y^b)$. -/
@[expose] def dualSlack (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) : Matrix.SymmFrobenius (Fin n) :=
  P.C - P.eqAdjoint yₐ - P.ineqAdjoint y_b

/-- Definitional formula for `MixedSdp.dualSlack`. -/
lemma dualSlack_def (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.dualSlack yₐ y_b = P.C - P.eqAdjoint yₐ - P.ineqAdjoint y_b := rfl
/-- Evaluation formula for `MixedSdp.dualSlack`. -/
@[simp, grind =]
lemma dualSlack_apply (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.dualSlack yₐ y_b = P.C - P.eqAdjoint yₐ - P.ineqAdjoint y_b := rfl

/-- Primal feasibility predicate for `(SDP)`: $X \in \mathcal{S}_+^n$, $\mathcal{A}(X) = a$,
and $\mathcal{B}(X)_j \ge b_j$ for all $j$. -/
@[expose] def IsPrimalFeasible (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) : Prop :=
  X ∈ ProperCone.psdCone (Fin n) ∧ P.eqOp X = WithLp.toLp 2 P.a ∧
    ∀ j, P.b j ≤ (P.ineqOp X).ofLp j

/-- Definitional formula for `MixedSdp.IsPrimalFeasible`. -/
lemma isPrimalFeasible_def (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) :
    P.IsPrimalFeasible X =
      (X ∈ ProperCone.psdCone (Fin n) ∧ P.eqOp X = WithLp.toLp 2 P.a ∧
        ∀ j, P.b j ≤ (P.ineqOp X).ofLp j) := rfl
/-- Characterization of primal feasibility for a `MixedSdp`. -/
@[simp, grind =]
lemma isPrimalFeasible_iff (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) :
    P.IsPrimalFeasible X ↔
      X ∈ ProperCone.psdCone (Fin n) ∧ P.eqOp X = WithLp.toLp 2 P.a ∧
        ∀ j, P.b j ≤ (P.ineqOp X).ofLp j := by rfl

/-- Convexity of the primal feasible set of a `MixedSdp`. -/
theorem convex_isPrimalFeasible (P : MixedSdp n mₐ m_b) :
    Convex ℝ {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X} := by
  rintro X hX Y hY u v hu hv huv
  refine ⟨(ProperCone.psdCone (Fin n)).convex hX.1 hY.1 hu hv huv, ?_, fun j ↦ ?_⟩
  · rw [eqOp_add, eqOp_smul, eqOp_smul, hX.2.1, hY.2.1, ← add_smul, huv, one_smul]
  · rw [ineqOp_add, ineqOp_smul, ineqOp_smul]
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hX.2.2 j) hu
    have h2 := mul_le_mul_of_nonneg_left (hY.2.2 j) hv
    have hpb : u * P.b j + v * P.b j = P.b j := by rw [← add_mul, huv, one_mul]
    linarith

/-- Closedness of the primal feasible set of a `MixedSdp`. -/
theorem isClosed_isPrimalFeasible (P : MixedSdp n mₐ m_b) :
    IsClosed {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X} := by
  have heq : {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X} =
      (ProperCone.psdCone (Fin n) : Set _) ∩ {X | P.eqOpCLM X = WithLp.toLp 2 P.a} ∩
        ⋂ j : Fin m_b, {X | P.b j ≤ (P.ineqOpCLM X).ofLp j} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_iInter,
      eqOpCLM_apply, ineqOpCLM_apply, isPrimalFeasible_iff]
    tauto
  rw [heq]
  exact ((ProperCone.psdCone (Fin n)).isClosed.inter
    (isClosed_singleton.preimage P.eqOpCLM.continuous)).inter
    (isClosed_iInter fun j ↦
      isClosed_Ici.preimage ((PiLp.continuous_apply 2 _ j).comp P.ineqOpCLM.continuous))

/-- Dual feasibility predicate for `(DSDP)`: $y^b \ge 0$ componentwise and
$C - \mathcal{A}^\top(y^a) - \mathcal{B}^\top(y^b) \in \mathcal{S}_+^n$. -/
@[expose] def IsDualFeasible (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) : Prop :=
  (∀ j, 0 ≤ y_b.ofLp j) ∧ P.dualSlack yₐ y_b ∈ ProperCone.psdCone (Fin n)

/-- Definitional formula for `MixedSdp.IsDualFeasible`. -/
lemma isDualFeasible_def (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.IsDualFeasible yₐ y_b =
      ((∀ j, 0 ≤ y_b.ofLp j) ∧ P.dualSlack yₐ y_b ∈ ProperCone.psdCone (Fin n)) := rfl
/-- Characterization of dual feasibility for a `MixedSdp`. -/
@[simp, grind =]
lemma isDualFeasible_iff (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.IsDualFeasible yₐ y_b ↔
      (∀ j, 0 ≤ y_b.ofLp j) ∧ P.dualSlack yₐ y_b ∈ ProperCone.psdCone (Fin n) := by rfl

/-- Primal Slater strict feasibility condition for `(SDP)`: there exists
$X \in \mathrm{int}(\mathcal{S}_+^n)$ with $\mathcal{A}(X) = a$ and
$\mathcal{B}(X)_j > b_j$ for all $j$. -/
@[expose] def IsPrimalSlater (P : MixedSdp n mₐ m_b) : Prop :=
  ∃ X ∈ interior (ProperCone.psdCone (Fin n) : Set _),
    P.eqOp X = WithLp.toLp 2 P.a ∧ ∀ j, P.b j < (P.ineqOp X).ofLp j

/-- Definitional formula for `MixedSdp.IsPrimalSlater`. -/
lemma isPrimalSlater_def (P : MixedSdp n mₐ m_b) :
    P.IsPrimalSlater =
      (∃ X ∈ interior (ProperCone.psdCone (Fin n) : Set _),
        P.eqOp X = WithLp.toLp 2 P.a ∧ ∀ j, P.b j < (P.ineqOp X).ofLp j) := rfl
/-- Characterization of primal Slater strict feasibility. -/
@[simp, grind =]
lemma isPrimalSlater_iff (P : MixedSdp n mₐ m_b) :
    P.IsPrimalSlater ↔
      ∃ X ∈ interior (ProperCone.psdCone (Fin n) : Set _),
        P.eqOp X = WithLp.toLp 2 P.a ∧ ∀ j, P.b j < (P.ineqOp X).ofLp j := by rfl
/-- Primal Slater strict feasibility implies nonemptiness of the primal feasible set. -/
theorem IsPrimalSlater.nonempty {P : MixedSdp n mₐ m_b} (h : P.IsPrimalSlater) :
    {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X}.Nonempty :=
  let ⟨X, hX_int, hX_eq, hX_lt⟩ := h; ⟨X, interior_subset hX_int, hX_eq, fun j ↦ (hX_lt j).le⟩

/-- Dual Slater strict feasibility condition for `(DSDP)`: there exist $y^a, y^b$ with
$y_j^b > 0$ for all $j$ and $C - \mathcal{A}^\top(y^a) - \mathcal{B}^\top(y^b) \in
\mathrm{int}(\mathcal{S}_+^n)$. -/
@[expose] def IsDualSlater (P : MixedSdp n mₐ m_b) : Prop :=
  ∃ yₐ y_b, (∀ j, 0 < y_b.ofLp j) ∧
    P.dualSlack yₐ y_b ∈ interior (ProperCone.psdCone (Fin n) : Set _)

/-- Definitional formula for `MixedSdp.IsDualSlater`. -/
lemma isDualSlater_def (P : MixedSdp n mₐ m_b) :
    P.IsDualSlater =
      (∃ yₐ y_b, (∀ j, 0 < y_b.ofLp j) ∧
        P.dualSlack yₐ y_b ∈ interior (ProperCone.psdCone (Fin n) : Set _)) := rfl
/-- Characterization of dual Slater strict feasibility. -/
@[simp, grind =]
lemma isDualSlater_iff (P : MixedSdp n mₐ m_b) :
    P.IsDualSlater ↔
      ∃ yₐ y_b, (∀ j, 0 < y_b.ofLp j) ∧
        P.dualSlack yₐ y_b ∈ interior (ProperCone.psdCone (Fin n) : Set _) := by rfl
/-- Dual Slater strict feasibility implies existence of a dual feasible pair. -/
theorem IsDualSlater.exists_feasible {P : MixedSdp n mₐ m_b} (h : P.IsDualSlater) :
    ∃ yₐ y_b, P.IsDualFeasible yₐ y_b :=
  let ⟨yₐ, y_b, hy_pos, hZ_int⟩ := h; ⟨yₐ, y_b, fun j ↦ (hy_pos j).le, interior_subset hZ_int⟩

/-- Karush–Kuhn–Tucker optimality triple `(X, yₐ, y_b)` for the primal-dual pair `(SDP)` and
`(DSDP)`: primal feasibility, dual feasibility, matrix complementary slackness
$\langle X, Z \rangle = 0$, and scalar inequality complementary slackness
$y_j^b (\langle B_j, X \rangle - b_j) = 0$. -/
@[expose] def IsKktTriple (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : Prop :=
  P.IsPrimalFeasible X ∧ P.IsDualFeasible yₐ y_b ∧
    inner ℝ X (P.dualSlack yₐ y_b) = 0 ∧
    ∀ j, y_b.ofLp j * ((P.ineqOp X).ofLp j - P.b j) = 0

/-- Definitional formula for `MixedSdp.IsKktTriple`. -/
lemma isKktTriple_def (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.IsKktTriple X yₐ y_b =
      (P.IsPrimalFeasible X ∧ P.IsDualFeasible yₐ y_b ∧
        inner ℝ X (P.dualSlack yₐ y_b) = 0 ∧
        ∀ j, y_b.ofLp j * ((P.ineqOp X).ofLp j - P.b j) = 0) := rfl
/-- Characterization of `MixedSdp.IsKktTriple`. -/
@[simp, grind =]
lemma isKktTriple_iff (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.IsKktTriple X yₐ y_b ↔
      P.IsPrimalFeasible X ∧ P.IsDualFeasible yₐ y_b ∧
        inner ℝ X (P.dualSlack yₐ y_b) = 0 ∧
        ∀ j, y_b.ofLp j * ((P.ineqOp X).ofLp j - P.b j) = 0 := by rfl

end OperatorsAndFeasibility

/-! ### 2. Duality gap, weak duality, conic reformulation, and Slater strong duality -/

section WeakDualityAndKkt

variable {n mₐ m_b : ℕ}

/-- Exact primal-dual gap identity whenever equality constraints $\mathcal{A}(X) = a$ hold:
$\langle C, X \rangle - (\langle a, y^a \rangle + \langle b, y^b \rangle) =
\langle X, Z \rangle + \sum_j y_j^b (\langle B_j, X \rangle - b_j)$. -/
theorem dualityGap_eq_of_eqOp (P : MixedSdp n mₐ m_b) {X : Matrix.SymmFrobenius (Fin n)}
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    (hX : P.eqOp X = WithLp.toLp 2 P.a) :
    P.primalObj X - P.dualObj yₐ y_b =
      inner ℝ X (P.dualSlack yₐ y_b) +
        ∑ j : Fin m_b, y_b.ofLp j * ((P.ineqOp X).ofLp j - P.b j) := by
  have heq_a : inner ℝ (WithLp.toLp 2 P.a) yₐ = inner ℝ X (P.eqAdjoint yₐ) := by
    rw [← hX, inner_eqAdjoint]
  have hsum_b : ∑ j : Fin m_b, y_b.ofLp j * ((P.ineqOp X).ofLp j - P.b j) =
      inner ℝ X (P.ineqAdjoint y_b) - inner ℝ (WithLp.toLp 2 P.b) y_b := by
    rw [inner_ineqAdjoint, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    change y_b.ofLp j * ((P.ineqOp X).ofLp j - P.b j) =
      y_b.ofLp j * (P.ineqOp X).ofLp j - y_b.ofLp j * P.b j
    ring
  rw [primalObj_apply, dualObj_apply, dualSlack_apply, inner_sub_right, inner_sub_right,
    real_inner_comm X P.C, heq_a, hsum_b]
  ring

/-- Exact primal-dual gap identity for primal feasible $X$. -/
theorem dualityGap_eq (P : MixedSdp n mₐ m_b) {X : Matrix.SymmFrobenius (Fin n)}
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    (hX : P.IsPrimalFeasible X) :
    P.primalObj X - P.dualObj yₐ y_b =
      inner ℝ X (P.dualSlack yₐ y_b) +
        ∑ j : Fin m_b, y_b.ofLp j * ((P.ineqOp X).ofLp j - P.b j) :=
  P.dualityGap_eq_of_eqOp yₐ y_b hX.2.1

/-- Weak duality for mixed SDPs: for every primal feasible $X$ and dual feasible $(y^a, y^b)$,
`P.dualObj yₐ y_b ≤ P.primalObj X`. -/
theorem weak_duality (P : MixedSdp n mₐ m_b) {X : Matrix.SymmFrobenius (Fin n)}
    {yₐ : EuclideanSpace ℝ (Fin mₐ)} {y_b : EuclideanSpace ℝ (Fin m_b)}
    (hX : P.IsPrimalFeasible X) (hY : P.IsDualFeasible yₐ y_b) :
    P.dualObj yₐ y_b ≤ P.primalObj X := by
  have hpsd := ProperCone.inner_nonneg_of_mem_psdCone hX.1 hY.2
  have hcomp : 0 ≤ ∑ j : Fin m_b, y_b.ofLp j * ((P.ineqOp X).ofLp j - P.b j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hY.1 j) (sub_nonneg.mpr (hX.2.2 j))
  linarith [P.dualityGap_eq yₐ y_b hX]

/-- Zero duality gap characterizes KKT optimality for primal-dual feasible pairs. -/
theorem zero_gap_iff_kkt (P : MixedSdp n mₐ m_b) {X : Matrix.SymmFrobenius (Fin n)}
    {yₐ : EuclideanSpace ℝ (Fin mₐ)} {y_b : EuclideanSpace ℝ (Fin m_b)}
    (hX : P.IsPrimalFeasible X) (hY : P.IsDualFeasible yₐ y_b) :
    P.primalObj X = P.dualObj yₐ y_b ↔ P.IsKktTriple X yₐ y_b := by
  refine ⟨fun hgap ↦ ?_, fun ⟨_, _, htr, hsc⟩ ↦ ?_⟩
  · have hsum_zero : inner ℝ X (P.dualSlack yₐ y_b) +
        ∑ j : Fin m_b, y_b.ofLp j * ((P.ineqOp X).ofLp j - P.b j) = 0 := by
      rw [← P.dualityGap_eq yₐ y_b hX, hgap, sub_self]
    have hpsd := ProperCone.inner_nonneg_of_mem_psdCone hX.1 hY.2
    have hterm_nn : ∀ j ∈ Finset.univ, 0 ≤ y_b.ofLp j * ((P.ineqOp X).ofLp j - P.b j) :=
      fun j _ ↦ mul_nonneg (hY.1 j) (sub_nonneg.mpr (hX.2.2 j))
    have hsum_nn := Finset.sum_nonneg hterm_nn
    exact ⟨hX, hY, by linarith, fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp (by linarith) j (Finset.mem_univ j)⟩
  · have hgap := P.dualityGap_eq yₐ y_b hX
    simp only [htr, hsc, Finset.sum_const_zero, add_zero] at hgap
    exact sub_eq_zero.mp hgap

/-- A primal-dual feasible pair with zero duality gap is globally primal optimal and globally
dual optimal, and forms a KKT triple. -/
theorem optimal_of_zero_gap (P : MixedSdp n mₐ m_b) {X : Matrix.SymmFrobenius (Fin n)}
    {yₐ : EuclideanSpace ℝ (Fin mₐ)} {y_b : EuclideanSpace ℝ (Fin m_b)}
    (hX : P.IsPrimalFeasible X) (hY : P.IsDualFeasible yₐ y_b)
    (hgap : P.primalObj X = P.dualObj yₐ y_b) :
    P.IsKktTriple X yₐ y_b ∧
      (∀ X', P.IsPrimalFeasible X' → P.primalObj X ≤ P.primalObj X') ∧
      (∀ yₐ' y_b', P.IsDualFeasible yₐ' y_b' → P.dualObj yₐ' y_b' ≤ P.dualObj yₐ y_b) :=
  ⟨(P.zero_gap_iff_kkt hX hY).mp hgap, fun _ hX' ↦ hgap ▸ P.weak_duality hX' hY,
    fun _ _ hY' ↦ hgap.symm ▸ P.weak_duality hX hY'⟩

end WeakDualityAndKkt

section ConicReformulation

variable {n mₐ m_b : ℕ}

/-- Product proper cone $\mathcal{S}_+^n \times \mathbb{R}_+^{m_b}$ used to cast `MixedSdp` into
conic linear programming standard form with nonnegative slack $s = \mathcal{B}(X) - b$. -/
@[expose] noncomputable def conicCone (n m_b : ℕ) :
    ProperCone ℝ (WithLp 2 (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m_b))) :=
  (ProperCone.psdCone (Fin n)).prodLp (ProperCone.nonnegOrthant (Fin m_b))

/-- Definitional formula for `MixedSdp.conicCone`. -/
lemma conicCone_def (n m_b : ℕ) :
    conicCone n m_b =
      (ProperCone.psdCone (Fin n)).prodLp (ProperCone.nonnegOrthant (Fin m_b)) := rfl
/-- Membership characterization for `MixedSdp.conicCone`. -/
@[simp, grind =]
lemma mem_conicCone_iff {z : WithLp 2 (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m_b))} :
    z ∈ conicCone n m_b ↔
      z.fst ∈ ProperCone.psdCone (Fin n) ∧ z.snd ∈ ProperCone.nonnegOrthant (Fin m_b) :=
  Iff.rfl

/-- Continuous linear map $(X, s) \mapsto (\mathcal{A}(X), \mathcal{B}(X) - s)$ casting `(SDP)`
into conic linear programming standard form. -/
@[expose] noncomputable def conicMap (P : MixedSdp n mₐ m_b) :
    WithLp 2 (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m_b)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin mₐ) × EuclideanSpace ℝ (Fin m_b)) :=
  LinearMap.toContinuousLinearMap
    { toFun z := WithLp.toLp 2 (P.eqOp z.fst, P.ineqOp z.fst - z.snd)
      map_add' z₁ z₂ := (WithLp.equiv 2 _).injective <| Prod.ext (P.eqOp_add z₁.fst z₂.fst)
        (by change P.ineqOp (z₁.fst + z₂.fst) - (z₁.snd + z₂.snd) =
              (P.ineqOp z₁.fst - z₁.snd) + (P.ineqOp z₂.fst - z₂.snd)
            rw [P.ineqOp_add]; abel)
      map_smul' c z := (WithLp.equiv 2 _).injective <| Prod.ext (P.eqOp_smul c z.fst)
        (by change P.ineqOp (c • z.fst) - c • z.snd = c • (P.ineqOp z.fst - z.snd)
            rw [P.ineqOp_smul, smul_sub]) }

/-- Definitional formula for `MixedSdp.conicMap`. -/
lemma conicMap_def (P : MixedSdp n mₐ m_b)
    (z : WithLp 2 (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m_b))) :
    P.conicMap z = WithLp.toLp 2 (P.eqOp z.fst, P.ineqOp z.fst - z.snd) := rfl
/-- Evaluation formula for `MixedSdp.conicMap`. -/
@[simp, grind =]
lemma conicMap_apply (P : MixedSdp n mₐ m_b)
    (z : WithLp 2 (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m_b))) :
    P.conicMap z = WithLp.toLp 2 (P.eqOp z.fst, P.ineqOp z.fst - z.snd) := rfl

/-- Cost vector $(C, 0)$ in the conic reformulation of `MixedSdp`. -/
@[expose] def conicCost (P : MixedSdp n mₐ m_b) :
    WithLp 2 (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m_b)) :=
  WithLp.toLp 2 (P.C, 0)

/-- Definitional formula for `MixedSdp.conicCost`. -/
lemma conicCost_def (P : MixedSdp n mₐ m_b) :
    P.conicCost = WithLp.toLp 2 (P.C, (0 : EuclideanSpace ℝ (Fin m_b))) := rfl
/-- Evaluation formula for `MixedSdp.conicCost`. -/
@[simp, grind =] lemma conicCost_apply (P : MixedSdp n mₐ m_b) :
    P.conicCost = WithLp.toLp 2 (P.C, (0 : EuclideanSpace ℝ (Fin m_b))) := rfl

/-- Right-hand side $(a, b)$ in the conic reformulation of `MixedSdp`. -/
@[expose] def conicRhs (P : MixedSdp n mₐ m_b) :
    WithLp 2 (EuclideanSpace ℝ (Fin mₐ) × EuclideanSpace ℝ (Fin m_b)) :=
  WithLp.toLp 2 (WithLp.toLp 2 P.a, WithLp.toLp 2 P.b)

/-- Definitional formula for `MixedSdp.conicRhs`. -/
lemma conicRhs_def (P : MixedSdp n mₐ m_b) :
    P.conicRhs = WithLp.toLp 2 (WithLp.toLp 2 P.a, WithLp.toLp 2 P.b) := rfl
/-- Evaluation formula for `MixedSdp.conicRhs`. -/
@[simp, grind =] lemma conicRhs_apply (P : MixedSdp n mₐ m_b) :
    P.conicRhs = WithLp.toLp 2 (WithLp.toLp 2 P.a, WithLp.toLp 2 P.b) := rfl

/-- Explicit Hilbert adjoint formula for `MixedSdp.conicMap`:
$(y^a, y^b) \mapsto (\mathcal{A}^\top(y^a) + \mathcal{B}^\top(y^b), -y^b)$. -/
@[simp, grind =]
theorem conicMap_adjoint_apply (P : MixedSdp n mₐ m_b)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin mₐ) × EuclideanSpace ℝ (Fin m_b))) :
    P.conicMap.adjoint y = WithLp.toLp 2 (P.eqAdjoint y.fst + P.ineqAdjoint y.snd, -y.snd) := by
  apply ext_inner_left ℝ; intro z
  rw [ContinuousLinearMap.adjoint_inner_right, conicMap_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  simp only [inner_add_right, inner_sub_left, inner_neg_right, P.inner_eqAdjoint,
    P.inner_ineqAdjoint]
  change inner ℝ (P.eqOp z.fst) y.fst + (inner ℝ (P.ineqOp z.fst) y.snd - inner ℝ z.snd y.snd) =
    inner ℝ (P.eqOp z.fst) y.fst + inner ℝ (P.ineqOp z.fst) y.snd + -inner ℝ z.snd y.snd
  ring

private lemma conicCost_sub_adjoint (P : MixedSdp n mₐ m_b)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin mₐ) × EuclideanSpace ℝ (Fin m_b))) :
    P.conicCost - P.conicMap.adjoint y = WithLp.toLp 2 (P.dualSlack y.fst y.snd, y.snd) := by
  rw [conicCost_apply, conicMap_adjoint_apply]
  exact (WithLp.equiv 2 _).injective <| Prod.ext
    (by change P.C - (P.eqAdjoint y.fst + P.ineqAdjoint y.snd) = P.dualSlack y.fst y.snd
        rw [dualSlack_apply]; abel)
    (by change (0 : EuclideanSpace ℝ (Fin m_b)) - -y.snd = y.snd; abel)

/-- Equivalence between conic primal feasibility of `(X, s)` and `P.IsPrimalFeasible X` with
slack $s = \mathcal{B}(X) - b$. -/
theorem mem_conicPrimalFeasible_iff (P : MixedSdp n mₐ m_b)
    {z : WithLp 2 (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m_b))} :
    z ∈ (conicCone n m_b).primalFeasible P.conicMap P.conicRhs ↔
      P.IsPrimalFeasible z.fst ∧ z.snd = P.ineqOp z.fst - WithLp.toLp 2 P.b := by
  rw [ProperCone.mem_primalFeasible_iff, mem_conicCone_iff, conicMap_apply, conicRhs_apply,
    isPrimalFeasible_iff]
  have hprod :
      WithLp.toLp 2 (P.eqOp z.fst, P.ineqOp z.fst - z.snd) =
        WithLp.toLp 2 (WithLp.toLp 2 P.a, WithLp.toLp 2 P.b) ↔
      P.eqOp z.fst = WithLp.toLp 2 P.a ∧ P.ineqOp z.fst - z.snd = WithLp.toLp 2 P.b :=
    ⟨fun h ↦ ⟨congrArg (fun w ↦ w.fst) h, congrArg (fun w ↦ w.snd) h⟩,
     fun ⟨h1, h2⟩ ↦ (WithLp.equiv 2 _).injective (Prod.ext h1 h2)⟩
  rw [hprod]
  constructor
  · rintro ⟨⟨hX, hs⟩, ha, hb⟩
    have hs_eq : z.snd = P.ineqOp z.fst - WithLp.toLp 2 P.b := by rw [← hb]; abel
    refine ⟨⟨hX, ha, fun j ↦ ?_⟩, hs_eq⟩
    have hj := (ProperCone.mem_nonnegOrthant_iff.mp hs) j
    rw [hs_eq] at hj
    simpa only [WithLp.ofLp_sub, Pi.sub_apply, sub_nonneg] using hj
  · rintro ⟨⟨hX, ha, hb⟩, hs_eq⟩
    refine ⟨⟨hX, ProperCone.mem_nonnegOrthant_iff.mpr fun j ↦ ?_⟩, ha, by rw [hs_eq]; abel⟩
    rw [hs_eq]; simp only [WithLp.ofLp_sub, Pi.sub_apply, sub_nonneg]; exact hb j

/-- Equivalence between conic dual feasibility of `y = (yₐ, y_b)` and
`P.IsDualFeasible y.fst y.snd`. -/
theorem mem_conicDualFeasible_iff (P : MixedSdp n mₐ m_b)
    {y : WithLp 2 (EuclideanSpace ℝ (Fin mₐ) × EuclideanSpace ℝ (Fin m_b))} :
    y ∈ (conicCone n m_b).dualFeasible P.conicMap P.conicCost ↔
      P.IsDualFeasible y.fst y.snd := by
  rw [ProperCone.mem_dualFeasible_iff, conicCone_def, ProperCone.innerDual_prodLp,
    ProperCone.innerDual_psdCone, (ProperCone.isSelfDual_nonnegOrthant (Fin m_b)).innerDual_eq,
    ProperCone.mem_prodLp_iff, conicCost_sub_adjoint]
  simp [isDualFeasible_iff, and_comm]

/-- Equivalence between `ProperCone.HasPrimalSlater` for the conic reformulation and
`P.IsPrimalSlater`. -/
theorem hasPrimalSlater_conic_iff (P : MixedSdp n mₐ m_b) :
    (conicCone n m_b).HasPrimalSlater P.conicMap P.conicRhs ↔ P.IsPrimalSlater := by
  rw [ProperCone.hasPrimalSlater_iff, isPrimalSlater_iff]
  constructor
  · rintro ⟨z, hz_int, hz_eq⟩
    rw [conicCone_def, ProperCone.mem_interior_prodLp_iff,
      ProperCone.mem_interior_nonnegOrthant_iff] at hz_int
    refine ⟨z.fst, hz_int.1, congrArg (fun w ↦ w.fst) hz_eq, fun j ↦ ?_⟩
    have hj := hz_int.2 j
    have hbj := congrFun (congrArg WithLp.ofLp (congrArg (fun w ↦ w.snd) hz_eq)) j
    change (P.ineqOp z.fst).ofLp j - z.snd.ofLp j = P.b j at hbj
    linarith
  · rintro ⟨X, hX_int, hX_eq, hX_lt⟩
    let s : EuclideanSpace ℝ (Fin m_b) := P.ineqOp X - WithLp.toLp 2 P.b
    refine ⟨WithLp.toLp 2 (X, s), ?_, (WithLp.equiv 2 _).injective <| Prod.ext hX_eq
      (by change P.ineqOp X - s = WithLp.toLp 2 P.b; dsimp [s]; abel)⟩
    rw [conicCone_def, ProperCone.mem_interior_prodLp_iff, WithLp.toLp_fst, WithLp.toLp_snd,
      ProperCone.mem_interior_nonnegOrthant_iff]
    exact ⟨hX_int, fun j ↦ by simp only [s, WithLp.ofLp_sub, Pi.sub_apply, sub_pos]; exact hX_lt j⟩

/-- Equivalence between `ProperCone.HasDualSlater` for the conic reformulation and
`P.IsDualSlater`. -/
theorem hasDualSlater_conic_iff (P : MixedSdp n mₐ m_b) :
    (conicCone n m_b).HasDualSlater P.conicMap P.conicCost ↔ P.IsDualSlater := by
  rw [ProperCone.hasDualSlater_iff, isDualSlater_iff]
  have hinnerDual : ProperCone.innerDual (conicCone n m_b : Set _) = conicCone n m_b := by
    rw [conicCone_def, ProperCone.innerDual_prodLp, ProperCone.innerDual_psdCone,
      (ProperCone.isSelfDual_nonnegOrthant (Fin m_b)).innerDual_eq]
  rw [hinnerDual]
  constructor
  · rintro ⟨y, hy_int⟩
    rw [conicCost_sub_adjoint, conicCone_def, ProperCone.mem_interior_prodLp_iff, WithLp.toLp_fst,
      WithLp.toLp_snd, ProperCone.mem_interior_nonnegOrthant_iff] at hy_int
    exact ⟨y.fst, y.snd, hy_int.2, hy_int.1⟩
  · rintro ⟨yₐ, y_b, hy_pos, hZ_int⟩
    refine ⟨WithLp.toLp 2 (yₐ, y_b), ?_⟩
    rw [conicCost_sub_adjoint, conicCone_def, ProperCone.mem_interior_prodLp_iff, WithLp.toLp_fst,
      WithLp.toLp_snd, ProperCone.mem_interior_nonnegOrthant_iff]
    exact ⟨hZ_int, hy_pos⟩

/-- **Slater strong duality and KKT attainment for mixed SDPs**: whenever both `P.IsPrimalSlater`
and `P.IsDualSlater` hold, there exists a KKT triple `(X, yₐ, y_b)` achieving zero duality gap
and global primal and dual optimality (with no surjectivity assumptions on `A` or `B`). -/
theorem slater_strong_duality_kkt (P : MixedSdp n mₐ m_b)
    (hP : P.IsPrimalSlater) (hD : P.IsDualSlater) :
    ∃ X yₐ y_b, P.IsKktTriple X yₐ y_b ∧
      P.primalObj X = P.dualObj yₐ y_b ∧
      (∀ X', P.IsPrimalFeasible X' → P.primalObj X ≤ P.primalObj X') ∧
      (∀ yₐ' y_b', P.IsDualFeasible yₐ' y_b' → P.dualObj yₐ' y_b' ≤ P.dualObj yₐ y_b) := by
  obtain ⟨_, _, _, z, y, hzOpt, hyOpt, hcompl⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater
      ((hasPrimalSlater_conic_iff P).mpr hP) ((hasDualSlater_conic_iff P).mpr hD)
  obtain ⟨hX_feas, _⟩ := (mem_conicPrimalFeasible_iff P).mp hzOpt.1
  have hy_feas : P.IsDualFeasible y.fst y.snd := (mem_conicDualFeasible_iff P).mp hyOpt.1
  have hobj_eq : P.primalObj z.fst = P.dualObj y.fst y.snd := by
    have hz_val : inner ℝ P.conicCost z = P.primalObj z.fst := by
      rw [conicCost_apply, WithLp.prod_inner_apply]
      change inner ℝ P.C z.fst + inner ℝ (0 : EuclideanSpace ℝ (Fin m_b)) z.snd = P.primalObj z.fst
      rw [inner_zero_left, add_zero, primalObj_apply]
    have hy_val : inner ℝ P.conicRhs y = P.dualObj y.fst y.snd := by
      rw [conicRhs_apply, WithLp.prod_inner_apply]; rfl
    have hgap_c := ProperCone.sub_inner_eq_inner_dualSlack (y := y) (c := P.conicCost) hzOpt.1
    rw [hcompl, sub_eq_zero] at hgap_c
    rw [← hz_val, ← hy_val, hgap_c]
  obtain ⟨hkkt, hpmin, hdmax⟩ := P.optimal_of_zero_gap hX_feas hy_feas hobj_eq
  exact ⟨z.fst, y.fst, y.snd, hkkt, hobj_eq, hpmin, hdmax⟩

end ConicReformulation

end MixedSdp

/-! ### 3. Burer–Monteiro factorization and Barvinok–Pataki rank bound -/

section BurerMonteiro

/-- Burer–Monteiro low-rank symmetric matrix factor $V^\top V \in \mathcal{S}^n$ for
$V \in \mathbb{R}^{k \times n}$. -/
@[expose] def bmFactor {k n : ℕ} (V : Matrix (Fin k) (Fin n) ℝ) : Matrix.SymmFrobenius (Fin n) :=
  Matrix.SymmFrobenius.ofIsSymm (Vᵀ * V) (by
    ext i j; simp only [Matrix.transpose_apply, Matrix.mul_apply, mul_comm])

/-- Definitional formula for `bmFactor`. -/
lemma bmFactor_def {k n : ℕ} (V : Matrix (Fin k) (Fin n) ℝ) :
    bmFactor V = Matrix.SymmFrobenius.ofIsSymm (Vᵀ * V) (by
      ext i j; simp only [Matrix.transpose_apply, Matrix.mul_apply, mul_comm]) := rfl
/-- Underlying matrix of `bmFactor V` is $V^\top V$. -/
theorem toMatrix_bmFactor {k n : ℕ} (V : Matrix (Fin k) (Fin n) ℝ) :
    (bmFactor V).toMatrix = Vᵀ * V := rfl
/-- Entrywise evaluation of `(bmFactor V).toMatrix`. -/
@[simp, grind =]
lemma toMatrix_bmFactor_apply {k n : ℕ} (V : Matrix (Fin k) (Fin n) ℝ) (i j : Fin n) :
    (bmFactor V).toMatrix i j = ∑ q : Fin k, V q i * V q j := by
  simp [toMatrix_bmFactor, Matrix.mul_apply]
/-- Every Burer–Monteiro factor `bmFactor V` is positive semidefinite. -/
theorem bmFactor_mem_psdCone {k n : ℕ} (V : Matrix (Fin k) (Fin n) ℝ) :
    bmFactor V ∈ ProperCone.psdCone (Fin n) := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_bmFactor]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self V
/-- Rank identity $\mathrm{rank}(V^\top V) = \mathrm{rank}(V)$. -/
theorem rank_bmFactor {k n : ℕ} (V : Matrix (Fin k) (Fin n) ℝ) :
    (bmFactor V).toMatrix.rank = V.rank := by
  rw [toMatrix_bmFactor, show Vᵀ * V = Vᵀ * (Vᵀ)ᵀ by rw [Matrix.transpose_transpose],
    Matrix.rank_self_mul_transpose Vᵀ, Matrix.rank_transpose]
/-- Rank bound $\mathrm{rank}(V^\top V) \le k$. -/
theorem rank_bmFactor_le {k n : ℕ} (V : Matrix (Fin k) (Fin n) ℝ) :
    (bmFactor V).toMatrix.rank ≤ k := by
  rw [rank_bmFactor, ← Matrix.rank_transpose]
  simpa only [Fintype.card_fin] using Matrix.rank_le_card_width Vᵀ
/-- Frobenius trace norm identity $\mathrm{tr}(V^\top V) = \|V\|_F^2$. -/
theorem trace_toMatrix_bmFactor_eq_norm_sq {k n : ℕ} (V : Matrix (Fin k) (Fin n) ℝ) :
    (bmFactor V).toMatrix.trace = ‖V‖ ^ 2 := by
  rw [toMatrix_bmFactor, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma posSemidef_spectral_factorization {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) :
    ∃ (r : ℕ) (U : Matrix (Fin n) (Fin r) ℝ),
      r = X.rank ∧ U * Uᵀ = X ∧
      (∀ Δ : Matrix (Fin r) (Fin r) ℝ, U * Δ * Uᵀ = 0 → Δ = 0) := by
  classical
  have hH : X.IsHermitian := hX.isHermitian
  let V : Matrix (Fin n) (Fin n) ℝ := ↑hH.eigenvectorUnitary
  have hV_mem : V ∈ Matrix.orthogonalGroup (Fin n) ℝ := hH.eigenvectorUnitary.prop
  have hVT_V : Vᵀ * V = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
  have hV_VT : V * Vᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
  let ev : Fin n → ℝ := hH.eigenvalues
  have hspec : X = V * diagonal ev * Vᵀ := by
    simpa only [V, ev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.mul_assoc] using hH.spectral_theorem
  have hev_nn : ∀ i : Fin n, 0 ≤ ev i := fun i ↦ hX.eigenvalues_nonneg i
  let P := {i : Fin n // 0 < ev i}
  have hr_eq : X.rank = Fintype.card P := by
    have hunitV : IsUnit V.det := by
      have hd := congr_arg Matrix.det hV_VT; rw [det_mul, det_transpose, det_one] at hd
      exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hd; exact zero_ne_one hd
    rw [hspec, rank_mul_eq_left_of_isUnit_det Vᵀ _ (by rw [det_transpose]; exact hunitV),
      rank_mul_eq_right_of_isUnit_det V _ hunitV, rank_diagonal]
    exact Fintype.card_congr ⟨fun ⟨i, hi⟩ ↦ ⟨i, lt_of_le_of_ne (hev_nn i) hi.symm⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, hi.ne'⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eP : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let U : Matrix (Fin n) (Fin (Fintype.card P)) ℝ :=
    Matrix.of fun i q ↦ V i (eP.symm q).1 * Real.sqrt (ev (eP.symm q).1)
  have hU_UT : U * Uᵀ = X := by
    have hVd : V * diagonal ev = Matrix.of fun i x ↦ V i x * ev x := by ext i x; simp [mul_diagonal]
    rw [hspec, hVd]; ext i j; simp only [Matrix.mul_apply, transpose_apply, U, of_apply]
    have hsumP : (∑ q : Fin (Fintype.card P),
          V i (eP.symm q).1 * Real.sqrt (ev (eP.symm q).1) *
            (V j (eP.symm q).1 * Real.sqrt (ev (eP.symm q).1))) =
        ∑ p : P, V i p.1 * ev p.1 * V j p.1 := by
      rw [← eP.sum_comp]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Equiv.symm_apply_apply]
      calc V i p.1 * Real.sqrt (ev p.1) * (V j p.1 * Real.sqrt (ev p.1))
          = V i p.1 * (Real.sqrt (ev p.1) * Real.sqrt (ev p.1)) * V j p.1 := by ring
        _ = V i p.1 * ev p.1 * V j p.1 := by rw [Real.mul_self_sqrt (hev_nn p.1)]
    rw [hsumP, (Finset.sum_subtype {x : Fin n | 0 < ev x} (fun _ ↦ by simp)
      (fun x ↦ V i x * ev x * V j x)).symm]
    have hz : (∑ x ∈ Finset.univ with ¬ 0 < ev x, V i x * ev x * V j x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        simp [le_antisymm hx (hev_nn x)]
    linarith [(Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 < ev x)
      (fun x ↦ V i x * ev x * V j x))]
  have hUT_U : Uᵀ * U = diagonal (fun q : Fin (Fintype.card P) ↦ ev (eP.symm q).1) := by
    ext q₁ q₂; simp only [Matrix.mul_apply, transpose_apply, U, of_apply, diagonal_apply]
    have hsum : (∑ i : Fin n, V i (eP.symm q₁).1 * Real.sqrt (ev (eP.symm q₁).1) *
        (V i (eP.symm q₂).1 * Real.sqrt (ev (eP.symm q₂).1))) =
        Real.sqrt (ev (eP.symm q₁).1) * Real.sqrt (ev (eP.symm q₂).1) *
          (Vᵀ * V) (eP.symm q₁).1 (eP.symm q₂).1 := by
      simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, congr_fun (congr_fun hVT_V (eP.symm q₁).1) (eP.symm q₂).1, Matrix.one_apply]
    by_cases hq : q₁ = q₂
    · subst hq; simp [Real.mul_self_sqrt (hev_nn _)]
    · have hne : (eP.symm q₁).1 ≠ (eP.symm q₂).1 :=
        fun hval ↦ hq (eP.symm.injective (Subtype.ext hval))
      simp [hq, hne]
  refine ⟨Fintype.card P, U, hr_eq.symm, hU_UT, fun Δ hΔ ↦ ?_⟩
  let Dinv := diagonal (fun q : Fin (Fintype.card P) ↦ (ev (eP.symm q).1)⁻¹)
  have hleft : Dinv * (Uᵀ * U) = 1 := by
    rw [hUT_U, diagonal_mul_diagonal]; ext q₁ q₂; rw [diagonal_apply, Matrix.one_apply]
    by_cases h : q₁ = q₂ <;> simp [h, (eP.symm q₂).2.ne']
  have hright : (Uᵀ * U) * Dinv = 1 := by
    rw [hUT_U, diagonal_mul_diagonal]; ext q₁ q₂; rw [diagonal_apply, Matrix.one_apply]
    by_cases h : q₁ = q₂ <;> simp [h, (eP.symm q₂).2.ne']
  calc Δ = 1 * Δ * 1 := by simp
    _ = (Dinv * (Uᵀ * U)) * Δ * ((Uᵀ * U) * Dinv) := by rw [hleft, hright]
    _ = (Dinv * Uᵀ) * (U * Δ * Uᵀ) * (U * Dinv) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hΔ]; simp

/-- Rank factorization theorem: every $X \in \mathcal{S}_+^n$ with $\mathrm{rank}(X) \le k$ admits
a Burer–Monteiro factor $V \in \mathbb{R}^{k \times n}$ satisfying $V^\top V = X$. -/
theorem exists_bmFactor_of_mem_psdCone {n k : ℕ} {X : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∈ ProperCone.psdCone (Fin n)) (hrk : X.toMatrix.rank ≤ k) :
    ∃ V : Matrix (Fin k) (Fin n) ℝ, bmFactor V = X := by
  obtain ⟨r, U, hr_eq, hU_UT, _⟩ := posSemidef_spectral_factorization hX
  rw [← hr_eq] at hrk
  let V : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun q i ↦ if h : q.1 < r then U i ⟨q.1, h⟩ else 0
  refine ⟨V, Matrix.SymmFrobenius.toMatrix_injective ?_⟩
  rw [← hU_UT]; ext i j
  simp only [toMatrix_bmFactor_apply, Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.of_apply]
  calc ∑ q : Fin k, (if h : q.1 < r then U i ⟨q.1, h⟩ else 0) *
        (if h : q.1 < r then U j ⟨q.1, h⟩ else 0)
    _ = ∑ q ∈ Finset.univ.filter (fun q : Fin k ↦ q.1 < r),
          (if h : q.1 < r then U i ⟨q.1, h⟩ else 0) *
          (if h : q.1 < r then U j ⟨q.1, h⟩ else 0) :=
        (Finset.sum_filter_of_ne fun q _ hne ↦ by contrapose! hne; simp [hne]).symm
    _ = ∑ q : Fin r, U i q * U j q :=
        Finset.sum_bij (fun q hq ↦ ⟨q.1, (Finset.mem_filter.mp hq).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun q _ ↦ ⟨⟨q.1, q.2.trans_le hrk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩,
            Fin.ext rfl⟩)
          (fun q hq ↦ by simp [(Finset.mem_filter.mp hq).2])

/-- Barvinok–Pataki rank parameter $k = \min(n, \lceil \sqrt{2(m_a + m_b)} \rceil)$ from the
Augmented Mixing Method. -/
@[expose] def barvinokPatakiRank (n mₐ m_b : ℕ) : ℕ :=
  min n (if mₐ + m_b = 0 then 0 else Nat.sqrt (2 * (mₐ + m_b) - 1) + 1)

/-- Definitional formula for `barvinokPatakiRank`. -/
lemma barvinokPatakiRank_def (n mₐ m_b : ℕ) :
    barvinokPatakiRank n mₐ m_b =
      min n (if mₐ + m_b = 0 then 0 else Nat.sqrt (2 * (mₐ + m_b) - 1) + 1) := rfl
/-- Evaluation formula for `barvinokPatakiRank`. -/
@[simp, grind =] lemma barvinokPatakiRank_apply (n mₐ m_b : ℕ) :
    barvinokPatakiRank n mₐ m_b =
      min n (if mₐ + m_b = 0 then 0 else Nat.sqrt (2 * (mₐ + m_b) - 1) + 1) := rfl

/-- Exact specification of `barvinokPatakiRank`: letting
$r = 0$ if $m_a + m_b = 0$ and $\lfloor \sqrt{2(m_a + m_b) - 1} \rfloor + 1$ otherwise,
we have `barvinokPatakiRank n mₐ m_b ≤ n`, $m_a + m_b \le r (r + 1) / 2$, and for $m_a + m_b \ge 1$,
$(r - 1)^2 < 2(m_a + m_b) \le r^2$ and $m_a + m_b < r (r + 1) / 2$ (confirming
$r = \lceil \sqrt{2(m_a + m_b)} \rceil$). -/
theorem barvinokPatakiRank_spec (n mₐ m_b : ℕ) :
    let r := if mₐ + m_b = 0 then 0 else Nat.sqrt (2 * (mₐ + m_b) - 1) + 1
    barvinokPatakiRank n mₐ m_b ≤ n ∧
      mₐ + m_b ≤ r * (r + 1) / 2 ∧
      (n ≤ barvinokPatakiRank n mₐ m_b ∨
        mₐ + m_b ≤ barvinokPatakiRank n mₐ m_b * (barvinokPatakiRank n mₐ m_b + 1) / 2) ∧
      (1 ≤ mₐ + m_b →
        (r - 1) ^ 2 < 2 * (mₐ + m_b) ∧ 2 * (mₐ + m_b) ≤ r ^ 2 ∧
          mₐ + m_b < r * (r + 1) / 2) := by
  dsimp only
  set m := mₐ + m_b
  set r := if m = 0 then 0 else Nat.sqrt (2 * m - 1) + 1
  have hr_tri : m ≤ r * (r + 1) / 2 := by
    by_cases hm0 : m = 0
    · simp [r, hm0]
    · have hr_eq : r = Optimization.bmSmoothRank m := by
        simp [r, hm0, Optimization.bmSmoothRank_def]
      rw [hr_eq]; exact (Optimization.bmSmoothRank_spec m).2.1.le
  refine ⟨min_le_left _ _, hr_tri, ?_, fun hm1 ↦ ?_⟩
  · by_cases hle : n ≤ r
    · left; exact le_min le_rfl hle
    · right; rw [barvinokPatakiRank_def, min_eq_right (Nat.le_of_not_ge hle)]; exact hr_tri
  · have hm0 : m ≠ 0 := by omega
    have hr_eq : r = Optimization.bmSmoothRank m := by
      simp [r, hm0, Optimization.bmSmoothRank_def]
    have hspec := Optimization.bmSmoothRank_spec m
    rw [hr_eq]; exact ⟨(hspec.2.2 hm1).1, (hspec.2.2 hm1).2, hspec.2.1⟩

namespace MixedSdp

section BurerMonteiroEquivalence

variable {n mₐ m_b : ℕ}

/-- Primal feasibility of a Burer–Monteiro factor $V \in \mathbb{R}^{k \times n}$ for `(BM-SDP)`:
$\mathcal{A}(V^\top V) = a$ and $\mathcal{B}(V^\top V)_j \ge b_j$ for all $j$. -/
@[expose]
def IsBmPrimalFeasible {k : ℕ} (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ) : Prop :=
  P.eqOp (bmFactor V) = WithLp.toLp 2 P.a ∧ ∀ j, P.b j ≤ (P.ineqOp (bmFactor V)).ofLp j

/-- Definitional formula for `MixedSdp.IsBmPrimalFeasible`. -/
lemma isBmPrimalFeasible_def {k : ℕ} (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ) :
    P.IsBmPrimalFeasible V =
      (P.eqOp (bmFactor V) = WithLp.toLp 2 P.a ∧ ∀ j, P.b j ≤ (P.ineqOp (bmFactor V)).ofLp j) :=
  rfl
/-- Characterization of Burer–Monteiro primal feasibility. -/
@[simp, grind =]
lemma isBmPrimalFeasible_iff {k : ℕ} (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ) :
    P.IsBmPrimalFeasible V ↔
      P.eqOp (bmFactor V) = WithLp.toLp 2 P.a ∧ ∀ j, P.b j ≤ (P.ineqOp (bmFactor V)).ofLp j := by
  rfl
/-- `bmFactor V` is primal feasible for `(SDP)` if and only if `V` is feasible for `(BM-SDP)`. -/
theorem bmFactor_mem_primalFeasible_iff {k : ℕ} (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) :
    P.IsPrimalFeasible (bmFactor V) ↔ P.IsBmPrimalFeasible V := by
  simp [isPrimalFeasible_iff, isBmPrimalFeasible_iff, bmFactor_mem_psdCone V]

/-- Burer–Monteiro objective $\langle C, V^\top V \rangle$. -/
@[expose]
noncomputable def bmObj {k : ℕ} (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ) : ℝ :=
  P.primalObj (bmFactor V)

/-- Definitional formula for `MixedSdp.bmObj`. -/
lemma bmObj_def {k : ℕ} (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ) :
    P.bmObj V = P.primalObj (bmFactor V) := rfl
/-- Evaluation formula for `MixedSdp.bmObj`. -/
@[simp, grind =] lemma bmObj_apply {k : ℕ} (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ) :
    P.bmObj V = P.primalObj (bmFactor V) := rfl

private lemma continuous_bmFactor {k n : ℕ} :
    Continuous (bmFactor : Matrix (Fin k) (Fin n) ℝ → Matrix.SymmFrobenius (Fin n)) := by
  have hiso : Isometry (Matrix.SymmFrobenius.toMatrix (n := Fin n)) :=
    isometry_iff_dist_eq.mpr fun _ _ ↦ rfl
  rw [hiso.isEmbedding.continuous_iff]
  change Continuous (fun V : Matrix (Fin k) (Fin n) ℝ ↦ Vᵀ * V)
  exact continuous_id.matrix_transpose.matrix_mul continuous_id

/-- Compactness of the primal feasible set of `(SDP)` implies compactness of the
Burer–Monteiro feasible set of `(BM-SDP)` for every factor rank $k$. -/
theorem isCompact_bmPrimalFeasible_of_isCompact {k : ℕ} (P : MixedSdp n mₐ m_b)
    (hcomp : IsCompact {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X}) :
    IsCompact {V : Matrix (Fin k) (Fin n) ℝ | P.IsBmPrimalFeasible V} := by
  have hpre : {V : Matrix (Fin k) (Fin n) ℝ | P.IsBmPrimalFeasible V} =
      bmFactor ⁻¹' {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X} := by
    ext V; exact (P.bmFactor_mem_primalFeasible_iff V).symm
  have hclosed : IsClosed {V : Matrix (Fin k) (Fin n) ℝ | P.IsBmPrimalFeasible V} :=
    hpre ▸ P.isClosed_isPrimalFeasible.preimage continuous_bmFactor
  rcases ({V : Matrix (Fin k) (Fin n) ℝ | P.IsBmPrimalFeasible V}).eq_empty_or_nonempty with
      hemp | ⟨V₀, _⟩
  · rw [hemp]; exact isCompact_empty
  · obtain ⟨R, hR⟩ := (hcomp.image
      (Continuous.matrix_trace Matrix.SymmFrobenius.continuous_toMatrix)).bddAbove
    refine Metric.isCompact_of_isClosed_isBounded hclosed
      (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt R, fun V hV ↦ Real.le_sqrt_of_sq_le ?_⟩)
    rw [← trace_toMatrix_bmFactor_eq_norm_sq V]
    exact hR ⟨bmFactor V, (P.bmFactor_mem_primalFeasible_iff V).mpr hV, rfl⟩

/-- **Equality-constrained Burer–Monteiro equivalence**: for a pure equality
SDP `P : MixedSdp n mₐ 0` with nonempty compact primal feasible set and $m_a \le k(k+1)/2$,
linking via $Y = V^\top$ to `Optimization.exists_bm_global_min_eq_sdp_of_triangle_ge` shows that
the Burer–Monteiro feasible set is compact and admits a global minimizer $V^\star$ whose factor
$V^{\star\top} V^\star$ globally minimizes `(SDP)`. -/
theorem bm_eq_sdp_equiv {k : ℕ} (P : MixedSdp n mₐ 0)
    (hcomp : IsCompact {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X})
    (hne : {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X}.Nonempty)
    (hm : mₐ ≤ k * (k + 1) / 2) :
    IsCompact {V : Matrix (Fin k) (Fin n) ℝ | P.IsBmPrimalFeasible V} ∧
      ∃ Vstar : Matrix (Fin k) (Fin n) ℝ,
        P.IsBmPrimalFeasible Vstar ∧
        IsMinOn P.primalObj {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X}
          (bmFactor Vstar) ∧
        IsMinOn P.bmObj {V : Matrix (Fin k) (Fin n) ℝ | P.IsBmPrimalFeasible V} Vstar ∧
        P.bmObj Vstar = P.primalObj (bmFactor Vstar) := by
  let Amat : Fin mₐ → Matrix (Fin n) (Fin n) ℝ := fun i ↦ (P.A i).toMatrix
  have hC : P.C.toMatrix.IsSymm := P.C.isSymm_toMatrix
  have hsdpMap_iff : ∀ X : Matrix.SymmFrobenius (Fin n),
      Optimization.sdpLinearMap Amat X.toMatrix = P.a ↔ P.eqOp X = WithLp.toLp 2 P.a := fun X ↦
    ⟨fun h ↦ by
       ext i; rw [eqOp_apply, Matrix.SymmFrobenius.inner_eq_trace_mul]; exact congr_fun h i,
     fun h ↦ by
       ext i; rw [Optimization.sdpLinearMap_apply, ← Matrix.SymmFrobenius.inner_eq_trace_mul]
       exact congrFun (congrArg WithLp.ofLp h) i⟩
  have hobj_eq : ∀ X : Matrix.SymmFrobenius (Fin n),
      Optimization.sdpObj P.C.toMatrix X.toMatrix = P.primalObj X := fun X ↦ by
    rw [Optimization.sdpObj_of_isSymm hC, ← Matrix.SymmFrobenius.inner_eq_trace_mul,
      primalObj_apply]
  have himage : Optimization.sdpFeasible Amat P.a =
      Matrix.SymmFrobenius.toMatrix ''
        {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X} := by
    ext M; simp only [Optimization.mem_sdpFeasible_iff, Set.mem_image, Set.mem_ofPred_eq,
      isPrimalFeasible_iff]
    constructor
    · rintro ⟨hM_psd, hM_eq⟩
      refine ⟨Matrix.SymmFrobenius.ofIsSymm M
        (Matrix.isHermitian_iff_isSymm.mp hM_psd.isHermitian), ⟨?_, ?_, fun j ↦ Fin.elim0 j⟩, rfl⟩
      · simpa only [ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm] using hM_psd
      · rw [← hsdpMap_iff]; simpa only [Matrix.SymmFrobenius.toMatrix_ofIsSymm] using hM_eq
    · rintro ⟨X, ⟨hX_psd, hX_eq, _⟩, rfl⟩; exact ⟨hX_psd, (hsdpMap_iff X).mpr hX_eq⟩
  obtain ⟨_, Ystar, hYs_mem, _, hYs_sdp_min, hYs_bm_min, _⟩ :=
    Optimization.exists_bm_global_min_eq_sdp_of_triangle_ge (τ := Fin k) hC
      (himage ▸ hcomp.image Matrix.SymmFrobenius.continuous_toMatrix)
      (himage ▸ hne.image Matrix.SymmFrobenius.toMatrix)
      (by simpa only [Fintype.card_fin] using hm)
  have hbm_iff : ∀ V : Matrix (Fin k) (Fin n) ℝ,
      P.IsBmPrimalFeasible V ↔ Vᵀ ∈ Optimization.bmManifold Amat P.a (Fin k) := fun V ↦ by
    rw [isBmPrimalFeasible_iff, Optimization.mem_bmManifold_iff, ← hsdpMap_iff,
      toMatrix_bmFactor, Matrix.transpose_transpose]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j ↦ Fin.elim0 j⟩⟩
  have hbmObj_eq : ∀ V : Matrix (Fin k) (Fin n) ℝ,
      P.bmObj V = Optimization.bmObj P.C.toMatrix Vᵀ := fun V ↦ by
    rw [bmObj_apply, ← hobj_eq, toMatrix_bmFactor,
      Optimization.bmObj_eq_sdpObj_mul_transpose hC Vᵀ, Matrix.transpose_transpose]
  let Vstar : Matrix (Fin k) (Fin n) ℝ := Ystarᵀ
  have hYs_tr : Vstarᵀ = Ystar := Matrix.transpose_transpose Ystar
  refine ⟨P.isCompact_bmPrimalFeasible_of_isCompact hcomp, Vstar,
    (hbm_iff Vstar).mpr (hYs_tr ▸ hYs_mem), ?_, ?_, rfl⟩
  · intro X hX; change P.primalObj (bmFactor Vstar) ≤ P.primalObj X
    rw [← hobj_eq, ← hobj_eq, toMatrix_bmFactor, hYs_tr]
    exact hYs_sdp_min (himage.symm ▸ ⟨X, hX, rfl⟩)
  · intro V hV; change P.bmObj Vstar ≤ P.bmObj V
    rw [hbmObj_eq, hbmObj_eq, hYs_tr]; exact hYs_bm_min ((hbm_iff V).mp hV)

/-- **Extreme-point attainment for compact mixed SDPs**: on any nonempty compact primal feasible
set, the linear objective `P.primalObj` attains its minimum at an extreme point. -/
theorem exists_extremePoint_isMinOn_primalObj (P : MixedSdp n mₐ m_b)
    (hcomp : IsCompact {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X})
    (hne : {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X}.Nonempty) :
    ∃ Xstar ∈ ({X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X}).extremePoints ℝ,
      IsMinOn P.primalObj {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X} Xstar := by
  have hcont_obj : Continuous P.primalObj := continuous_const.inner continuous_id
  obtain ⟨X₀, hX₀_mem, hX₀_min⟩ := hcomp.exists_isMinOn hne hcont_obj.continuousOn
  obtain ⟨Xstar, ⟨hXs_feas, hXs_val⟩, hXs_max_norm⟩ :=
    (hcomp.inter_right (isClosed_eq hcont_obj continuous_const)).exists_isMaxOn ⟨X₀, hX₀_mem, rfl⟩
      (continuous_norm.pow 2).continuousOn
  have hXs_eq : P.primalObj Xstar = P.primalObj X₀ := hXs_val
  have hXs_min : IsMinOn P.primalObj {X | P.IsPrimalFeasible X} Xstar := fun X hX ↦ by
    change P.primalObj Xstar ≤ P.primalObj X; rw [hXs_eq]; exact hX₀_min hX
  refine ⟨Xstar, ⟨hXs_feas, fun X₁ hX₁ X₂ hX₂ hseg ↦ ?_⟩, hXs_min⟩
  obtain ⟨α, β, hα, hβ, hsum, hcomb⟩ := hseg
  have hlin : P.primalObj Xstar = α * P.primalObj X₁ + β * P.primalObj X₂ := by
    rw [← hcomb, primalObj_apply, primalObj_apply, primalObj_apply, inner_add_right,
      inner_smul_right, inner_smul_right]
  have hge₁ : P.primalObj X₀ ≤ P.primalObj X₁ := hX₀_min hX₁
  have hge₂ : P.primalObj X₀ ≤ P.primalObj X₂ := hX₀_min hX₂
  have hsum_val : (α + β) * P.primalObj X₀ = P.primalObj X₀ := by rw [hsum, one_mul]
  have hval₁ : P.primalObj X₁ = P.primalObj X₀ := by
    by_contra hne₁
    have h1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne hge₁ (Ne.symm hne₁)) hα
    have h2 := mul_le_mul_of_nonneg_left hge₂ hβ.le
    rw [hXs_eq] at hlin; linarith
  have hval₂ : P.primalObj X₂ = P.primalObj X₀ := by
    rw [hval₁, hXs_eq] at hlin; exact mul_left_cancel₀ hβ.ne' (by linarith)
  have hdiff_zero : ‖X₁ - X₂‖ ^ 2 = 0 := by
    have hid : ‖α • X₁ + β • X₂‖ ^ 2 + α * β * ‖X₁ - X₂‖ ^ 2 =
        α * ‖X₁‖ ^ 2 + β * ‖X₂‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      have hβ_sub : β = 1 - α := by linarith
      rw [hβ_sub]; ring
    have hle_comb : ‖Xstar‖ ^ 2 + α * β * ‖X₁ - X₂‖ ^ 2 ≤ ‖Xstar‖ ^ 2 := by
      calc ‖Xstar‖ ^ 2 + α * β * ‖X₁ - X₂‖ ^ 2
          = ‖α • X₁ + β • X₂‖ ^ 2 + α * β * ‖X₁ - X₂‖ ^ 2 := by rw [hcomb]
        _ = α * ‖X₁‖ ^ 2 + β * ‖X₂‖ ^ 2 := hid
        _ ≤ α * ‖Xstar‖ ^ 2 + β * ‖Xstar‖ ^ 2 := add_le_add
            (mul_le_mul_of_nonneg_left (hXs_max_norm ⟨hX₁, hval₁⟩) hα.le)
            (mul_le_mul_of_nonneg_left (hXs_max_norm ⟨hX₂, hval₂⟩) hβ.le)
        _ = ‖Xstar‖ ^ 2 := by rw [← add_mul, hsum, one_mul]
    nlinarith [mul_pos hα hβ, sq_nonneg ‖X₁ - X₂‖]
  have hX₁₂ : X₁ = X₂ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_zero))
  subst hX₁₂; rw [← hcomb, ← add_smul, hsum, one_smul]

private lemma one_add_smul_posSemidef_of_norm_le {r : ℕ} {Δ : Matrix (Fin r) (Fin r) ℝ}
    {ε : ℝ} (hΔ : Δ.IsSymm) (hε_nn : 0 ≤ ε) (hε_le : ε * ‖Δ‖ ≤ 1) :
    (1 + ε • Δ).PosSemidef := by
  have hH : (1 + ε • Δ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_one.add (hΔ.smul ε))
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  simp only [star_trivial, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hcs : |x ⬝ᵥ (Δ *ᵥ x)| ≤ ‖Δ‖ * (x ⬝ᵥ x) := by
    have hinner : x ⬝ᵥ (Δ *ᵥ x) = ⟪Δ, vecMulVec x x⟫_ℝ := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul]
      simp [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, mul_left_comm]
    have hvec_norm : ‖vecMulVec x x‖ = x ⬝ᵥ x := by
      have hsq : ‖vecMulVec x x‖ ^ 2 = (x ⬝ᵥ x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
        simp only [vecMulVec_apply, dotProduct]
        calc (∑ i : Fin r, ∑ j : Fin r, x i * x j * (x i * x j))
            = ∑ i : Fin r, ∑ j : Fin r, (x i * x i) * (x j * x j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ i : Fin r, x i * x i) ^ 2 := by rw [sq, Finset.sum_mul_sum]
      nlinarith [norm_nonneg (vecMulVec x x)]
    rw [hinner]; exact (abs_real_inner_le_norm Δ (vecMulVec x x)).trans_eq (by rw [hvec_norm])
  have h2 : -(ε * ‖Δ‖ * (x ⬝ᵥ x)) ≤ ε * (x ⬝ᵥ (Δ *ᵥ x)) := by
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hcs).1 hε_nn]
  linarith [mul_le_mul_of_nonneg_right hε_le hx_nn]

/-- **Active-set Barvinok–Pataki rank bound for mixed SDPs**: every extreme point $X$ of the
primal feasible set of `MixedSdp n mₐ m_b` satisfies
$\mathrm{rank}(X)(\mathrm{rank}(X) + 1)/2 \le m_a + |\{j : \langle B_j, X \rangle = b_j\}|$. -/
theorem extremePoint_rank_triangle_le_active (P : MixedSdp n mₐ m_b)
    {X : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∈ {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X}.extremePoints ℝ) :
    X.toMatrix.rank * (X.toMatrix.rank + 1) / 2 ≤
      mₐ + Fintype.card {j : Fin m_b // (P.ineqOp X).ofLp j = P.b j} := by
  classical
  by_contra hgt; push Not at hgt
  obtain ⟨r, U, hr_eq, hU_UT, hU_inj⟩ := posSemidef_spectral_factorization hX.1.1
  rw [← hr_eq, ← Matrix.card_upperTriIdx r] at hgt
  let Iact := {j : Fin m_b // (P.ineqOp X).ofLp j = P.b j}
  let L : (Matrix.UpperTriIdx r → ℝ) →ₗ[ℝ] (Fin mₐ → ℝ) × (Iact → ℝ) :=
    { toFun v :=
        (fun i ↦ ((P.A i).toMatrix * (U * Matrix.svecInv v * Uᵀ)).trace,
         fun j ↦ ((P.B j.1).toMatrix * (U * Matrix.svecInv v * Uᵀ)).trace)
      map_add' _ _ := by
        ext k <;> simp [Matrix.svecInv_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' c v := by
        have hsv : Matrix.svecInv (c • v) = c • Matrix.svecInv v :=
          (Matrix.SymmFrobenius.toMatrix.comp
            (Matrix.SymmFrobenius.svecLinearEquiv r).symm.toLinearMap).map_smul c v
        ext k <;> simp [hsv, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul] }
  have hnot_inj : ¬ Function.Injective L := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin] at hle
    exact absurd hle (not_le_of_gt hgt)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj; push Not at hnot_inj
  obtain ⟨v, hv_ker, hv_ne⟩ := hnot_inj
  let Δ := Matrix.svecInv v
  have hΔ_symm : Δ.IsSymm := Matrix.isSymm_svecInv v
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hv_ne <| by
    have hs := congr_arg Matrix.svec h0
    rwa [Matrix.svec_zero, show Δ.svec = v from
      (Matrix.SymmFrobenius.svecLinearEquiv r).apply_symm_apply v] at hs
  let Hmat := U * Δ * Uᵀ
  have hH_symm : Hmat.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hΔ_symm.eq, ← Matrix.mul_assoc]
  let H := Matrix.SymmFrobenius.ofIsSymm Hmat hH_symm
  have hA_zero : P.eqOp H = 0 := by
    ext i; rw [eqOp_apply, Matrix.SymmFrobenius.inner_eq_trace_mul,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact congrFun (congrArg Prod.fst hv_ker) i
  have hB_act_zero : ∀ j : Fin m_b, (P.ineqOp X).ofLp j = P.b j → (P.ineqOp H).ofLp j = 0 := by
    intro j hj; rw [ineqOp_apply, Matrix.SymmFrobenius.inner_eq_trace_mul,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact congrFun (congrArg Prod.snd hv_ker) ⟨j, hj⟩
  let Msum : ℝ := ∑ j : Fin m_b,
    if P.b j < (P.ineqOp X).ofLp j then
      |(P.ineqOp H).ofLp j| / ((P.ineqOp X).ofLp j - P.b j)
    else 0
  have hM_nn : 0 ≤ Msum := Finset.sum_nonneg fun j _ ↦ by
    split_ifs with hj <;> [exact div_nonneg (abs_nonneg _) (sub_nonneg.mpr hj.le); exact le_rfl]
  let D : ℝ := ‖Δ‖ + 1 + Msum
  have hD_pos : 0 < D := by linarith [norm_nonneg Δ]
  let ε : ℝ := 1 / D
  have hε_pos : 0 < ε := div_pos zero_lt_one hD_pos
  have hε_le : ε * ‖Δ‖ ≤ 1 := by
    dsimp [ε]; rw [div_mul_eq_mul_div, one_mul, div_le_one hD_pos]; linarith
  let X₁ := X + ε • H; let X₂ := X - ε • H
  have hX₁_psd : X₁ ∈ ProperCone.psdCone (Fin n) := by
    rw [ProperCone.mem_psdCone_iff]
    have hmat : X₁.toMatrix = U * (1 + ε • Δ) * Uᵀ := by
      simp only [X₁, map_add, map_smul, H, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Hmat]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_UT, Matrix.mul_smul, Matrix.smul_mul]
    rw [hmat]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (one_add_smul_posSemidef_of_norm_le hΔ_symm hε_pos.le hε_le).mul_mul_conjTranspose_same U
  have hX₂_psd : X₂ ∈ ProperCone.psdCone (Fin n) := by
    rw [ProperCone.mem_psdCone_iff]
    have hmat : X₂.toMatrix = U * (1 + ε • (-Δ)) * Uᵀ := by
      simp only [X₂, map_sub, map_smul, H, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Hmat]
      rw [smul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_UT, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, sub_eq_add_neg]
    rw [hmat]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (one_add_smul_posSemidef_of_norm_le hΔ_symm.neg hε_pos.le
        (by rwa [norm_neg])).mul_mul_conjTranspose_same U
  have hineq_bound : ∀ j : Fin m_b,
      P.b j ≤ (P.ineqOp X₁).ofLp j ∧ P.b j ≤ (P.ineqOp X₂).ofLp j := fun j ↦ by
    have hineq₁ : (P.ineqOp X₁).ofLp j = (P.ineqOp X).ofLp j + ε * (P.ineqOp H).ofLp j := by
      simp [X₁, P.ineqOp_add, P.ineqOp_smul]
    have hineq₂ : (P.ineqOp X₂).ofLp j = (P.ineqOp X).ofLp j - ε * (P.ineqOp H).ofLp j := by
      simp [X₂, P.ineqOp_sub, P.ineqOp_smul]
    rcases lt_or_eq_of_le (hX.1.2.2 j) with hj_lt | hj_eq
    · have hgap : 0 < (P.ineqOp X).ofLp j - P.b j := sub_pos.mpr hj_lt
      have hsingle : |(P.ineqOp H).ofLp j| / ((P.ineqOp X).ofLp j - P.b j) ≤ Msum := by
        simpa only [hj_lt, ↓reduceIte] using Finset.single_le_sum (s := Finset.univ)
          (f := fun k : Fin m_b ↦ if P.b k < (P.ineqOp X).ofLp k then
            |(P.ineqOp H).ofLp k| / ((P.ineqOp X).ofLp k - P.b k) else 0)
          (fun k _ ↦ by split_ifs with hk <;>
            [exact div_nonneg (abs_nonneg _) (sub_nonneg.mpr hk.le); exact le_rfl])
          (Finset.mem_univ j)
      have hmul_le : ε * |(P.ineqOp H).ofLp j| ≤ (P.ineqOp X).ofLp j - P.b j := by
        have hdiv_le : |(P.ineqOp H).ofLp j| / ((P.ineqOp X).ofLp j - P.b j) ≤ D :=
          hsingle.trans (by dsimp [D]; linarith [norm_nonneg Δ])
        have h2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hgap).mp hdiv_le) hε_pos.le
        have hεD : ε * D = 1 := by dsimp [ε]; exact one_div_mul_cancel hD_pos.ne'
        rwa [← mul_assoc, hεD, one_mul] at h2
      have hlow : -(ε * |(P.ineqOp H).ofLp j|) ≤ ε * (P.ineqOp H).ofLp j := by
        nlinarith [neg_abs_le ((P.ineqOp H).ofLp j)]
      have hhigh : ε * (P.ineqOp H).ofLp j ≤ ε * |(P.ineqOp H).ofLp j| := by
        nlinarith [le_abs_self ((P.ineqOp H).ofLp j)]
      rw [hineq₁, hineq₂]; exact ⟨by linarith, by linarith⟩
    · have hj0 : (P.ineqOp H).ofLp j = 0 := hB_act_zero j hj_eq.symm
      rw [hineq₁, hineq₂, hj0, mul_zero, add_zero, sub_zero, hj_eq]; exact ⟨le_rfl, le_rfl⟩
  have hX₁_eq_X : X₁ = X := hX.2
    ⟨hX₁_psd, by simp [X₁, P.eqOp_add, P.eqOp_smul, hA_zero, hX.1.2.1], fun j ↦ (hineq_bound j).1⟩
    ⟨hX₂_psd, by simp [X₂, P.eqOp_sub, P.eqOp_smul, hA_zero, hX.1.2.1], fun j ↦ (hineq_bound j).2⟩
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by dsimp [X₁, X₂]; module⟩
  have hH_zero : H = 0 := by
    have hdiff : X₁ - X = ε • H := by dsimp [X₁]; module
    rw [hX₁_eq_X, sub_self] at hdiff
    exact (smul_eq_zero.mp hdiff.symm).resolve_left hε_pos.ne'
  have hUDU_zero : U * Δ * Uᵀ = 0 := by
    simpa only [H, Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_zero] using
      congrArg Matrix.SymmFrobenius.toMatrix hH_zero
  exact hΔ_ne (hU_inj Δ hUDU_zero)

/-- **Barvinok–Pataki extreme-point rank bound for mixed SDPs**: every extreme point $X$ of the
primal feasible set of `MixedSdp n mₐ m_b` satisfies $\mathrm{rank}(X)(\mathrm{rank}(X) + 1) / 2
\le m_a + m_b$. -/
theorem extremePoint_rank_triangle_le (P : MixedSdp n mₐ m_b)
    {X : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∈ {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X}.extremePoints ℝ) :
    X.toMatrix.rank * (X.toMatrix.rank + 1) / 2 ≤ mₐ + m_b := by
  have hcard : Fintype.card {j : Fin m_b // (P.ineqOp X).ofLp j = P.b j} ≤ m_b := by
    simpa only [Fintype.card_fin] using
      Fintype.card_subtype_le (fun j : Fin m_b ↦ (P.ineqOp X).ofLp j = P.b j)
  exact (P.extremePoint_rank_triangle_le_active hX).trans (Nat.add_le_add_left hcard mₐ)

private lemma triangle_lt_succ (p : ℕ) : p * (p + 1) / 2 < (p + 1) * (p + 2) / 2 := by
  obtain ⟨k, _⟩ := Nat.even_mul_succ_self p
  have hk : p * (p + 1) = 2 * k := by omega
  have h2 : (p + 1) * (p + 2) = 2 * (k + (p + 1)) := by linear_combination hk
  rw [hk, h2, Nat.mul_div_right _ (by positivity), Nat.mul_div_right _ (by positivity)]; omega

/-- **Mixed-SDP Burer–Monteiro global equivalence**: if the primal feasible set
of `P : MixedSdp n mₐ m_b` is nonempty and compact and either $n \le k$ or
$m_a + m_b \le k(k+1)/2$, then the Burer–Monteiro feasible set is compact and admits a feasible
factor $V^\star \in \mathbb{R}^{k \times n}$ such that $V^{\star\top} V^\star$ globally minimizes
`P.primalObj` on `P.IsPrimalFeasible` and $V^\star$ globally minimizes `P.bmObj` on
`P.IsBmPrimalFeasible`. -/
theorem bm_mixedSdp_equiv_of_triangle_ge {k : ℕ} (P : MixedSdp n mₐ m_b)
    (hcomp : IsCompact {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X})
    (hne : {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X}.Nonempty)
    (hk : n ≤ k ∨ mₐ + m_b ≤ k * (k + 1) / 2) :
    IsCompact {V : Matrix (Fin k) (Fin n) ℝ | P.IsBmPrimalFeasible V} ∧
      ∃ Vstar : Matrix (Fin k) (Fin n) ℝ, P.IsBmPrimalFeasible Vstar ∧
        IsMinOn P.primalObj {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X}
          (bmFactor Vstar) ∧
        IsMinOn P.bmObj {V : Matrix (Fin k) (Fin n) ℝ | P.IsBmPrimalFeasible V} Vstar ∧
        P.bmObj Vstar = P.primalObj (bmFactor Vstar) := by
  obtain ⟨Xstar, hXs_ext, hXs_min⟩ := P.exists_extremePoint_isMinOn_primalObj hcomp hne
  have hrk_le : Xstar.toMatrix.rank ≤ k := by
    rcases hk with hn_le | hm_le
    · exact (Matrix.rank_le_card_width Xstar.toMatrix).trans (by simpa only [Fintype.card_fin])
    · have htri := (P.extremePoint_rank_triangle_le hXs_ext).trans hm_le
      by_contra hlt; push Not at hlt
      exact absurd (htri.trans_lt (triangle_lt_succ k)) (not_lt_of_ge <| Nat.div_le_div_right
        (c := 2) (Nat.mul_le_mul hlt (by omega : k + 2 ≤ Xstar.toMatrix.rank + 1)))
  obtain ⟨Vstar, hVstar_eq⟩ := exists_bmFactor_of_mem_psdCone hXs_ext.1.1 hrk_le
  refine ⟨P.isCompact_bmPrimalFeasible_of_isCompact hcomp, Vstar,
    (P.bmFactor_mem_primalFeasible_iff Vstar).mp (hVstar_eq ▸ hXs_ext.1), hVstar_eq ▸ hXs_min,
    fun V hV ↦ ?_, rfl⟩
  change P.bmObj Vstar ≤ P.bmObj V; rw [bmObj_apply, bmObj_apply, hVstar_eq]
  exact hXs_min ((P.bmFactor_mem_primalFeasible_iff V).mpr hV)

/-- **Mixed-SDP Burer–Monteiro equivalence at the Augmented Mixing rank `barvinokPatakiRank`**:
for $k = \min(n, \lceil \sqrt{2(m_a + m_b)} \rceil)$, compactness and nonemptiness of the primal
feasible set yield a global minimizer $V^\star \in \mathbb{R}^{k \times n}$ whose factor
$V^{\star\top} V^\star$ globally minimizes `(SDP)`. -/
theorem bm_mixedSdp_equiv_barvinokPatakiRank (P : MixedSdp n mₐ m_b)
    (hcomp : IsCompact {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X})
    (hne : {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X}.Nonempty) :
    let k := barvinokPatakiRank n mₐ m_b
    IsCompact {V : Matrix (Fin k) (Fin n) ℝ | P.IsBmPrimalFeasible V} ∧
      ∃ Vstar : Matrix (Fin k) (Fin n) ℝ, P.IsBmPrimalFeasible Vstar ∧
        IsMinOn P.primalObj {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X}
          (bmFactor Vstar) ∧
        IsMinOn P.bmObj {V : Matrix (Fin k) (Fin n) ℝ | P.IsBmPrimalFeasible V} Vstar ∧
        P.bmObj Vstar = P.primalObj (bmFactor Vstar) :=
  P.bm_mixedSdp_equiv_of_triangle_ge hcomp hne (barvinokPatakiRank_spec n mₐ m_b).2.2.1

/-- Any global minimizer `V₀` of `P.bmObj` on `P.IsBmPrimalFeasible` produces a global minimizer
`bmFactor V₀` of `(SDP)` whenever `(SDP)` has a nonempty compact feasible set and
$n \le k \lor m_a + m_b \le k(k+1)/2$. -/
theorem isMinOn_primalObj_bmFactor_of_isMinOn_bmObj {k : ℕ} (P : MixedSdp n mₐ m_b)
    (hcomp : IsCompact {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X})
    (hne : {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X}.Nonempty)
    (hk : n ≤ k ∨ mₐ + m_b ≤ k * (k + 1) / 2) {V₀ : Matrix (Fin k) (Fin n) ℝ}
    (hV₀_min : IsMinOn P.bmObj {V : Matrix (Fin k) (Fin n) ℝ | P.IsBmPrimalFeasible V} V₀) :
    IsMinOn P.primalObj {X : Matrix.SymmFrobenius (Fin n) | P.IsPrimalFeasible X}
      (bmFactor V₀) := by
  obtain ⟨_, _, hVs_feas, hVs_sdp_min, _, _⟩ := P.bm_mixedSdp_equiv_of_triangle_ge hcomp hne hk
  exact fun _ hX ↦ (hV₀_min hVs_feas).trans (hVs_sdp_min hX)

end BurerMonteiroEquivalence

end MixedSdp

end BurerMonteiro

/-! ### 4. Concrete non-degenerate `Fin 2` witness -/

section Fin2Witness

/-- Concrete non-degenerate `Fin 2` witness for `MixedSdp 2 1 1` with one equality constraint
$\mathrm{tr}(X) = 5$, one inequality constraint $2 X_{01} \ge 4$, and cost matrix
$\mathrm{diag}(2, 5)$:
- `P.IsPrimalSlater` and `P.IsDualSlater` both hold strictly;
- `barvinokPatakiRank 2 1 1 = 2`, and the rank-1 factor $V^\star = \begin{pmatrix} 2 & 1 \\
  0 & 0 \end{pmatrix}$ satisfies `P.IsBmPrimalFeasible Vstar` with active inequality and
  dual multipliers $(y_a^\star, y_b^\star) = (1, 2)$ forming a KKT triple of objective value `13`;
- `bmFactor Vstar` globally minimizes `P.primalObj` and `Vstar` globally minimizes `P.bmObj`;
- `0` fails primal feasibility and `(3, 0)` fails dual feasibility. -/
theorem mixedSdp_slater_kkt_bm_fin2 :
    let Cmat : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 1, 1 => 5 | _, _ => 0
    let Amat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Bmat : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
    let C := Matrix.SymmFrobenius.ofIsSymm Cmat (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let A0 := Matrix.SymmFrobenius.ofIsSymm Amat Matrix.isSymm_one
    let B0 := Matrix.SymmFrobenius.ofIsSymm Bmat (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let P : MixedSdp 2 1 1 :=
      { C := C, A := fun _ ↦ A0, B := fun _ ↦ B0, a := fun _ ↦ 5, b := fun _ ↦ 4 }
    let Vstar : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun q i ↦ match q, i with | 0, 0 => 2 | 0, 1 => 1 | _, _ => 0
    let yₐstar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let y_bstar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 2
    P.IsPrimalSlater ∧ P.IsDualSlater ∧ barvinokPatakiRank 2 1 1 = 2 ∧
      P.IsBmPrimalFeasible Vstar ∧ P.IsKktTriple (bmFactor Vstar) yₐstar y_bstar ∧
      P.primalObj (bmFactor Vstar) = 13 ∧ P.dualObj yₐstar y_bstar = 13 ∧
      IsMinOn P.primalObj {X : Matrix.SymmFrobenius (Fin 2) | P.IsPrimalFeasible X}
        (bmFactor Vstar) ∧
      IsMinOn P.bmObj {V : Matrix (Fin 2) (Fin 2) ℝ | P.IsBmPrimalFeasible V} Vstar ∧
      ¬ P.IsPrimalFeasible 0 ∧ ¬ P.IsDualFeasible (WithLp.toLp 2 fun _ ↦ 3) 0 := by
  intro Cmat Amat Bmat C A0 B0 P Vstar yₐstar y_bstar
  have hsq_pos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < x 0 ^ 2 + x 1 ^ 2 := fun x hx ↦ by
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0; push Not at h0; apply hx; ext i; fin_cases i <;> simp [h0.1, h0.2]
    rcases hne with h0 | h1 <;>
      [nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)];
       nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]]
  have hP_slater : P.IsPrimalSlater := by
    let XsMat : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (5 / 2 : ℝ) else (9 / 4 : ℝ)
    let Xs := Matrix.SymmFrobenius.ofIsSymm XsMat (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [XsMat])
    have hXs_mat : Xs.toMatrix = XsMat := rfl
    have hXs_pd : Xs.toMatrix.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
      Xs.isHermitian_toMatrix fun x hx ↦ by
        have hq : star x ⬝ᵥ Xs.toMatrix *ᵥ x =
            (9 / 4 : ℝ) * (x 0 + x 1) ^ 2 + (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
          simp [hXs_mat, XsMat, dotProduct, mulVec, Fin.sum_univ_two]; ring
        rw [hq]; nlinarith [hsq_pos x hx, sq_nonneg (x 0 + x 1)]
    refine ⟨Xs, ProperCone.mem_interior_psdCone_iff.mpr hXs_pd, ?_, fun j ↦ ?_⟩
    · ext i; fin_cases i
      simp [P, A0, Amat, hXs_mat, XsMat, Matrix.SymmFrobenius.inner_eq_sum,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Fin.sum_univ_two]
    · fin_cases j
      simp [P, B0, Bmat, hXs_mat, XsMat, Matrix.SymmFrobenius.inner_eq_sum,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Fin.sum_univ_two]; norm_num
  have hD_slater : P.IsDualSlater := by
    let yₐ0 : EuclideanSpace ℝ (Fin 1) := 0
    let y_b1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    refine ⟨yₐ0, y_b1, fun j ↦ by fin_cases j; simp [y_b1], ProperCone.mem_interior_psdCone_iff.mpr
      (Matrix.PosDef.of_dotProduct_mulVec_pos (P.dualSlack yₐ0 y_b1).isHermitian_toMatrix
        fun x hx ↦ ?_)⟩
    have hq : star x ⬝ᵥ (P.dualSlack yₐ0 y_b1).toMatrix *ᵥ x =
        (x 0 - x 1) ^ 2 + x 0 ^ 2 + 4 * x 1 ^ 2 := by
      simp [P, C, Cmat, A0, Amat, B0, Bmat, yₐ0, y_b1, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]; nlinarith [hsq_pos x hx, sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
  have hrank : barvinokPatakiRank 2 1 1 = 2 := by
    rw [barvinokPatakiRank_def]
    have hsq : Nat.sqrt (2 * (1 + 1) - 1) = 1 := le_antisymm
      (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
    norm_num [hsq]
  have hVs_feas : P.IsBmPrimalFeasible Vstar := by
    refine ⟨?_, fun j ↦ ?_⟩
    · ext i; fin_cases i; simp [P, A0, Amat, Vstar, Matrix.SymmFrobenius.inner_eq_sum,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Fin.sum_univ_two]; norm_num
    · fin_cases j; simp [P, B0, Bmat, Vstar, Matrix.SymmFrobenius.inner_eq_sum,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Fin.sum_univ_two]; norm_num
  have hX_feas := (P.bmFactor_mem_primalFeasible_iff Vstar).mpr hVs_feas
  have hY_feas : P.IsDualFeasible yₐstar y_bstar := by
    refine ⟨fun j ↦ by fin_cases j; simp [y_bstar], ?_⟩
    rw [ProperCone.mem_psdCone_iff]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := (P.dualSlack yₐstar y_bstar).toMatrix
    have hZ_eq : Z = Matrix.vecMulVec (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -2)
        (star (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -2)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Z, P, C, Cmat, A0, Amat, B0, Bmat, yₐstar, y_bstar,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.vecMulVec_apply] <;> norm_num
    change Z.PosSemidef; rw [hZ_eq]; exact Matrix.posSemidef_vecMulVec_self_star _
  have hp_val : P.primalObj (bmFactor Vstar) = 13 := by
    simp [P, C, Cmat, Vstar, Matrix.SymmFrobenius.inner_eq_sum,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Fin.sum_univ_two]; norm_num
  have hd_val : P.dualObj yₐstar y_bstar = 13 := by
    simp [P, yₐstar, y_bstar, PiLp.inner_apply]; norm_num
  obtain ⟨hkkt, hX_min, _⟩ := P.optimal_of_zero_gap hX_feas hY_feas (hp_val.trans hd_val.symm)
  have hnotP0 : ¬ P.IsPrimalFeasible 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h.2.1) 0; simp [P] at h0
  have hnotD : ¬ P.IsDualFeasible (WithLp.toLp 2 fun _ ↦ (3 : ℝ)) 0 := fun h ↦ by
    have h00 := h.2.dotProduct_mulVec_nonneg (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    simp [P, C, Cmat, A0, Amat, Matrix.SymmFrobenius.toMatrix_ofIsSymm, dotProduct, mulVec] at h00
    norm_num at h00
  exact ⟨hP_slater, hD_slater, hrank, hVs_feas, hkkt, hp_val, hd_val, fun X hX ↦ hX_min X hX,
    fun V hV ↦ hX_min (bmFactor V) ((P.bmFactor_mem_primalFeasible_iff V).mpr hV), hnotP0, hnotD⟩

end Fin2Witness

attribute [nolint defsWithUnderscore] MixedSdp.C MixedSdp.A MixedSdp.B MixedSdp.a MixedSdp.b
  MixedSdp.eqOp MixedSdp.ineqOp MixedSdp.eqOpCLM MixedSdp.ineqOpCLM MixedSdp.eqAdjoint
  MixedSdp.ineqAdjoint MixedSdp.primalObj MixedSdp.dualObj MixedSdp.dualSlack
  MixedSdp.IsPrimalFeasible MixedSdp.IsDualFeasible MixedSdp.IsPrimalSlater MixedSdp.IsDualSlater
  MixedSdp.IsKktTriple MixedSdp.conicCone MixedSdp.conicMap MixedSdp.conicCost MixedSdp.conicRhs
  bmFactor barvinokPatakiRank MixedSdp.IsBmPrimalFeasible MixedSdp.bmObj

end Papers.arxiv_2507_20386

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damola Ajeyemi, Saber Jafarpour, Emiliano
   Dall'Anese, "Neural Network-assisted Interval Reachability for Systems with Control Barrier
   Function-Based Safe Controllers", arXiv:2504.08249 (v1), https://arxiv.org/abs/2504.08249.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Analysis.ODE.Contraction
public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.EReal.Lemmas

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Preliminaries: Norms, Comparison Functions, One-Sided Lipschitz Constants, and Boxes

Formalization in Lean under standard Lean axioms of the mathematical notation and preliminary
concepts from Ajeyemi, Jafarpour, and Dall'Anese, *Neural Network-assisted Interval Reachability
for Systems with Control Barrier Function-Based Safe Controllers* (`arXiv:2504.08249v1`).

## Main declarations

- **Minkowski sums**: `minkowskiSum`, `minkowskiSum_def`, `mem_minkowskiSum_iff`,
  `minkowskiSum_comm`, `minkowskiSum_assoc`, `zero_mem_minkowskiSum`, `minkowskiSum_mono`.
- **Induced matrix norms, norm balls, and weighted $\ell_2$ norm**: `linearEquivCLM`, `matrixCLM`,
  `inducedMatrixNorm`, `norm_eX_mulVec_le`, `inducedMatrixNorm_le_of_forall`,
  `inducedMatrixNorm_add_le`, `inducedMatrixNorm_smul`, `normBall`,
  `normBall_refl_eq_closedBall`, `center_mem_normBall`, `normBall_mono`, `weightedL2Norm`,
  `weightedL2Norm_eq_weightedNorm`, `weightedL2Norm_eq_norm_weightedEuclidean`,
  `weightedL2Norm_add_le`, `weightedL2Norm_eq_zero_iff`.
- **Class $\mathcal{K}$, $\mathcal{K}_\infty$, and extended class $\mathcal{K}$ comparison
  functions**: `IsClassKIco`, `isClassKIco_of_isClassK`, `IsExtendedClassK`, `IsExtendedClassKInf`,
  bridges to `ODE.IsClassK` and `ODE.IsClassKInf`, sign characterizations, and linear gain
  witnesses.
- **One-sided Lipschitz constant $\mathrm{osLip}_C(F)$**: `osLipOn`, `osLipOn_le_coe_iff`,
  `osLipOn_mono_set`, `osLipOn_add_le_of_lipschitzOnWith`, `osLipOn_le_of_fderiv_logNorm_le`,
  `osLipOn_le_coe_iff_inner`.
- **Vector concatenation, coordinate substitution, matrix parts, and box-ball Minkowski sums**:
  `vecConcat`, `coordReplace`, `posPartMatrix`, `negPartMatrix`,
  `posPartMatrix_mulVec_add_negPartMatrix_mulVec_le`,
  `le_posPartMatrix_mulVec_add_negPartMatrix_mulVec`, `lipschitzWith_posPartMatrix_mulVec`,
  `lipschitzWith_negPartMatrix_mulVec`, `Icc_minkowskiSum_closedBall_zero_eq`.

## Source correspondence

- `main.tex` (`arXiv:2504.08249v1`), Section 2.1
  (Notation and Definitions, lines 125–131) and Section 3.2 (line 323):
  - Minkowski sum $\mathcal{X} \oplus \mathcal{Y}$: `minkowskiSum` and its algebraic and
    monotonicity API.
  - Induced matrix norm $\|A\|$, norm ball $\mathcal{B}_{\|\cdot\|}(r, z)$, and weighted $\ell_2$
    norm $\|x\|_P = \sqrt{x^\top P x}$: `linearEquivCLM`, `matrixCLM`, `inducedMatrixNorm`,
    `normBall`, `weightedL2Norm`, and their bridges to `Matrix.weightedNorm` and
    `Matrix.WeightedEuclidean`.
  - Class $\mathcal{K}$ on $[0, a)$, class $\mathcal{K}_\infty$, and extended class $\mathcal{K}$ /
    $\mathcal{K}_\infty$ functions: `IsClassKIco`, `ODE.IsClassK`, `ODE.IsClassKInf`,
    `IsExtendedClassK`, and `IsExtendedClassKInf`.
  - One-sided Lipschitz constant $\mathrm{osLip}_C(F)$: `osLipOn` and its characterization,
    Lipschitz perturbation, Jacobian logarithmic-norm, and inner-product lemmas.
  - Vector concatenation $(x, z) \in \mathbb{R}^{2n}$, coordinate substitution $z_{[i:w]}$,
    entrywise matrix parts $[A]^+, [A]^-$, and $\ell_\infty$ box-ball Minkowski sum
    $[a, b] \oplus \mathcal{B}_\infty(r, 0) = [a - r, b + r]$: `vecConcat`, `coordReplace`,
    `posPartMatrix`, `negPartMatrix`, and `Icc_minkowskiSum_closedBall_zero_eq`.
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal Pointwise

namespace Papers.arxiv_2504_08249

/-! ### 1. Minkowski Sum -/

section MinkowskiSum

/-- The Minkowski sum `X + Y = {x + y | x ∈ X, y ∈ Y}` of two subsets of an additive type. -/
def minkowskiSum {E : Type*} [Add E] (X Y : Set E) : Set E := X + Y

/-- Definitional unfolding of `minkowskiSum`. -/
theorem minkowskiSum_def {E : Type*} [Add E] (X Y : Set E) :
    minkowskiSum X Y = X + Y := by rfl

@[grind =]
theorem mem_minkowskiSum_iff {E : Type*} [Add E] {X Y : Set E} {z : E} :
    z ∈ minkowskiSum X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x + y = z := Set.mem_add

/-- Commutativity of `minkowskiSum` in a commutative additive magma. -/
theorem minkowskiSum_comm {E : Type*} [AddCommMagma E] (X Y : Set E) :
    minkowskiSum X Y = minkowskiSum Y X := by
  ext z
  simp only [mem_minkowskiSum_iff]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, (add_comm y x).trans h⟩,
    fun ⟨y, hy, x, hx, h⟩ ↦ ⟨x, hx, y, hy, (add_comm x y).trans h⟩⟩

/-- Associativity of `minkowskiSum` in an additive semigroup. -/
theorem minkowskiSum_assoc {E : Type*} [AddSemigroup E] (X Y Z : Set E) :
    minkowskiSum (minkowskiSum X Y) Z = minkowskiSum X (minkowskiSum Y Z) := by
  ext w
  simp only [mem_minkowskiSum_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    exact ⟨x, hx, y + z, ⟨y, hy, z, hz, rfl⟩, (add_assoc x y z).symm⟩
  · rintro ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, z, hz, add_assoc x y z⟩

/-- Membership of `0` in `minkowskiSum X Y` when `0 ∈ X` and `0 ∈ Y`. -/
theorem zero_mem_minkowskiSum {E : Type*} [AddZeroClass E] {X Y : Set E}
    (hX : (0 : E) ∈ X) (hY : (0 : E) ∈ Y) : (0 : E) ∈ minkowskiSum X Y :=
  mem_minkowskiSum_iff.mpr ⟨0, hX, 0, hY, zero_add 0⟩

/-- Monotonicity of `minkowskiSum` with respect to set inclusion. -/
theorem minkowskiSum_mono {E : Type*} [Add E] {X₁ X₂ Y₁ Y₂ : Set E}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) : minkowskiSum X₁ Y₁ ⊆ minkowskiSum X₂ Y₂ := by
  rintro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_minkowskiSum_iff.mp hz
  exact mem_minkowskiSum_iff.mpr ⟨x, hX hx, y, hY hy, rfl⟩

end MinkowskiSum

/-! ### 2. Induced Matrix Norms, Norm Balls, and Weighted $\ell_2$ Norm -/

section MatrixNormsAndBalls

/-- Continuous linear equivalence `(Fin n → ℝ) ≃L[ℝ] X` induced by a linear equivalence onto a
real normed space `X`. -/
noncomputable def linearEquivCLM {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) : (Fin n → ℝ) ≃L[ℝ] X :=
  let _ : FiniteDimensional ℝ X := Module.Finite.equiv eX
  eX.toContinuousLinearEquiv

/-- Definitional unfolding of `linearEquivCLM`. -/
theorem linearEquivCLM_def {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) :
    linearEquivCLM eX =
      let _ : FiniteDimensional ℝ X := Module.Finite.equiv eX
      eX.toContinuousLinearEquiv := by rfl

@[simp, grind =]
theorem linearEquivCLM_apply {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (v : Fin n → ℝ) :
    linearEquivCLM eX v = eX v := by rfl

@[simp, grind =]
theorem linearEquivCLM_symm_apply {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (x : X) :
    (linearEquivCLM eX).symm x = eX.symm x := by rfl

/-- Continuous linear map `U →L[ℝ] X` representing a real matrix `A : Matrix (Fin n) (Fin m) ℝ`
with respect to coordinate linear equivalences `eU : (Fin m → ℝ) ≃ₗ[ℝ] U` and
`eX : (Fin n → ℝ) ≃ₗ[ℝ] X`. -/
noncomputable def matrixCLM {n m : ℕ} {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (A : Matrix (Fin n) (Fin m) ℝ) : U →L[ℝ] X :=
  let _ : FiniteDimensional ℝ U := Module.Finite.equiv eU
  ((eX.toLinearMap.comp (Matrix.mulVecLin A)).comp eU.symm.toLinearMap).toContinuousLinearMap

/-- Definitional unfolding of `matrixCLM`. -/
theorem matrixCLM_def {n m : ℕ} {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    matrixCLM eX eU A =
      let _ : FiniteDimensional ℝ U := Module.Finite.equiv eU
      ((eX.toLinearMap.comp (Matrix.mulVecLin A)).comp eU.symm.toLinearMap).toContinuousLinearMap :=
  by rfl

@[simp, grind =]
theorem matrixCLM_apply {n m : ℕ} {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (A : Matrix (Fin n) (Fin m) ℝ) (u : U) :
    matrixCLM eX eU A u = eX (A *ᵥ eU.symm u) := by rfl

/-- Evaluating `matrixCLM eX eU A` on `eU v` yields `eX (A *ᵥ v)`. -/
theorem matrixCLM_apply_eU {n m : ℕ} {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (A : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ) :
    matrixCLM eX eU A (eU v) = eX (A *ᵥ v) := by
  simp

/-- Additivity of `matrixCLM` in the matrix argument. -/
theorem matrixCLM_add {n m : ℕ} {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (A B : Matrix (Fin n) (Fin m) ℝ) :
    matrixCLM eX eU (A + B) = matrixCLM eX eU A + matrixCLM eX eU B := by
  ext u
  simp [Matrix.add_mulVec]

/-- Scalar multiplication compatibility of `matrixCLM` in the matrix argument. -/
theorem matrixCLM_smul {n m : ℕ} {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (c : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    matrixCLM eX eU (c • A) = c • matrixCLM eX eU A := by
  ext u
  simp [Matrix.smul_mulVec]

/-- The matrix norm of `A : Matrix (Fin n) (Fin m) ℝ` induced by the norms on `U` and `X` via
the coordinate equivalences `eU` and `eX`. -/
noncomputable def inducedMatrixNorm {n m : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ‖matrixCLM eX eU A‖

/-- Definitional unfolding of `inducedMatrixNorm`. -/
theorem inducedMatrixNorm_def {n m : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    inducedMatrixNorm eX eU A = ‖matrixCLM eX eU A‖ := by rfl

@[simp, grind =]
theorem inducedMatrixNorm_zero {n m : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U) :
    inducedMatrixNorm eX eU 0 = 0 := by
  rw [inducedMatrixNorm_def]
  have h0 : matrixCLM eX eU (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
    ext u; simp
  rw [h0, norm_zero]

/-- Nonnegativity of `inducedMatrixNorm`. -/
theorem inducedMatrixNorm_nonneg {n m : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ inducedMatrixNorm eX eU A :=
  norm_nonneg _

/-- Operator norm bound `‖eX (A *ᵥ v)‖ ≤ inducedMatrixNorm eX eU A * ‖eU v‖`. -/
theorem norm_eX_mulVec_le {n m : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (A : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ) :
    ‖eX (A *ᵥ v)‖ ≤ inducedMatrixNorm eX eU A * ‖eU v‖ := by
  calc ‖eX (A *ᵥ v)‖
    _ = ‖matrixCLM eX eU A (eU v)‖ := by rw [matrixCLM_apply_eU]
    _ ≤ ‖matrixCLM eX eU A‖ * ‖eU v‖ := (matrixCLM eX eU A).le_opNorm (eU v)
    _ = inducedMatrixNorm eX eU A * ‖eU v‖ := by rw [inducedMatrixNorm_def]

/-- Upper bound criterion for `inducedMatrixNorm` from a universal vector bound. -/
theorem inducedMatrixNorm_le_of_forall {n m : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (A : Matrix (Fin n) (Fin m) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : Fin m → ℝ, ‖eX (A *ᵥ v)‖ ≤ C * ‖eU v‖) :
    inducedMatrixNorm eX eU A ≤ C := by
  rw [inducedMatrixNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  simpa using h (eU.symm u)

/-- Triangle inequality for `inducedMatrixNorm`. -/
theorem inducedMatrixNorm_add_le {n m : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (A B : Matrix (Fin n) (Fin m) ℝ) :
    inducedMatrixNorm eX eU (A + B) ≤ inducedMatrixNorm eX eU A + inducedMatrixNorm eX eU B := by
  rw [inducedMatrixNorm_def, inducedMatrixNorm_def, inducedMatrixNorm_def, matrixCLM_add]
  exact norm_add_le _ _

/-- Positive homogeneity of `inducedMatrixNorm` under scalar multiplication. -/
theorem inducedMatrixNorm_smul {n m : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (c : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    inducedMatrixNorm eX eU (c • A) = |c| * inducedMatrixNorm eX eU A := by
  rw [inducedMatrixNorm_def, inducedMatrixNorm_def, matrixCLM_smul, norm_smul, Real.norm_eq_abs]

/-- The norm ball `{x : Fin n → ℝ | ‖eX (x - z)‖ ≤ r}` of radius `r` centered at `z` with
respect to the norm transported from `X` via `eX`. -/
def normBall {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (r : ℝ) (z : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ‖eX (x - z)‖ ≤ r}

/-- Definitional unfolding of `normBall`. -/
theorem normBall_def {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (r : ℝ) (z : Fin n → ℝ) :
    normBall eX r z = {x | ‖eX (x - z)‖ ≤ r} := by rfl

@[simp, grind =]
theorem mem_normBall_iff {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (r : ℝ) (z x : Fin n → ℝ) :
    x ∈ normBall eX r z ↔ ‖eX (x - z)‖ ≤ r := Iff.rfl

/-- Under the identity equivalence on `Fin n → ℝ`, `normBall` coincides with `Metric.closedBall`. -/
theorem normBall_refl_eq_closedBall {n : ℕ} (r : ℝ) (z : Fin n → ℝ) :
    normBall (LinearEquiv.refl ℝ (Fin n → ℝ)) r z = Metric.closedBall z r := by
  ext x
  rw [mem_normBall_iff, LinearEquiv.refl_apply, ← dist_eq_norm, ← Metric.mem_closedBall]

/-- The center `z` belongs to `normBall eX r z` whenever `0 ≤ r`. -/
theorem center_mem_normBall {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) {r : ℝ} (hr : 0 ≤ r) (z : Fin n → ℝ) :
    z ∈ normBall eX r z := by
  rw [mem_normBall_iff, sub_self, map_zero, norm_zero]
  exact hr

/-- Monotonicity of `normBall` in the radius parameter. -/
theorem normBall_mono {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (z : Fin n → ℝ) :
    normBall eX r₁ z ⊆ normBall eX r₂ z := by
  intro x hx
  rw [mem_normBall_iff] at hx ⊢
  exact hx.trans hr

/-- The `P`-weighted `ℓ₂` norm `√(xᵀ P x)` on `Fin n → ℝ`. -/
noncomputable def weightedL2Norm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (x ⬝ᵥ (P *ᵥ x))

/-- Definitional unfolding of `weightedL2Norm`. -/
theorem weightedL2Norm_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    weightedL2Norm P x = Real.sqrt (x ⬝ᵥ (P *ᵥ x)) := by rfl

/-- Nonnegativity of `weightedL2Norm`. -/
theorem weightedL2Norm_nonneg {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    0 ≤ weightedL2Norm P x :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem weightedL2Norm_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    weightedL2Norm P 0 = 0 := by
  simp [weightedL2Norm_def]

@[simp, grind =]
theorem weightedL2Norm_neg {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    weightedL2Norm P (-x) = weightedL2Norm P x := by
  rw [weightedL2Norm_def, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg,
    weightedL2Norm_def]

@[simp, grind =]
theorem weightedL2Norm_smul {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : Fin n → ℝ) :
    weightedL2Norm P (c • x) = |c| * weightedL2Norm P x := by
  rw [weightedL2Norm_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    weightedL2Norm_def]

/-- Bridge between `weightedL2Norm P x` on `Fin n → ℝ` and `Matrix.weightedNorm P` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem weightedL2Norm_eq_weightedNorm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    weightedL2Norm P x = Matrix.weightedNorm P (WithLp.toLp 2 x) := by
  rw [weightedL2Norm_def, Matrix.weightedNorm_def]
  congr 1
  simpa only [Matrix.toEuclideanCLM_apply] using
    (Matrix.inner_toEuclideanCLM P (WithLp.toLp 2 x) (WithLp.toLp 2 x)).symm

/-- Bridge between `weightedL2Norm P x` and the Hilbert-space norm on `Matrix.WeightedEuclidean P`
when `P` is positive definite. -/
theorem weightedL2Norm_eq_norm_weightedEuclidean {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    [Fact P.PosDef] (x : Fin n → ℝ) :
    weightedL2Norm P x = ‖Matrix.toWeightedEuclidean (P := P) x‖ := by
  rw [weightedL2Norm_def, Matrix.norm_weightedEuclidean_apply,
    Matrix.ofWeightedEuclidean_toWeightedEuclidean]

/-- Triangle inequality for `weightedL2Norm P` when `P` is positive definite. -/
theorem weightedL2Norm_add_le {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (x y : Fin n → ℝ) :
    weightedL2Norm P (x + y) ≤ weightedL2Norm P x + weightedL2Norm P y := by
  let _ : Fact P.PosDef := ⟨hP⟩
  rw [weightedL2Norm_eq_norm_weightedEuclidean, weightedL2Norm_eq_norm_weightedEuclidean,
    weightedL2Norm_eq_norm_weightedEuclidean, map_add]
  exact norm_add_le _ _

/-- Definiteness `weightedL2Norm P x = 0 ↔ x = 0` when `P` is positive definite. -/
theorem weightedL2Norm_eq_zero_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {x : Fin n → ℝ} :
    weightedL2Norm P x = 0 ↔ x = 0 := by
  let _ : Fact P.PosDef := ⟨hP⟩
  rw [weightedL2Norm_eq_norm_weightedEuclidean, norm_eq_zero]
  exact ⟨fun h ↦ by
      simpa only [Matrix.ofWeightedEuclidean_toWeightedEuclidean, map_zero] using
        congrArg (Matrix.ofWeightedEuclidean (P := P)) h,
    fun h ↦ by subst h; simp⟩

end MatrixNormsAndBalls

/-! ### 3. Class $\mathcal{K}$, $\mathcal{K}_\infty$, and Extended Class $\mathcal{K}$ Functions -/

section ExtendedClassK

/-- Class $\mathcal{K}$ on a finite interval $[0, a)$ (`0 < a`): continuous and nonnegative on
`Set.Ico 0 a`, vanishing at `0`, and strictly increasing on `Set.Ico 0 a`. -/
def IsClassKIco (a : ℝ) (α : ℝ → ℝ) : Prop :=
  0 < a ∧ ContinuousOn α (Set.Ico 0 a) ∧ (∀ s ∈ Set.Ico 0 a, 0 ≤ α s) ∧
    α 0 = 0 ∧ StrictMonoOn α (Set.Ico 0 a)

/-- Definitional unfolding of `IsClassKIco`. -/
theorem isClassKIco_def (a : ℝ) (α : ℝ → ℝ) :
    IsClassKIco a α =
      (0 < a ∧ ContinuousOn α (Set.Ico 0 a) ∧ (∀ s ∈ Set.Ico 0 a, 0 ≤ α s) ∧
        α 0 = 0 ∧ StrictMonoOn α (Set.Ico 0 a)) := by rfl

@[grind =]
theorem isClassKIco_iff {a : ℝ} {α : ℝ → ℝ} :
    IsClassKIco a α ↔
      0 < a ∧ ContinuousOn α (Set.Ico 0 a) ∧ (∀ s ∈ Set.Ico 0 a, 0 ≤ α s) ∧
        α 0 = 0 ∧ StrictMonoOn α (Set.Ico 0 a) := Iff.rfl

/-- Every global class-$\mathcal{K}$ function `ODE.IsClassK α` restricts to `IsClassKIco a α` on
`[0, a)` for every `0 < a`. -/
theorem isClassKIco_of_isClassK {a : ℝ} {α : ℝ → ℝ} (ha : 0 < a) (hα : ODE.IsClassK α) :
    IsClassKIco a α := by
  have hsub : Set.Ico 0 a ⊆ Set.Ici (0 : ℝ) := fun _ hs ↦ hs.1
  refine ⟨ha, hα.1.mono hsub, fun s hs ↦ ?_, hα.2.1, hα.2.2.mono hsub⟩
  rcases hs.1.eq_or_lt with rfl | hpos
  · exact hα.2.1.symm.le
  · exact (hα.2.1 ▸ hα.2.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs.1 hpos).le

/-- Extended class $\mathcal{K}$: continuous on `ℝ`, vanishing at `0`, strictly increasing on `ℝ`,
and diverging to `+∞` as `s → +∞`. -/
def IsExtendedClassK (α : ℝ → ℝ) : Prop :=
  Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧ Tendsto α atTop atTop

/-- Definitional unfolding of `IsExtendedClassK`. -/
theorem isExtendedClassK_def (α : ℝ → ℝ) :
    IsExtendedClassK α =
      (Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧ Tendsto α atTop atTop) := by rfl

@[grind =]
theorem isExtendedClassK_iff {α : ℝ → ℝ} :
    IsExtendedClassK α ↔
      Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧ Tendsto α atTop atTop := Iff.rfl

/-- Extended class $\mathcal{K}_\infty$: extended class $\mathcal{K}$ together with divergence to
`-∞` as `s → -∞`. -/
def IsExtendedClassKInf (α : ℝ → ℝ) : Prop :=
  IsExtendedClassK α ∧ Tendsto α atBot atBot

/-- Definitional unfolding of `IsExtendedClassKInf`. -/
theorem isExtendedClassKInf_def (α : ℝ → ℝ) :
    IsExtendedClassKInf α = (IsExtendedClassK α ∧ Tendsto α atBot atBot) := by rfl

@[grind =]
theorem isExtendedClassKInf_iff {α : ℝ → ℝ} :
    IsExtendedClassKInf α ↔
      (Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧ Tendsto α atTop atTop) ∧
        Tendsto α atBot atBot := Iff.rfl

/-- Every extended class-$\mathcal{K}_\infty$ function belongs to extended class $\mathcal{K}$. -/
theorem IsExtendedClassKInf.isExtendedClassK {α : ℝ → ℝ} (h : IsExtendedClassKInf α) :
    IsExtendedClassK α := h.1

/-- Divergence to `-∞` at `-∞` for extended class-$\mathcal{K}_\infty$ functions. -/
theorem IsExtendedClassKInf.tendsto_atBot {α : ℝ → ℝ} (h : IsExtendedClassKInf α) :
    Tendsto α atBot atBot := h.2

/-- Continuity on `ℝ` for extended class-$\mathcal{K}$ functions. -/
theorem IsExtendedClassK.continuous {α : ℝ → ℝ} (h : IsExtendedClassK α) :
    Continuous α := h.1

/-- Vanishing at `0` for extended class-$\mathcal{K}$ functions. -/
theorem IsExtendedClassK.map_zero {α : ℝ → ℝ} (h : IsExtendedClassK α) :
    α 0 = 0 := h.2.1

/-- Strict monotonicity on `ℝ` for extended class-$\mathcal{K}$ functions. -/
theorem IsExtendedClassK.strictMono {α : ℝ → ℝ} (h : IsExtendedClassK α) :
    StrictMono α := h.2.2.1

/-- Divergence to `+∞` at `+∞` for extended class-$\mathcal{K}$ functions. -/
theorem IsExtendedClassK.tendsto_atTop {α : ℝ → ℝ} (h : IsExtendedClassK α) :
    Tendsto α atTop atTop := h.2.2.2

/-- Restricting an extended class-$\mathcal{K}$ function to `[0, ∞)` yields a class-$\mathcal{K}$
function. -/
theorem IsExtendedClassK.isClassK {α : ℝ → ℝ} (h : IsExtendedClassK α) :
    ODE.IsClassK α :=
  ⟨h.continuous.continuousOn, h.map_zero, h.strictMono.strictMonoOn _⟩

/-- Restricting an extended class-$\mathcal{K}$ function to `[0, ∞)` yields a
class-$\mathcal{K}_\infty$ function. -/
theorem IsExtendedClassK.isClassKInf {α : ℝ → ℝ} (h : IsExtendedClassK α) :
    ODE.IsClassKInf α :=
  ⟨h.isClassK, h.tendsto_atTop⟩

/-- Restricting an extended class-$\mathcal{K}_\infty$ function to `[0, ∞)` yields a
class-$\mathcal{K}_\infty$ function. -/
theorem IsExtendedClassKInf.isClassKInf {α : ℝ → ℝ} (h : IsExtendedClassKInf α) :
    ODE.IsClassKInf α :=
  h.isExtendedClassK.isClassKInf

/-- Extended class-$\mathcal{K}$ functions are strictly negative on negative inputs. -/
theorem IsExtendedClassK.neg_of_neg {α : ℝ → ℝ} (h : IsExtendedClassK α) {x : ℝ} (hx : x < 0) :
    α x < 0 :=
  h.map_zero ▸ h.strictMono hx

/-- Extended class-$\mathcal{K}$ functions are strictly positive on positive inputs. -/
theorem IsExtendedClassK.pos_of_pos {α : ℝ → ℝ} (h : IsExtendedClassK α) {x : ℝ} (hx : 0 < x) :
    0 < α x :=
  h.map_zero ▸ h.strictMono hx

/-- Nonnegativity equivalence `0 ≤ α x ↔ 0 ≤ x` for extended class-$\mathcal{K}$ functions. -/
theorem IsExtendedClassK.nonneg_iff {α : ℝ → ℝ} (h : IsExtendedClassK α) {x : ℝ} :
    0 ≤ α x ↔ 0 ≤ x :=
  ⟨fun hax ↦ by_contra fun hx ↦ not_le_of_gt (h.neg_of_neg (not_le.mp hx)) hax,
    fun hx ↦ h.map_zero ▸ h.strictMono.monotone hx⟩

/-- The identity function on `ℝ` belongs to extended class $\mathcal{K}_\infty$. -/
theorem isExtendedClassKInf_id : IsExtendedClassKInf (id : ℝ → ℝ) :=
  ⟨⟨continuous_id, rfl, strictMono_id, tendsto_id⟩, tendsto_id⟩

/-- Positive linear gains `r ↦ c * r` (`0 < c`) belong to extended class $\mathcal{K}_\infty$. -/
theorem isExtendedClassKInf_mul_left {c : ℝ} (hc : 0 < c) :
    IsExtendedClassKInf (fun r ↦ c * r) :=
  ⟨⟨continuous_const.mul continuous_id, mul_zero c,
    fun _ _ hab ↦ mul_lt_mul_of_pos_left hab hc, Tendsto.const_mul_atTop hc tendsto_id⟩,
    Tendsto.const_mul_atBot hc tendsto_id⟩

end ExtendedClassK

/-! ### 4. One-Sided Lipschitz Constant $\mathrm{osLip}_C(F)$ -/

section OneSidedLipschitz

/-- The minimal one-sided Lipschitz constant $\mathrm{osLip}_C(F)$ of `F : E → E` on a subset
`C : Set E`, defined via the upper directional tangent slope `NormedSpace.normTangentPos`. -/
noncomputable def osLipOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (C : Set E) : EReal :=
  ⨆ (x : C) (y : C) (_ : (x : E) ≠ y),
    ((NormedSpace.normTangentPos ((x : E) - y) (F x - F y) / ‖(x : E) - y‖ : ℝ) : EReal)

/-- Definitional unfolding of `osLipOn`. -/
theorem osLipOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (C : Set E) :
    osLipOn F C =
      ⨆ (x : C) (y : C) (_ : (x : E) ≠ y),
        ((NormedSpace.normTangentPos ((x : E) - y) (F x - F y) /
          ‖(x : E) - y‖ : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem osLipOn_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → E) :
    osLipOn F ∅ = ⊥ := by
  rw [osLipOn_def]
  refine le_bot_iff.mp (iSup_le fun x ↦ ?_)
  exact False.elim x.2

@[simp, grind =]
theorem osLipOn_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (x : E) :
    osLipOn F {x} = ⊥ := by
  rw [osLipOn_def]
  refine le_bot_iff.mp (iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun huv ↦ ?_)
  exact False.elim (huv (u.2.trans v.2.symm))

/-- Characterization of `osLipOn F C ≤ (c : EReal)` for arbitrary `c : ℝ` (including `c < 0`)
and arbitrary `C : Set E`. -/
theorem osLipOn_le_coe_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {C : Set E} {c : ℝ} :
    osLipOn F C ≤ (c : EReal) ↔
      ∀ x ∈ C, ∀ y ∈ C, NormedSpace.normTangentPos (x - y) (F x - F y) ≤ c * ‖x - y‖ := by
  rw [osLipOn_def]
  constructor
  · intro h x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · let g : C → C → EReal := fun u v ↦
        ⨆ (_ : (u : E) ≠ v),
          ((NormedSpace.normTangentPos ((u : E) - v) (F u - F v) /
            ‖(u : E) - v‖ : ℝ) : EReal)
      have h1 : g ⟨x, hx⟩ ⟨y, hy⟩ ≤ ⨆ (u : C) (v : C), g u v :=
        (le_iSup (g ⟨x, hx⟩) ⟨y, hy⟩).trans (le_iSup (fun u : C ↦ ⨆ v : C, g u v) ⟨x, hx⟩)
      have h0 :
          ((NormedSpace.normTangentPos (x - y) (F x - F y) / ‖x - y‖ : ℝ) : EReal) ≤
            g ⟨x, hx⟩ ⟨y, hy⟩ :=
        le_iSup
          (fun _ : x ≠ y ↦
            ((NormedSpace.normTangentPos (x - y) (F x - F y) / ‖x - y‖ : ℝ) : EReal))
          hxy
      have hreal : NormedSpace.normTangentPos (x - y) (F x - F y) / ‖x - y‖ ≤ c :=
        EReal.coe_le_coe_iff.mp (h0.trans (h1.trans h))
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))).mp hreal
  · intro h
    refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦ ?_
    refine EReal.coe_le_coe_iff.mpr ?_
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))).mpr (h x.1 x.2 y.1 y.2)

/-- Subset monotonicity of `osLipOn`. -/
theorem osLipOn_mono_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) {C₁ C₂ : Set E} (hC : C₁ ⊆ C₂) :
    osLipOn F C₁ ≤ osLipOn F C₂ := by
  rw [osLipOn_def, osLipOn_def]
  refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦ ?_
  let g : C₂ → C₂ → EReal := fun u v ↦
    ⨆ (_ : (u : E) ≠ v),
      ((NormedSpace.normTangentPos ((u : E) - v) (F u - F v) /
        ‖(u : E) - v‖ : ℝ) : EReal)
  have h1 : g ⟨x.1, hC x.2⟩ ⟨y.1, hC y.2⟩ ≤ ⨆ (u : C₂) (v : C₂), g u v :=
    (le_iSup (g ⟨x.1, hC x.2⟩) ⟨y.1, hC y.2⟩).trans
      (le_iSup (fun u : C₂ ↦ ⨆ v : C₂, g u v) ⟨x.1, hC x.2⟩)
  have h0 :
      ((NormedSpace.normTangentPos ((x : E) - y) (F x - F y) /
        ‖(x : E) - y‖ : ℝ) : EReal) ≤ g ⟨x.1, hC x.2⟩ ⟨y.1, hC y.2⟩ :=
    le_iSup
      (fun _ : (x : E) ≠ y ↦
        ((NormedSpace.normTangentPos ((x : E) - y) (F x - F y) /
          ‖(x : E) - y‖ : ℝ) : EReal))
      hxy
  exact h0.trans h1

/-- Additive perturbation bound for `osLipOn` by a Lipschitz map on `C`. -/
theorem osLipOn_add_le_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₁ F₂ : E → E} {C : Set E} {c₀ : ℝ} {L : ℝ≥0}
    (h₁ : osLipOn F₁ C ≤ (c₀ : EReal)) (h₂ : LipschitzOnWith L F₂ C) :
    osLipOn (fun x ↦ F₁ x + F₂ x) C ≤ ((c₀ + L : ℝ) : EReal) := by
  rw [osLipOn_le_coe_iff] at h₁ ⊢
  intro x hx y hy
  have hdiff : (F₁ x + F₂ x) - (F₁ y + F₂ y) = (F₁ x - F₁ y) + (F₂ x - F₂ y) := by abel
  rw [hdiff]
  have hlip : ‖F₂ x - F₂ y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using h₂.dist_le_mul x hx y hy
  calc NormedSpace.normTangentPos (x - y) ((F₁ x - F₁ y) + (F₂ x - F₂ y))
    _ ≤ NormedSpace.normTangentPos (x - y) (F₁ x - F₁ y) +
          NormedSpace.normTangentPos (x - y) (F₂ x - F₂ y) :=
        NormedSpace.normTangentPos_add_le _ _ _
    _ ≤ c₀ * ‖x - y‖ + ‖F₂ x - F₂ y‖ :=
        add_le_add (h₁ x hx y hy) (NormedSpace.normTangentPos_le_norm _ _)
    _ ≤ c₀ * ‖x - y‖ + (L : ℝ) * ‖x - y‖ := by linarith
    _ = (c₀ + (L : ℝ)) * ‖x - y‖ := by ring

/-- Jacobian logarithmic-norm upper bound for `osLipOn` on a convex open subset of a
finite-dimensional normed space. -/
theorem osLipOn_le_of_fderiv_logNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} {F : E → E} {b : ℝ}
    (hC_conv : Convex ℝ C) (hC_open : IsOpen C) (hF_loc : LocallyLipschitzOn C F)
    (hF_log : ∀ z ∈ C, DifferentiableAt ℝ F z → (fderiv ℝ F z).logNorm ≤ b) :
    osLipOn F C ≤ (b : EReal) :=
  osLipOn_le_coe_iff.mpr fun _ hx _ hy ↦
    ODE.normTangentPos_sub_le_of_locallyLipschitzOn_fderiv_logNorm_le
      hC_conv hC_open hF_loc hF_log hx hy

/-- Jacobian logarithmic-norm upper bound for `osLipOn` on a convex subset where `F` is
everywhere differentiable on `C`. -/
theorem osLipOn_le_of_differentiableAt_fderiv_logNorm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} {F : E → E} {b : ℝ}
    (hC_conv : Convex ℝ C) (hF_diff : ∀ z ∈ C, DifferentiableAt ℝ F z)
    (hF_log : ∀ z ∈ C, (fderiv ℝ F z).logNorm ≤ b) :
    osLipOn F C ≤ (b : EReal) :=
  osLipOn_le_coe_iff.mpr fun _ hx _ hy ↦
    ODE.normTangentPos_sub_le_of_fderiv_logNorm_le hC_conv hF_diff hF_log hx hy

/-- Inner-product characterization of `osLipOn F C ≤ (c : EReal)` on a real inner product space. -/
theorem osLipOn_le_coe_iff_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {C : Set E} {c : ℝ} :
    osLipOn F C ≤ (c : EReal) ↔
      ∀ x ∈ C, ∀ y ∈ C, ⟪x - y, F x - F y⟫_ℝ ≤ c * ‖x - y‖ ^ 2 := by
  rw [osLipOn_le_coe_iff]
  refine forall₄_congr fun x _ y _ ↦ ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [ODE.normTangentPos_eq_inner_div_norm (sub_ne_zero.mpr hxy) (F x - F y),
      div_le_iff₀ hpos, sq, mul_assoc]

end OneSidedLipschitz

/-! ### 5. Vector Concatenation, Coordinate Substitution, Matrix Parts, and Box Sums -/

section VectorAndMatrixOperations

/-- Concatenation `(x, z) ∈ Fin (n + n) → ℝ` of two vectors `x, z : Fin n → ℝ`. -/
def vecConcat {n : ℕ} (x z : Fin n → ℝ) : Fin (n + n) → ℝ := Fin.append x z

/-- Definitional unfolding of `vecConcat`. -/
theorem vecConcat_def {n : ℕ} (x z : Fin n → ℝ) :
    vecConcat x z = Fin.append x z := by rfl

@[simp, grind =]
theorem vecConcat_left {n : ℕ} (x z : Fin n → ℝ) (i : Fin n) :
    vecConcat x z (Fin.castAdd n i) = x i :=
  Fin.append_left x z i

@[simp, grind =]
theorem vecConcat_right {n : ℕ} (x z : Fin n → ℝ) (i : Fin n) :
    vecConcat x z (i.addNat n) = z i := by
  rw [vecConcat_def, ← Fin.natAdd_eq_addNat, Fin.append_right]

/-- Coordinate substitution `z_{[i:w]}`, replacing the `i`-th coordinate of `z` with `w i`. -/
def coordReplace {n : ℕ} (z w : Fin n → ℝ) (i : Fin n) : Fin n → ℝ :=
  Function.update z i (w i)

/-- Definitional unfolding of `coordReplace`. -/
theorem coordReplace_def {n : ℕ} (z w : Fin n → ℝ) (i : Fin n) :
    coordReplace z w i = Function.update z i (w i) := by rfl

@[simp, grind =]
theorem coordReplace_apply_self {n : ℕ} (z w : Fin n → ℝ) (i : Fin n) :
    coordReplace z w i i = w i := by
  rw [coordReplace_def, Function.update_self]

@[simp, grind =]
theorem coordReplace_apply_of_ne {n : ℕ} (z w : Fin n → ℝ) {i j : Fin n} (hji : j ≠ i) :
    coordReplace z w i j = z j := by
  rw [coordReplace_def, Function.update_of_ne hji]

@[simp, grind =]
theorem coordReplace_self {n : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    coordReplace z z i = z :=
  Function.update_eq_self i z

/-- If `x ≤ y`, replacing coordinate `i` of `y` with `x i` stays in `[x, y]`. -/
theorem coordReplace_mem_Icc_left {n : ℕ} {x y : Fin n → ℝ} (hxy : x ≤ y) (i : Fin n) :
    coordReplace y x i ∈ Set.Icc x y := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rcases eq_or_ne j i with rfl | hji
    · rw [coordReplace_apply_self]
    · rw [coordReplace_apply_of_ne y x hji]
      exact hxy j
  · rcases eq_or_ne j i with rfl | hji
    · rw [coordReplace_apply_self]
      exact hxy j
    · rw [coordReplace_apply_of_ne y x hji]

/-- If `x ≤ y`, replacing coordinate `i` of `x` with `y i` stays in `[x, y]`. -/
theorem coordReplace_mem_Icc_right {n : ℕ} {x y : Fin n → ℝ} (hxy : x ≤ y) (i : Fin n) :
    coordReplace x y i ∈ Set.Icc x y := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rcases eq_or_ne j i with rfl | hji
    · rw [coordReplace_apply_self]
      exact hxy j
    · rw [coordReplace_apply_of_ne x y hji]
  · rcases eq_or_ne j i with rfl | hji
    · rw [coordReplace_apply_self]
    · rw [coordReplace_apply_of_ne x y hji]
      exact hxy j

/-- Any `z ∈ [x, y]` with `z i = x i` lies in the lower face `[x, y_{[i:x]}]`. -/
theorem mem_Icc_coordReplace_of_eq_left {n : ℕ} {x y z : Fin n → ℝ} {i : Fin n}
    (hxz : x ≤ z) (hzy : z ≤ y) (hzi : z i = x i) :
    z ∈ Set.Icc x (coordReplace y x i) := by
  refine ⟨hxz, fun j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · rw [coordReplace_apply_self, hzi]
  · rw [coordReplace_apply_of_ne y x hji]
    exact hzy j

/-- Any `z ∈ [x, y]` with `z i = y i` lies in the upper face `[x_{[i:y]}, y]`. -/
theorem mem_Icc_coordReplace_of_eq_right {n : ℕ} {x y z : Fin n → ℝ} {i : Fin n}
    (hxz : x ≤ z) (hzy : z ≤ y) (hzi : z i = y i) :
    z ∈ Set.Icc (coordReplace x y i) y := by
  refine ⟨fun j ↦ ?_, hzy⟩
  rcases eq_or_ne j i with rfl | hji
  · rw [coordReplace_apply_self, hzi]
  · rw [coordReplace_apply_of_ne x y hji]
    exact hxz j

/-- Entrywise nonnegative part `[A]^+ = max(A, 0)` of a real matrix `A`. -/
def posPartMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ max (A i j) 0

/-- Definitional unfolding of `posPartMatrix`. -/
theorem posPartMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    posPartMatrix A = Matrix.of fun i j ↦ max (A i j) 0 := by rfl

@[simp, grind =]
theorem posPartMatrix_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    posPartMatrix A i j = max (A i j) 0 := by rfl

@[simp, grind =]
theorem posPartMatrix_zero {n m : ℕ} :
    posPartMatrix (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
  ext i j; simp

/-- Entrywise nonpositive part `[A]^- = min(A, 0)` of a real matrix `A`. -/
def negPartMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ min (A i j) 0

/-- Definitional unfolding of `negPartMatrix`. -/
theorem negPartMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    negPartMatrix A = Matrix.of fun i j ↦ min (A i j) 0 := by rfl

@[simp, grind =]
theorem negPartMatrix_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    negPartMatrix A i j = min (A i j) 0 := by rfl

@[simp, grind =]
theorem negPartMatrix_zero {n m : ℕ} :
    negPartMatrix (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
  ext i j; simp

/-- Every entry of `posPartMatrix A` is nonnegative. -/
theorem posPartMatrix_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    0 ≤ posPartMatrix A i j :=
  le_max_right _ _

/-- Every entry of `negPartMatrix A` is nonpositive. -/
theorem negPartMatrix_nonpos {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    negPartMatrix A i j ≤ 0 :=
  min_le_right _ _

/-- Splitting decomposition `[A]^+ + [A]^- = A`. -/
theorem posPartMatrix_add_negPartMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    posPartMatrix A + negPartMatrix A = A := by
  ext i j
  simp only [Matrix.add_apply, posPartMatrix_apply, negPartMatrix_apply]
  exact (max_add_min (A i j) 0).trans (add_zero _)

/-- Lower interval inclusion bound `[A]^+ u + [A]^- w ≤ A v` for `v ∈ [u, w]`. -/
theorem posPartMatrix_mulVec_add_negPartMatrix_mulVec_le {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) {u v w : Fin m → ℝ} (hv : v ∈ Set.Icc u w) :
    posPartMatrix A *ᵥ u + negPartMatrix A *ᵥ w ≤ A *ᵥ v := by
  intro i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, posPartMatrix_apply, negPartMatrix_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hpos : max (A i j) 0 * u j ≤ max (A i j) 0 * v j :=
    mul_le_mul_of_nonneg_left (hv.1 j) (le_max_right _ _)
  have hneg : min (A i j) 0 * w j ≤ min (A i j) 0 * v j :=
    mul_le_mul_of_nonpos_left (hv.2 j) (min_le_right _ _)
  have hsum : (max (A i j) 0 + min (A i j) 0) * v j = A i j * v j := by
    rw [max_add_min, add_zero]
  linarith

/-- Upper interval inclusion bound `A v ≤ [A]^+ w + [A]^- u` for `v ∈ [u, w]`. -/
theorem le_posPartMatrix_mulVec_add_negPartMatrix_mulVec {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) {u v w : Fin m → ℝ} (hv : v ∈ Set.Icc u w) :
    A *ᵥ v ≤ posPartMatrix A *ᵥ w + negPartMatrix A *ᵥ u := by
  intro i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, posPartMatrix_apply, negPartMatrix_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hpos : max (A i j) 0 * v j ≤ max (A i j) 0 * w j :=
    mul_le_mul_of_nonneg_left (hv.2 j) (le_max_right _ _)
  have hneg : min (A i j) 0 * v j ≤ min (A i j) 0 * u j :=
    mul_le_mul_of_nonpos_left (hv.1 j) (min_le_right _ _)
  have hsum : (max (A i j) 0 + min (A i j) 0) * v j = A i j * v j := by
    rw [max_add_min, add_zero]
  linarith

private lemma lipschitzWith_mulVec {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    LipschitzWith (Finset.univ.sup fun i ↦ ∑ j, ‖B i j‖₊) (fun x ↦ B *ᵥ x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [dist_eq_norm, ← Pi.sub_apply, ← Matrix.mulVec_sub]
  calc ‖(B *ᵥ (x - y)) i‖
    _ = ‖∑ j, B i j * (x - y) j‖ := by rfl
    _ ≤ ∑ j, ‖B i j * (x - y) j‖ := norm_sum_le _ _
    _ = ∑ j, ‖B i j‖ * ‖(x - y) j‖ := by simp_rw [norm_mul]
    _ ≤ ∑ j, ‖B i j‖ * ‖x - y‖ :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) j) (norm_nonneg _)
    _ = (∑ j, ‖B i j‖) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (↑(Finset.univ.sup fun i' ↦ ∑ j, ‖B i' j‖₊) : ℝ) * dist x y := by
        rw [dist_eq_norm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hle : (∑ j, ‖B i j‖₊) ≤ Finset.univ.sup fun i' ↦ ∑ j, ‖B i' j‖₊ :=
          Finset.le_sup (f := fun i' ↦ ∑ j, ‖B i' j‖₊) (Finset.mem_univ i)
        have hle' : ((∑ j, ‖B i j‖₊ : ℝ≥0) : ℝ) ≤ ↑(Finset.univ.sup fun i' ↦ ∑ j, ‖B i' j‖₊) :=
          NNReal.coe_le_coe.mpr hle
        simpa only [NNReal.coe_sum, coe_nnNorm] using hle'

/-- Global Lipschitz continuity of `x ↦ [A]^+ *ᵥ x` on `Fin m → ℝ`. -/
theorem lipschitzWith_posPartMatrix_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    LipschitzWith (Finset.univ.sup fun i ↦ ∑ j, ‖posPartMatrix A i j‖₊)
      (fun x ↦ posPartMatrix A *ᵥ x) :=
  lipschitzWith_mulVec (posPartMatrix A)

/-- Global Lipschitz continuity of `x ↦ [A]^- *ᵥ x` on `Fin m → ℝ`. -/
theorem lipschitzWith_negPartMatrix_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    LipschitzWith (Finset.univ.sup fun i ↦ ∑ j, ‖negPartMatrix A i j‖₊)
      (fun x ↦ negPartMatrix A *ᵥ x) :=
  lipschitzWith_mulVec (negPartMatrix A)

/-- Minkowski sum of a hyper-rectangle `[a, b]` and the `ℓ_∞` closed ball `B_∞(r, 0)` of
nonnegative radius `r` in `Fin n → ℝ`. -/
theorem Icc_minkowskiSum_closedBall_zero_eq {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b)
    {r : ℝ} (hr : 0 ≤ r) :
    minkowskiSum (Set.Icc a b) (Metric.closedBall (0 : Fin n → ℝ) r) =
      Set.Icc (a - fun _ ↦ r) (b + fun _ ↦ r) := by
  ext z
  rw [mem_minkowskiSum_iff]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr] at hy
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hyi : -r ≤ y i := (abs_le.mp (by simpa [Real.norm_eq_abs] using hy i)).1
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith [hx.1 i]
    · have hyi : y i ≤ r := (abs_le.mp (by simpa [Real.norm_eq_abs] using hy i)).2
      simp only [Pi.add_apply]
      linarith [hx.2 i]
  · intro hz
    let x : Fin n → ℝ := fun i ↦ max (a i) (min (b i) (z i))
    refine ⟨x, ⟨fun i ↦ le_max_left _ _, fun i ↦ max_le (hab i) (min_le_left _ _)⟩,
      z - x, ?_, add_sub_cancel x z⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have hlo : a i - r ≤ z i := hz.1 i
    have hhi : z i ≤ b i + r := hz.2 i
    have habi : a i ≤ b i := hab i
    dsimp only [x]
    rcases lt_trichotomy (z i) (a i) with hlt | heq | hgt
    · have hmin : min (b i) (z i) = z i := min_eq_right (hlt.le.trans habi)
      have hmax : max (a i) (min (b i) (z i)) = a i := by rw [hmin, max_eq_left hlt.le]
      rw [hmax]
      constructor <;> linarith
    · have hmin : min (b i) (z i) = z i := min_eq_right (heq ▸ habi)
      have hmax : max (a i) (min (b i) (z i)) = z i := by rw [hmin, heq, max_self]
      rw [hmax, sub_self]
      exact ⟨neg_nonpos.mpr hr, hr⟩
    · rcases le_or_gt (z i) (b i) with hle | hgtb
      · have hmin : min (b i) (z i) = z i := min_eq_right hle
        have hmax : max (a i) (min (b i) (z i)) = z i := by rw [hmin, max_eq_right hgt.le]
        rw [hmax, sub_self]
        exact ⟨neg_nonpos.mpr hr, hr⟩
      · have hmin : min (b i) (z i) = b i := min_eq_left hgtb.le
        have hmax : max (a i) (min (b i) (z i)) = b i := by rw [hmin, max_eq_right habi]
        rw [hmax]
        constructor <;> linarith

end VectorAndMatrixOperations

end Papers.arxiv_2504_08249

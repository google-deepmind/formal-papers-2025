module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Krylov iterative methods for
   linear least squares problems with linear equality constraints", arXiv:2501.01655 (v1),
   https://arxiv.org/abs/2501.01655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode; Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01655.NullSpaceDecomposed

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Synthetic LSE Test-Problem Construction and Exactness

This module formalizes the synthetic test-problem generation procedure of Section 5
(Eq. (5.1), lines 837–855, 865) of Haibo Li, *"Krylov iterative methods for
linear least squares problems with linear equality constraints"* (`arXiv:2501.01655v1`), under
standard Lean axioms, developing the seven-step construction of generalized equality-constrained
least-squares (LSE) test problems with known exact minimum 2-norm solutions:

1. **Seven-step synthetic LSE test-problem procedure (`Papers.arxiv_2501_01655.testProblemX1`,
   `Papers.arxiv_2501_01655.testProblemD`, `Papers.arxiv_2501_01655.testProblemX2`,
   `Papers.arxiv_2501_01655.testProblemB`, `Papers.arxiv_2501_01655.testProblemSol`)**:
   closed-form construction of exact reference components
   $x_1^\dagger = w_1 - B (B^{\mathsf{T}} G B)^{-1} B^{\mathsf{T}} G w_1$ (with
   $G = A^{\mathsf{T}} A + C^{\mathsf{T}} C$), $d = C x_1^\dagger + z_1$, $x_2^\dagger = B w_2$,
   $b = A x_2^\dagger + z_2$, and $x^\dagger = x_1^\dagger + x_2^\dagger$.
2. **Nonsingularity characterization of $B^{\mathsf{T}} (A^{\mathsf{T}} A + C^{\mathsf{T}} C) B$**:
   reduction $B^{\mathsf{T}} G B = (A B)^{\mathsf{T}} (A B)$ on $\ker(C)$ and equivalence of
   `IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)` and `(Bᵀ * (Aᵀ * A + Cᵀ * C) * B).PosDef` with triviality
   of $\ker(A) \cap \ker(C) = \{0\}$ whenever the columns of $B$ form a basis of $\ker(C)$.
3. **Exact recovery of `Papers.arxiv_2501_01655.lseFirstComp`,
   `Papers.arxiv_2501_01655.lseSecondComp`, and `Papers.arxiv_2501_01655.lseMinNormSol`**:
   exactness $x_1^\dagger = C_A^\dagger d = \mathrm{lseFirstComp}(A, C, d)$ when
   $z_1 \in \mathrm{range}(C)^\perp$ and $\ker(A) \cap \ker(C) = \{0\}$ (plus $x_1^\dagger = w_1$
   for $w_1 \in \ker(A)$); exactness $x_2^\dagger = A_{\mathcal{N}(C)}^\dagger b =
   \mathrm{lseSecondComp}(A, C, b)$ both for orthonormal null-space bases $B^{\mathsf{T}} B = I_t$
   with $w_2 \in \ker(A B)^\perp$ and for arbitrary null-space bases under `IsUnit (Bᵀ * G * B)`,
   paired with a `Fin 2` counterexample when $B^{\mathsf{T}} B \neq I_t$ and
   $\ker(A) \cap \ker(C) \neq \{0\}$; and full LSE exactness
   $x^\dagger = \mathrm{lseMinNormSol}(A, C, b, d)$.

## Main declarations

- `Papers.arxiv_2501_01655.testProblemX1`, `Papers.arxiv_2501_01655.testProblemD`,
  `Papers.arxiv_2501_01655.testProblemX2`, `Papers.arxiv_2501_01655.testProblemB`,
  `Papers.arxiv_2501_01655.testProblemSol`.
- `Papers.arxiv_2501_01655.posSemidef_transpose_mul_jointGram_mul`,
  `Papers.arxiv_2501_01655.posDef_transpose_mul_jointGram_mul_iff_isUnit`,
  `Papers.arxiv_2501_01655.transpose_mul_jointGram_mul_eq_of_range_le_ker`,
  `Papers.arxiv_2501_01655.posDef_transpose_mul_jointGram_mul_iff`,
  `Papers.arxiv_2501_01655.isUnit_transpose_mul_jointGram_mul_iff`,
  `Papers.arxiv_2501_01655.posDef_transpose_mul_jointGram_mul_of_posDef`,
  `Papers.arxiv_2501_01655.isUnit_transpose_mul_jointGram_mul_of_posDef`,
  `Papers.arxiv_2501_01655.range_jointGram_eq_top_of_ker_inf_eq_bot`,
  `Papers.arxiv_2501_01655.ker_mul_eq_bot_of_ker_inf_eq_bot`,
  `Papers.arxiv_2501_01655.ker_mul_eq_bot_of_isUnit`.
- `Papers.arxiv_2501_01655.toEuclideanLin_testProblemX1`,
  `Papers.arxiv_2501_01655.testProblemX1_eq_self_of_mem_ker`,
  `Papers.arxiv_2501_01655.testProblemX1_eq_weightedPinv_of_isUnit`,
  `Papers.arxiv_2501_01655.testProblemX1_eq_weightedPinv`,
  `Papers.arxiv_2501_01655.testProblemX1_eq_lseFirstComp_of_isUnit`,
  `Papers.arxiv_2501_01655.testProblemX1_eq_lseFirstComp`.
- `Papers.arxiv_2501_01655.col_transpose_mem_orthogonal_ker`,
  `Papers.arxiv_2501_01655.testProblemX2_eq_nullSpaceRestrictedPinv`,
  `Papers.arxiv_2501_01655.testProblemX2_eq_nullSpaceRestrictedPinv_of_ker_inf_eq_bot`,
  `Papers.arxiv_2501_01655.testProblemX2_eq_nullSpaceRestrictedPinv_of_isUnit`,
  `Papers.arxiv_2501_01655.testProblemX2_eq_lseSecondComp`,
  `Papers.arxiv_2501_01655.testProblemX2_eq_lseSecondComp_of_ker_inf_eq_bot`,
  `Papers.arxiv_2501_01655.testProblemX2_eq_lseSecondComp_of_isUnit`,
  `Papers.arxiv_2501_01655.exists_testProblemX2_ne_lseSecondComp_of_not_orthonormal`.
- `Papers.arxiv_2501_01655.testProblemSol_eq_lseMinNormSol_of_isUnit`,
  `Papers.arxiv_2501_01655.testProblemSol_eq_lseMinNormSol`,
  `Papers.arxiv_2501_01655.testProblemSol_isLSESol_min_norm`,
  `Papers.arxiv_2501_01655.testProblemSol_eq_lseMinNormSol_of_transpose_mul_self`.

## Source correspondence

- `manuscript.tex` (`arXiv:2501.01655v1`), Section 5
  (Eq. (5.1), lines 840–855, 865):
  `Papers.arxiv_2501_01655.testProblemX1`, `Papers.arxiv_2501_01655.testProblemD`,
  `Papers.arxiv_2501_01655.testProblemX2`, `Papers.arxiv_2501_01655.testProblemB`,
  `Papers.arxiv_2501_01655.testProblemSol`,
  `Papers.arxiv_2501_01655.isUnit_transpose_mul_jointGram_mul_iff`,
  `Papers.arxiv_2501_01655.testProblemX1_eq_lseFirstComp`,
  `Papers.arxiv_2501_01655.testProblemX2_eq_lseSecondComp`,
  `Papers.arxiv_2501_01655.testProblemX2_eq_lseSecondComp_of_isUnit`,
  `Papers.arxiv_2501_01655.testProblemSol_eq_lseMinNormSol`,
  `Papers.arxiv_2501_01655.testProblemSol_isLSESol_min_norm`.

## Formalization notes

- **Section 5, Steps (2)–(6) (Eq. (5.1), `manuscript.tex` lines 844–854, 865)**: writing
  $(B^{\mathsf{T}} G B)^{-1}$ in Eq. (5.1) assumes `IsUnit (Bᵀ * G * B)`, equivalent to
  $\mathcal{N}(A) \cap \mathcal{N}(C) = \{0\}$
  (`Papers.arxiv_2501_01655.isUnit_transpose_mul_jointGram_mul_iff`), under which Step (6) holds
  for any basis $B$ of $\mathcal{N}(C)$
  (`Papers.arxiv_2501_01655.testProblemX2_eq_lseSecondComp_of_isUnit`). For general
  rank-deficient $G$, Step (6) holds when $B^{\mathsf{T}} B = I_t$ as produced by `null(C)` on
  line 865 (`Papers.arxiv_2501_01655.testProblemX2_eq_lseSecondComp`, with sharpness shown in
  `Papers.arxiv_2501_01655.exists_testProblemX2_ne_lseSecondComp_of_not_orthonormal`).
-/

public section

namespace Papers.arxiv_2501_01655

open Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. Synthetic LSE Test-Problem Definitions -/

section TestProblemDefs

/-- **Synthetic first LSE solution component**
`x₁† = w₁ - (B * (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)⁻¹ * Bᵀ * (Aᵀ * A + Cᵀ * C)) w₁`. -/
noncomputable def testProblemX1 {m n p t : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq n] [Fintype t] [DecidableEq t] (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (B : Matrix n t ℝ) (w₁ : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  w₁ - (B * (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)⁻¹ * Bᵀ * (Aᵀ * A + Cᵀ * C)).toEuclideanLin w₁

/-- Definitional formula for `testProblemX1`. -/
theorem testProblemX1_def {m n p t : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]
    [Fintype t] [DecidableEq t] (A : Matrix m n ℝ) (C : Matrix p n ℝ) (B : Matrix n t ℝ)
    (w₁ : EuclideanSpace ℝ n) :
    testProblemX1 A C B w₁ =
      w₁ - (B * (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)⁻¹ * Bᵀ * (Aᵀ * A + Cᵀ * C)).toEuclideanLin w₁ := by
  rfl

@[simp, grind =] theorem testProblemX1_zero_vec {m n p t : Type*} [Fintype m] [Fintype p]
    [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t] (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (B : Matrix n t ℝ) : testProblemX1 A C B 0 = 0 := by simp [testProblemX1_def]

@[simp, grind =] theorem testProblemX1_zero_basis {m n p t : Type*} [Fintype m] [Fintype p]
    [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t] (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (w₁ : EuclideanSpace ℝ n) : testProblemX1 A C (0 : Matrix n t ℝ) w₁ = w₁ := by
  simp [testProblemX1_def]

/-- **Synthetic constraint right-hand side** `d = C x₁ + z₁` obtained by adding `z₁` to `C x₁`. -/
noncomputable def testProblemD {n p : Type*} [Fintype n] [DecidableEq n] (C : Matrix p n ℝ)
    (x₁ : EuclideanSpace ℝ n) (z₁ : EuclideanSpace ℝ p) : EuclideanSpace ℝ p :=
  C.toEuclideanLin x₁ + z₁

/-- Definitional formula for `testProblemD`. -/
theorem testProblemD_def {n p : Type*} [Fintype n] [DecidableEq n] (C : Matrix p n ℝ)
    (x₁ : EuclideanSpace ℝ n) (z₁ : EuclideanSpace ℝ p) :
    testProblemD C x₁ z₁ = C.toEuclideanLin x₁ + z₁ := by rfl

@[simp, grind =] theorem testProblemD_zero_orth {n p : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix p n ℝ) (x₁ : EuclideanSpace ℝ n) : testProblemD C x₁ 0 = C.toEuclideanLin x₁ := by
  simp [testProblemD_def]

@[simp, grind =] theorem testProblemD_zero_sol {n p : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix p n ℝ) (z₁ : EuclideanSpace ℝ p) : testProblemD C 0 z₁ = z₁ := by
  simp [testProblemD_def]

/-- **Synthetic second LSE solution component** `x₂† = B w₂` generated from `B` and `w₂`. -/
noncomputable def testProblemX2 {n t : Type*} [Fintype t] [DecidableEq t] (B : Matrix n t ℝ)
    (w₂ : EuclideanSpace ℝ t) : EuclideanSpace ℝ n :=
  B.toEuclideanLin w₂

/-- Definitional formula for `testProblemX2`. -/
theorem testProblemX2_def {n t : Type*} [Fintype t] [DecidableEq t] (B : Matrix n t ℝ)
    (w₂ : EuclideanSpace ℝ t) : testProblemX2 B w₂ = B.toEuclideanLin w₂ := by rfl

@[simp, grind =] theorem testProblemX2_zero {n t : Type*} [Fintype t] [DecidableEq t]
    (B : Matrix n t ℝ) : testProblemX2 B 0 = 0 := by simp [testProblemX2_def]

@[simp, grind =] theorem testProblemX2_zero_basis {n t : Type*} [Fintype t] [DecidableEq t]
    (w₂ : EuclideanSpace ℝ t) : testProblemX2 (0 : Matrix n t ℝ) w₂ = 0 := by
  simp [testProblemX2_def]

/-- **Synthetic objective right-hand side** `b = A x₂ + z₂` obtained by adding `z₂` to `A x₂`. -/
noncomputable def testProblemB {m n : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x₂ : EuclideanSpace ℝ n) (z₂ : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  A.toEuclideanLin x₂ + z₂

/-- Definitional formula for `testProblemB`. -/
theorem testProblemB_def {m n : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x₂ : EuclideanSpace ℝ n) (z₂ : EuclideanSpace ℝ m) :
    testProblemB A x₂ z₂ = A.toEuclideanLin x₂ + z₂ := by rfl

@[simp, grind =] theorem testProblemB_zero_orth {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x₂ : EuclideanSpace ℝ n) : testProblemB A x₂ 0 = A.toEuclideanLin x₂ := by
  simp [testProblemB_def]

@[simp, grind =] theorem testProblemB_zero_sol {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (z₂ : EuclideanSpace ℝ m) : testProblemB A 0 z₂ = z₂ := by
  simp [testProblemB_def]

/-- **Synthetic total LSE reference solution** `x† = x₁ + x₂`. -/
def testProblemSol {n : Type*} (x₁ x₂ : EuclideanSpace ℝ n) : EuclideanSpace ℝ n := x₁ + x₂

/-- Definitional formula for `testProblemSol`. -/
theorem testProblemSol_def {n : Type*} (x₁ x₂ : EuclideanSpace ℝ n) :
    testProblemSol x₁ x₂ = x₁ + x₂ := by rfl

@[simp, grind =] theorem testProblemSol_zero_left {n : Type*} (x₂ : EuclideanSpace ℝ n) :
    testProblemSol (0 : EuclideanSpace ℝ n) x₂ = x₂ := by simp [testProblemSol_def]

@[simp, grind =] theorem testProblemSol_zero_right {n : Type*} (x₁ : EuclideanSpace ℝ n) :
    testProblemSol x₁ (0 : EuclideanSpace ℝ n) = x₁ := by simp [testProblemSol_def]

end TestProblemDefs

/-! ### 2. Nonsingularity of `Bᵀ * (Aᵀ * A + Cᵀ * C) * B` and Subspace Reductions -/

section ReducedJointGram

private lemma jointGram_eq_transpose_mul_add {m n p : Type*} [Fintype m] [Fintype p]
    (A : Matrix m n ℝ) (C : Matrix p n ℝ) : A.jointGram C = Aᵀ * A + Cᵀ * C := by
  rw [jointGram_def, conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial]

private lemma mulVec_injective_iff_toEuclideanLin {m t : Type*} [Fintype t] [DecidableEq t]
    (M : Matrix m t ℝ) : Function.Injective M.mulVec ↔ Function.Injective M.toEuclideanLin :=
  ⟨fun h _ _ huv ↦ (WithLp.ofLp_injective 2) (h (congrArg (WithLp.ofLp (p := 2)) huv)),
    fun h _ _ hxy ↦ congrArg (WithLp.ofLp (p := 2)) (h ((WithLp.ofLp_injective 2) hxy))⟩

private lemma mul_eq_zero_of_range_le_ker {n p t : Type*} [Fintype n] [DecidableEq n] [Fintype t]
    [DecidableEq t] {C : Matrix p n ℝ} {B : Matrix n t ℝ}
    (hBC : LinearMap.range B.toEuclideanLin ≤ LinearMap.ker C.toEuclideanLin) : C * B = 0 := by
  refine (toLpLin 2 2 (R := ℝ)).injective (LinearMap.ext fun u ↦ ?_)
  rw [map_zero, LinearMap.zero_apply, toLpLin_mul_same, LinearMap.comp_apply]
  exact LinearMap.mem_ker.mp (hBC ⟨u, rfl⟩)

/-- The reduced joint Gram matrix `Bᵀ * (Aᵀ * A + Cᵀ * C) * B` is positive semidefinite. -/
theorem posSemidef_transpose_mul_jointGram_mul {m n p t : Type*} [Fintype m] [Fintype p]
    [Fintype n] (A : Matrix m n ℝ) (C : Matrix p n ℝ) (B : Matrix n t ℝ) :
    (Bᵀ * (Aᵀ * A + Cᵀ * C) * B).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial B]
  exact (jointGram_eq_transpose_mul_add A C ▸ posSemidef_jointGram A C).conjTranspose_mul_mul_same B

/-- Positive definiteness of `Bᵀ * (Aᵀ * A + Cᵀ * C) * B` is equivalent to `IsUnit`. -/
theorem posDef_transpose_mul_jointGram_mul_iff_isUnit {m n p t : Type*} [Fintype m] [Fintype p]
    [Fintype n] [Fintype t] [DecidableEq t] (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (B : Matrix n t ℝ) :
    (Bᵀ * (Aᵀ * A + Cᵀ * C) * B).PosDef ↔ IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B) := by
  exact (posSemidef_transpose_mul_jointGram_mul A C B).posDef_iff_isUnit

/-- Whenever `range B ≤ ker C`, `Bᵀ * (Aᵀ * A + Cᵀ * C) * B` simplifies to `(A * B)ᵀ * (A * B)`. -/
theorem transpose_mul_jointGram_mul_eq_of_range_le_ker {m n p t : Type*} [Fintype m] [Fintype p]
    [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t] (A : Matrix m n ℝ)
    {C : Matrix p n ℝ} {B : Matrix n t ℝ}
    (hBC : LinearMap.range B.toEuclideanLin ≤ LinearMap.ker C.toEuclideanLin) :
    Bᵀ * (Aᵀ * A + Cᵀ * C) * B = (A * B)ᵀ * (A * B) := by
  calc Bᵀ * (Aᵀ * A + Cᵀ * C) * B
      = (Bᵀ * Aᵀ) * (A * B) + (Bᵀ * Cᵀ) * (C * B) := by
          rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
    _ = (A * B)ᵀ * (A * B) := by
          rw [← transpose_mul A B, mul_eq_zero_of_range_le_ker hBC, Matrix.mul_zero, add_zero]

private lemma posDef_transpose_mul_self_iff_injective {m t : Type*} [Fintype m] [Fintype t]
    [DecidableEq t] (M : Matrix m t ℝ) : (Mᵀ * M).PosDef ↔ Function.Injective M.toEuclideanLin := by
  rw [← mulVec_injective_iff_toEuclideanLin, ← conjTranspose_eq_transpose_of_trivial M]
  refine ⟨fun h x y hxy ↦ h.mulVec_injective ?_, fun h ↦ PosDef.conjTranspose_mul_self M h⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]

private lemma injective_mul_iff_ker_inf_eq_bot {m n p t : Type*} [Fintype n] [DecidableEq n]
    [Fintype t] [DecidableEq t] (A : Matrix m n ℝ) {C : Matrix p n ℝ} {B : Matrix n t ℝ}
    (hB_inj : Function.Injective B.toEuclideanLin)
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin) :
    Function.Injective (A * B).toEuclideanLin ↔
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥ := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff, eq_bot_iff]
  refine ⟨fun h z ⟨hzA, hzC⟩ ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hB_range.symm ▸ hzC
    have hu_ker : u ∈ LinearMap.ker (A * B).toEuclideanLin := by
      rw [LinearMap.mem_ker, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      exact LinearMap.mem_ker.mp hzA
    rw [(Submodule.mem_bot ℝ).mp (h hu_ker), map_zero, Submodule.mem_bot]
  · rw [Submodule.mem_bot]
    have hBu_C : B.toEuclideanLin u ∈ LinearMap.ker C.toEuclideanLin := hB_range ▸ ⟨u, rfl⟩
    have hBu_A : B.toEuclideanLin u ∈ LinearMap.ker A.toEuclideanLin := by
      rw [LinearMap.mem_ker]
      simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using
        LinearMap.mem_ker.mp hu
    exact hB_inj (((Submodule.mem_bot ℝ).mp (h ⟨hBu_A, hBu_C⟩)).trans (map_zero _).symm)

/-- **Positive-definiteness characterization of `Bᵀ * (Aᵀ * A + Cᵀ * C) * B` for a basis `B` of
`ker C`.** -/
theorem posDef_transpose_mul_jointGram_mul_iff {m n p t : Type*} [Fintype m] [Fintype p]
    [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t] (A : Matrix m n ℝ) {C : Matrix p n ℝ}
    {B : Matrix n t ℝ} (hB_inj : Function.Injective B.toEuclideanLin)
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin) :
    (Bᵀ * (Aᵀ * A + Cᵀ * C) * B).PosDef ↔
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥ := by
  rw [transpose_mul_jointGram_mul_eq_of_range_le_ker A hB_range.le,
    posDef_transpose_mul_self_iff_injective, injective_mul_iff_ker_inf_eq_bot A hB_inj hB_range]

/-- **Nonsingularity characterization of `Bᵀ * (Aᵀ * A + Cᵀ * C) * B` for a basis `B` of
`ker C`.** -/
theorem isUnit_transpose_mul_jointGram_mul_iff {m n p t : Type*} [Fintype m] [Fintype p]
    [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t] (A : Matrix m n ℝ) {C : Matrix p n ℝ}
    {B : Matrix n t ℝ} (hB_inj : Function.Injective B.toEuclideanLin)
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin) :
    IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B) ↔
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥ := by
  rw [← posDef_transpose_mul_jointGram_mul_iff_isUnit,
    posDef_transpose_mul_jointGram_mul_iff A hB_inj hB_range]

/-- If `(Aᵀ * A + Cᵀ * C).PosDef` and `B` is injective, `(Bᵀ * (Aᵀ * A + Cᵀ * C) * B).PosDef`. -/
theorem posDef_transpose_mul_jointGram_mul_of_posDef {m n p t : Type*} [Fintype m] [Fintype p]
    [Fintype n] [Fintype t] [DecidableEq t] {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {B : Matrix n t ℝ} (hG : (Aᵀ * A + Cᵀ * C).PosDef)
    (hB_inj : Function.Injective B.toEuclideanLin) :
    (Bᵀ * (Aᵀ * A + Cᵀ * C) * B).PosDef := by
  rw [← conjTranspose_eq_transpose_of_trivial B]
  exact hG.conjTranspose_mul_mul_same ((mulVec_injective_iff_toEuclideanLin B).mpr hB_inj)

/-- If `(Aᵀ * A + Cᵀ * C).PosDef` and `B` is injective, `IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)`. -/
theorem isUnit_transpose_mul_jointGram_mul_of_posDef {m n p t : Type*} [Fintype m] [Fintype p]
    [Fintype n] [Fintype t] [DecidableEq t] {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {B : Matrix n t ℝ} (hG : (Aᵀ * A + Cᵀ * C).PosDef)
    (hB_inj : Function.Injective B.toEuclideanLin) :
    IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B) := by
  exact (posDef_transpose_mul_jointGram_mul_of_posDef hG hB_inj).isUnit

/-- When `ker A ⊓ ker C = ⊥`, `LinearMap.range (Aᵀ * A + Cᵀ * C).toEuclideanLin = ⊤`. -/
theorem range_jointGram_eq_top_of_ker_inf_eq_bot {m n p : Type*} [Fintype m] [Fintype p]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥) :
    LinearMap.range (Aᵀ * A + Cᵀ * C).toEuclideanLin = ⊤ := by
  rw [← jointGram_eq_transpose_mul_add, range_toEuclideanLin_jointGram, hker,
    Submodule.bot_orthogonal_eq_top]

/-- When `B` is injective with range in `ker C` and `ker A ⊓ ker C = ⊥`, `ker (A * B) = ⊥`. -/
theorem ker_mul_eq_bot_of_ker_inf_eq_bot {m n p t : Type*} [Fintype n] [DecidableEq n]
    [Fintype t] [DecidableEq t] {A : Matrix m n ℝ} {C : Matrix p n ℝ} {B : Matrix n t ℝ}
    (hB_inj : Function.Injective B.toEuclideanLin)
    (hB_le : LinearMap.range B.toEuclideanLin ≤ LinearMap.ker C.toEuclideanLin)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥) :
    LinearMap.ker (A * B).toEuclideanLin = ⊥ := by
  rw [eq_bot_iff]; intro u hu; rw [Submodule.mem_bot]
  have hBu_A : B.toEuclideanLin u ∈ LinearMap.ker A.toEuclideanLin := by
    rw [LinearMap.mem_ker]
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using
      LinearMap.mem_ker.mp hu
  have hmem : B.toEuclideanLin u ∈
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin := ⟨hBu_A, hB_le ⟨u, rfl⟩⟩
  rw [hker, Submodule.mem_bot] at hmem
  exact hB_inj (hmem.trans (map_zero _).symm)

private lemma injective_of_isUnit_transpose_mul_jointGram_mul {m n p t : Type*} [Fintype m]
    [Fintype p] [Fintype n] [Fintype t] [DecidableEq t] {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {B : Matrix n t ℝ} (hBG : IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)) :
    Function.Injective B.toEuclideanLin := by
  rw [← mulVec_injective_iff_toEuclideanLin]
  have hM := ((posDef_transpose_mul_jointGram_mul_iff_isUnit A C B).mpr hBG).mulVec_injective
  intro x y hxy; apply hM; simp only [Matrix.mul_assoc, ← mulVec_mulVec, hxy]

/-- Whenever `range B ≤ ker C` and `IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)`, `ker (A * B) = ⊥`. -/
theorem ker_mul_eq_bot_of_isUnit {m n p t : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq n] [Fintype t] [DecidableEq t] {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {B : Matrix n t ℝ} (hB_le : LinearMap.range B.toEuclideanLin ≤ LinearMap.ker C.toEuclideanLin)
    (hBG : IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)) :
    LinearMap.ker (A * B).toEuclideanLin = ⊥ := by
  have hpd : ((A * B)ᵀ * (A * B)).PosDef := by
    rw [← transpose_mul_jointGram_mul_eq_of_range_le_ker A hB_le]
    exact (posDef_transpose_mul_jointGram_mul_iff_isUnit A C B).mpr hBG
  exact LinearMap.ker_eq_bot.mpr ((posDef_transpose_mul_self_iff_injective (A * B)).mp hpd)

end ReducedJointGram

/-! ### 3. Exact Recovery of `lseFirstComp`, `lseSecondComp`, and `lseMinNormSol` -/

section FirstComponentExactness

variable {m n p t : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]
  [Fintype t] [DecidableEq t]

/-- **Constraint-image invariance of `testProblemX1`.** Whenever `range B ≤ ker C`,
`C (testProblemX1 A C B w₁) = C w₁`. -/
theorem toEuclideanLin_testProblemX1 (A : Matrix m n ℝ) {C : Matrix p n ℝ} {B : Matrix n t ℝ}
    (hBC : LinearMap.range B.toEuclideanLin ≤ LinearMap.ker C.toEuclideanLin)
    (w₁ : EuclideanSpace ℝ n) :
    C.toEuclideanLin (testProblemX1 A C B w₁) = C.toEuclideanLin w₁ := by
  rw [testProblemX1_def, map_sub, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
  have hmat : C * (B * (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)⁻¹ * Bᵀ * (Aᵀ * A + Cᵀ * C)) = 0 := by
    calc C * (B * (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)⁻¹ * Bᵀ * (Aᵀ * A + Cᵀ * C))
        = (C * B) * ((Bᵀ * (Aᵀ * A + Cᵀ * C) * B)⁻¹ * Bᵀ * (Aᵀ * A + Cᵀ * C)) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [mul_eq_zero_of_range_le_ker hBC, Matrix.zero_mul]
  rw [hmat, map_zero, LinearMap.zero_apply, sub_zero]

/-- **Kernel fixed-point property of `testProblemX1`.** Whenever `w₁ ∈ ker A` and
`range B ≤ ker C`, `testProblemX1 A C B w₁ = w₁`. -/
theorem testProblemX1_eq_self_of_mem_ker {A : Matrix m n ℝ} {C : Matrix p n ℝ} {B : Matrix n t ℝ}
    (hBC : LinearMap.range B.toEuclideanLin ≤ LinearMap.ker C.toEuclideanLin)
    {w₁ : EuclideanSpace ℝ n} (hw₁ : w₁ ∈ LinearMap.ker A.toEuclideanLin) :
    testProblemX1 A C B w₁ = w₁ := by
  classical
  have hBCt : Bᵀ * Cᵀ = 0 := by
    rw [← transpose_mul, mul_eq_zero_of_range_le_ker hBC, transpose_zero]
  set G := Aᵀ * A + Cᵀ * C
  have hGw₁ : G.toEuclideanLin w₁ = (Cᵀ * C).toEuclideanLin w₁ := by
    dsimp [G]; rw [map_add, LinearMap.add_apply]
    have hAw : (Aᵀ * A).toEuclideanLin w₁ = 0 := by
      rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, ← toEuclideanLin,
        LinearMap.mem_ker.mp hw₁, map_zero]
    rw [hAw, zero_add]
  have hBGw₁ : (Bᵀ * G).toEuclideanLin w₁ = 0 := by
    have hcomp : (Bᵀ * G).toEuclideanLin w₁ = Bᵀ.toEuclideanLin (G.toEuclideanLin w₁) := by
      rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, hGw₁, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      ← Matrix.mul_assoc, hBCt, Matrix.zero_mul, map_zero, LinearMap.zero_apply]
  rw [testProblemX1_def]
  have hsub : (B * (Bᵀ * G * B)⁻¹ * Bᵀ * G).toEuclideanLin w₁ =
      (B * (Bᵀ * G * B)⁻¹).toEuclideanLin ((Bᵀ * G).toEuclideanLin w₁) := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, Matrix.mul_assoc]
  dsimp only [G] at hsub hBGw₁
  rw [hsub, hBGw₁, map_zero, sub_zero]

variable [DecidableEq p]

/-- **Eldén weighted-pseudoinverse exactness of `testProblemX1` under
`IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)`.** -/
theorem testProblemX1_eq_weightedPinv_of_isUnit (A : Matrix m n ℝ) {C : Matrix p n ℝ}
    {B : Matrix n t ℝ}
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (hBG : IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)) (w₁ : EuclideanSpace ℝ n)
    {z₁ : EuclideanSpace ℝ p} (hz₁ : z₁ ∈ (LinearMap.range C.toEuclideanLin)ᗮ) :
    let x₁ := testProblemX1 A C B w₁
    x₁ = (C.weightedPinv A).toEuclideanLin (testProblemD C x₁ z₁) := by
  intro x₁
  set d := testProblemD C x₁ z₁
  set G := Aᵀ * A + Cᵀ * C
  have hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥ :=
    (isUnit_transpose_mul_jointGram_mul_iff A
      (injective_of_isUnit_transpose_mul_jointGram_mul hBG) hB_range).mp hBG
  have hJG_CA : C.jointGram A = G := by rw [jointGram_comm, jointGram_eq_transpose_mul_add]
  refine mem_range_jointGram_and_isGLSSol_iff.mp ⟨?_, ?_⟩
  · rw [hJG_CA, range_jointGram_eq_top_of_ker_inf_eq_bot hker]; exact Submodule.mem_top
  · rw [isGLSSol_iff_normal_and_jointGram_orthog_real]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · have hdiff : C.toEuclideanLin x₁ - d = -z₁ := by dsimp [d]; rw [testProblemD_def]; abel
      rw [hdiff, map_neg, neg_eq_zero]
      refine ext_inner_left ℝ fun u ↦ ?_
      rw [inner_zero_right, ← conjTranspose_eq_transpose_of_trivial,
        toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      exact (Submodule.mem_orthogonal _ _).mp hz₁ (C.toEuclideanLin u) ⟨u, rfl⟩
    · obtain ⟨u, rfl⟩ := hB_range.symm ▸ hz
      rw [add_comm (Cᵀ * C) (Aᵀ * A)]
      have hdet : IsUnit (Bᵀ * G * B).det := (isUnit_iff_isUnit_det _).mp hBG
      have hBG_mat : (Bᵀ * G) * (1 - B * (Bᵀ * G * B)⁻¹ * Bᵀ * G) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one,
          show (Bᵀ * G) * (B * (Bᵀ * G * B)⁻¹ * Bᵀ * G) =
            ((Bᵀ * G * B) * (Bᵀ * G * B)⁻¹) * (Bᵀ * G) by simp only [Matrix.mul_assoc],
          mul_nonsing_inv _ hdet, Matrix.one_mul, sub_self]
      have hx₁_rew : x₁ = (1 - B * (Bᵀ * G * B)⁻¹ * Bᵀ * G).toEuclideanLin w₁ := by
        dsimp [x₁, G]; rw [testProblemX1_def, map_sub, LinearMap.sub_apply, toEuclideanLin,
          toLpLin_one, LinearMap.id_apply]
      have hGT : Gᴴ = G := by
        dsimp [G]; rw [← jointGram_eq_transpose_mul_add A C, conjTranspose_jointGram]
      have hadjG : G.toEuclideanLin.adjoint = G.toEuclideanLin := by
        rw [← toEuclideanLin_conjTranspose_eq_adjoint, hGT]
      have hadjB : B.toEuclideanLin.adjoint = Bᵀ.toEuclideanLin := by
        rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
      calc ⟪x₁, G.toEuclideanLin (B.toEuclideanLin u)⟫_ℝ
          = ⟪Bᵀ.toEuclideanLin (G.toEuclideanLin x₁), u⟫_ℝ := by
              rw [← hadjB, LinearMap.adjoint_inner_left, ← hadjG, LinearMap.adjoint_inner_left,
                hadjG]
        _ = ⟪((Bᵀ * G) * (1 - B * (Bᵀ * G * B)⁻¹ * Bᵀ * G)).toEuclideanLin w₁, u⟫_ℝ := by
              rw [hx₁_rew]
              simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, Matrix.mul_assoc]
        _ = 0 := by rw [hBG_mat, map_zero, LinearMap.zero_apply, inner_zero_left]

/-- **Eldén weighted-pseudoinverse exactness of `testProblemX1`.** -/
theorem testProblemX1_eq_weightedPinv (A : Matrix m n ℝ) {C : Matrix p n ℝ} {B : Matrix n t ℝ}
    (hB_inj : Function.Injective B.toEuclideanLin)
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥)
    (w₁ : EuclideanSpace ℝ n) {z₁ : EuclideanSpace ℝ p}
    (hz₁ : z₁ ∈ (LinearMap.range C.toEuclideanLin)ᗮ) :
    let x₁ := testProblemX1 A C B w₁
    x₁ = (C.weightedPinv A).toEuclideanLin (testProblemD C x₁ z₁) := by
  exact testProblemX1_eq_weightedPinv_of_isUnit A hB_range
    ((isUnit_transpose_mul_jointGram_mul_iff A hB_inj hB_range).mpr hker) w₁ hz₁

/-- **First-component `lseFirstComp` exactness under `IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)`.** -/
theorem testProblemX1_eq_lseFirstComp_of_isUnit (A : Matrix m n ℝ) {C : Matrix p n ℝ}
    {B : Matrix n t ℝ}
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (hBG : IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)) (w₁ : EuclideanSpace ℝ n)
    {z₁ : EuclideanSpace ℝ p} (hz₁ : z₁ ∈ (LinearMap.range C.toEuclideanLin)ᗮ) :
    let x₁ := testProblemX1 A C B w₁
    x₁ = lseFirstComp A C (testProblemD C x₁ z₁) := by
  intro x₁; rw [lseFirstComp_def]
  exact testProblemX1_eq_weightedPinv_of_isUnit A hB_range hBG w₁ hz₁

/-- **First-component `lseFirstComp` exactness.** -/
theorem testProblemX1_eq_lseFirstComp (A : Matrix m n ℝ) {C : Matrix p n ℝ} {B : Matrix n t ℝ}
    (hB_inj : Function.Injective B.toEuclideanLin)
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥)
    (w₁ : EuclideanSpace ℝ n) {z₁ : EuclideanSpace ℝ p}
    (hz₁ : z₁ ∈ (LinearMap.range C.toEuclideanLin)ᗮ) :
    let x₁ := testProblemX1 A C B w₁
    x₁ = lseFirstComp A C (testProblemD C x₁ z₁) := by
  intro x₁; rw [lseFirstComp_def]
  exact testProblemX1_eq_weightedPinv A hB_inj hB_range hker w₁ hz₁

end FirstComponentExactness

section SecondComponentExactness

/-- Every column of `Mᵀ` lies in `(LinearMap.ker M.toEuclideanLin)ᗮ`. -/
theorem col_transpose_mem_orthogonal_ker {m t : Type*} [Finite m] [Fintype t] [DecidableEq t]
    (M : Matrix m t ℝ) (i : m) :
    WithLp.toLp 2 (Mᵀ.col i) ∈ (LinearMap.ker M.toEuclideanLin)ᗮ := by
  classical
  have := Fintype.ofFinite m
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hcol : WithLp.toLp 2 (Mᵀ.col i) = Mᵀ.toEuclideanLin (EuclideanSpace.single i 1) := by
    ext j; simp [toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single, Matrix.col]
  rw [hcol, ← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right, LinearMap.mem_ker.mp hu, inner_zero_left]

private lemma starProjection_ker_residual_testProblemB_eq_zero {m n p t : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t] (A : Matrix m n ℝ)
    {C : Matrix p n ℝ} {B : Matrix n t ℝ}
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (x₂ : EuclideanSpace ℝ n) {z₂ : EuclideanSpace ℝ m}
    (hz₂ : z₂ ∈ (LinearMap.range (A * B).toEuclideanLin)ᗮ) :
    (LinearMap.ker C.toEuclideanLin).starProjection
        (Aᵀ.toEuclideanLin (A.toEuclideanLin x₂ - testProblemB A x₂ z₂)) = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro z hz
  obtain ⟨u, rfl⟩ := hB_range.symm ▸ hz
  have hdiff : A.toEuclideanLin x₂ - testProblemB A x₂ z₂ = -z₂ := by
    rw [testProblemB_def]; abel
  rw [hdiff, map_neg, inner_neg_right, neg_eq_zero, ← conjTranspose_eq_transpose_of_trivial,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  refine (Submodule.mem_orthogonal _ _).mp hz₂ _ ⟨u, ?_⟩
  rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

section NullSpaceRestrictedPinvExactness

variable {m n p t : Type*} [Fintype m] [DecidableEq m] [Fintype p] [Fintype n] [DecidableEq n]
  [Fintype t] [DecidableEq t]

/-- **Null-space restricted pseudoinverse exactness of `testProblemX2` for an orthonormal
null-space basis** (valid even when `ker A ⊓ ker C ≠ ⊥`). -/
theorem testProblemX2_eq_nullSpaceRestrictedPinv (A : Matrix m n ℝ) {C : Matrix p n ℝ}
    {B : Matrix n t ℝ} (hB_orth : Bᵀ * B = 1)
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    {w₂ : EuclideanSpace ℝ t} (hw₂ : w₂ ∈ (LinearMap.ker (A * B).toEuclideanLin)ᗮ)
    {z₂ : EuclideanSpace ℝ m} (hz₂ : z₂ ∈ (LinearMap.range (A * B).toEuclideanLin)ᗮ) :
    let x₂ := testProblemX2 B w₂
    x₂ = (nullSpaceRestrictedPinv A C).toEuclideanLin (testProblemB A x₂ z₂) := by
  intro x₂
  have hx₂_ker : x₂ ∈ LinearMap.ker C.toEuclideanLin :=
    hB_range ▸ ⟨w₂, (testProblemX2_def B w₂).symm⟩
  rw [eq_nullSpaceRestrictedPinv_iff_isNullSpaceLSSol_and_forall_norm_le,
    isNullSpaceLSSol_and_forall_norm_le_iff_starProjection A C (testProblemB A x₂ z₂) hx₂_ker]
  refine ⟨starProjection_ker_residual_testProblemB_eq_zero A hB_range x₂ hz₂, ?_⟩
  rw [Submodule.mem_orthogonal]
  rintro z ⟨hzA, hzC⟩
  obtain ⟨u, rfl⟩ := hB_range.symm ▸ hzC
  have hu_ker : u ∈ LinearMap.ker (A * B).toEuclideanLin := by
    rw [LinearMap.mem_ker, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    exact LinearMap.mem_ker.mp hzA
  dsimp [x₂]
  rw [testProblemX2_def, ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial, toEuclideanLin, ← LinearMap.comp_apply,
    ← toLpLin_mul_same, hB_orth, toLpLin_one, LinearMap.id_apply]
  exact (Submodule.mem_orthogonal _ _).mp hw₂ u hu_ker

/-- **Null-space restricted pseudoinverse exactness of `testProblemX2` under
`ker A ⊓ ker C = ⊥`.** -/
theorem testProblemX2_eq_nullSpaceRestrictedPinv_of_ker_inf_eq_bot (A : Matrix m n ℝ)
    {C : Matrix p n ℝ} {B : Matrix n t ℝ}
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥)
    (w₂ : EuclideanSpace ℝ t) {z₂ : EuclideanSpace ℝ m}
    (hz₂ : z₂ ∈ (LinearMap.range (A * B).toEuclideanLin)ᗮ) :
    let x₂ := testProblemX2 B w₂
    x₂ = (nullSpaceRestrictedPinv A C).toEuclideanLin (testProblemB A x₂ z₂) := by
  intro x₂
  have hx₂_ker : x₂ ∈ LinearMap.ker C.toEuclideanLin :=
    hB_range ▸ ⟨w₂, (testProblemX2_def B w₂).symm⟩
  rw [eq_nullSpaceRestrictedPinv_iff_isNullSpaceLSSol_and_forall_norm_le,
    isNullSpaceLSSol_and_forall_norm_le_iff_starProjection A C (testProblemB A x₂ z₂) hx₂_ker,
    hker, Submodule.bot_orthogonal_eq_top]
  exact ⟨starProjection_ker_residual_testProblemB_eq_zero A hB_range x₂ hz₂, Submodule.mem_top⟩

/-- **Null-space restricted pseudoinverse exactness of `testProblemX2` under
`IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)`.** -/
theorem testProblemX2_eq_nullSpaceRestrictedPinv_of_isUnit (A : Matrix m n ℝ) {C : Matrix p n ℝ}
    {B : Matrix n t ℝ}
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (hBG : IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)) (w₂ : EuclideanSpace ℝ t)
    {z₂ : EuclideanSpace ℝ m} (hz₂ : z₂ ∈ (LinearMap.range (A * B).toEuclideanLin)ᗮ) :
    let x₂ := testProblemX2 B w₂
    x₂ = (nullSpaceRestrictedPinv A C).toEuclideanLin (testProblemB A x₂ z₂) := by
  exact testProblemX2_eq_nullSpaceRestrictedPinv_of_ker_inf_eq_bot A hB_range
    ((isUnit_transpose_mul_jointGram_mul_iff A
      (injective_of_isUnit_transpose_mul_jointGram_mul hBG) hB_range).mp hBG) w₂ hz₂

/-- **Second-component `lseSecondComp` exactness for an orthonormal null-space basis.** -/
theorem testProblemX2_eq_lseSecondComp (A : Matrix m n ℝ) {C : Matrix p n ℝ} {B : Matrix n t ℝ}
    (hB_orth : Bᵀ * B = 1)
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    {w₂ : EuclideanSpace ℝ t} (hw₂ : w₂ ∈ (LinearMap.ker (A * B).toEuclideanLin)ᗮ)
    {z₂ : EuclideanSpace ℝ m} (hz₂ : z₂ ∈ (LinearMap.range (A * B).toEuclideanLin)ᗮ) :
    let x₂ := testProblemX2 B w₂
    x₂ = lseSecondComp A C (testProblemB A x₂ z₂) := by
  intro x₂; rw [← toEuclideanLin_nullSpaceRestrictedPinv_eq_lseSecondComp]
  exact testProblemX2_eq_nullSpaceRestrictedPinv A hB_orth hB_range hw₂ hz₂

/-- **Second-component `lseSecondComp` exactness under `ker A ⊓ ker C = ⊥`.** -/
theorem testProblemX2_eq_lseSecondComp_of_ker_inf_eq_bot (A : Matrix m n ℝ) {C : Matrix p n ℝ}
    {B : Matrix n t ℝ}
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥)
    (w₂ : EuclideanSpace ℝ t) {z₂ : EuclideanSpace ℝ m}
    (hz₂ : z₂ ∈ (LinearMap.range (A * B).toEuclideanLin)ᗮ) :
    let x₂ := testProblemX2 B w₂
    x₂ = lseSecondComp A C (testProblemB A x₂ z₂) := by
  intro x₂; rw [← toEuclideanLin_nullSpaceRestrictedPinv_eq_lseSecondComp]
  exact testProblemX2_eq_nullSpaceRestrictedPinv_of_ker_inf_eq_bot A hB_range hker w₂ hz₂

/-- **Second-component `lseSecondComp` exactness under `IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)`.** -/
theorem testProblemX2_eq_lseSecondComp_of_isUnit (A : Matrix m n ℝ) {C : Matrix p n ℝ}
    {B : Matrix n t ℝ}
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (hBG : IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)) (w₂ : EuclideanSpace ℝ t)
    {z₂ : EuclideanSpace ℝ m} (hz₂ : z₂ ∈ (LinearMap.range (A * B).toEuclideanLin)ᗮ) :
    let x₂ := testProblemX2 B w₂
    x₂ = lseSecondComp A C (testProblemB A x₂ z₂) := by
  intro x₂; rw [← toEuclideanLin_nullSpaceRestrictedPinv_eq_lseSecondComp]
  exact testProblemX2_eq_nullSpaceRestrictedPinv_of_isUnit A hB_range hBG w₂ hz₂

end NullSpaceRestrictedPinvExactness

/-- **Counterexample to `lseSecondComp` exactness for a non-orthonormal null-space basis when
`ker A ⊓ ker C ≠ ⊥`.** -/
theorem exists_testProblemX2_ne_lseSecondComp_of_not_orthonormal :
    ∃ (A C B : Matrix (Fin 2) (Fin 2) ℝ) (w₂ z₂ : EuclideanSpace ℝ (Fin 2)),
      Function.Injective B.toEuclideanLin ∧
      LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin ∧
      w₂ ∈ (LinearMap.ker (A * B).toEuclideanLin)ᗮ ∧
      z₂ ∈ (LinearMap.range (A * B).toEuclideanLin)ᗮ ∧
      testProblemX2 B w₂ ≠ lseSecondComp A C (testProblemB A (testProblemX2 B w₂) z₂) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := 0
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j ∨ (i = 1 ∧ j = 0) then (1 : ℝ) else 0
  let w₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let z₂ : EuclideanSpace ℝ (Fin 2) := 0
  have hAu (u : EuclideanSpace ℝ (Fin 2)) :
      (A.toEuclideanLin u) 0 = u 0 ∧ (A.toEuclideanLin u) 1 = 0 := by
    constructor <;> simp [A, toLpLin_apply, mulVec, dotProduct]
  have hBu (u : EuclideanSpace ℝ (Fin 2)) :
      (B.toEuclideanLin u) 0 = u 0 ∧ (B.toEuclideanLin u) 1 = u 0 + u 1 := by
    constructor <;> simp [B, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have hB_inj : Function.Injective B.toEuclideanLin := fun u v huv ↦ by
    have h0 : u 0 = v 0 := by
      simpa [(hBu u).1, (hBu v).1] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) huv
    have h01 : u 0 + u 1 = v 0 + v 1 := by
      simpa [(hBu u).2, (hBu v).2] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) huv
    ext j; fin_cases j
    · exact h0
    · simpa using (by linarith : u 1 = v 1)
  have hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin := by
    rw [show LinearMap.ker C.toEuclideanLin = ⊤ by simp [C], eq_top_iff]
    intro x _; refine ⟨WithLp.toLp 2 ![x 0, x 1 - x 0], ?_⟩
    ext j; fin_cases j
    · change (B.toEuclideanLin _) 0 = x 0; rw [(hBu _).1]; simp
    · change (B.toEuclideanLin _) 1 = x 1; rw [(hBu _).2]; simp
  have hAB : A * B = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
  have hw₂_orth : w₂ ∈ (LinearMap.ker (A * B).toEuclideanLin)ᗮ := by
    rw [hAB, Submodule.mem_orthogonal]; intro u hu
    have hu0 : u 0 = 0 := by
      simpa [(hAu u).1] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
        (LinearMap.mem_ker.mp hu)
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w₂, hu0]
  refine ⟨A, C, B, w₂, z₂, hB_inj, hB_range, hw₂_orth, Submodule.zero_mem _, fun heq ↦ ?_⟩
  have hmin := (eq_lseSecondComp_iff_isNullSpaceLSSol_and_forall_norm_le A C
    (testProblemB A (testProblemX2 B w₂) z₂) (testProblemX2 B w₂)).mp heq
  have hw₂_ns : IsNullSpaceLSSol A C (testProblemB A (testProblemX2 B w₂) z₂) w₂ := by
    rw [isNullSpaceLSSol_iff]
    have hAeq : A.toEuclideanLin w₂ = testProblemB A (testProblemX2 B w₂) z₂ := by
      rw [testProblemB_def, testProblemX2_def, show z₂ = 0 from rfl, add_zero]
      ext i; fin_cases i
      · change (A.toEuclideanLin w₂) 0 = (A.toEuclideanLin (B.toEuclideanLin w₂)) 0
        rw [(hAu w₂).1, (hAu _).1, (hBu w₂).1]
      · change (A.toEuclideanLin w₂) 1 = (A.toEuclideanLin (B.toEuclideanLin w₂)) 1
        rw [(hAu w₂).2, (hAu _).2]
    exact ⟨by simp [C], fun _ _ ↦ by rw [hAeq, sub_self, norm_zero]; exact norm_nonneg _⟩
  have hle := pow_le_pow_left₀ (norm_nonneg _) (hmin.2 w₂ hw₂_ns) 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two] at hle
  have hx₂0 : (testProblemX2 B w₂) 0 = 1 := by rw [testProblemX2_def, (hBu w₂).1]; simp [w₂]
  have hx₂1 : (testProblemX2 B w₂) 1 = 1 := by rw [testProblemX2_def, (hBu w₂).2]; simp [w₂]
  rw [hx₂0, hx₂1] at hle; simp [w₂] at hle; linarith

end SecondComponentExactness

section TotalSolutionExactness

private lemma testProblemSol_eq_lseMinNormSol_of_eq {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    {x₁ x₂ : EuclideanSpace ℝ n} {b : EuclideanSpace ℝ m} {d : EuclideanSpace ℝ p}
    (hx₁ : x₁ = lseFirstComp A C d) (hx₂ : x₂ = lseSecondComp A C b) :
    testProblemSol x₁ x₂ = lseMinNormSol A C b d := by
  rw [testProblemSol_def, lseMinNormSol_def, ← hx₁, ← hx₂]

section TotalSolEq

variable {m n p t : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]

/-- **Full LSE exactness of `testProblemSol` under `IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)`.** -/
theorem testProblemSol_eq_lseMinNormSol_of_isUnit (A : Matrix m n ℝ) {C : Matrix p n ℝ}
    {B : Matrix n t ℝ}
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (hBG : IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)) (w₁ : EuclideanSpace ℝ n)
    {z₁ : EuclideanSpace ℝ p} (hz₁ : z₁ ∈ (LinearMap.range C.toEuclideanLin)ᗮ)
    (w₂ : EuclideanSpace ℝ t) {z₂ : EuclideanSpace ℝ m}
    (hz₂ : z₂ ∈ (LinearMap.range (A * B).toEuclideanLin)ᗮ) :
    let x₁ := testProblemX1 A C B w₁; let d := testProblemD C x₁ z₁
    let x₂ := testProblemX2 B w₂; let b := testProblemB A x₂ z₂
    testProblemSol x₁ x₂ = lseMinNormSol A C b d := by
  exact testProblemSol_eq_lseMinNormSol_of_eq A C
    (testProblemX1_eq_lseFirstComp_of_isUnit A hB_range hBG w₁ hz₁)
    (testProblemX2_eq_lseSecondComp_of_isUnit A hB_range hBG w₂ hz₂)

/-- **Full LSE exactness (`lseMinNormSol` identification).** -/
theorem testProblemSol_eq_lseMinNormSol (A : Matrix m n ℝ) {C : Matrix p n ℝ} {B : Matrix n t ℝ}
    (hB_inj : Function.Injective B.toEuclideanLin)
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥)
    (w₁ : EuclideanSpace ℝ n) {z₁ : EuclideanSpace ℝ p}
    (hz₁ : z₁ ∈ (LinearMap.range C.toEuclideanLin)ᗮ) (w₂ : EuclideanSpace ℝ t)
    {z₂ : EuclideanSpace ℝ m} (hz₂ : z₂ ∈ (LinearMap.range (A * B).toEuclideanLin)ᗮ) :
    let x₁ := testProblemX1 A C B w₁; let d := testProblemD C x₁ z₁
    let x₂ := testProblemX2 B w₂; let b := testProblemB A x₂ z₂
    testProblemSol x₁ x₂ = lseMinNormSol A C b d := by
  exact testProblemSol_eq_lseMinNormSol_of_isUnit A hB_range
    ((isUnit_transpose_mul_jointGram_mul_iff A hB_inj hB_range).mpr hker) w₁ hz₁ w₂ hz₂

/-- **Full LSE exactness for an orthonormal null-space basis under
`IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)`.** -/
theorem testProblemSol_eq_lseMinNormSol_of_transpose_mul_self (A : Matrix m n ℝ) {C : Matrix p n ℝ}
    {B : Matrix n t ℝ} (hB_orth : Bᵀ * B = 1)
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (hBG : IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B)) (w₁ : EuclideanSpace ℝ n)
    {z₁ : EuclideanSpace ℝ p} (hz₁ : z₁ ∈ (LinearMap.range C.toEuclideanLin)ᗮ)
    {w₂ : EuclideanSpace ℝ t} (hw₂ : w₂ ∈ (LinearMap.ker (A * B).toEuclideanLin)ᗮ)
    {z₂ : EuclideanSpace ℝ m} (hz₂ : z₂ ∈ (LinearMap.range (A * B).toEuclideanLin)ᗮ) :
    let x₁ := testProblemX1 A C B w₁; let d := testProblemD C x₁ z₁
    let x₂ := testProblemX2 B w₂; let b := testProblemB A x₂ z₂
    testProblemSol x₁ x₂ = lseMinNormSol A C b d := by
  exact testProblemSol_eq_lseMinNormSol_of_eq A C
    (testProblemX1_eq_lseFirstComp_of_isUnit A hB_range hBG w₁ hz₁)
    (testProblemX2_eq_lseSecondComp A hB_orth hB_range hw₂ hz₂)

end TotalSolEq

/-- **Minimum 2-norm LSE optimality of `testProblemSol`.** -/
theorem testProblemSol_isLSESol_min_norm {m n p t : Type*} [Fintype m] [Fintype p]
    [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t] (A : Matrix m n ℝ) {C : Matrix p n ℝ}
    {B : Matrix n t ℝ} (hB_inj : Function.Injective B.toEuclideanLin)
    (hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥)
    (w₁ : EuclideanSpace ℝ n) {z₁ : EuclideanSpace ℝ p}
    (hz₁ : z₁ ∈ (LinearMap.range C.toEuclideanLin)ᗮ) (w₂ : EuclideanSpace ℝ t)
    {z₂ : EuclideanSpace ℝ m} (hz₂ : z₂ ∈ (LinearMap.range (A * B).toEuclideanLin)ᗮ) :
    let x₁ := testProblemX1 A C B w₁; let d := testProblemD C x₁ z₁
    let x₂ := testProblemX2 B w₂; let b := testProblemB A x₂ z₂
    IsLSESol A C b d (testProblemSol x₁ x₂) ∧
      ∀ y : EuclideanSpace ℝ n, IsLSESol A C b d y → ‖testProblemSol x₁ x₂‖ ≤ ‖y‖ := by
  classical
  intro x₁ d x₂ b
  exact (eq_lseMinNormSol_iff_isLSESol_and_forall_norm_le A C b d (testProblemSol x₁ x₂)).mp
    (testProblemSol_eq_lseMinNormSol A hB_inj hB_range hker w₁ hz₁ w₂ hz₂)

end TotalSolutionExactness

end Papers.arxiv_2501_01655

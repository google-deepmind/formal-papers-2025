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

public import PaperLib.NumericalAnalysis.LinearAlgebra.GeneralizedLeastSquares
public import Papers.arxiv_2501_01655.ClassicalElimination

/-!
# Generalized LSE Formulation and First Decomposed-Form Solution

This module formalizes the first half of Section 3 (`manuscript.tex` lines 291–379) of Haibo Li,
*"Krylov iterative methods for linear least squares problems with linear equality constraints"*
(`arXiv:2501.01655v1`), under standard Lean axioms, developing the generalized equality-constrained
least-squares formulation, its generalized linear least-squares (GLS) reduction, and the first
decomposed-form minimum 2-norm solution:

1. **Generalized LSE formulation (`Papers.arxiv_2501_01655.IsLSESol`)**: minimization of
   $\|A x - b\|_2$ over the Euclidean least-squares solution set
   $\mathcal{S} = \{x \in \mathbb{R}^n : \|C x - d\|_2 = \min\}$, unconditional solvability,
   specialization to generalized linear least squares at $b = 0$, and equivalence with
   `Papers.arxiv_2501_01655.IsStrictLSESol` whenever $d \in \mathrm{range}(C)$.
2. **Generalized linear least-squares structure (`Papers.arxiv_2501_01655.gls_solv_properties`,
   `Papers.arxiv_2501_01655.gramRangeOp_min_norm_iff_isGLSSol_min_norm`)**: bundled real
   characterization combining the normal-equation and joint-Gram orthogonality criterion, unique
   selection in $\mathrm{range}(K^{\mathsf{T}} K + L^{\mathsf{T}} L)$ via Eldén's weighted
   pseudoinverse $K_L^\dagger g$, and identification with the operator Moore–Penrose solution on
   `Matrix.GramRangeSpace K L`.
3. **First decomposed-form minimum-norm LSE solution (`Papers.arxiv_2501_01655.lseFirstComp`,
   `Papers.arxiv_2501_01655.lseSecondComp`, `Papers.arxiv_2501_01655.lseMinNormSol`)**:
   splitting $x^\dagger = x_1^\dagger + x_2^\dagger$ with $x_1^\dagger = C_A^\dagger d$ and
   $x_2^\dagger = (\mathcal{P}_{\mathcal{R}(G)} - C_A^\dagger C) A^\dagger b$ for
   $G = A^{\mathsf{T}} A + C^{\mathsf{T}} C$, shifted GLS reformulation via
   $\tilde{x} = x - A^\dagger b$, affine solution coset $x^\dagger + \ker(G)$, unique selection in
   $\mathrm{range}(G)$, Pythagorean norm identity, minimum Euclidean norm characterization, and a
   non-degenerate inconsistent-constraint `Fin 3` witness (`d ∉ range(C)`).

## Main declarations

- `Papers.arxiv_2501_01655.IsLSESol`,
  `Papers.arxiv_2501_01655.isLSESol_iff_isStrictLSESol_of_mem_range`.
- `Papers.arxiv_2501_01655.gls_solv_properties`,
  `Papers.arxiv_2501_01655.gramRangeOp_min_norm_iff_isGLSSol_min_norm`.
- `Papers.arxiv_2501_01655.lseFirstComp`,
  `Papers.arxiv_2501_01655.lseSecondComp`,
  `Papers.arxiv_2501_01655.lseMinNormSol`,
  `Papers.arxiv_2501_01655.isGLSSol_lseFirstComp`,
  `Papers.arxiv_2501_01655.eq_lseFirstComp_iff_isGLSSol_and_forall_norm_le`,
  `Papers.arxiv_2501_01655.val_moorePenroseInverse_gramRangeOp_eq_lseFirstComp`,
  `Papers.arxiv_2501_01655.isLSESol_iff_isGLSSol_sub_pinv`,
  `Papers.arxiv_2501_01655.isLSESol_iff_sub_mem_ker_jointGram`,
  `Papers.arxiv_2501_01655.isLSESol_lseMinNormSol`,
  `Papers.arxiv_2501_01655.setOf_isLSESol_eq`,
  `Papers.arxiv_2501_01655.mem_range_jointGram_and_isLSESol_iff`,
  `Papers.arxiv_2501_01655.existsUnique_mem_range_jointGram_isLSESol`,
  `Papers.arxiv_2501_01655.eq_lseMinNormSol_iff_isLSESol_and_forall_norm_le`,
  `Papers.arxiv_2501_01655.exists_inconsistent_isLSESol_fin_three`.

## Source correspondence

- `manuscript.tex` (`arXiv:2501.01655v1`), Section 3 (lines 291–379):
  - Eq. (3.1) (lines 293–297):
    `Papers.arxiv_2501_01655.IsLSESol`,
    `Papers.arxiv_2501_01655.isLSESol_def`,
    `Papers.arxiv_2501_01655.isLSESol_iff`,
    `Papers.arxiv_2501_01655.IsLSESol.isLeastSquaresSol`,
    `Papers.arxiv_2501_01655.IsLSESol.norm_sub_le`,
    `Papers.arxiv_2501_01655.isLSESol_zero_constraints`,
    `Papers.arxiv_2501_01655.isLSESol_zero_objective_rhs`,
    `Papers.arxiv_2501_01655.isLSESol_iff_isStrictLSESol_of_mem_range`.
  - Theorem 3.1, Eqs. (3.2)–(3.3) and Eq. (3.5) (lines 301–328):
    `Papers.arxiv_2501_01655.gls_solv_properties`,
    `Papers.arxiv_2501_01655.gramRangeOp_min_norm_iff_isGLSSol_min_norm`.
  - Theorem 3.2, Eqs. (3.6)–(3.7) and Eq. (3.10) (lines 332–379):
    `Papers.arxiv_2501_01655.lseFirstComp`,
    `Papers.arxiv_2501_01655.lseFirstComp_def`,
    `Papers.arxiv_2501_01655.lseFirstComp_zero_rhs`,
    `Papers.arxiv_2501_01655.isGLSSol_lseFirstComp`,
    `Papers.arxiv_2501_01655.eq_lseFirstComp_iff_isGLSSol_and_forall_norm_le`,
    `Papers.arxiv_2501_01655.val_moorePenroseInverse_gramRangeOp_eq_lseFirstComp`,
    `Papers.arxiv_2501_01655.lseFirstComp_mem_range_jointGram`,
    `Papers.arxiv_2501_01655.lseSecondComp`,
    `Papers.arxiv_2501_01655.lseSecondComp_def`,
    `Papers.arxiv_2501_01655.lseSecondComp_zero_rhs`,
    `Papers.arxiv_2501_01655.lseSecondComp_mem_range_jointGram`,
    `Papers.arxiv_2501_01655.isLSESol_iff_isGLSSol_sub_pinv`,
    `Papers.arxiv_2501_01655.lseMinNormSol`,
    `Papers.arxiv_2501_01655.lseMinNormSol_def`,
    `Papers.arxiv_2501_01655.lseMinNormSol_mem_range_jointGram`,
    `Papers.arxiv_2501_01655.isLSESol_iff_sub_mem_ker_jointGram`,
    `Papers.arxiv_2501_01655.isLSESol_lseMinNormSol`,
    `Papers.arxiv_2501_01655.setOf_isLSESol_eq`,
    `Papers.arxiv_2501_01655.mem_range_jointGram_and_isLSESol_iff`,
    `Papers.arxiv_2501_01655.existsUnique_mem_range_jointGram_isLSESol`,
    `Papers.arxiv_2501_01655.norm_sq_eq_norm_lseMinNormSol_sq_add_norm_sub_sq`,
    `Papers.arxiv_2501_01655.norm_lseMinNormSol_le_of_isLSESol`,
    `Papers.arxiv_2501_01655.eq_lseMinNormSol_iff_isLSESol_and_forall_norm_le`,
    `Papers.arxiv_2501_01655.exists_inconsistent_isLSESol_fin_three`.

## Formalization notes

- **Section 3 notation slip (`manuscript.tex` lines 312, 325)**: in Eq. (3.2), the
  right-hand side vector is $g \in \mathbb{R}^m$ (matching $x = K_L^\dagger g$ in part (2)),
  whereas Eqs. (3.3) and (3.5) print $b$ in place of $g$.
-/

public section

namespace Papers.arxiv_2501_01655

open Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. Generalized LSE Problem -/

section GeneralizedLSEDefs

variable {m n p : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]

/-- A vector `x : EuclideanSpace ℝ n` is a *generalized equality-constrained least-squares (LSE)
solution* for objective `(A, b)` and linear constraint `(C, d)` if `x` minimizes
`‖C.toEuclideanLin · - d‖` over `EuclideanSpace ℝ n` and minimizes `‖A.toEuclideanLin · - b‖`
among all least-squares minimizers of `(C, d)`. -/
def IsLSESol (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) : Prop :=
  C.IsLeastSquaresSol d x ∧
    ∀ y : EuclideanSpace ℝ n, C.IsLeastSquaresSol d y →
      ‖A.toEuclideanLin x - b‖ ≤ ‖A.toEuclideanLin y - b‖

/-- Definitional characterization of `IsLSESol`. -/
theorem isLSESol_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) :
    IsLSESol A C b d x ↔
      C.IsLeastSquaresSol d x ∧
        ∀ y : EuclideanSpace ℝ n, C.IsLeastSquaresSol d y →
          ‖A.toEuclideanLin x - b‖ ≤ ‖A.toEuclideanLin y - b‖ :=
  Iff.rfl

/-- Simplification characterization of `IsLSESol`. -/
@[simp, grind =]
theorem isLSESol_iff {A : Matrix m n ℝ} {C : Matrix p n ℝ} {b : EuclideanSpace ℝ m}
    {d : EuclideanSpace ℝ p} {x : EuclideanSpace ℝ n} :
    IsLSESol A C b d x ↔
      C.IsLeastSquaresSol d x ∧
        ∀ y : EuclideanSpace ℝ n, C.IsLeastSquaresSol d y →
          ‖A.toEuclideanLin x - b‖ ≤ ‖A.toEuclideanLin y - b‖ :=
  Iff.rfl

/-- Constraint least-squares projection from `IsLSESol`. -/
theorem IsLSESol.isLeastSquaresSol {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {d : EuclideanSpace ℝ p} {x : EuclideanSpace ℝ n}
    (hx : IsLSESol A C b d x) : C.IsLeastSquaresSol d x :=
  hx.1

/-- Objective residual bound from `IsLSESol` over constraint least-squares minimizers. -/
theorem IsLSESol.norm_sub_le {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {d : EuclideanSpace ℝ p} {x y : EuclideanSpace ℝ n}
    (hx : IsLSESol A C b d x) (hy : C.IsLeastSquaresSol d y) :
    ‖A.toEuclideanLin x - b‖ ≤ ‖A.toEuclideanLin y - b‖ :=
  hx.2 y hy

/-- With zero constraint matrix `C = 0`, `IsLSESol` reduces to unconstrained
`Matrix.IsLeastSquaresSol` for `(A, b)` regardless of `d`. -/
theorem isLSESol_zero_constraints (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) :
    IsLSESol A (0 : Matrix p n ℝ) b d x ↔ A.IsLeastSquaresSol b x := by
  simp

/-- At `b = 0`, `IsLSESol A C 0 d x` coincides with `C.IsGLSSol A d x`. -/
theorem isLSESol_zero_objective_rhs (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (d : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) :
    IsLSESol A C 0 d x ↔ C.IsGLSSol A d x := by
  simp [isGLSSol_iff]

/-- **Consistency equivalence between generalized and strict LSE formulations.** Whenever the
constraint system `C x = d` is consistent (`d ∈ LinearMap.range C.toEuclideanLin`),
`IsLSESol A C b d x` is equivalent to `IsStrictLSESol A C b d x`. -/
theorem isLSESol_iff_isStrictLSESol_of_mem_range {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {d : EuclideanSpace ℝ p}
    (hd : d ∈ LinearMap.range C.toEuclideanLin) {x : EuclideanSpace ℝ n} :
    IsLSESol A C b d x ↔ IsStrictLSESol A C b d x := by
  obtain ⟨x₀, hx₀⟩ := hd
  have hcons : ∀ y : EuclideanSpace ℝ n, C.IsLeastSquaresSol d y ↔ C.toEuclideanLin y = d :=
    fun y ↦ ⟨fun hy ↦ by
      have hle := isLeastSquaresSol_iff.mp hy x₀
      rw [hx₀, sub_self, norm_zero] at hle
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))),
      isLeastSquaresSol_of_toEuclideanLin_eq⟩
  rw [isLSESol_iff, isStrictLSESol_iff, hcons x]
  exact and_congr_right' (forall_congr' fun y ↦ imp_congr_left (hcons y))

end GeneralizedLSEDefs

/-! ### 2. Generalized Linear Least-Squares Properties -/

section GLSSolvProperties

private lemma jointGram_eq_transpose_mul_add {m n p : Type*} [Fintype m] [Fintype p]
    (K : Matrix m n ℝ) (L : Matrix p n ℝ) :
    K.jointGram L = Kᵀ * K + Lᵀ * L := by
  rw [jointGram_def, conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial]

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p]

/-- **Three-part structural theorem for generalized linear least squares.** For any
`K : Matrix m n ℝ`, `L : Matrix p n ℝ`, and `g : EuclideanSpace ℝ m`:
1. `x` solves `K.IsGLSSol L g x` if and only if `Kᵀ (K x - g) = 0` and
   `⟪x, (Kᵀ * K + Lᵀ * L) z⟫_ℝ = 0` for every `z ∈ ker K`;
2. `range (Kᵀ * K + Lᵀ * L)` contains a unique GLS solution, which equals
   `(K.weightedPinv L).toEuclideanLin g` and is simultaneously the unique minimum 2-norm GLS
   solution;
3. For `gramRangeOp K L : GramRangeSpace K L →ₗ[ℝ] EuclideanSpace ℝ m`, the ambient vector of
   `(gramRangeOp K L).moorePenroseInverse g` equals `(K.weightedPinv L).toEuclideanLin g` and
   uniquely minimizes the `GramRangeSpace K L` norm among least-squares minimizers of
   `‖gramRangeOp K L · - g‖`. -/
theorem gls_solv_properties (K : Matrix m n ℝ) (L : Matrix p n ℝ) (g : EuclideanSpace ℝ m) :
    (∀ x : EuclideanSpace ℝ n,
      K.IsGLSSol L g x ↔
        Kᵀ.toEuclideanLin (K.toEuclideanLin x - g) = 0 ∧
          ∀ z ∈ LinearMap.ker K.toEuclideanLin,
            ⟪x, (Kᵀ * K + Lᵀ * L).toEuclideanLin z⟫_ℝ = 0) ∧
    ((∃! x : EuclideanSpace ℝ n,
        x ∈ LinearMap.range (Kᵀ * K + Lᵀ * L).toEuclideanLin ∧ K.IsGLSSol L g x) ∧
      ∀ x : EuclideanSpace ℝ n,
        (x = (K.weightedPinv L).toEuclideanLin g ↔
          K.IsGLSSol L g x ∧ ∀ y : EuclideanSpace ℝ n, K.IsGLSSol L g y → ‖x‖ ≤ ‖y‖) ∧
        (x ∈ LinearMap.range (Kᵀ * K + Lᵀ * L).toEuclideanLin ∧ K.IsGLSSol L g x ↔
          x = (K.weightedPinv L).toEuclideanLin g)) ∧
    (((gramRangeOp K L).moorePenroseInverse g).val = (K.weightedPinv L).toEuclideanLin g ∧
      ∀ v : GramRangeSpace K L,
        v = (gramRangeOp K L).moorePenroseInverse g ↔
          (∀ w : GramRangeSpace K L, ‖gramRangeOp K L v - g‖ ≤ ‖gramRangeOp K L w - g‖) ∧
            ∀ w : GramRangeSpace K L,
              (∀ z : GramRangeSpace K L, ‖gramRangeOp K L w - g‖ ≤ ‖gramRangeOp K L z - g‖) →
                ‖v‖ ≤ ‖w‖) := by
  refine ⟨fun _ ↦ isGLSSol_iff_normal_and_jointGram_orthog_real, ⟨?_, fun x ↦ ⟨
    eq_weightedPinv_iff_isGLSSol_and_forall_norm_le, ?_⟩⟩,
    val_moorePenroseInverse_gramRangeOp K L g, eq_moorePenroseInverse_gramRangeOp_iff K L g⟩
  · rw [← jointGram_eq_transpose_mul_add]
    exact existsUnique_mem_range_jointGram_isGLSSol K L g
  · rw [← jointGram_eq_transpose_mul_add]
    exact mem_range_jointGram_and_isGLSSol_iff

end GLSSolvProperties

section GLSSolvMinNormEquiv

variable {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]

/-- Equivalence between minimum `GramRangeSpace K L`-norm least-squares optimality for
`gramRangeOp K L` and minimum Euclidean-norm GLS optimality of the underlying ambient vector
`v.val`. -/
theorem gramRangeOp_min_norm_iff_isGLSSol_min_norm (K : Matrix m n ℝ) (L : Matrix p n ℝ)
    (g : EuclideanSpace ℝ m) (v : GramRangeSpace K L) :
    ((∀ w : GramRangeSpace K L, ‖gramRangeOp K L v - g‖ ≤ ‖gramRangeOp K L w - g‖) ∧
      ∀ w : GramRangeSpace K L,
        (∀ z : GramRangeSpace K L, ‖gramRangeOp K L w - g‖ ≤ ‖gramRangeOp K L z - g‖) →
          ‖v‖ ≤ ‖w‖) ↔
      K.IsGLSSol L g v.val ∧ ∀ y : EuclideanSpace ℝ n, K.IsGLSSol L g y → ‖v.val‖ ≤ ‖y‖ := by
  classical
  rw [← eq_moorePenroseInverse_gramRangeOp_iff, ← eq_weightedPinv_iff_isGLSSol_and_forall_norm_le,
    ← val_moorePenroseInverse_gramRangeOp, GramRangeSpace.ext_iff]

end GLSSolvMinNormEquiv

/-! ### 3. First Decomposed-Form Solution of the LSE Problem -/

section LSEFirstCompDefs

variable {m n p : Type*} [Fintype m] [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]

/-- **First LSE solution component** `x₁† = (C.weightedPinv A).toEuclideanLin d` solving the
constraint-driven GLS subproblem `min ‖A x‖₂` subject to `‖C x - d‖₂ = min`. -/
noncomputable def lseFirstComp (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (d : EuclideanSpace ℝ p) : EuclideanSpace ℝ n :=
  (C.weightedPinv A).toEuclideanLin d

/-- Definitional formula for `lseFirstComp`. -/
theorem lseFirstComp_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (d : EuclideanSpace ℝ p) :
    lseFirstComp A C d = (C.weightedPinv A).toEuclideanLin d := by
  rfl

@[simp, grind =]
theorem lseFirstComp_zero_rhs (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    lseFirstComp A C 0 = 0 := by
  rw [lseFirstComp_def, map_zero]

/-- `lseFirstComp A C d` solves the generalized linear least-squares problem `C.IsGLSSol A d`. -/
theorem isGLSSol_lseFirstComp (A : Matrix m n ℝ) (C : Matrix p n ℝ) (d : EuclideanSpace ℝ p) :
    C.IsGLSSol A d (lseFirstComp A C d) := by
  rw [lseFirstComp_def]
  exact isGLSSol_weightedPinv C A d

/-- `lseFirstComp A C d` is the unique minimum 2-norm solution of `C.IsGLSSol A d`. -/
theorem eq_lseFirstComp_iff_isGLSSol_and_forall_norm_le (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (d : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) :
    x = lseFirstComp A C d ↔
      C.IsGLSSol A d x ∧ ∀ y : EuclideanSpace ℝ n, C.IsGLSSol A d y → ‖x‖ ≤ ‖y‖ := by
  rw [lseFirstComp_def, eq_weightedPinv_iff_isGLSSol_and_forall_norm_le]

/-- Operator Moore–Penrose realization of `lseFirstComp` on `GramRangeSpace C A`. -/
theorem val_moorePenroseInverse_gramRangeOp_eq_lseFirstComp (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (d : EuclideanSpace ℝ p) :
    ((gramRangeOp C A).moorePenroseInverse d).val = lseFirstComp A C d := by
  rw [lseFirstComp_def]
  exact val_moorePenroseInverse_gramRangeOp C A d

/-- `lseFirstComp A C d` belongs to `LinearMap.range (Aᵀ * A + Cᵀ * C).toEuclideanLin`. -/
theorem lseFirstComp_mem_range_jointGram (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (d : EuclideanSpace ℝ p) :
    lseFirstComp A C d ∈ LinearMap.range (Aᵀ * A + Cᵀ * C).toEuclideanLin := by
  have hmem : lseFirstComp A C d ∈ LinearMap.range (C.jointGram A).toEuclideanLin := by
    rw [lseFirstComp_def]
    exact range_toEuclideanLin_weightedPinv_le C A ⟨d, rfl⟩
  rwa [jointGram_comm, jointGram_eq_transpose_mul_add] at hmem

end LSEFirstCompDefs

section LSESecondCompDefs

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [Fintype n] [DecidableEq n]

/-- **Second LSE solution component**
`x₂† = (((Aᵀ * A + Cᵀ * C).rangeProj - C.weightedPinv A * C) * A.pinv).toEuclideanLin b`. -/
noncomputable def lseSecondComp (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  (((Aᵀ * A + Cᵀ * C).rangeProj - C.weightedPinv A * C) * A.pinv).toEuclideanLin b

/-- Definitional formula for `lseSecondComp`. -/
theorem lseSecondComp_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) :
    lseSecondComp A C b =
      (((Aᵀ * A + Cᵀ * C).rangeProj - C.weightedPinv A * C) * A.pinv).toEuclideanLin b := by
  rfl

@[simp, grind =]
theorem lseSecondComp_zero_rhs (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    lseSecondComp A C 0 = 0 := by
  rw [lseSecondComp_def, map_zero]

/-- `lseSecondComp A C b` belongs to `LinearMap.range (Aᵀ * A + Cᵀ * C).toEuclideanLin`. -/
theorem lseSecondComp_mem_range_jointGram (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) :
    lseSecondComp A C b ∈ LinearMap.range (Aᵀ * A + Cᵀ * C).toEuclideanLin := by
  set G := Aᵀ * A + Cᵀ * C
  have hG_eq : G = C.jointGram A := by rw [jointGram_comm, jointGram_eq_transpose_mul_add]
  have hfix : G.rangeProj * ((G.rangeProj - C.weightedPinv A * C) * A.pinv) =
      (G.rangeProj - C.weightedPinv A * C) * A.pinv := by
    have hW : G.rangeProj * C.weightedPinv A = C.weightedPinv A := by
      rw [hG_eq, rangeProj_jointGram_mul_weightedPinv]
    rw [← Matrix.mul_assoc, Matrix.mul_sub, rangeProj_mul_self, ← Matrix.mul_assoc G.rangeProj, hW]
  refine ⟨(G.pinv * ((G.rangeProj - C.weightedPinv A * C) * A.pinv)).toEuclideanLin b, ?_⟩
  rw [lseSecondComp_def, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    ← Matrix.mul_assoc, ← rangeProj_def, hfix]

/-- **Shifted GLS reformulation of the generalized LSE problem.** Setting `x_A = A⁺ b`, a vector
`x` solves `IsLSESol A C b d x` if and only if `x - x_A` solves the GLS problem
`C.IsGLSSol A (d - C x_A) (x - x_A)`. -/
theorem isLSESol_iff_isGLSSol_sub_pinv (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) :
    IsLSESol A C b d x ↔
      C.IsGLSSol A (d - C.toEuclideanLin (A.pinv.toEuclideanLin b))
        (x - A.pinv.toEuclideanLin b) := by
  set xA := A.pinv.toEuclideanLin b
  have hshift_ls : ∀ u : EuclideanSpace ℝ n,
      C.IsLeastSquaresSol d u ↔ C.IsLeastSquaresSol (d - C.toEuclideanLin xA) (u - xA) := by
    intro u
    rw [isLeastSquaresSol_iff, isLeastSquaresSol_iff]
    have hres : ∀ v : EuclideanSpace ℝ n,
        C.toEuclideanLin v - d =
          C.toEuclideanLin (v - xA) - (d - C.toEuclideanLin xA) := fun v ↦ by
      rw [map_sub]; abel
    refine ⟨fun hu z ↦ ?_, fun hu y ↦ ?_⟩
    · have h := hu (z + xA)
      rw [hres u, hres (z + xA), add_sub_cancel_right] at h
      exact h
    · rw [hres u, hres y]
      exact hu (y - xA)
  have hshift_obj : ∀ u v : EuclideanSpace ℝ n,
      ‖A.toEuclideanLin u - b‖ ≤ ‖A.toEuclideanLin v - b‖ ↔
        ‖A.toEuclideanLin (u - xA)‖ ≤ ‖A.toEuclideanLin (v - xA)‖ := by
    intro u v
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_toEuclideanLin_sub_sq_eq_pinv A b u,
      norm_toEuclideanLin_sub_sq_eq_pinv A b v, add_le_add_iff_right]
  rw [isLSESol_iff, isGLSSol_iff, hshift_ls x]
  refine and_congr_right' ⟨fun h z hz ↦ ?_, fun h y hy ↦ ?_⟩
  · have hy : C.IsLeastSquaresSol d (z + xA) := by
      rw [hshift_ls (z + xA), add_sub_cancel_right]; exact hz
    have hle := (hshift_obj x (z + xA)).mp (h (z + xA) hy)
    rwa [add_sub_cancel_right] at hle
  · exact (hshift_obj x y).mpr (h (y - xA) ((hshift_ls y).mp hy))

end LSESecondCompDefs

section LSEMinNormSolTheory

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype n] [DecidableEq n]

/-- **Decomposed-form minimum 2-norm LSE solution**
`x† = lseFirstComp A C d + lseSecondComp A C b`. -/
noncomputable def lseMinNormSol (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) : EuclideanSpace ℝ n :=
  lseFirstComp A C d + lseSecondComp A C b

/-- Definitional splitting of `lseMinNormSol` into `lseFirstComp` and `lseSecondComp`. -/
theorem lseMinNormSol_def (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) :
    lseMinNormSol A C b d = lseFirstComp A C d + lseSecondComp A C b := by
  rfl

/-- `lseMinNormSol A C b d` belongs to `LinearMap.range (Aᵀ * A + Cᵀ * C).toEuclideanLin`. -/
theorem lseMinNormSol_mem_range_jointGram (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) :
    lseMinNormSol A C b d ∈ LinearMap.range (Aᵀ * A + Cᵀ * C).toEuclideanLin :=
  Submodule.add_mem _ (lseFirstComp_mem_range_jointGram A C d)
    (lseSecondComp_mem_range_jointGram A C b)

/-- **Kernel characterization of generalized LSE solutions.** A vector `x` solves
`IsLSESol A C b d x` if and only if
`x - lseMinNormSol A C b d ∈ LinearMap.ker (Aᵀ * A + Cᵀ * C).toEuclideanLin`. -/
theorem isLSESol_iff_sub_mem_ker_jointGram {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {d : EuclideanSpace ℝ p} {x : EuclideanSpace ℝ n} :
    IsLSESol A C b d x ↔
      x - lseMinNormSol A C b d ∈ LinearMap.ker (Aᵀ * A + Cᵀ * C).toEuclideanLin := by
  set G := Aᵀ * A + Cᵀ * C
  have hG_CA : C.jointGram A = G := by rw [jointGram_comm, jointGram_eq_transpose_mul_add]
  have hG_AC : A.jointGram C = G := jointGram_eq_transpose_mul_add A C
  rw [isLSESol_iff_isGLSSol_sub_pinv, isGLSSol_iff_sub_mem_ker_jointGram, hG_CA]
  set w := A.pinv.toEuclideanLin b +
    (C.weightedPinv A).toEuclideanLin (d - C.toEuclideanLin (A.pinv.toEuclideanLin b))
  have hdiff_w : x - A.pinv.toEuclideanLin b -
      (C.weightedPinv A).toEuclideanLin (d - C.toEuclideanLin (A.pinv.toEuclideanLin b)) =
      x - w := by dsimp [w]; abel
  rw [hdiff_w]
  have hw_sub : w - lseMinNormSol A C b d =
      ((1 - G.rangeProj) * A.pinv).toEuclideanLin b := by
    dsimp [w]
    rw [lseMinNormSol_def, lseFirstComp_def, lseSecondComp_def, map_sub]
    simp only [Matrix.sub_mul, Matrix.one_mul, map_sub, LinearMap.sub_apply, toEuclideanLin,
      toLpLin_mul_same, LinearMap.comp_apply]
    abel
  have hw_ker : w - lseMinNormSol A C b d ∈ LinearMap.ker G.toEuclideanLin := by
    rw [hw_sub, LinearMap.mem_ker, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
    have hnull : 1 - G.rangeProj = G.nullSpaceProj := by
      rw [← hG_AC, (isHermitian_jointGram A C).nullSpaceProj_eq_one_sub_rangeProj]
    rw [hnull, ← Matrix.mul_assoc, mul_nullSpaceProj_eq_zero, Matrix.zero_mul, map_zero,
      LinearMap.zero_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hsum := Submodule.add_mem _ hx hw_ker
    rwa [sub_add_sub_cancel] at hsum
  · have hsub := Submodule.sub_mem _ hx hw_ker
    rwa [sub_sub_sub_cancel_right] at hsub

/-- `lseMinNormSol A C b d` solves the generalized LSE problem `IsLSESol A C b d`. -/
theorem isLSESol_lseMinNormSol (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) :
    IsLSESol A C b d (lseMinNormSol A C b d) := by
  rw [isLSESol_iff_sub_mem_ker_jointGram, sub_self]
  exact Submodule.zero_mem _

/-- **Affine solution-set structure of the generalized LSE problem.** The set of all solutions of
`IsLSESol A C b d` equals the affine coset `lseMinNormSol A C b d + ker (Aᵀ * A + Cᵀ * C)`. -/
theorem setOf_isLSESol_eq (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) :
    {x | IsLSESol A C b d x} =
      (fun z ↦ lseMinNormSol A C b d + z) ''
        (LinearMap.ker (Aᵀ * A + Cᵀ * C).toEuclideanLin : Set (EuclideanSpace ℝ n)) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, isLSESol_iff_sub_mem_ker_jointGram]
  refine ⟨fun hx ↦ ⟨x - lseMinNormSol A C b d, hx, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  rwa [add_sub_cancel_left]

/-- `lseMinNormSol A C b d` is the unique solution of `IsLSESol A C b d` lying in
`LinearMap.range (Aᵀ * A + Cᵀ * C).toEuclideanLin`. -/
theorem mem_range_jointGram_and_isLSESol_iff {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {d : EuclideanSpace ℝ p} {x : EuclideanSpace ℝ n} :
    x ∈ LinearMap.range (Aᵀ * A + Cᵀ * C).toEuclideanLin ∧ IsLSESol A C b d x ↔
      x = lseMinNormSol A C b d := by
  set G := Aᵀ * A + Cᵀ * C
  have hG : A.jointGram C = G := jointGram_eq_transpose_mul_add A C
  have hx₀_range : lseMinNormSol A C b d ∈ LinearMap.range G.toEuclideanLin :=
    lseMinNormSol_mem_range_jointGram A C b d
  refine ⟨fun ⟨hrange, hlse⟩ ↦ ?_, ?_⟩
  · have hsub_orth : x - lseMinNormSol A C b d ∈ (LinearMap.ker G.toEuclideanLin)ᗮ := by
      rw [← hG, ker_toEuclideanLin_jointGram, ← range_toEuclideanLin_jointGram, hG]
      exact Submodule.sub_mem _ hrange hx₀_range
    have hsub_ker : x - lseMinNormSol A C b d ∈ LinearMap.ker G.toEuclideanLin :=
      isLSESol_iff_sub_mem_ker_jointGram.mp hlse
    have hbot : x - lseMinNormSol A C b d ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ n)) := by
      rw [← Submodule.inf_orthogonal_eq_bot (LinearMap.ker G.toEuclideanLin)]
      exact ⟨hsub_ker, hsub_orth⟩
    rw [Submodule.mem_bot] at hbot
    exact sub_eq_zero.mp hbot
  · rintro rfl
    exact ⟨hx₀_range, isLSESol_lseMinNormSol A C b d⟩

/-- **Pythagorean minimum-norm decomposition for generalized LSE solutions.** Every solution `x`
of `IsLSESol A C b d` satisfies
`‖x‖ ^ 2 = ‖lseMinNormSol A C b d‖ ^ 2 + ‖x - lseMinNormSol A C b d‖ ^ 2`. -/
theorem norm_sq_eq_norm_lseMinNormSol_sq_add_norm_sub_sq {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {d : EuclideanSpace ℝ p} {x : EuclideanSpace ℝ n}
    (hx : IsLSESol A C b d x) :
    ‖x‖ ^ 2 =
      ‖lseMinNormSol A C b d‖ ^ 2 + ‖x - lseMinNormSol A C b d‖ ^ 2 := by
  set x₀ := lseMinNormSol A C b d
  set G := Aᵀ * A + Cᵀ * C
  have hG : A.jointGram C = G := jointGram_eq_transpose_mul_add A C
  have hx₀_orth : x₀ ∈ (LinearMap.ker G.toEuclideanLin)ᗮ := by
    rw [← hG, ker_toEuclideanLin_jointGram, ← range_toEuclideanLin_jointGram, hG]
    exact lseMinNormSol_mem_range_jointGram A C b d
  have hd_ker : x - x₀ ∈ LinearMap.ker G.toEuclideanLin :=
    isLSESol_iff_sub_mem_ker_jointGram.mp hx
  have horth : ⟪x₀, x - x₀⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hx₀_orth (x - x₀) hd_ker
  conv_lhs => rw [(add_sub_cancel x₀ x).symm]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]

/-- `lseMinNormSol A C b d` has minimum Euclidean norm among all solutions of `IsLSESol A C b d`.
-/
theorem norm_lseMinNormSol_le_of_isLSESol {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {d : EuclideanSpace ℝ p} {x : EuclideanSpace ℝ n}
    (hx : IsLSESol A C b d x) :
    ‖lseMinNormSol A C b d‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_norm_lseMinNormSol_sq_add_norm_sub_sq hx]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Minimum 2-norm characterization of `lseMinNormSol`.** A vector `x` equals
`lseMinNormSol A C b d` if and only if `x` solves `IsLSESol A C b d` with minimal Euclidean norm.
-/
theorem eq_lseMinNormSol_iff_isLSESol_and_forall_norm_le (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) :
    x = lseMinNormSol A C b d ↔
      IsLSESol A C b d x ∧ ∀ y : EuclideanSpace ℝ n, IsLSESol A C b d y → ‖x‖ ≤ ‖y‖ := by
  refine ⟨?_, fun ⟨hx, hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨isLSESol_lseMinNormSol A C b d, fun _ hy ↦ norm_lseMinNormSol_le_of_isLSESol hy⟩
  · have hle : ‖x‖ ^ 2 ≤ ‖lseMinNormSol A C b d‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmin _ (isLSESol_lseMinNormSol A C b d)) 2
    have hsq := norm_sq_eq_norm_lseMinNormSol_sq_add_norm_sub_sq hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith [sq_nonneg ‖x - lseMinNormSol A C b d‖])))

end LSEMinNormSolTheory

section LSEExistsUniqueRange

variable {m n p : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]

/-- **Existence and uniqueness of a generalized LSE solution in `range (Aᵀ * A + Cᵀ * C)`.** -/
theorem existsUnique_mem_range_jointGram_isLSESol (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) :
    ∃! x : EuclideanSpace ℝ n,
      x ∈ LinearMap.range (Aᵀ * A + Cᵀ * C).toEuclideanLin ∧ IsLSESol A C b d x := by
  classical
  exact ⟨lseMinNormSol A C b d, mem_range_jointGram_and_isLSESol_iff.mpr rfl,
    fun _ hx ↦ mem_range_jointGram_and_isLSESol_iff.mp hx⟩

end LSEExistsUniqueRange

/-! ### 4. Non-Degenerate Inconsistent-Constraint `Fin 3` Witness -/

section ConcreteInconsistentWitness

/-- **Non-degenerate inconsistent-constraint `Fin 3` LSE witness (`m = Fin 2, n = Fin 3,
p = Fin 2`).** Exhibits `A, C, b, d` for which `d ∉ LinearMap.range C.toEuclideanLin` (so no strict
solution `C x = d` exists), yet `IsLSESol A C b d` admits a unique solution `lseMinNormSol A C b d`
with both components `lseFirstComp A C d ≠ 0` and `lseSecondComp A C b ≠ 0` (and
`lseFirstComp A C d ≠ C.pinv.toEuclideanLin d`). -/
theorem exists_inconsistent_isLSESol_fin_three :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (C : Matrix (Fin 2) (Fin 3) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (d : EuclideanSpace ℝ (Fin 2)),
      A ≠ 0 ∧ C ≠ 0 ∧
      d ∉ LinearMap.range C.toEuclideanLin ∧
      (¬ ∃ x, IsStrictLSESol A C b d x) ∧
      lseFirstComp A C d ≠ 0 ∧
      lseSecondComp A C b ≠ 0 ∧
      lseFirstComp A C d ≠ C.pinv.toEuclideanLin d ∧
      (∃! x, IsLSESol A C b d x) ∧
      IsLSESol A C b d (lseMinNormSol A C b d) := by
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then (1 : ℝ) else 0
  let C : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ (j = 0 ∨ j = 1) then (1 : ℝ) else 0
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3]
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 2, 0]
  let x₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 3]
  have hCy : ∀ y : EuclideanSpace ℝ (Fin 3),
      (C.toEuclideanLin y) 0 = y 0 + y 1 ∧ (C.toEuclideanLin y) 1 = 0 := fun y ↦ by
    constructor <;> simp [C, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_three]
  have hAy : ∀ y : EuclideanSpace ℝ (Fin 3),
      (A.toEuclideanLin y) 0 = y 0 ∧ (A.toEuclideanLin y) 1 = y 2 := fun y ↦ by
    constructor <;> simp [A, toLpLin_apply, mulVec, dotProduct]
  have hd_not_range : d ∉ LinearMap.range C.toEuclideanLin := by
    rintro ⟨y, hy⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hy
    rw [(hCy y).2] at h1
    simp [d] at h1
  have hCls_iff : ∀ y : EuclideanSpace ℝ (Fin 3),
      C.IsLeastSquaresSol d y ↔ y 0 + y 1 = 2 := by
    intro y
    have hnorm_sq : ∀ z : EuclideanSpace ℝ (Fin 3),
        ‖C.toEuclideanLin z - d‖ ^ 2 = (z 0 + z 1 - 2) ^ 2 + 1 := fun z ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, (hCy z).1, (hCy z).2, d, Real.norm_eq_abs, sq_abs]
      norm_num
    rw [isLeastSquaresSol_iff]
    refine ⟨fun hy ↦ ?_, fun hy z ↦ ?_⟩
    · have hle := pow_le_pow_left₀ (norm_nonneg _) (hy x₁) 2
      rw [hnorm_sq y, hnorm_sq x₁] at hle
      have hx₁_sum : x₁ 0 + x₁ 1 - 2 = 0 := by simp [x₁]
      rw [hx₁_sum] at hle
      have hsq0 : (y 0 + y 1 - 2) ^ 2 ≤ 0 := by linarith
      linarith [sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))]
    · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hnorm_sq y, hnorm_sq z, hy]
      linarith [sq_nonneg (z 0 + z 1 - 2)]
  have hx₁_eq : x₁ = lseFirstComp A C d := by
    rw [eq_lseFirstComp_iff_isGLSSol_and_forall_norm_le, isGLSSol_iff]
    have hx₁_ls : C.IsLeastSquaresSol d x₁ := (hCls_iff x₁).mpr (by simp [x₁])
    have hAx₁ : A.toEuclideanLin x₁ = 0 := by
      refine (WithLp.ofLp_injective 2) (funext fun i ↦ ?_)
      fin_cases i
      · change (A.toEuclideanLin x₁) 0 = 0; rw [(hAy x₁).1]; simp [x₁]
      · change (A.toEuclideanLin x₁) 1 = 0; rw [(hAy x₁).2]; simp [x₁]
    refine ⟨⟨hx₁_ls, fun y _ ↦ by rw [hAx₁, norm_zero]; exact norm_nonneg _⟩, fun y hy ↦ ?_⟩
    rw [isGLSSol_iff] at hy
    have hy_sum : y 0 + y 1 = 2 := (hCls_iff y).mp hy.1
    have hy_A0 : A.toEuclideanLin y = 0 := by
      have hle := hy.2 x₁ hx₁_ls
      rw [hAx₁, norm_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hy0 : y 0 = 0 := by
      simpa [(hAy y).1] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hy_A0
    have hy2 : y 2 = 0 := by
      simpa [(hAy y).2] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hy_A0
    have hy_eq : y = x₁ := by
      ext j; fin_cases j <;> simp [x₁, hy0, hy2]; linarith
    rw [hy_eq]
  have hkerG_bot : LinearMap.ker (Aᵀ * A + Cᵀ * C).toEuclideanLin = ⊥ := by
    rw [← jointGram_eq_transpose_mul_add, ker_toEuclideanLin_jointGram, eq_bot_iff]
    intro z ⟨hzA, hzC⟩
    rw [Submodule.mem_bot]
    have hz0 : z 0 = 0 := by
      simpa [(hAy z).1] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (LinearMap.mem_ker.mp hzA)
    have hz2 : z 2 = 0 := by
      simpa [(hAy z).2] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (LinearMap.mem_ker.mp hzA)
    have hz01 : z 0 + z 1 = 0 := by
      simpa [(hCy z).1] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (LinearMap.mem_ker.mp hzC)
    ext j; fin_cases j <;> simp <;> linarith
  have hAsum : A.toEuclideanLin (x₁ + x₂) = b := by
    refine (WithLp.ofLp_injective 2) (funext fun i ↦ ?_)
    fin_cases i
    · change (A.toEuclideanLin (x₁ + x₂)) 0 = b 0; rw [(hAy (x₁ + x₂)).1]; simp [x₁, x₂, b]
    · change (A.toEuclideanLin (x₁ + x₂)) 1 = b 1; rw [(hAy (x₁ + x₂)).2]; simp [x₁, x₂, b]
  have hsol_sum : IsLSESol A C b d (x₁ + x₂) :=
    ⟨(hCls_iff (x₁ + x₂)).mpr (by simp [x₁, x₂]),
      fun y _ ↦ by rw [hAsum, sub_self, norm_zero]; exact norm_nonneg _⟩
  have hx₂_eq : x₂ = lseSecondComp A C b := by
    have hmem := isLSESol_iff_sub_mem_ker_jointGram.mp hsol_sum
    rw [hkerG_bot, Submodule.mem_bot] at hmem
    have hsum_eq := sub_eq_zero.mp hmem
    rw [lseMinNormSol_def, ← hx₁_eq] at hsum_eq
    exact add_left_cancel hsum_eq
  have hx₁_ne_pinv : lseFirstComp A C d ≠ C.pinv.toEuclideanLin d := by
    rw [← hx₁_eq]
    intro heq
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    have hu_ls : C.IsLeastSquaresSol d u := (hCls_iff u).mpr (by simp [u]; norm_num)
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_pinv_toEuclideanLin_le hu_ls) 2
    rw [← heq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three] at hle
    simp [x₁, u] at hle
    linarith
  refine ⟨A, C, b, d,
    fun h ↦ by simpa [A] using congrArg (fun M ↦ M 0 0) h,
    fun h ↦ by simpa [C] using congrArg (fun M ↦ M 0 0) h,
    hd_not_range,
    fun hex ↦ hd_not_range ((exists_isStrictLSESol_iff A C b d).mp hex),
    by
      rw [← hx₁_eq]
      intro h
      simpa [x₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h,
    by
      rw [← hx₂_eq]
      intro h
      simpa [x₂] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h,
    hx₁_ne_pinv,
    ⟨lseMinNormSol A C b d, isLSESol_lseMinNormSol A C b d, fun y hy ↦ ?_⟩,
    isLSESol_lseMinNormSol A C b d⟩
  have hsub := isLSESol_iff_sub_mem_ker_jointGram.mp hy
  rw [hkerG_bot, Submodule.mem_bot] at hsub
  exact sub_eq_zero.mp hsub

end ConcreteInconsistentWitness

end Papers.arxiv_2501_01655

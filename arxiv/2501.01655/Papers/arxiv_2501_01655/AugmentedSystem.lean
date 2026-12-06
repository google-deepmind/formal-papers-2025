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

public import Papers.arxiv_2501_01655.ClassicalElimination
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Augmented KKT System for Equality-Constrained Linear Least Squares

This module formalizes Section 2.3 of Haibo Li, *"Krylov iterative methods for linear least
squares problems with linear equality constraints"* (`arXiv:2501.01655v1`), under standard Lean
axioms, developing the Lagrange multiplier formulation, symmetric $3 \times 3$ block augmented KKT
system, and concrete `Fin 3` benchmark witnesses for the classical LSE methods:

1. **Lagrangian and primal gradient stationarity (`Papers.arxiv_2501_01655.lseLagrangian`,
   `Papers.arxiv_2501_01655.hasGradientAt_lseLagrangian`,
   `Papers.arxiv_2501_01655.gradient_lseLagrangian_eq_zero_iff`)**: quadratic Lagrangian
   $f(x, \lambda) = \frac{1}{2}\|A x - b\|_2^2 + \langle \lambda, d - C x\rangle$ and Fréchet
   gradient stationarity $\nabla_x f(x, \lambda) = A^{\mathsf{T}} A x - A^{\mathsf{T}} b -
   C^{\mathsf{T}} \lambda = 0$.
2. **Symmetric $3 \times 3$ augmented KKT system (`Papers.arxiv_2501_01655.lseAugmentedMatrix`,
   `Papers.arxiv_2501_01655.isStrictLSESol_iff_exists_lseAugmentedMatrix`,
   `Papers.arxiv_2501_01655.isUnit_lseAugmentedMatrix_iff`)**: block symmetry, homogeneous
   kernel decoupling, unconditional KKT optimality equivalence for `IsStrictLSESol`, and sharp
   nonsingularity characterization under full column rank of
   $\begin{pmatrix} A \\ C \end{pmatrix}$ and full row rank of $C$.
3. **Non-degenerate `Fin 3` benchmark witnesses
   (`Papers.arxiv_2501_01655.exists_strictLSE_classical_methods_fin_three`,
   `Papers.arxiv_2501_01655.exists_not_isStrictLSESol_fin_three`)**: joint satisfiability of
   unique `IsStrictLSESol`, null-space substitution, direct elimination, and nonsingular symmetric
   `lseAugmentedMatrix` on a coupled $m = 2, n = 3, p = 1$ system, paired with a negative
   separation witness.

## Main declarations

- `Papers.arxiv_2501_01655.lseLagrangian`,
  `Papers.arxiv_2501_01655.lseLagrangian_add`,
  `Papers.arxiv_2501_01655.hasGradientAt_lseLagrangian`,
  `Papers.arxiv_2501_01655.gradient_lseLagrangian_eq_zero_iff`.
- `Papers.arxiv_2501_01655.lseAugmentedMatrix`,
  `Papers.arxiv_2501_01655.isSymm_lseAugmentedMatrix`,
  `Papers.arxiv_2501_01655.lseAugmentedMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2501_01655.isStrictLSESol_iff_kkt`,
  `Papers.arxiv_2501_01655.isStrictLSESol_iff_exists_lseAugmentedMatrix`,
  `Papers.arxiv_2501_01655.isStrictLSESol_iff_exists_mulVec_lseAugmentedMatrix`,
  `Papers.arxiv_2501_01655.isUnit_lseAugmentedMatrix_iff`.
- `Papers.arxiv_2501_01655.exists_strictLSE_classical_methods_fin_three`,
  `Papers.arxiv_2501_01655.exists_not_isStrictLSESol_fin_three`.

## Source correspondence

- `manuscript.tex` (`arXiv:2501.01655v1`), Section 2.3:
  - Eq. (2.8) (lines 265–287):
    `Papers.arxiv_2501_01655.lseLagrangian`,
    `Papers.arxiv_2501_01655.lseLagrangian_def`,
    `Papers.arxiv_2501_01655.lseLagrangian_add`,
    `Papers.arxiv_2501_01655.hasGradientAt_lseLagrangian`,
    `Papers.arxiv_2501_01655.gradient_lseLagrangian_eq_zero_iff`,
    `Papers.arxiv_2501_01655.lseAugmentedMatrix`,
    `Papers.arxiv_2501_01655.lseAugmentedMatrix_def`,
    `Papers.arxiv_2501_01655.isSymm_lseAugmentedMatrix`,
    `Papers.arxiv_2501_01655.lseAugmentedMatrix_mulVec`,
    `Papers.arxiv_2501_01655.lseAugmentedMatrix_mulVec_eq_iff`,
    `Papers.arxiv_2501_01655.lseAugmentedMatrix_mulVec_eq_zero_iff`,
    `Papers.arxiv_2501_01655.isStrictLSESol_iff_kkt`,
    `Papers.arxiv_2501_01655.isStrictLSESol_iff_exists_lseAugmentedMatrix`,
    `Papers.arxiv_2501_01655.isStrictLSESol_iff_exists_mulVec_lseAugmentedMatrix`,
    `Papers.arxiv_2501_01655.isUnit_lseAugmentedMatrix_iff`.

## Formalization notes

- **Section 2.3, lines 274–287**: the augmented system Eq. (2.8) uses $C^{\mathsf{T}}, C$ for the
  constraint blocks, with nonsingularity characterized by
  `Papers.arxiv_2501_01655.isUnit_lseAugmentedMatrix_iff`.
-/

public section

namespace Papers.arxiv_2501_01655

open Matrix InnerProductSpace Filter
open scoped Matrix Gradient InnerProductSpace Topology

/-! ### Section 2.3: Lagrangian and Symmetric 3 × 3 Augmented KKT System -/

section Lagrangian

variable {m n p : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]

/-- **Constrained LSE Lagrangian**
`f(x, lam) = (1 / 2) * ‖A x - b‖ ^ 2 + ⟪lam, d - C x⟫_ℝ` for the equality-constrained
least-squares problem. -/
noncomputable def lseLagrangian (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) (lam : EuclideanSpace ℝ p) : ℝ :=
  (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 + ⟪lam, d - C.toEuclideanLin x⟫_ℝ

/-- Definitional formula for `lseLagrangian`. -/
theorem lseLagrangian_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) (lam : EuclideanSpace ℝ p) :
    lseLagrangian A C b d x lam =
      (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 + ⟪lam, d - C.toEuclideanLin x⟫_ℝ := by
  rfl

@[simp, grind =]
theorem lseLagrangian_zero_multiplier (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) :
    lseLagrangian A C b d x 0 = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 := by
  rw [lseLagrangian_def]
  simp

/-- On the feasible set `C.toEuclideanLin x = d`, `lseLagrangian A C b d x lam` equals
`(1 / 2) * ‖A.toEuclideanLin x - b‖ ^ 2` independently of `lam`. -/
theorem lseLagrangian_of_constraint_eq (A : Matrix m n ℝ) {C : Matrix p n ℝ}
    (b : EuclideanSpace ℝ m) {d : EuclideanSpace ℝ p} {x : EuclideanSpace ℝ n}
    (hx : C.toEuclideanLin x = d) (lam : EuclideanSpace ℝ p) :
    lseLagrangian A C b d x lam = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 := by
  rw [lseLagrangian_def, hx]
  simp

omit [Fintype m] [Fintype p] [Fintype n] [DecidableEq n] in
private lemma inner_transpose_toEuclideanLin_left {k l : Type*} [Fintype k] [DecidableEq k]
    [Fintype l] [DecidableEq l] (M : Matrix k l ℝ) (u : EuclideanSpace ℝ k)
    (v : EuclideanSpace ℝ l) :
    ⟪Mᵀ.toEuclideanLin u, v⟫_ℝ = ⟪u, M.toEuclideanLin v⟫_ℝ := by
  have hMT : Mᵀ = Mᴴ := (conjTranspose_eq_transpose_of_trivial M).symm
  rw [hMT, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- **Exact quadratic expansion of `lseLagrangian` in `x`.** For every perturbation `v`,
`f(x + v, lam) = f(x, lam) + ⟪(Aᵀ * A) x - Aᵀ b - Cᵀ lam, v⟫_ℝ + (1 / 2) * ‖A v‖ ^ 2`. -/
theorem lseLagrangian_add [DecidableEq m] [DecidableEq p] (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) (x v : EuclideanSpace ℝ n)
    (lam : EuclideanSpace ℝ p) :
    lseLagrangian A C b d (x + v) lam =
      lseLagrangian A C b d x lam +
        ⟪(Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b - Cᵀ.toEuclideanLin lam, v⟫_ℝ +
        (1 / 2 : ℝ) * ‖A.toEuclideanLin v‖ ^ 2 := by
  have hsq : ‖A.toEuclideanLin (x + v) - b‖ ^ 2 =
      ‖A.toEuclideanLin x - b‖ ^ 2 +
        2 * ⟪A.toEuclideanLin x - b, A.toEuclideanLin v⟫_ℝ + ‖A.toEuclideanLin v‖ ^ 2 := by
    have hsplit : A.toEuclideanLin (x + v) - b =
        (A.toEuclideanLin x - b) + A.toEuclideanLin v := by
      rw [map_add]; abel
    rw [hsplit, norm_add_sq_real]
  have hlin : d - C.toEuclideanLin (x + v) = (d - C.toEuclideanLin x) - C.toEuclideanLin v := by
    rw [map_add]; abel
  have hgrad : ⟪(Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b - Cᵀ.toEuclideanLin lam, v⟫_ℝ =
      ⟪A.toEuclideanLin x - b, A.toEuclideanLin v⟫_ℝ - ⟪lam, C.toEuclideanLin v⟫_ℝ := by
    have hATA : (Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b =
        Aᵀ.toEuclideanLin (A.toEuclideanLin x - b) := by
      rw [map_sub]
      simp [toEuclideanLin, toLpLin_mul_same]
    rw [hATA, inner_sub_left, inner_transpose_toEuclideanLin_left,
      inner_transpose_toEuclideanLin_left]
  rw [lseLagrangian_def, lseLagrangian_def, hsq, hlin, inner_sub_right, hgrad]
  ring

/-- **Gradient of `lseLagrangian` with respect to `x`.** At every `(x, lam)`, the primal gradient
of `y ↦ lseLagrangian A C b d y lam` is
`(Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b - Cᵀ.toEuclideanLin lam`. -/
theorem hasGradientAt_lseLagrangian [DecidableEq m] [DecidableEq p] (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p)
    (x : EuclideanSpace ℝ n) (lam : EuclideanSpace ℝ p) :
    HasGradientAt (fun y ↦ lseLagrangian A C b d y lam)
      ((Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b - Cᵀ.toEuclideanLin lam) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  set g := (Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b - Cᵀ.toEuclideanLin lam
  let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m := A.toEuclideanLin.toContinuousLinearMap
  have hrem : (fun v ↦ lseLagrangian A C b d (x + v) lam - lseLagrangian A C b d x lam -
      toDual ℝ (EuclideanSpace ℝ n) g v) = fun v ↦ (1 / 2 : ℝ) * ‖T v‖ ^ 2 := by
    ext v
    have hexp := lseLagrangian_add A C b d x v lam
    have hdual : toDual ℝ (EuclideanSpace ℝ n) g v = ⟪g, v⟫_ℝ := toDual_apply_apply
    have hTv : T v = A.toEuclideanLin v := rfl
    rw [hdual, hTv]
    linarith
  rw [hrem]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun v : EuclideanSpace ℝ n ↦ ‖v‖ ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound ((1 / 2 : ℝ) * ‖T‖ ^ 2)
      (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg ‖v‖)]
    have hle : ‖T v‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖v‖ ^ 2 := by
      have h1 := T.le_opNorm v
      nlinarith [norm_nonneg (T v), norm_nonneg T, norm_nonneg v]
    nlinarith
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ n) hc] with v hv
    rw [mem_ball_zero_iff] at hv
    rw [Real.norm_of_nonneg (sq_nonneg ‖v‖), sq]
    exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg v)

/-- First-order stationarity characterization: `∇ (y ↦ lseLagrangian A C b d y lam) x = 0` holds
if and only if `(Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b - Cᵀ.toEuclideanLin lam = 0`. -/
theorem gradient_lseLagrangian_eq_zero_iff [DecidableEq m] [DecidableEq p] (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p)
    (x : EuclideanSpace ℝ n) (lam : EuclideanSpace ℝ p) :
    ∇ (fun y ↦ lseLagrangian A C b d y lam) x = 0 ↔
      (Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b - Cᵀ.toEuclideanLin lam = 0 := by
  rw [(hasGradientAt_lseLagrangian A C b d x lam).gradient]

end Lagrangian

section AugmentedSystem

/-- **Symmetric `3 × 3` block augmented KKT matrix**
`[[0, Aᵀ, Cᵀ], [A, 1, 0], [C, 0, 0]]` on `(n ⊕ m) ⊕ p` associated with the equality-constrained
least-squares problem. -/
def lseAugmentedMatrix {m n p : Type*} [DecidableEq m] (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) ℝ :=
  fromBlocks
    (fromBlocks (0 : Matrix n n ℝ) Aᵀ A (1 : Matrix m m ℝ))
    (fromRows Cᵀ (0 : Matrix m p ℝ))
    (fromCols C (0 : Matrix p m ℝ))
    (0 : Matrix p p ℝ)

/-- Definitional block expansion of `lseAugmentedMatrix`. -/
theorem lseAugmentedMatrix_def {m n p : Type*} [DecidableEq m] (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) :
    lseAugmentedMatrix A C =
      fromBlocks
        (fromBlocks (0 : Matrix n n ℝ) Aᵀ A (1 : Matrix m m ℝ))
        (fromRows Cᵀ (0 : Matrix m p ℝ))
        (fromCols C (0 : Matrix p m ℝ))
        (0 : Matrix p p ℝ) := by
  rfl

@[simp, grind =]
theorem transpose_lseAugmentedMatrix {m n p : Type*} [DecidableEq m] (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) :
    (lseAugmentedMatrix A C)ᵀ = lseAugmentedMatrix A C := by
  rw [lseAugmentedMatrix_def]
  simp [fromBlocks_transpose, transpose_fromRows, transpose_fromCols]

/-- `lseAugmentedMatrix A C` is symmetric. -/
theorem isSymm_lseAugmentedMatrix {m n p : Type*} [DecidableEq m] (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) :
    (lseAugmentedMatrix A C).IsSymm :=
  transpose_lseAugmentedMatrix A C

@[simp, grind =]
theorem lseAugmentedMatrix_mulVec {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Fintype p] (A : Matrix m n ℝ) (C : Matrix p n ℝ) (x : n → ℝ) (r : m → ℝ) (lam : p → ℝ) :
    lseAugmentedMatrix A C *ᵥ Sum.elim (Sum.elim x r) lam =
      Sum.elim (Sum.elim (Aᵀ *ᵥ r + Cᵀ *ᵥ lam) (A *ᵥ x + r)) (C *ᵥ x) := by
  ext ((i | j) | k) <;> simp [lseAugmentedMatrix_def, fromBlocks_mulVec]

/-- Block-row splitting of the `3 × 3` augmented linear system
`lseAugmentedMatrix A C *ᵥ (x, r, lam) = (0, b, d)`. -/
theorem lseAugmentedMatrix_mulVec_eq_iff {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Fintype p] (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : m → ℝ) (d : p → ℝ)
    (x : n → ℝ) (r : m → ℝ) (lam : p → ℝ) :
    lseAugmentedMatrix A C *ᵥ Sum.elim (Sum.elim x r) lam =
      Sum.elim (Sum.elim (0 : n → ℝ) b) d ↔
      Aᵀ *ᵥ r + Cᵀ *ᵥ lam = 0 ∧ A *ᵥ x + r = b ∧ C *ᵥ x = d := by
  rw [lseAugmentedMatrix_mulVec]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h₁, h₂, h₃⟩ ↦ by rw [h₁, h₂, h₃]⟩
  · ext i; simpa using congrFun h (Sum.inl (Sum.inl i))
  · ext j; simpa using congrFun h (Sum.inl (Sum.inr j))
  · ext k; simpa using congrFun h (Sum.inr k)

/-- **Homogeneous kernel decoupling of `lseAugmentedMatrix`.** A triple `(x, r, lam)` lies in
the null space of `lseAugmentedMatrix A C` if and only if `A *ᵥ x = 0`, `C *ᵥ x = 0`, `r = 0`, and
`Cᵀ *ᵥ lam = 0`. -/
theorem lseAugmentedMatrix_mulVec_eq_zero_iff {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [Fintype n] (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (x : n → ℝ) (r : m → ℝ) (lam : p → ℝ) :
    lseAugmentedMatrix A C *ᵥ Sum.elim (Sum.elim x r) lam = 0 ↔
      A *ᵥ x = 0 ∧ C *ᵥ x = 0 ∧ r = 0 ∧ Cᵀ *ᵥ lam = 0 := by
  classical
  have hzero :
      (0 : (n ⊕ m) ⊕ p → ℝ) = Sum.elim (Sum.elim (0 : n → ℝ) (0 : m → ℝ)) (0 : p → ℝ) := by
    ext ((_ | _) | _) <;> rfl
  rw [hzero, lseAugmentedMatrix_mulVec_eq_iff]
  refine ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ?_, fun ⟨hAx, hCx, hr, hClam⟩ ↦ ?_⟩
  · let x' : EuclideanSpace ℝ n := WithLp.toLp 2 x
    let r' : EuclideanSpace ℝ m := WithLp.toLp 2 r
    let lam' : EuclideanSpace ℝ p := WithLp.toLp 2 lam
    have h₁' : Aᵀ.toEuclideanLin r' + Cᵀ.toEuclideanLin lam' = 0 :=
      (WithLp.ofLp_injective 2) h₁
    have hr' : r' = -A.toEuclideanLin x' := by
      apply (WithLp.ofLp_injective 2)
      exact eq_neg_of_add_eq_zero_right h₂
    have hCx' : C.toEuclideanLin x' = 0 := (WithLp.ofLp_injective 2) h₃
    have hinner : ⟪Aᵀ.toEuclideanLin r' + Cᵀ.toEuclideanLin lam', x'⟫_ℝ = 0 := by
      rw [h₁', inner_zero_left]
    rw [inner_add_left, inner_transpose_toEuclideanLin_left,
      inner_transpose_toEuclideanLin_left, hCx', inner_zero_right, add_zero, hr',
      inner_neg_left, real_inner_self_eq_norm_sq] at hinner
    have hAx0 : A.toEuclideanLin x' = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (neg_eq_zero.mp hinner))
    have hAx : A *ᵥ x = 0 := congrArg WithLp.ofLp hAx0
    have hr0 : r = 0 := by
      have h := h₂
      rwa [hAx, zero_add] at h
    have hClam : Cᵀ *ᵥ lam = 0 := by
      rwa [hr0, mulVec_zero, zero_add] at h₁
    exact ⟨hAx, h₃, hr0, hClam⟩
  · simp [hAx, hCx, hr, hClam]

end AugmentedSystem

section AugmentedOptimalityAndRank

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype n] [DecidableEq n]

/-- **KKT optimality characterization of strict LSE solutions.** A vector `x` solves
`IsStrictLSESol A C b d x` if and only if there exist `r : EuclideanSpace ℝ m` and
`lam : EuclideanSpace ℝ p` such that `Aᵀ r + Cᵀ lam = 0`, `A x + r = b`, and `C x = d`. -/
theorem isStrictLSESol_iff_kkt (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) :
    IsStrictLSESol A C b d x ↔
      ∃ (r : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ p),
        Aᵀ.toEuclideanLin r + Cᵀ.toEuclideanLin lam = 0 ∧
          A.toEuclideanLin x + r = b ∧ C.toEuclideanLin x = d := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · set r := b - A.toEuclideanLin x
    have h0ls : (A * C.nullSpaceProj).IsLeastSquaresSol r 0 := by
      have hx0 : x + C.nullSpaceProj.toEuclideanLin 0 = x := by simp
      have hiff := isStrictLSESol_add_iff_isLeastSquaresSol A b hx.constraint_eq
        (range_toEuclideanLin_nullSpaceProj C) 0
      rw [hx0] at hiff
      exact hiff.mp hx
    have hnorm_eq := (isLeastSquaresSol_iff_normal_eq.mp h0ls).symm
    rw [map_zero, conjTranspose_mul, conjTranspose_nullSpaceProj,
      conjTranspose_eq_transpose_of_trivial A, toEuclideanLin, toLpLin_mul_same,
      LinearMap.comp_apply] at hnorm_eq
    have hPC : C.pinv * C = Cᵀ * (C.pinv)ᵀ := by
      calc C.pinv * C = (C.pinv * C)ᴴ := (isHermitian_pinv_mul C).eq.symm
        _ = (C.pinv * C)ᵀ := conjTranspose_eq_transpose_of_trivial _
        _ = Cᵀ * (C.pinv)ᵀ := transpose_mul C.pinv C
    have hw : (Cᵀ * (C.pinv)ᵀ).toEuclideanLin (Aᵀ.toEuclideanLin r) = Aᵀ.toEuclideanLin r := by
      rw [← hPC]
      have hid := congrArg (fun M : Matrix n n ℝ ↦ M.toEuclideanLin (Aᵀ.toEuclideanLin r))
        (pinv_mul_add_nullSpaceProj C)
      rw [map_add, LinearMap.add_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply] at hid
      change (C.pinv * C).toEuclideanLin (Aᵀ.toEuclideanLin r) +
        C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin r) = Aᵀ.toEuclideanLin r at hid
      rw [hnorm_eq, add_zero] at hid
      exact hid
    set lam := -(C.pinv)ᵀ.toEuclideanLin (Aᵀ.toEuclideanLin r)
    refine ⟨r, lam, ?_, by simp [r], hx.constraint_eq⟩
    have hClam : Cᵀ.toEuclideanLin lam = -Aᵀ.toEuclideanLin r := by
      simp only [lam, map_neg]
      rw [neg_inj]
      simpa [toEuclideanLin, toLpLin_mul_same] using hw
    rw [hClam, add_neg_cancel]
  · rintro ⟨r, lam, hkkt, hr, hCx⟩
    rw [isStrictLSESol_iff]
    refine ⟨hCx, fun y hy ↦ ?_⟩
    have hr_eq : r = b - A.toEuclideanLin x := eq_sub_of_add_eq' hr
    have hgrad0 :
        (Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b - Cᵀ.toEuclideanLin lam = 0 := by
      have hATA : (Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b = -Aᵀ.toEuclideanLin r := by
        rw [hr_eq, map_sub]
        simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
        abel
      rw [hATA, sub_eq_add_neg, ← neg_add, hkkt, neg_zero]
    have hexp := lseLagrangian_add A C b d x (y - x) lam
    rw [add_sub_cancel, lseLagrangian_of_constraint_eq A b hy lam,
      lseLagrangian_of_constraint_eq A b hCx lam, hgrad0, inner_zero_left, add_zero] at hexp
    have hle_sq : ‖A.toEuclideanLin x - b‖ ^ 2 ≤ ‖A.toEuclideanLin y - b‖ ^ 2 := by
      have hnn : 0 ≤ ‖A.toEuclideanLin (y - x)‖ ^ 2 := sq_nonneg _
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq

omit [DecidableEq p] in
/-- **Augmented `3 × 3` linear system characterization of strict LSE solutions** with explicit
residual `r = b - A.toEuclideanLin x`. -/
theorem isStrictLSESol_iff_exists_lseAugmentedMatrix (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) :
    IsStrictLSESol A C b d x ↔
      C.toEuclideanLin x = d ∧
        ∃ (r : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ p),
          r = b - A.toEuclideanLin x ∧
            lseAugmentedMatrix A C *ᵥ Sum.elim (Sum.elim x.ofLp r.ofLp) lam.ofLp =
              Sum.elim (Sum.elim (0 : n → ℝ) b.ofLp) d.ofLp := by
  classical
  rw [isStrictLSESol_iff_kkt]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, lam, h₁, h₂, h₃⟩
    refine ⟨h₃, r, lam, eq_sub_of_add_eq' h₂, ?_⟩
    rw [lseAugmentedMatrix_mulVec_eq_iff]
    exact ⟨congrArg WithLp.ofLp h₁, congrArg WithLp.ofLp h₂, congrArg WithLp.ofLp h₃⟩
  · rintro ⟨_, r, lam, _, haug⟩
    rw [lseAugmentedMatrix_mulVec_eq_iff] at haug
    rcases haug with ⟨h₁, h₂, h₃⟩
    exact ⟨r, lam, (WithLp.ofLp_injective 2) h₁, (WithLp.ofLp_injective 2) h₂,
      (WithLp.ofLp_injective 2) h₃⟩

omit [DecidableEq p] in
/-- **Unpacked augmented `3 × 3` linear system characterization**: `x` solves
`IsStrictLSESol A C b d` if and only if `(x, r, lam)` solves
`lseAugmentedMatrix A C *ᵥ (x, r, lam) = (0, b, d)` for some `(r, lam)`. -/
theorem isStrictLSESol_iff_exists_mulVec_lseAugmentedMatrix (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) :
    IsStrictLSESol A C b d x ↔
      ∃ (r : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ p),
        lseAugmentedMatrix A C *ᵥ Sum.elim (Sum.elim x.ofLp r.ofLp) lam.ofLp =
          Sum.elim (Sum.elim (0 : n → ℝ) b.ofLp) d.ofLp := by
  rw [isStrictLSESol_iff_exists_lseAugmentedMatrix]
  refine ⟨fun ⟨_, r, lam, _, haug⟩ ↦ ⟨r, lam, haug⟩, fun ⟨r, lam, haug⟩ ↦ ?_⟩
  have hsplit :=
    (lseAugmentedMatrix_mulVec_eq_iff A C b.ofLp d.ofLp x.ofLp r.ofLp lam.ofLp).mp haug
  have hr : A.toEuclideanLin x + r = b := (WithLp.ofLp_injective 2) hsplit.2.1
  exact ⟨(WithLp.ofLp_injective 2) hsplit.2.2, r, lam, eq_sub_of_add_eq' hr, haug⟩

omit [Fintype m] [DecidableEq m] in
private lemma injective_transpose_toEuclideanLin_iff_surjective (C : Matrix p n ℝ) :
    Function.Injective Cᵀ.toEuclideanLin ↔ Function.Surjective C.toEuclideanLin := by
  refine ⟨fun hinj d ↦ ?_, fun hsurj u v huv ↦ ?_⟩
  · refine ⟨C.pinv.toEuclideanLin d, ?_⟩
    have hzero_mat : Cᵀ * (C * C.pinv - 1) = 0 := by
      have hCC : (C * C.pinv)ᵀ = C * C.pinv := by
        rw [← conjTranspose_eq_transpose_of_trivial, (isHermitian_mul_pinv C).eq]
      apply transpose_injective
      rw [transpose_zero, transpose_mul, transpose_sub, transpose_one, transpose_transpose, hCC,
        Matrix.sub_mul, Matrix.one_mul, mul_pinv_mul_self, sub_self]
    have hv : Cᵀ.toEuclideanLin (C.toEuclideanLin (C.pinv.toEuclideanLin d) - d) = 0 := by
      have hrew : C.toEuclideanLin (C.pinv.toEuclideanLin d) - d =
          (C * C.pinv - 1).toEuclideanLin d := by
        rw [map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
          toLpLin_mul_same, LinearMap.comp_apply]
      rw [hrew, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hzero_mat, map_zero,
        LinearMap.zero_apply]
    exact sub_eq_zero.mp (hinj (hv.trans (map_zero _).symm))
  · have hdiff : Cᵀ.toEuclideanLin (u - v) = 0 := by rw [map_sub, huv, sub_self]
    obtain ⟨x, hx⟩ := hsurj (u - v)
    have hnorm : ⟪u - v, u - v⟫_ℝ = 0 := by
      calc ⟪u - v, u - v⟫_ℝ = ⟪u - v, C.toEuclideanLin x⟫_ℝ := by rw [hx]
        _ = ⟪Cᵀ.toEuclideanLin (u - v), x⟫_ℝ := (inner_transpose_toEuclideanLin_left C _ _).symm
        _ = 0 := by rw [hdiff, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm)

/-- **Sharp nonsingularity characterization of `lseAugmentedMatrix`.** The `(n + m + p)`
augmented KKT matrix `lseAugmentedMatrix A C` is nonsingular (`IsUnit`) if and only if
`(fromRows A C).toEuclideanLin` is injective (full column rank) and `C.toEuclideanLin` is
surjective (full row rank). -/
theorem isUnit_lseAugmentedMatrix_iff (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    IsUnit (lseAugmentedMatrix A C) ↔
      Function.Injective (fromRows A C).toEuclideanLin ∧
        Function.Surjective C.toEuclideanLin := by
  let N := (n ⊕ m) ⊕ p
  let M : Matrix N N ℝ := lseAugmentedMatrix A C
  have hisUnit_iff : IsUnit M ↔ ∀ v : N → ℝ, M *ᵥ v = 0 → v = 0 := by
    rw [← M.mulVec_injective_iff_isUnit]
    refine ⟨fun hinj v hv ↦ hinj (hv.trans (mulVec_zero M).symm), fun h v₁ v₂ hv ↦ ?_⟩
    exact sub_eq_zero.mp (h (v₁ - v₂) (by rw [mulVec_sub, hv, sub_self]))
  rw [hisUnit_iff, ← injective_transpose_toEuclideanLin_iff_surjective C]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hinjAC, hinjCT⟩ v hv ↦ ?_⟩
  · intro x₁ x₂ hx
    have hsub : (fromRows A C).toEuclideanLin (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
    have hker : x₁ - x₂ ∈ LinearMap.ker (fromRows A C).toEuclideanLin :=
      LinearMap.mem_ker.mpr hsub
    rw [ker_fromRows_toEuclideanLin] at hker
    have hAx : A *ᵥ (x₁ - x₂).ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hker.1)
    have hCx : C *ᵥ (x₁ - x₂).ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hker.2)
    have hv0 := h (Sum.elim (Sum.elim (x₁ - x₂).ofLp 0) 0)
      ((lseAugmentedMatrix_mulVec_eq_zero_iff A C _ 0 0).mpr ⟨hAx, hCx, rfl, mulVec_zero _⟩)
    have hx0 : (x₁ - x₂).ofLp = 0 := by
      ext i; simpa using congrFun hv0 (Sum.inl (Sum.inl i))
    exact sub_eq_zero.mp ((WithLp.ofLp_injective 2) hx0)
  · intro u₁ u₂ hu
    have hCT : Cᵀ *ᵥ (u₁ - u₂).ofLp = 0 := by
      have hsub : Cᵀ.toEuclideanLin (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
      exact congrArg WithLp.ofLp hsub
    have hv0 := h (Sum.elim (Sum.elim 0 0) (u₁ - u₂).ofLp)
      ((lseAugmentedMatrix_mulVec_eq_zero_iff A C 0 0 _).mpr
        ⟨mulVec_zero _, mulVec_zero _, rfl, hCT⟩)
    have hu0 : (u₁ - u₂).ofLp = 0 := by
      ext k; simpa using congrFun hv0 (Sum.inr k)
    exact sub_eq_zero.mp ((WithLp.ofLp_injective 2) hu0)
  · let x : n → ℝ := v ∘ Sum.inl ∘ Sum.inl
    let r : m → ℝ := v ∘ Sum.inl ∘ Sum.inr
    let lam : p → ℝ := v ∘ Sum.inr
    have hv_eq : v = Sum.elim (Sum.elim x r) lam := by
      ext ((i | j) | k) <;> rfl
    rw [hv_eq] at hv ⊢
    obtain ⟨hAx, hCx, hr0, hClam⟩ := (lseAugmentedMatrix_mulVec_eq_zero_iff A C x r lam).mp hv
    have hx_ker : WithLp.toLp 2 x ∈ LinearMap.ker (fromRows A C).toEuclideanLin := by
      rw [ker_fromRows_toEuclideanLin]
      exact ⟨LinearMap.mem_ker.mpr ((WithLp.ofLp_injective 2) hAx),
        LinearMap.mem_ker.mpr ((WithLp.ofLp_injective 2) hCx)⟩
    have hx0 : x = 0 :=
      congrArg WithLp.ofLp (hinjAC ((LinearMap.mem_ker.mp hx_ker).trans (map_zero _).symm))
    have hlam0 : lam = 0 := by
      have hCT0 : Cᵀ.toEuclideanLin (WithLp.toLp 2 lam) = 0 := (WithLp.ofLp_injective 2) hClam
      exact congrArg WithLp.ofLp (hinjCT (hCT0.trans (map_zero _).symm))
    rw [hx0, hr0, hlam0]
    ext ((_ | _) | _) <;> rfl

end AugmentedOptimalityAndRank

/-! ### Concrete Non-Degenerate `Fin 3` Benchmark Witnesses -/

section ConcreteWitnesses

/-- **Joint `Fin 3` benchmark witness (`m = 2, n = 3, p = 1`)** verifying simultaneous
satisfiability of unique `IsStrictLSESol`, null-space substitution (`Z : 3 × 2`), direct
elimination (`σ = finSumFinEquiv.symm : Fin 3 ≃ Fin 1 ⊕ Fin 2`), and nonsingular symmetric
`lseAugmentedMatrix`. -/
theorem exists_strictLSE_classical_methods_fin_three :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (C : Matrix (Fin 1) (Fin 3) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (d : EuclideanSpace ℝ (Fin 1))
      (x x₀ : EuclideanSpace ℝ (Fin 3)) (Z : Matrix (Fin 3) (Fin 2) ℝ)
      (y : EuclideanSpace ℝ (Fin 2))
      (A₁ : Matrix (Fin 2) (Fin 1) ℝ) (A₂ : Matrix (Fin 2) (Fin 2) ℝ)
      (C₁ : Matrix (Fin 1) (Fin 1) ℝ) (C₂ : Matrix (Fin 1) (Fin 2) ℝ),
      A ≠ 0 ∧ C ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧
      (∃! z, IsStrictLSESol A C b d z) ∧
      IsStrictLSESol A C b d x ∧
      C.toEuclideanLin x₀ = d ∧
      LinearMap.range Z.toEuclideanLin = LinearMap.ker C.toEuclideanLin ∧
      Function.Injective Z.toEuclideanLin ∧
      x = x₀ + Z.toEuclideanLin y ∧
      (A * Z).IsLeastSquaresSol (b - A.toEuclideanLin x₀) y ∧
      IsUnit C₁ ∧
      C * ((@finSumFinEquiv 1 2).symm.toPEquiv.toMatrix : Matrix (Fin 3) (Fin 1 ⊕ Fin 2) ℝ) =
        fromCols C₁ C₂ ∧
      A * ((@finSumFinEquiv 1 2).symm.toPEquiv.toMatrix : Matrix (Fin 3) (Fin 1 ⊕ Fin 2) ℝ) =
        fromCols A₁ A₂ ∧
      x = directElimVec (@finSumFinEquiv 1 2).symm C₁ C₂ d y ∧
      (directElimMatrix A₁ A₂ C₁ C₂).IsLeastSquaresSol
        (b - (A₁ * C₁⁻¹).toEuclideanLin d) y ∧
      (lseAugmentedMatrix A C).IsSymm ∧
      IsUnit (lseAugmentedMatrix A C) := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 1]]
  let C : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 1, 0]]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 3]
  let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 2]
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
  let Z : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![1, 0], ![0, 1]]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let A₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![1, 1]]
  let C₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
  have hCx : C.toEuclideanLin x = d := by
    ext i; fin_cases i
    simp [C, x, d, toLpLin_apply]
    norm_num
  have hAx : A.toEuclideanLin x = b := by
    ext i; fin_cases i <;>
      simp [A, x, b, toLpLin_apply]; norm_num
  have hx_sol : IsStrictLSESol A C b d x := by
    rw [isStrictLSESol_iff]
    refine ⟨hCx, fun z _ ↦ ?_⟩
    rw [hAx, sub_self, norm_zero]
    exact norm_nonneg _
  have hCx₀ : C.toEuclideanLin x₀ = d := by
    ext i; fin_cases i
    simp [C, x₀, d, toLpLin_apply]
  have hZ_range : LinearMap.range Z.toEuclideanLin = LinearMap.ker C.toEuclideanLin := by
    ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨u, rfl⟩
      ext i; fin_cases i
      simp [C, Z, toLpLin_apply]
    · have hv0 := congrFun (congrArg WithLp.ofLp hv) 0
      simp [C, toLpLin_apply] at hv0
      dsimp [vecHead, vecTail] at hv0
      refine ⟨WithLp.toLp 2 ![v 1, v 2], ?_⟩
      ext j; fin_cases j <;>
        simp [Z, toLpLin_apply]; linarith
  have hZ_inj : Function.Injective Z.toEuclideanLin := by
    intro u₁ u₂ hu
    ext j; fin_cases j
    · simpa [Z, toLpLin_apply, vecHead] using congrFun (congrArg WithLp.ofLp hu) 1
    · simpa [Z, toLpLin_apply, vecHead, vecTail] using congrFun (congrArg WithLp.ofLp hu) 2
  have hx_decomp : x = x₀ + Z.toEuclideanLin y := by
    ext j; fin_cases j <;>
      simp [x, x₀, Z, y, toLpLin_apply]; norm_num
  have hy_ls : (A * Z).IsLeastSquaresSol (b - A.toEuclideanLin x₀) y := by
    have hx' := hx_sol
    rw [hx_decomp] at hx'
    exact (isStrictLSESol_add_iff_isLeastSquaresSol A b hCx₀ hZ_range y).mp hx'
  have hinjAC : Function.Injective (fromRows A C).toEuclideanLin := by
    rw [injective_fromRows_toEuclideanLin_iff, eq_bot_iff]
    intro v ⟨hAv, hCv⟩
    rw [Submodule.mem_bot]
    have h0 : v 0 = 0 :=
      by simpa [A, toLpLin_apply, vecHead] using congrFun (congrArg WithLp.ofLp hAv) 0
    have h1 : v 1 + v 2 = 0 :=
      by simpa [A, toLpLin_apply, vecHead, vecTail] using congrFun (congrArg WithLp.ofLp hAv) 1
    have h2 : v 0 + v 1 = 0 :=
      by simpa [C, toLpLin_apply, vecHead, vecTail] using congrFun (congrArg WithLp.ofLp hCv) 0
    ext j; fin_cases j <;> simp <;> linarith
  have hsurjC : Function.Surjective C.toEuclideanLin := fun w ↦ by
    refine ⟨WithLp.toLp 2 ![w 0, 0, 0], ?_⟩
    ext i; fin_cases i
    simp [C, toLpLin_apply]
  have hC₁_unit : IsUnit C₁ := isUnit_one
  let σ : Fin 3 ≃ Fin 1 ⊕ Fin 2 := (@finSumFinEquiv 1 2).symm
  have hC_part :
      C * (σ.toPEquiv.toMatrix : Matrix (Fin 3) (Fin 1 ⊕ Fin 2) ℝ) = fromCols C₁ C₂ := by
    rw [PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm]
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
  have hA_part :
      A * (σ.toPEquiv.toMatrix : Matrix (Fin 3) (Fin 1 ⊕ Fin 2) ℝ) = fromCols A₁ A₂ := by
    rw [PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm]
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
  have hx_elim : x = directElimVec σ C₁ C₂ d y := by
    have hinv : C₁⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := inv_one
    rw [directElimVec_def]
    ext j
    change x.ofLp j =
      (σ.toPEquiv.toMatrix *ᵥ
        Sum.elim (C₁⁻¹ *ᵥ (d.ofLp - C₂ *ᵥ y.ofLp)) y.ofLp) j
    rw [hinv, one_mulVec, PEquiv.toMatrix_toPEquiv_mulVec]
    fin_cases j
    · change (1 : ℝ) = Sum.elim (d.ofLp - C₂ *ᵥ y.ofLp) y.ofLp (σ 0)
      have hs0 : σ 0 = Sum.inl 0 := by decide
      rw [hs0]
      simp [d, C₂, y, vecHead, vecTail]
      norm_num
    · change (1 : ℝ) = Sum.elim (d.ofLp - C₂ *ᵥ y.ofLp) y.ofLp (σ 1)
      have hs1 : σ 1 = Sum.inr 0 := by decide
      rw [hs1]
      simp [y]
    · change (2 : ℝ) = Sum.elim (d.ofLp - C₂ *ᵥ y.ofLp) y.ofLp (σ 2)
      have hs2 : σ 2 = Sum.inr 1 := by decide
      rw [hs2]
      simp [y]
  have hy_elim_ls :
      (directElimMatrix A₁ A₂ C₁ C₂).IsLeastSquaresSol
        (b - (A₁ * C₁⁻¹).toEuclideanLin d) y := by
    have hx' := hx_sol
    rw [hx_elim] at hx'
    exact (isStrictLSESol_directElimVec_iff_isLeastSquaresSol hC₁_unit hC_part hA_part b d y).mp
      hx'
  refine ⟨A, C, b, d, x, x₀, Z, y, A₁, A₂, C₁, C₂,
    fun h ↦ by simpa [A] using congrArg (fun M ↦ M 0 0) h,
    fun h ↦ by simpa [C] using congrArg (fun M ↦ M 0 0) h,
    fun h ↦ by simpa [x] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h,
    fun h ↦ by simpa [y] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
    (existsUnique_isStrictLSESol_iff A C b d).mpr ⟨⟨x, hCx⟩, hinjAC⟩,
    hx_sol, hCx₀, hZ_range, hZ_inj, hx_decomp, hy_ls, hC₁_unit, hC_part, hA_part,
    hx_elim, hy_elim_ls, isSymm_lseAugmentedMatrix A C,
    (isUnit_lseAugmentedMatrix_iff A C).mpr ⟨hinjAC, hsurjC⟩⟩

/-- **Negative separation witness (`Fin 3`)**: a feasible point `x` (`C x = d`) that is not a
strict equality-constrained least-squares solution (`¬ IsStrictLSESol A C b d x`). -/
theorem exists_not_isStrictLSESol_fin_three :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (C : Matrix (Fin 1) (Fin 3) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (d : EuclideanSpace ℝ (Fin 1))
      (x : EuclideanSpace ℝ (Fin 3)),
      C.toEuclideanLin x = d ∧ ¬ IsStrictLSESol A C b d x := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0]]
  let C : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 1, 0]]
  let b : EuclideanSpace ℝ (Fin 2) := 0
  let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  have hCx : C.toEuclideanLin x = d := by
    ext i; fin_cases i
    simp [C, x, d, toLpLin_apply]
  have hCy : C.toEuclideanLin y = d := by
    ext i; fin_cases i
    simp [C, y, d, toLpLin_apply]
    norm_num
  refine ⟨A, C, b, d, x, hCx, fun hx ↦ ?_⟩
  have hle := pow_le_pow_left₀ (norm_nonneg _) (hx.norm_sub_le hCy) 2
  dsimp [b] at hle
  rw [sub_zero, sub_zero, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two] at hle
  simp [A, x, y, toLpLin_apply] at hle
  linarith

end ConcreteWitnesses

end Papers.arxiv_2501_01655

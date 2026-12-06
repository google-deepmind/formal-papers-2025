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

public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspacePreconditioning
public import Mathlib.Data.Matrix.PEquiv

/-!
# Equality-Constrained Linear Least Squares and Classical Elimination Methods

This module formalizes Section 1 and Sections 2.1–2.2 of Haibo Li, *"Krylov iterative methods for
linear least squares problems with linear equality constraints"* (`arXiv:2501.01655v1`), under
standard Lean axioms, developing the variational characterization of strict equality-constrained
Euclidean least squares and the two classical constraint-elimination reductions:

1. **Strict equality-constrained least squares (`Papers.arxiv_2501_01655.IsStrictLSESol`)**:
   variational definition of $\min_{x \in \mathbb{R}^n} \|A x - b\|_2$ subject to $C x = d$,
   unconstrained specialization at $C = 0, d = 0$, existence equivalence
   $d \in \mathrm{range}(C)$, and uniqueness characterization via full column rank of
   $\begin{pmatrix} A \\ C \end{pmatrix}$ ($\ker(A) \cap \ker(C) = \{0\}$).
2. **Null-space substitution (`Papers.arxiv_2501_01655.pivotedQRParticularSol`,
   `Papers.arxiv_2501_01655.isStrictLSESol_add_iff_isLeastSquaresSol`)**: affine
   parametrization $x = x_0 + Z y$ for any particular solution $C x_0 = d$ and null-space
   generator $\mathrm{range}(Z) = \ker(C)$, pivoted QR particular-solution formula
   $x_0 = P \begin{pmatrix} R^{-1} Q^{\mathsf{T}} d \\ 0 \end{pmatrix}$, and exact equivalence
   with the unconstrained problem $\min_y \|A Z y - (b - A x_0)\|_2$.
3. **Direct elimination (`Papers.arxiv_2501_01655.directElimMatrix`,
   `Papers.arxiv_2501_01655.directElimVec`,
   `Papers.arxiv_2501_01655.isStrictLSESol_directElimVec_iff_isLeastSquaresSol`)**:
   block-column elimination $y_1 = C_1^{-1}(d - C_2 y_2)$ under nonsingular $C_1$, the Schur-type
   reduced matrix $\widetilde{A} = A_2 - A_1 C_1^{-1} C_2$, exact residual preservation, and
   equivalence with $\min_{y_2} \|\widetilde{A} y_2 - (b - A_1 C_1^{-1} d)\|_2$.

## Main declarations

- `Papers.arxiv_2501_01655.IsStrictLSESol`,
  `Papers.arxiv_2501_01655.exists_isStrictLSESol_iff`,
  `Papers.arxiv_2501_01655.injective_fromRows_toEuclideanLin_iff`,
  `Papers.arxiv_2501_01655.existsUnique_isStrictLSESol_iff_of_mem_range`,
  `Papers.arxiv_2501_01655.existsUnique_isStrictLSESol_iff`.
- `Papers.arxiv_2501_01655.toEuclideanLin_eq_iff_exists_add_nullSpace`,
  `Papers.arxiv_2501_01655.isStrictLSESol_add_iff_isLeastSquaresSol`,
  `Papers.arxiv_2501_01655.isStrictLSESol_add_pinv`,
  `Papers.arxiv_2501_01655.pivotedQRParticularSol`,
  `Papers.arxiv_2501_01655.mulVec_pivotedQR_particularSol`,
  `Papers.arxiv_2501_01655.toEuclideanLin_pivotedQRParticularSol`.
- `Papers.arxiv_2501_01655.directElimMatrix`,
  `Papers.arxiv_2501_01655.directElimVec`,
  `Papers.arxiv_2501_01655.mulVec_eq_iff_exists_directElim`,
  `Papers.arxiv_2501_01655.mulVec_directElim_sub_eq`,
  `Papers.arxiv_2501_01655.isStrictLSESol_directElimVec_iff_isLeastSquaresSol`.

## Source correspondence

- `manuscript.tex` (`arXiv:2501.01655v1`), Sections 1 and 2.1–2.2:
  - Section 1, Eq. (1.1) (lines 181–189):
    `Papers.arxiv_2501_01655.IsStrictLSESol`,
    `Papers.arxiv_2501_01655.isStrictLSESol_def`,
    `Papers.arxiv_2501_01655.isStrictLSESol_iff`,
    `Papers.arxiv_2501_01655.isStrictLSESol_zero_constraints`,
    `Papers.arxiv_2501_01655.exists_isStrictLSESol_iff`,
    `Papers.arxiv_2501_01655.injective_fromRows_toEuclideanLin_iff`,
    `Papers.arxiv_2501_01655.existsUnique_isStrictLSESol_iff_of_mem_range`,
    `Papers.arxiv_2501_01655.existsUnique_isStrictLSESol_iff`.
  - Section 2, Eq. (2.3) (lines 212–232):
    `Papers.arxiv_2501_01655.toEuclideanLin_eq_iff_exists_add_nullSpace`,
    `Papers.arxiv_2501_01655.toEuclideanLin_eq_iff_existsUnique_add_nullSpace`,
    `Papers.arxiv_2501_01655.isStrictLSESol_add_iff_isLeastSquaresSol`,
    `Papers.arxiv_2501_01655.isStrictLSESol_add_pinv`,
    `Papers.arxiv_2501_01655.range_toEuclideanLin_nullSpaceProj`,
    `Papers.arxiv_2501_01655.isStrictLSESol_add_nullSpaceProj_pinv`,
    `Papers.arxiv_2501_01655.pivotedQRParticularSol`,
    `Papers.arxiv_2501_01655.mulVec_pivotedQR_particularSol`,
    `Papers.arxiv_2501_01655.mulVec_perm_pivotedQR_particularSol`,
    `Papers.arxiv_2501_01655.toEuclideanLin_pivotedQRParticularSol`,
    `Papers.arxiv_2501_01655.isStrictLSESol_pivotedQRParticularSol_add_pinv`.
  - Section 2, Eqs. (2.5)–(2.6) (lines 236–261):
    `Papers.arxiv_2501_01655.directElimMatrix`,
    `Papers.arxiv_2501_01655.directElimMatrix_def`,
    `Papers.arxiv_2501_01655.directElimVec`,
    `Papers.arxiv_2501_01655.directElimVec_def`,
    `Papers.arxiv_2501_01655.mulVec_perm_sumElim_eq_iff`,
    `Papers.arxiv_2501_01655.mulVec_eq_iff_exists_directElim`,
    `Papers.arxiv_2501_01655.mulVec_directElim_sub_eq`,
    `Papers.arxiv_2501_01655.toEuclideanLin_directElimVec`,
    `Papers.arxiv_2501_01655.toEuclideanLin_eq_iff_exists_directElimVec`,
    `Papers.arxiv_2501_01655.toEuclideanLin_directElimVec_sub_eq`,
    `Papers.arxiv_2501_01655.isStrictLSESol_directElimVec_iff_isLeastSquaresSol`,
    `Papers.arxiv_2501_01655.isStrictLSESol_directElimVec_pinv`.

## Formalization notes

- **Section 1, line 188 (implicit consistency in uniqueness of Eq. (1.1))**: uniqueness of Eq. (1.1)
  under full column rank of $(A^{\mathsf{T}}, C^{\mathsf{T}})^{\mathsf{T}}$ implicitly assumes
  $C x = d$ is consistent; both the conditional equivalence under $d \in \mathrm{range}(C)$
  (`Papers.arxiv_2501_01655.existsUnique_isStrictLSESol_iff_of_mem_range`) and the
  unconditional joint characterization
  (`Papers.arxiv_2501_01655.existsUnique_isStrictLSESol_iff`) are proved.
- **Section 2, lines 214–261**: the pivoted QR particular solution makes `IsUnit R` explicit, and
  the second column-block width of $A P = (A_1 \ A_2)$ is $n - p$ (Eq. (2.4)).
-/

public section

namespace Papers.arxiv_2501_01655

open Matrix InnerProductSpace Filter
open scoped Matrix InnerProductSpace Topology

/-! ### Section 1: Strict Equality-Constrained Least Squares -/

section StrictLSEDefs

variable {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- A vector `x : EuclideanSpace ℝ n` is a *strict equality-constrained least-squares solution*
for objective `(A, b)` and linear equality constraint `C x = d` if `C.toEuclideanLin x = d` and
`‖A.toEuclideanLin x - b‖ ≤ ‖A.toEuclideanLin y - b‖` for all `y` with `C.toEuclideanLin y = d`.
-/
def IsStrictLSESol (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) : Prop :=
  C.toEuclideanLin x = d ∧
    ∀ y : EuclideanSpace ℝ n, C.toEuclideanLin y = d →
      ‖A.toEuclideanLin x - b‖ ≤ ‖A.toEuclideanLin y - b‖

/-- Definitional characterization of `IsStrictLSESol`. -/
theorem isStrictLSESol_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) :
    IsStrictLSESol A C b d x ↔
      C.toEuclideanLin x = d ∧
        ∀ y : EuclideanSpace ℝ n, C.toEuclideanLin y = d →
          ‖A.toEuclideanLin x - b‖ ≤ ‖A.toEuclideanLin y - b‖ :=
  Iff.rfl

@[simp, grind =]
theorem isStrictLSESol_iff {A : Matrix m n ℝ} {C : Matrix p n ℝ} {b : EuclideanSpace ℝ m}
    {d : EuclideanSpace ℝ p} {x : EuclideanSpace ℝ n} :
    IsStrictLSESol A C b d x ↔
      C.toEuclideanLin x = d ∧
        ∀ y : EuclideanSpace ℝ n, C.toEuclideanLin y = d →
          ‖A.toEuclideanLin x - b‖ ≤ ‖A.toEuclideanLin y - b‖ :=
  Iff.rfl

/-- Feasibility projection from `IsStrictLSESol`. -/
theorem IsStrictLSESol.constraint_eq {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {d : EuclideanSpace ℝ p} {x : EuclideanSpace ℝ n}
    (hx : IsStrictLSESol A C b d x) : C.toEuclideanLin x = d :=
  hx.1

/-- Residual optimality bound from `IsStrictLSESol`. -/
theorem IsStrictLSESol.norm_sub_le {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {d : EuclideanSpace ℝ p} {x y : EuclideanSpace ℝ n}
    (hx : IsStrictLSESol A C b d x) (hy : C.toEuclideanLin y = d) :
    ‖A.toEuclideanLin x - b‖ ≤ ‖A.toEuclideanLin y - b‖ :=
  hx.2 y hy

/-- With zero constraint matrix `C = 0` and zero right-hand side `d = 0`, `IsStrictLSESol`
reduces to unconstrained `Matrix.IsLeastSquaresSol`. -/
theorem isStrictLSESol_zero_constraints (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    IsStrictLSESol A (0 : Matrix p n ℝ) b 0 x ↔ A.IsLeastSquaresSol b x := by
  simp

/-- Any two strict LSE solutions for `(A, C, b, d)` have identical `A`-images:
`A.toEuclideanLin x₁ = A.toEuclideanLin x₂`. -/
theorem IsStrictLSESol.toEuclideanLin_eq {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {d : EuclideanSpace ℝ p} {x₁ x₂ : EuclideanSpace ℝ n}
    (hx₁ : IsStrictLSESol A C b d x₁) (hx₂ : IsStrictLSESol A C b d x₂) :
    A.toEuclideanLin x₁ = A.toEuclideanLin x₂ := by
  have hnorm_eq : ‖A.toEuclideanLin x₁ - b‖ = ‖A.toEuclideanLin x₂ - b‖ :=
    le_antisymm (hx₁.norm_sub_le hx₂.constraint_eq) (hx₂.norm_sub_le hx₁.constraint_eq)
  set m_pt : EuclideanSpace ℝ n := (2⁻¹ : ℝ) • (x₁ + x₂)
  have hm_feas : C.toEuclideanLin m_pt = d := by
    simp only [m_pt, map_smul, map_add, hx₁.constraint_eq, hx₂.constraint_eq]
    module
  have hm_le : ‖A.toEuclideanLin x₁ - b‖ ^ 2 ≤ ‖A.toEuclideanLin m_pt - b‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hx₁.norm_sub_le hm_feas) 2
  set u := A.toEuclideanLin x₁ - b
  set v := A.toEuclideanLin x₂ - b
  have hmid : A.toEuclideanLin m_pt - b = (2⁻¹ : ℝ) • (u + v) := by
    simp only [m_pt, u, v, map_smul, map_add]
    module
  have hpara := parallelogram_law_with_norm ℝ u v
  have huv_add : ‖u + v‖ ^ 2 = 4 * ‖A.toEuclideanLin m_pt - b‖ ^ 2 := by
    rw [hmid, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    ring
  have huv_sub : ‖u - v‖ ^ 2 ≤ 0 := by
    have hnorm_sq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by dsimp [u, v]; rw [hnorm_eq]
    linarith
  have hzero : u - v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm huv_sub (sq_nonneg _)))
  exact sub_left_inj.mp (sub_eq_zero.mp hzero)

end StrictLSEDefs

/-! ### Stacked Row Kernel and Existence/Uniqueness of Strict LSE Solutions -/

section StackedKernel

variable {m n p : Type*} [Fintype n] [DecidableEq n]

/-- The kernel of `(fromRows A C).toEuclideanLin` is the intersection of the kernels of
`A.toEuclideanLin` and `C.toEuclideanLin`. -/
theorem ker_fromRows_toEuclideanLin (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    LinearMap.ker (fromRows A C).toEuclideanLin =
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_inf, ← (WithLp.ofLp_injective 2).eq_iff,
    WithLp.ofLp_zero, toLpLin_apply, fromRows_mulVec]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hA, hC⟩ ↦ ?_⟩
  · ext i; simpa using congrFun h (Sum.inl i)
  · ext j; simpa using congrFun h (Sum.inr j)
  · ext (i | j)
    · simpa using congrFun hA i
    · simpa using congrFun hC j

/-- `(fromRows A C).toEuclideanLin` has full column rank (is injective) if and only if
`LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥`. -/
theorem injective_fromRows_toEuclideanLin_iff (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    Function.Injective (fromRows A C).toEuclideanLin ↔
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥ := by
  rw [← LinearMap.ker_eq_bot, ker_fromRows_toEuclideanLin]

end StackedKernel

section NullSpaceProjRange

variable {n p : Type*} [Fintype p] [Fintype n] [DecidableEq n]

/-- The Euclidean range of `C.nullSpaceProj.toEuclideanLin` equals
`LinearMap.ker C.toEuclideanLin`. -/
theorem range_toEuclideanLin_nullSpaceProj (C : Matrix p n ℝ) :
    LinearMap.range C.nullSpaceProj.toEuclideanLin = LinearMap.ker C.toEuclideanLin := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨?_, fun hx ↦ ⟨x, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, mul_nullSpaceProj_eq_zero,
      map_zero, LinearMap.zero_apply]
  · rw [toEuclideanLin_nullSpaceProj_eq_starProjection_ker, ContinuousLinearMap.coe_coe,
      Submodule.starProjection_eq_self_iff]
    exact hx

end NullSpaceProjRange

section StrictLSEExistenceUniqueness

variable {m n p : Type*} [Fintype m] [Finite p] [Fintype n] [DecidableEq n]

/-- **Existence characterization of strict LSE solutions.** A strict equality-constrained
least-squares solution exists if and only if `d ∈ LinearMap.range C.toEuclideanLin`. -/
theorem exists_isStrictLSESol_iff (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) :
    (∃ x, IsStrictLSESol A C b d x) ↔ d ∈ LinearMap.range C.toEuclideanLin := by
  classical
  have := Fintype.ofFinite p
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.constraint_eq⟩, ?_⟩
  rintro ⟨x₀, hx₀⟩
  set y₀ := (A * C.nullSpaceProj).pinv.toEuclideanLin (b - A.toEuclideanLin x₀)
  refine ⟨x₀ + C.nullSpaceProj.toEuclideanLin y₀, ?_, fun y hy ↦ ?_⟩
  · have hCz : C.toEuclideanLin (C.nullSpaceProj.toEuclideanLin y₀) = 0 := by
      rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, mul_nullSpaceProj_eq_zero,
        map_zero, LinearMap.zero_apply]
    rw [map_add, hx₀, hCz, add_zero]
  · have hker : y - x₀ ∈ LinearMap.ker C.toEuclideanLin := by
      rw [LinearMap.mem_ker, map_sub, hy, hx₀, sub_self]
    rw [← range_toEuclideanLin_nullSpaceProj C] at hker
    obtain ⟨w, hw⟩ := hker
    have hy_eq : y = x₀ + C.nullSpaceProj.toEuclideanLin w := by
      rw [hw, add_sub_cancel]
    have hres : ∀ u : EuclideanSpace ℝ n,
        A.toEuclideanLin (x₀ + C.nullSpaceProj.toEuclideanLin u) - b =
          (A * C.nullSpaceProj).toEuclideanLin u - (b - A.toEuclideanLin x₀) := fun u ↦ by
      simp only [map_add, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      abel
    rw [hy_eq, hres y₀, hres w]
    exact isLeastSquaresSol_pinv (A * C.nullSpaceProj) (b - A.toEuclideanLin x₀) w

/-- **Uniqueness characterization of strict LSE solutions under consistency.** Assuming
`d ∈ LinearMap.range C.toEuclideanLin`, `IsStrictLSESol A C b d` admits a unique solution if and
only if `(fromRows A C).toEuclideanLin` is injective. -/
theorem existsUnique_isStrictLSESol_iff_of_mem_range (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) {d : EuclideanSpace ℝ p}
    (hd : d ∈ LinearMap.range C.toEuclideanLin) :
    (∃! x, IsStrictLSESol A C b d x) ↔ Function.Injective (fromRows A C).toEuclideanLin := by
  rw [injective_fromRows_toEuclideanLin_iff, eq_bot_iff]
  obtain ⟨xs, hxs⟩ := (exists_isStrictLSESol_iff A C b d).mpr hd
  refine ⟨fun ⟨x₀, hx₀, huniq⟩ z hz ↦ ?_, fun hker ↦ ⟨xs, hxs, fun y hy ↦ ?_⟩⟩
  · rw [Submodule.mem_bot]
    rcases hz with ⟨hAz, hCz⟩
    have hAz' : A.toEuclideanLin z = 0 := LinearMap.mem_ker.mp hAz
    have hCz' : C.toEuclideanLin z = 0 := LinearMap.mem_ker.mp hCz
    have hxz : IsStrictLSESol A C b d (x₀ + z) := by
      refine ⟨by rw [map_add, hx₀.1, hCz', add_zero], fun y hy ↦ ?_⟩
      rw [map_add, hAz', add_zero]
      exact hx₀.2 y hy
    simpa using huniq (x₀ + z) hxz
  · have hAy : A.toEuclideanLin y = A.toEuclideanLin xs := hy.toEuclideanLin_eq hxs
    have hmem : y - xs ∈ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin := by
      refine ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
      · rw [map_sub, hAy, sub_self]
      · rw [map_sub, hy.constraint_eq, hxs.constraint_eq, sub_self]
    exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp (hker hmem))

/-- **Unconditional existence-and-uniqueness characterization of strict LSE solutions.**
`IsStrictLSESol A C b d` admits a unique solution if and only if
`d ∈ LinearMap.range C.toEuclideanLin` and `(fromRows A C).toEuclideanLin` is injective. -/
theorem existsUnique_isStrictLSESol_iff (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) :
    (∃! x, IsStrictLSESol A C b d x) ↔
      d ∈ LinearMap.range C.toEuclideanLin ∧
        Function.Injective (fromRows A C).toEuclideanLin := by
  by_cases hd : d ∈ LinearMap.range C.toEuclideanLin
  · simp only [hd, true_and]
    exact existsUnique_isStrictLSESol_iff_of_mem_range A C b hd
  · refine ⟨fun ⟨x, hx, _⟩ ↦ (hd ⟨x, hx.constraint_eq⟩).elim, fun h ↦ (hd h.1).elim⟩

end StrictLSEExistenceUniqueness

/-! ### Section 2.1: Null-Space Substitution and Pivoted QR Particular Solution -/

section NullSpaceMethod

variable {m n p t : Type*} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]

/-- **Affine null-space constraint parametrization.** Given `C.toEuclideanLin x₀ = d` and
`LinearMap.range Z.toEuclideanLin = LinearMap.ker C.toEuclideanLin`, a vector `x` satisfies
`C.toEuclideanLin x = d` if and only if `x = x₀ + Z.toEuclideanLin y` for some `y`. -/
theorem toEuclideanLin_eq_iff_exists_add_nullSpace {C : Matrix p n ℝ} {d : EuclideanSpace ℝ p}
    {x₀ : EuclideanSpace ℝ n} {Z : Matrix n t ℝ} (hx₀ : C.toEuclideanLin x₀ = d)
    (hZ : LinearMap.range Z.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (x : EuclideanSpace ℝ n) :
    C.toEuclideanLin x = d ↔ ∃ y : EuclideanSpace ℝ t, x = x₀ + Z.toEuclideanLin y := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hker : x - x₀ ∈ LinearMap.ker C.toEuclideanLin := by
      rw [LinearMap.mem_ker, map_sub, hx, hx₀, sub_self]
    obtain ⟨y, hy⟩ := hZ.symm ▸ hker
    exact ⟨y, by rw [hy, add_sub_cancel]⟩
  · rintro ⟨y, rfl⟩
    have hZy : Z.toEuclideanLin y ∈ LinearMap.ker C.toEuclideanLin := hZ ▸ ⟨y, rfl⟩
    rw [map_add, hx₀, LinearMap.mem_ker.mp hZy, add_zero]

/-- **Unique affine null-space basis parametrization.** When the columns of `Z` form a basis of
`LinearMap.ker C.toEuclideanLin` (`LinearMap.range Z.toEuclideanLin` equals
`LinearMap.ker C.toEuclideanLin` and `Function.Injective Z.toEuclideanLin`), every `x` solving
`C.toEuclideanLin x = d` is uniquely represented as `x = x₀ + Z.toEuclideanLin y`. -/
theorem toEuclideanLin_eq_iff_existsUnique_add_nullSpace {C : Matrix p n ℝ}
    {d : EuclideanSpace ℝ p} {x₀ : EuclideanSpace ℝ n} {Z : Matrix n t ℝ}
    (hx₀ : C.toEuclideanLin x₀ = d)
    (hZ : LinearMap.range Z.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (hZ_inj : Function.Injective Z.toEuclideanLin) (x : EuclideanSpace ℝ n) :
    C.toEuclideanLin x = d ↔ ∃! y : EuclideanSpace ℝ t, x = x₀ + Z.toEuclideanLin y := by
  rw [toEuclideanLin_eq_iff_exists_add_nullSpace hx₀ hZ]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy, fun y' hy' ↦ hZ_inj (add_left_cancel (hy'.symm.trans hy))⟩,
    fun ⟨y, hy, _⟩ ↦ ⟨y, hy⟩⟩

/-- Exact residual shift identity `A (x₀ + Z y) - b = (A * Z) y - (b - A x₀)`. -/
theorem toEuclideanLin_add_sub_eq_mul (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x₀ : EuclideanSpace ℝ n) (Z : Matrix n t ℝ) (y : EuclideanSpace ℝ t) :
    A.toEuclideanLin (x₀ + Z.toEuclideanLin y) - b =
      (A * Z).toEuclideanLin y - (b - A.toEuclideanLin x₀) := by
  simp only [map_add, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  abel

/-- **Null-space substitution equivalence.** Under `C.toEuclideanLin x₀ = d` and
`LinearMap.range Z.toEuclideanLin = LinearMap.ker C.toEuclideanLin`, `x₀ + Z.toEuclideanLin y`
solves `IsStrictLSESol A C b d` if and only if `y` solves the unconstrained least-squares problem
`(A * Z).IsLeastSquaresSol (b - A.toEuclideanLin x₀) y`. -/
theorem isStrictLSESol_add_iff_isLeastSquaresSol [Fintype m] (A : Matrix m n ℝ)
    {C : Matrix p n ℝ} (b : EuclideanSpace ℝ m) {d : EuclideanSpace ℝ p}
    {x₀ : EuclideanSpace ℝ n} {Z : Matrix n t ℝ} (hx₀ : C.toEuclideanLin x₀ = d)
    (hZ : LinearMap.range Z.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (y : EuclideanSpace ℝ t) :
    IsStrictLSESol A C b d (x₀ + Z.toEuclideanLin y) ↔
      (A * Z).IsLeastSquaresSol (b - A.toEuclideanLin x₀) y := by
  have hfeas : ∀ u : EuclideanSpace ℝ t, C.toEuclideanLin (x₀ + Z.toEuclideanLin u) = d :=
    fun u ↦ (toEuclideanLin_eq_iff_exists_add_nullSpace hx₀ hZ _).mpr ⟨u, rfl⟩
  refine ⟨fun hx u ↦ ?_, fun hy ↦ ⟨hfeas y, fun z hz ↦ ?_⟩⟩
  · have hle := hx.norm_sub_le (hfeas u)
    rwa [toEuclideanLin_add_sub_eq_mul, toEuclideanLin_add_sub_eq_mul] at hle
  · obtain ⟨u, rfl⟩ := (toEuclideanLin_eq_iff_exists_add_nullSpace hx₀ hZ z).mp hz
    rw [toEuclideanLin_add_sub_eq_mul, toEuclideanLin_add_sub_eq_mul]
    exact hy u

/-- **Pseudoinverse null-space solution.** Under `C.toEuclideanLin x₀ = d` and
`LinearMap.range Z.toEuclideanLin = LinearMap.ker C.toEuclideanLin`,
`x₀ + Z.toEuclideanLin ((A * Z).pinv.toEuclideanLin (b - A.toEuclideanLin x₀))` solves
`IsStrictLSESol A C b d`. -/
theorem isStrictLSESol_add_pinv [Fintype m] [DecidableEq m] (A : Matrix m n ℝ)
    {C : Matrix p n ℝ} (b : EuclideanSpace ℝ m) {d : EuclideanSpace ℝ p}
    {x₀ : EuclideanSpace ℝ n} {Z : Matrix n t ℝ} (hx₀ : C.toEuclideanLin x₀ = d)
    (hZ : LinearMap.range Z.toEuclideanLin = LinearMap.ker C.toEuclideanLin) :
    IsStrictLSESol A C b d
      (x₀ + Z.toEuclideanLin ((A * Z).pinv.toEuclideanLin (b - A.toEuclideanLin x₀))) :=
  (isStrictLSESol_add_iff_isLeastSquaresSol A b hx₀ hZ _).mpr
    (isLeastSquaresSol_pinv (A * Z) (b - A.toEuclideanLin x₀))

/-- Specializing `Z = C.nullSpaceProj` yields the canonical projector LSE solution
`x₀ + C.nullSpaceProj.toEuclideanLin ((A * C.nullSpaceProj).pinv.toEuclideanLin (b - A x₀))`. -/
theorem isStrictLSESol_add_nullSpaceProj_pinv [Fintype m] [DecidableEq m] [Fintype p]
    (A : Matrix m n ℝ) {C : Matrix p n ℝ} (b : EuclideanSpace ℝ m) {d : EuclideanSpace ℝ p}
    {x₀ : EuclideanSpace ℝ n} (hx₀ : C.toEuclideanLin x₀ = d) :
    IsStrictLSESol A C b d
      (x₀ + C.nullSpaceProj.toEuclideanLin
        ((A * C.nullSpaceProj).pinv.toEuclideanLin (b - A.toEuclideanLin x₀))) :=
  isStrictLSESol_add_pinv A b hx₀ (range_toEuclideanLin_nullSpaceProj C)

end NullSpaceMethod

section PivotedQRParticularSolDefs

variable {n p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- Euclidean particular-solution vector
`σ.toPEquiv.toMatrix *ᵥ Sum.elim ((R⁻¹ * Qᵀ) *ᵥ d) 0` associated with a pivoted QR factorization
of `C`. -/
noncomputable def pivotedQRParticularSol (σ : n ≃ p ⊕ q) (Q R : Matrix p p ℝ)
    (d : EuclideanSpace ℝ p) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (σ.toPEquiv.toMatrix *ᵥ Sum.elim ((R⁻¹ * Qᵀ) *ᵥ d.ofLp) 0)

/-- Definitional formula for `pivotedQRParticularSol`. -/
theorem pivotedQRParticularSol_def (σ : n ≃ p ⊕ q) (Q R : Matrix p p ℝ)
    (d : EuclideanSpace ℝ p) :
    pivotedQRParticularSol σ Q R d =
      WithLp.toLp 2 (σ.toPEquiv.toMatrix *ᵥ Sum.elim ((R⁻¹ * Qᵀ) *ᵥ d.ofLp) 0) := by
  rfl

end PivotedQRParticularSolDefs

section PivotedQRParticularSol

variable {m n p q t : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n]

/-- **Pivoted QR particular-solution formula (coordinate `mulVec` form).** For any
column-partition equivalence `σ : n ≃ p ⊕ q` (including `P : Equiv.Perm (p ⊕ q)` when
`n = p ⊕ q`), orthogonal `Q ∈ Matrix.orthogonalGroup p ℝ`, and nonsingular `R : Matrix p p ℝ`
satisfying `C * σ.toPEquiv.toMatrix = Q * fromCols R 0`, the vector
`x₀ = σ.toPEquiv.toMatrix *ᵥ Sum.elim ((R⁻¹ * Qᵀ) *ᵥ d) 0` satisfies `C *ᵥ x₀ = d`. -/
theorem mulVec_pivotedQR_particularSol {C : Matrix p n ℝ} {σ : n ≃ p ⊕ q}
    {Q R : Matrix p p ℝ} (hQ : Q ∈ Matrix.orthogonalGroup p ℝ) (hR : IsUnit R)
    (hQR : C * σ.toPEquiv.toMatrix = Q * fromCols R (0 : Matrix p q ℝ)) (d : p → ℝ) :
    C *ᵥ (σ.toPEquiv.toMatrix *ᵥ Sum.elim ((R⁻¹ * Qᵀ) *ᵥ d) 0) = d := by
  have hdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  have hQQ : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff p ℝ).mp hQ
  calc C *ᵥ (σ.toPEquiv.toMatrix *ᵥ Sum.elim ((R⁻¹ * Qᵀ) *ᵥ d) 0)
      = (C * σ.toPEquiv.toMatrix) *ᵥ Sum.elim ((R⁻¹ * Qᵀ) *ᵥ d) 0 := by rw [mulVec_mulVec]
    _ = Q *ᵥ (fromCols R (0 : Matrix p q ℝ) *ᵥ Sum.elim ((R⁻¹ * Qᵀ) *ᵥ d) 0) := by
          rw [hQR, ← mulVec_mulVec]
    _ = Q *ᵥ (R *ᵥ ((R⁻¹ * Qᵀ) *ᵥ d)) := by rw [fromCols_mulVec_sumElim, zero_mulVec, add_zero]
    _ = Q *ᵥ (Qᵀ *ᵥ d) := by
          rw [mulVec_mulVec _ R (R⁻¹ * Qᵀ), ← Matrix.mul_assoc R, mul_nonsing_inv R hdet,
            Matrix.one_mul]
    _ = d := by rw [mulVec_mulVec d Q Qᵀ, hQQ, one_mulVec]

/-- **Pivoted QR particular-solution formula with separate column permutation `P : Equiv.Perm n`
and block split `e : n ≃ p ⊕ q`.** -/
theorem mulVec_perm_pivotedQR_particularSol [DecidableEq n] {C : Matrix p n ℝ}
    {P : Equiv.Perm n} {e : n ≃ p ⊕ q} {Q R : Matrix p p ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup p ℝ) (hR : IsUnit R)
    (hQR : C * (P.toPEquiv.toMatrix * e.toPEquiv.toMatrix) =
      Q * fromCols R (0 : Matrix p q ℝ))
    (d : p → ℝ) :
    C *ᵥ ((P.toPEquiv.toMatrix * e.toPEquiv.toMatrix) *ᵥ Sum.elim ((R⁻¹ * Qᵀ) *ᵥ d) 0) = d := by
  have htrans : (P.trans e).toPEquiv.toMatrix =
      (P.toPEquiv.toMatrix : Matrix n n ℝ) * e.toPEquiv.toMatrix := by
    rw [← PEquiv.toMatrix_trans]
    ext i j
    simp [PEquiv.toMatrix_apply, PEquiv.trans, Equiv.toPEquiv_apply]
  rw [← htrans] at hQR ⊢
  exact mulVec_pivotedQR_particularSol hQ hR hQR d

/-- Feasibility of `pivotedQRParticularSol` in `EuclideanSpace ℝ n`: under
`Q ∈ Matrix.orthogonalGroup p ℝ`, `IsUnit R`, and `C * σ.toPEquiv.toMatrix = Q * fromCols R 0`,
one has `C.toEuclideanLin (pivotedQRParticularSol σ Q R d) = d`. -/
theorem toEuclideanLin_pivotedQRParticularSol [DecidableEq n] {C : Matrix p n ℝ} {σ : n ≃ p ⊕ q}
    {Q R : Matrix p p ℝ} (hQ : Q ∈ Matrix.orthogonalGroup p ℝ) (hR : IsUnit R)
    (hQR : C * σ.toPEquiv.toMatrix = Q * fromCols R (0 : Matrix p q ℝ))
    (d : EuclideanSpace ℝ p) :
    C.toEuclideanLin (pivotedQRParticularSol σ Q R d) = d := by
  apply (WithLp.ofLp_injective 2)
  rw [pivotedQRParticularSol_def]
  exact mulVec_pivotedQR_particularSol hQ hR hQR d.ofLp

/-- Combining `pivotedQRParticularSol` with `isStrictLSESol_add_pinv` yields a closed-form
solution of `IsStrictLSESol A C b d`. -/
theorem isStrictLSESol_pivotedQRParticularSol_add_pinv [Fintype m] [DecidableEq m]
    [DecidableEq n] [Fintype t] [DecidableEq t] (A : Matrix m n ℝ) {C : Matrix p n ℝ}
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) {σ : n ≃ p ⊕ q} {Q R : Matrix p p ℝ}
    {Z : Matrix n t ℝ} (hQ : Q ∈ Matrix.orthogonalGroup p ℝ) (hR : IsUnit R)
    (hQR : C * σ.toPEquiv.toMatrix = Q * fromCols R (0 : Matrix p q ℝ))
    (hZ : LinearMap.range Z.toEuclideanLin = LinearMap.ker C.toEuclideanLin) :
    let x₀ := pivotedQRParticularSol σ Q R d
    IsStrictLSESol A C b d
      (x₀ + Z.toEuclideanLin ((A * Z).pinv.toEuclideanLin (b - A.toEuclideanLin x₀))) :=
  isStrictLSESol_add_pinv A b (toEuclideanLin_pivotedQRParticularSol hQ hR hQR d) hZ

end PivotedQRParticularSol

/-! ### Section 2.2: Direct Elimination -/

section DirectEliminationDefs

variable {m n p q : Type*} [Fintype p] [DecidableEq p]

/-- **Direct-elimination reduced matrix** (`A₂ - A₁ * C₁⁻¹ * C₂`) obtained by eliminating the
nonsingular `p × p` constraint block `C₁`. -/
noncomputable def directElimMatrix (A₁ : Matrix m p ℝ) (A₂ : Matrix m q ℝ)
    (C₁ : Matrix p p ℝ) (C₂ : Matrix p q ℝ) : Matrix m q ℝ :=
  A₂ - A₁ * C₁⁻¹ * C₂

/-- Definitional formula for `directElimMatrix`. -/
theorem directElimMatrix_def (A₁ : Matrix m p ℝ) (A₂ : Matrix m q ℝ)
    (C₁ : Matrix p p ℝ) (C₂ : Matrix p q ℝ) :
    directElimMatrix A₁ A₂ C₁ C₂ = A₂ - A₁ * C₁⁻¹ * C₂ := by
  rfl

@[simp, grind =]
theorem directElimMatrix_zero_left (A₂ : Matrix m q ℝ) (C₁ : Matrix p p ℝ)
    (C₂ : Matrix p q ℝ) :
    directElimMatrix (0 : Matrix m p ℝ) A₂ C₁ C₂ = A₂ := by
  rw [directElimMatrix_def]
  simp

@[simp, grind =]
theorem directElimMatrix_zero_right (A₁ : Matrix m p ℝ) (A₂ : Matrix m q ℝ)
    (C₁ : Matrix p p ℝ) :
    directElimMatrix A₁ A₂ C₁ (0 : Matrix p q ℝ) = A₂ := by
  rw [directElimMatrix_def]
  simp

/-- **Direct-elimination reconstruction map** sending a free subvector `y₂ : EuclideanSpace ℝ q`
to `P *ᵥ Sum.elim (C₁⁻¹ *ᵥ (d - C₂ *ᵥ y₂)) y₂` in `EuclideanSpace ℝ n` along `σ : n ≃ p ⊕ q`. -/
noncomputable def directElimVec [Fintype q] [DecidableEq q] (σ : n ≃ p ⊕ q)
    (C₁ : Matrix p p ℝ) (C₂ : Matrix p q ℝ) (d : EuclideanSpace ℝ p)
    (y₂ : EuclideanSpace ℝ q) : EuclideanSpace ℝ n :=
  WithLp.toLp 2
    (σ.toPEquiv.toMatrix *ᵥ Sum.elim (C₁⁻¹ *ᵥ (d.ofLp - C₂ *ᵥ y₂.ofLp)) y₂.ofLp)

/-- Definitional formula for `directElimVec`. -/
theorem directElimVec_def [Fintype q] [DecidableEq q] (σ : n ≃ p ⊕ q)
    (C₁ : Matrix p p ℝ) (C₂ : Matrix p q ℝ) (d : EuclideanSpace ℝ p)
    (y₂ : EuclideanSpace ℝ q) :
    directElimVec σ C₁ C₂ d y₂ =
      WithLp.toLp 2
        (σ.toPEquiv.toMatrix *ᵥ Sum.elim (C₁⁻¹ *ᵥ (d.ofLp - C₂ *ᵥ y₂.ofLp)) y₂.ofLp) := by
  rfl

end DirectEliminationDefs

section DirectEliminationTheory

variable {m n p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n]

omit [Fintype q] [DecidableEq q] [Fintype n] in
private lemma mulVec_eq_iff_eq_inv_mulVec {C₁ : Matrix p p ℝ} (hC₁ : IsUnit C₁)
    (y₁ d₁ : p → ℝ) : C₁ *ᵥ y₁ = d₁ ↔ y₁ = C₁⁻¹ *ᵥ d₁ := by
  have hdet : IsUnit C₁.det := (isUnit_iff_isUnit_det C₁).mp hC₁
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, mulVec_mulVec, nonsing_inv_mul C₁ hdet, one_mulVec]
  · rw [h, mulVec_mulVec, mul_nonsing_inv C₁ hdet, one_mulVec]

/-- **Componentwise constraint elimination.** Under `IsUnit C₁` and
`C * σ.toPEquiv.toMatrix = fromCols C₁ C₂`, the permuted block vector `P *ᵥ Sum.elim y₁ y₂`
satisfies `C *ᵥ (P *ᵥ Sum.elim y₁ y₂) = d` if and only if `y₁ = C₁⁻¹ *ᵥ (d - C₂ *ᵥ y₂)`. -/
theorem mulVec_perm_sumElim_eq_iff {C : Matrix p n ℝ} {σ : n ≃ p ⊕ q}
    {C₁ : Matrix p p ℝ} {C₂ : Matrix p q ℝ} (hC₁ : IsUnit C₁)
    (hC : C * σ.toPEquiv.toMatrix = fromCols C₁ C₂) (d y₁ : p → ℝ) (y₂ : q → ℝ) :
    C *ᵥ (σ.toPEquiv.toMatrix *ᵥ Sum.elim y₁ y₂) = d ↔
      y₁ = C₁⁻¹ *ᵥ (d - C₂ *ᵥ y₂) := by
  rw [mulVec_mulVec, hC, fromCols_mulVec_sumElim, ← eq_sub_iff_add_eq,
    mulVec_eq_iff_eq_inv_mulVec hC₁]

/-- **Full coordinate parametrization of `{x | C *ᵥ x = d}` via direct elimination.** Under
`IsUnit C₁` and `C * σ.toPEquiv.toMatrix = fromCols C₁ C₂`, `C *ᵥ x = d` holds if and only if
`x = σ.toPEquiv.toMatrix *ᵥ Sum.elim (C₁⁻¹ *ᵥ (d - C₂ *ᵥ y₂)) y₂` for some `y₂ : q → ℝ`. -/
theorem mulVec_eq_iff_exists_directElim {C : Matrix p n ℝ} {σ : n ≃ p ⊕ q}
    {C₁ : Matrix p p ℝ} {C₂ : Matrix p q ℝ} (hC₁ : IsUnit C₁)
    (hC : C * σ.toPEquiv.toMatrix = fromCols C₁ C₂) (d : p → ℝ) (x : n → ℝ) :
    C *ᵥ x = d ↔
      ∃ y₂ : q → ℝ, x = σ.toPEquiv.toMatrix *ᵥ Sum.elim (C₁⁻¹ *ᵥ (d - C₂ *ᵥ y₂)) y₂ := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let y : p ⊕ q → ℝ := x ∘ σ.symm
    have hxy : x = σ.toPEquiv.toMatrix *ᵥ Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) := by
      rw [Sum.elim_comp_inl_inr, PEquiv.toMatrix_toPEquiv_mulVec]
      ext i
      simp [y]
    rw [hxy] at hx
    have hy₁ := (mulVec_perm_sumElim_eq_iff hC₁ hC d (y ∘ Sum.inl) (y ∘ Sum.inr)).mp hx
    exact ⟨y ∘ Sum.inr, by rw [← hy₁]; exact hxy⟩
  · rintro ⟨y₂, rfl⟩
    exact (mulVec_perm_sumElim_eq_iff hC₁ hC d _ y₂).mpr rfl

/-- **Exact direct-elimination residual identity (`mulVec` form).** When
`A * σ.toPEquiv.toMatrix = fromCols A₁ A₂`, substituting `y₁ = C₁⁻¹ *ᵥ (d - C₂ *ᵥ y₂)` gives
`A *ᵥ (P *ᵥ Sum.elim y₁ y₂) - b = directElimMatrix A₁ A₂ C₁ C₂ *ᵥ y₂ - (b - (A₁ * C₁⁻¹) *ᵥ d)`. -/
theorem mulVec_directElim_sub_eq {A : Matrix m n ℝ} {σ : n ≃ p ⊕ q}
    {A₁ : Matrix m p ℝ} {A₂ : Matrix m q ℝ} (C₁ : Matrix p p ℝ) (C₂ : Matrix p q ℝ)
    (hA : A * σ.toPEquiv.toMatrix = fromCols A₁ A₂) (b : m → ℝ) (d : p → ℝ) (y₂ : q → ℝ) :
    A *ᵥ (σ.toPEquiv.toMatrix *ᵥ Sum.elim (C₁⁻¹ *ᵥ (d - C₂ *ᵥ y₂)) y₂) - b =
      directElimMatrix A₁ A₂ C₁ C₂ *ᵥ y₂ - (b - (A₁ * C₁⁻¹) *ᵥ d) := by
  rw [mulVec_mulVec _ A _, hA, fromCols_mulVec_sumElim, mulVec_mulVec _ A₁ C₁⁻¹, mulVec_sub,
    mulVec_mulVec _ (A₁ * C₁⁻¹) C₂, directElimMatrix_def, sub_mulVec]
  abel

/-- Feasibility of `directElimVec` in `EuclideanSpace ℝ n`. -/
theorem toEuclideanLin_directElimVec [DecidableEq n] {C : Matrix p n ℝ} {σ : n ≃ p ⊕ q}
    {C₁ : Matrix p p ℝ} {C₂ : Matrix p q ℝ} (hC₁ : IsUnit C₁)
    (hC : C * σ.toPEquiv.toMatrix = fromCols C₁ C₂) (d : EuclideanSpace ℝ p)
    (y₂ : EuclideanSpace ℝ q) :
    C.toEuclideanLin (directElimVec σ C₁ C₂ d y₂) = d := by
  apply (WithLp.ofLp_injective 2)
  rw [directElimVec_def]
  exact (mulVec_perm_sumElim_eq_iff hC₁ hC d.ofLp _ y₂.ofLp).mpr rfl

/-- Euclidean parametrization `C.toEuclideanLin x = d ↔ ∃ y₂, x = directElimVec σ C₁ C₂ d y₂`. -/
theorem toEuclideanLin_eq_iff_exists_directElimVec [DecidableEq n] {C : Matrix p n ℝ}
    {σ : n ≃ p ⊕ q} {C₁ : Matrix p p ℝ} {C₂ : Matrix p q ℝ} (hC₁ : IsUnit C₁)
    (hC : C * σ.toPEquiv.toMatrix = fromCols C₁ C₂) (d : EuclideanSpace ℝ p)
    (x : EuclideanSpace ℝ n) :
    C.toEuclideanLin x = d ↔
      ∃ y₂ : EuclideanSpace ℝ q, x = directElimVec σ C₁ C₂ d y₂ := by
  rw [← (WithLp.ofLp_injective 2).eq_iff, toLpLin_apply,
    mulVec_eq_iff_exists_directElim hC₁ hC d.ofLp x.ofLp]
  refine ⟨fun ⟨y₂, hy₂⟩ ↦ ⟨WithLp.toLp 2 y₂, ?_⟩, fun ⟨y₂, hy₂⟩ ↦ ⟨y₂.ofLp, ?_⟩⟩
  · apply (WithLp.ofLp_injective 2)
    rw [directElimVec_def]
    exact hy₂
  · rw [hy₂, directElimVec_def]

/-- Euclidean residual identity for `directElimVec`. -/
theorem toEuclideanLin_directElimVec_sub_eq [DecidableEq n] {A : Matrix m n ℝ}
    {σ : n ≃ p ⊕ q} {A₁ : Matrix m p ℝ} {A₂ : Matrix m q ℝ} (C₁ : Matrix p p ℝ)
    (C₂ : Matrix p q ℝ) (hA : A * σ.toPEquiv.toMatrix = fromCols A₁ A₂)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) (y₂ : EuclideanSpace ℝ q) :
    A.toEuclideanLin (directElimVec σ C₁ C₂ d y₂) - b =
      (directElimMatrix A₁ A₂ C₁ C₂).toEuclideanLin y₂ -
        (b - (A₁ * C₁⁻¹).toEuclideanLin d) := by
  apply (WithLp.ofLp_injective 2)
  rw [directElimVec_def]
  exact mulVec_directElim_sub_eq C₁ C₂ hA b.ofLp d.ofLp y₂.ofLp

/-- **Direct-elimination reduced least-squares equivalence.** Under `IsUnit C₁`,
`C * σ.toPEquiv.toMatrix = fromCols C₁ C₂`, and `A * σ.toPEquiv.toMatrix = fromCols A₁ A₂`,
`directElimVec σ C₁ C₂ d y₂` solves `IsStrictLSESol A C b d` if and only if `y₂` solves the
unconstrained reduced problem
`(directElimMatrix A₁ A₂ C₁ C₂).IsLeastSquaresSol (b - (A₁ * C₁⁻¹).toEuclideanLin d) y₂`. -/
theorem isStrictLSESol_directElimVec_iff_isLeastSquaresSol [Fintype m] [DecidableEq n]
    {A : Matrix m n ℝ} {C : Matrix p n ℝ} {σ : n ≃ p ⊕ q}
    {A₁ : Matrix m p ℝ} {A₂ : Matrix m q ℝ} {C₁ : Matrix p p ℝ} {C₂ : Matrix p q ℝ}
    (hC₁ : IsUnit C₁) (hC : C * σ.toPEquiv.toMatrix = fromCols C₁ C₂)
    (hA : A * σ.toPEquiv.toMatrix = fromCols A₁ A₂) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) (y₂ : EuclideanSpace ℝ q) :
    IsStrictLSESol A C b d (directElimVec σ C₁ C₂ d y₂) ↔
      (directElimMatrix A₁ A₂ C₁ C₂).IsLeastSquaresSol
        (b - (A₁ * C₁⁻¹).toEuclideanLin d) y₂ := by
  refine ⟨fun hx u ↦ ?_, fun hy₂ ↦ ⟨toEuclideanLin_directElimVec hC₁ hC d y₂, fun z hz ↦ ?_⟩⟩
  · have hle := hx.norm_sub_le (toEuclideanLin_directElimVec hC₁ hC d u)
    rwa [toEuclideanLin_directElimVec_sub_eq C₁ C₂ hA,
      toEuclideanLin_directElimVec_sub_eq C₁ C₂ hA] at hle
  · obtain ⟨u, rfl⟩ := (toEuclideanLin_eq_iff_exists_directElimVec hC₁ hC d z).mp hz
    rw [toEuclideanLin_directElimVec_sub_eq C₁ C₂ hA,
      toEuclideanLin_directElimVec_sub_eq C₁ C₂ hA]
    exact hy₂ u

/-- Closed-form direct-elimination pseudoinverse solution of `IsStrictLSESol A C b d`. -/
theorem isStrictLSESol_directElimVec_pinv [Fintype m] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {C : Matrix p n ℝ} {σ : n ≃ p ⊕ q}
    {A₁ : Matrix m p ℝ} {A₂ : Matrix m q ℝ} {C₁ : Matrix p p ℝ} {C₂ : Matrix p q ℝ}
    (hC₁ : IsUnit C₁) (hC : C * σ.toPEquiv.toMatrix = fromCols C₁ C₂)
    (hA : A * σ.toPEquiv.toMatrix = fromCols A₁ A₂) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) :
    IsStrictLSESol A C b d
      (directElimVec σ C₁ C₂ d
        ((directElimMatrix A₁ A₂ C₁ C₂).pinv.toEuclideanLin
          (b - (A₁ * C₁⁻¹).toEuclideanLin d))) :=
  (isStrictLSESol_directElimVec_iff_isLeastSquaresSol hC₁ hC hA b d _).mpr
    (isLeastSquaresSol_pinv _ _)

end DirectEliminationTheory

end Papers.arxiv_2501_01655

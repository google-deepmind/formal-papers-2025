module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine J. Pearce, Anna Yesypenko, James
   Levitt, Per-Gunnar Martinsson, "Randomized Block Low-Rank Matrix Compression by Tagging",
   arXiv:2501.05528v2, https://arxiv.org/abs/2501.05528v2, DOI: https://doi.org/10.1137/25m175857x.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05528.Defs
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Numerical Experiment Benchmark Operators for Uniform BLR Compression

Formalization of the two primary benchmark matrix operators from Section 7 of
`arXiv:2501.05528v2` (*"Randomized Block Low-Rank Matrix Compression by Tagging"* by Katherine J.
Pearce, Anna Yesypenko, James Levitt, and Per-Gunnar Martinsson):

1. **2D Laplace Green's Function Kernel (`laplaceKernel2D`)**:
   the `N × N` symmetric real matrix `A_{i, j} = log ‖x_i - x_j‖` for `i ≠ j` and `A_{i, i} = 0`
   on a configuration `x : Fin N → EuclideanSpace ℝ (Fin 2)`, together with symmetry, strict
   distance monotonicity, and rigid-motion (`R x_i + c`) invariance.
2. **Sparse Frontal Schur Complement for a Thin Slab (`helmholtzSchurComplement`)**:
   the frontal Schur complement `T_ff = A_ff - A_fi * A_ii⁻¹ * A_if` eliminating internal nodes
   `Ji` in favor of frontal nodes `Jf` for a discretized Helmholtz boundary-value problem on an
   `n × n × l` slab (`N = n ^ 2` frontal unknowns, `n ^ 2 * l` total grid unknowns), together with
   its black-box fast matrix-vector product formula, exact elimination of internal degrees of
   freedom, and invertibility equivalence.

## Main declarations

- `Papers.arxiv_2501_05528.laplaceKernel2D`,
  `Papers.arxiv_2501_05528.laplaceKernel2D_diag`,
  `Papers.arxiv_2501_05528.laplaceKernel2D_offDiag`,
  `Papers.arxiv_2501_05528.isSymm_laplaceKernel2D`,
  `Papers.arxiv_2501_05528.isHermitian_laplaceKernel2D`,
  `Papers.arxiv_2501_05528.laplaceKernel2D_lt_of_dist_lt`,
  `Papers.arxiv_2501_05528.laplaceKernel2D_isometry_add`.
- `Papers.arxiv_2501_05528.helmholtzSchurComplement`,
  `Papers.arxiv_2501_05528.helmholtzSchurComplement_def`,
  `Papers.arxiv_2501_05528.helmholtzSchurComplement_mulVec`,
  `Papers.arxiv_2501_05528.fromBlocks_mulVec_elim_internal`,
  `Papers.arxiv_2501_05528.isUnit_fromBlocks_iff_helmholtzSchurComplement`,
  `Papers.arxiv_2501_05528.det_fromBlocks_eq_det_mul_helmholtzSchurComplement`,
  `Papers.arxiv_2501_05528.card_slab_front_eq`,
  `Papers.arxiv_2501_05528.card_slab_grid_eq`.

## Source correspondence

- `sec_results.tex`, Subsection 7.1 (*2D Laplace Kernel*):
  - 2D Laplace Green's function matrix `A_{ij} = \log(\|x_i - x_j\|)` (`i ≠ j`), `A_{ii} = 0`:
    `laplaceKernel2D`, `laplaceKernel2D_diag`, `laplaceKernel2D_offDiag`,
    `isSymm_laplaceKernel2D`, `isHermitian_laplaceKernel2D`, `laplaceKernel2D_lt_of_dist_lt`,
    `laplaceKernel2D_isometry_add`.
- `sec_results.tex`, Subsection 7.2 (*Sparse Schur Complement for a Thin Slab*):
  - Thin-slab grid dimensions `n × n × l` and frontal size `N = n^2`:
    `card_slab_front_eq`, `card_slab_grid_eq`, `card_thin_slab_grid_eq`.
  - Frontal Schur complement `T_{ff} = A_{ff} - A_{fi} A_{ii}^{-1} A_{if}` and fast matvec:
    `helmholtzSchurComplement`, `helmholtzSchurComplement_def`,
    `helmholtzSchurComplement_mulVec`, `fromBlocks_mulVec_elim_internal`,
    `isUnit_fromBlocks_iff_helmholtzSchurComplement`,
    `det_fromBlocks_eq_det_mul_helmholtzSchurComplement`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2501_05528

/-! ### 1. 2D Laplace Kernel Benchmark -/

section LaplaceKernel2D

/-- The `N × N` Green's function matrix of the 2D Laplace equation evaluated at points
`x : Fin N → EuclideanSpace ℝ (Fin 2)`, with off-diagonal entries `Real.log ‖x i - x j‖` and
diagonal entries equal to `0`. -/
@[nolint defsWithUnderscore]
noncomputable def laplaceKernel2D {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else Real.log ‖x i - x j‖

/-- Definitional formula for `laplaceKernel2D`. -/
theorem laplaceKernel2D_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    laplaceKernel2D x = Matrix.of fun i j ↦ if i = j then 0 else Real.log ‖x i - x j‖ :=
  by rfl

/-- Entrywise evaluation of `laplaceKernel2D`. -/
theorem laplaceKernel2D_apply {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) (i j : Fin N) :
    laplaceKernel2D x i j = if i = j then 0 else Real.log ‖x i - x j‖ :=
  by rfl

/-- Diagonal entries of the 2D Laplace kernel matrix vanish. -/
@[simp]
theorem laplaceKernel2D_diag {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    laplaceKernel2D x i i = 0 := by
  simp [laplaceKernel2D_apply]

/-- Off-diagonal entries (`i ≠ j`) of the 2D Laplace kernel matrix equal
`Real.log ‖x i - x j‖`. -/
theorem laplaceKernel2D_offDiag {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2))
    {i j : Fin N} (hij : i ≠ j) :
    laplaceKernel2D x i j = Real.log ‖x i - x j‖ := by
  simp [laplaceKernel2D_apply, hij]

/-- The 2D Laplace kernel matrix is symmetric. -/
theorem isSymm_laplaceKernel2D {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (laplaceKernel2D x).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.transpose_apply, laplaceKernel2D_offDiag x (Ne.symm hij),
      laplaceKernel2D_offDiag x hij, norm_sub_rev]

/-- The 2D Laplace kernel matrix is Hermitian over `ℝ`. -/
theorem isHermitian_laplaceKernel2D {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (laplaceKernel2D x).IsHermitian :=
  isSymm_laplaceKernel2D x

/-- Strict monotonicity of the 2D Laplace kernel in pairwise Euclidean distance: whenever
`x i ≠ x j` and `‖x i - x j‖ < ‖x u - x v‖`, we have
`laplaceKernel2D x i j < laplaceKernel2D x u v`. -/
theorem laplaceKernel2D_lt_of_dist_lt {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2))
    {i j u v : Fin N} (hxij : x i ≠ x j) (hdist : ‖x i - x j‖ < ‖x u - x v‖) :
    laplaceKernel2D x i j < laplaceKernel2D x u v := by
  have hij : i ≠ j := fun h ↦ hxij (congrArg x h)
  have hpos_ij : 0 < ‖x i - x j‖ := norm_sub_pos_iff.mpr hxij
  have hpos_uv : 0 < ‖x u - x v‖ := lt_trans hpos_ij hdist
  have hxuv : x u ≠ x v := norm_sub_pos_iff.mp hpos_uv
  have huv : u ≠ v := fun h ↦ hxuv (congrArg x h)
  rw [laplaceKernel2D_offDiag x hij, laplaceKernel2D_offDiag x huv]
  exact Real.log_lt_log hpos_ij hdist

/-- Rigid-motion invariance of the 2D Laplace kernel: transforming the point configuration by any
linear isometry equivalence `R` and translation `c` leaves `laplaceKernel2D` unchanged. -/
theorem laplaceKernel2D_isometry_add {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    laplaceKernel2D (fun i ↦ R (x i) + c) = laplaceKernel2D x := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · rw [laplaceKernel2D_offDiag _ hij, laplaceKernel2D_offDiag _ hij]
    have hsub : (R (x i) + c) - (R (x j) + c) = R (x i - x j) := by
      rw [add_sub_add_right_eq_sub, ← map_sub]
    rw [hsub, R.norm_map]

/-- Linear-isometry invariance of the 2D Laplace kernel. -/
theorem laplaceKernel2D_isometry {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    laplaceKernel2D (fun i ↦ R (x i)) = laplaceKernel2D x := by
  simpa using laplaceKernel2D_isometry_add x R 0

/-- Translation invariance of the 2D Laplace kernel. -/
theorem laplaceKernel2D_add {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    laplaceKernel2D (fun i ↦ x i + c) = laplaceKernel2D x := by
  simpa using laplaceKernel2D_isometry_add x (LinearIsometryEquiv.refl ℝ _) c

end LaplaceKernel2D

/-! ### 2. Sparse Schur Complement for a Thin Slab -/

section HelmholtzSchurComplement

/-- The dense frontal Schur complement `T_ff = A_ff - A_fi * A_ii⁻¹ * A_if` obtained by
eliminating internal degrees of freedom `Ji` in favor of frontal degrees of freedom `Jf` in a
thin-slab discretization of the Helmholtz boundary-value problem. -/
@[nolint defsWithUnderscore]
noncomputable def helmholtzSchurComplement {Jf Ji : Type*} [Fintype Ji] [DecidableEq Ji]
    {𝕜 : Type*} [Field 𝕜]
    (Aff : Matrix Jf Jf 𝕜) (Afi : Matrix Jf Ji 𝕜) (Aif : Matrix Ji Jf 𝕜)
    (Aii : Matrix Ji Ji 𝕜) : Matrix Jf Jf 𝕜 :=
  Matrix.genSchurComplement₂₂ Aff Afi Aif Aii⁻¹

/-- Definitional formula for `helmholtzSchurComplement`: `Aff - Afi * Aii⁻¹ * Aif`. -/
theorem helmholtzSchurComplement_def {Jf Ji : Type*} [Fintype Ji] [DecidableEq Ji]
    {𝕜 : Type*} [Field 𝕜]
    (Aff : Matrix Jf Jf 𝕜) (Afi : Matrix Jf Ji 𝕜) (Aif : Matrix Ji Jf 𝕜)
    (Aii : Matrix Ji Ji 𝕜) :
    helmholtzSchurComplement Aff Afi Aif Aii = Aff - Afi * Aii⁻¹ * Aif :=
  by rfl

/-- Entrywise formula for `helmholtzSchurComplement`. -/
@[simp, grind =]
theorem helmholtzSchurComplement_apply {Jf Ji : Type*} [Fintype Ji] [DecidableEq Ji]
    {𝕜 : Type*} [Field 𝕜]
    (Aff : Matrix Jf Jf 𝕜) (Afi : Matrix Jf Ji 𝕜) (Aif : Matrix Ji Jf 𝕜)
    (Aii : Matrix Ji Ji 𝕜) (i j : Jf) :
    helmholtzSchurComplement Aff Afi Aif Aii i j =
      Aff i j - (Afi * Aii⁻¹ * Aif) i j :=
  by rfl

/-- Black-box matrix-vector product formula for the frontal Schur complement: applying
`helmholtzSchurComplement Aff Afi Aif Aii` to `x : Jf → 𝕜` evaluates as
`Aff *ᵥ x - Afi *ᵥ (Aii⁻¹ *ᵥ (Aif *ᵥ x))` without explicitly forming `T_ff`. -/
theorem helmholtzSchurComplement_mulVec {Jf Ji : Type*} [Fintype Jf] [Fintype Ji]
    [DecidableEq Ji] {𝕜 : Type*} [Field 𝕜]
    (Aff : Matrix Jf Jf 𝕜) (Afi : Matrix Jf Ji 𝕜) (Aif : Matrix Ji Jf 𝕜)
    (Aii : Matrix Ji Ji 𝕜) (x : Jf → 𝕜) :
    helmholtzSchurComplement Aff Afi Aif Aii *ᵥ x =
      Aff *ᵥ x - Afi *ᵥ (Aii⁻¹ *ᵥ (Aif *ᵥ x)) := by
  rw [helmholtzSchurComplement_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

/-- Exact elimination of internal degrees of freedom: when the internal block `Aii` is a unit,
lifting a frontal vector `uf : Jf → 𝕜` via `ui = -(Aii⁻¹ *ᵥ (Aif *ᵥ uf))` annihilates the
internal residual in the block system `Matrix.fromBlocks Aff Afi Aif Aii` and reduces the frontal
action to `helmholtzSchurComplement Aff Afi Aif Aii *ᵥ uf`. -/
theorem fromBlocks_mulVec_elim_internal {Jf Ji : Type*} [Fintype Jf] [Fintype Ji]
    [DecidableEq Ji] {𝕜 : Type*} [Field 𝕜]
    (Aff : Matrix Jf Jf 𝕜) (Afi : Matrix Jf Ji 𝕜) (Aif : Matrix Ji Jf 𝕜)
    {Aii : Matrix Ji Ji 𝕜} (hunit : IsUnit Aii) (uf : Jf → 𝕜) :
    Matrix.fromBlocks Aff Afi Aif Aii *ᵥ Sum.elim uf (-(Aii⁻¹ *ᵥ (Aif *ᵥ uf))) =
      Sum.elim (helmholtzSchurComplement Aff Afi Aif Aii *ᵥ uf) 0 := by
  have hdet : IsUnit Aii.det := (Matrix.isUnit_iff_isUnit_det Aii).mp hunit
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.mulVec_neg, Matrix.mulVec_neg, ← sub_eq_add_neg, ← sub_eq_add_neg,
    ← helmholtzSchurComplement_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Aii hdet,
    Matrix.one_mulVec, sub_self]

/-- Solution lifting for the block system: if `uf` solves the reduced Schur complement equation
`helmholtzSchurComplement Aff Afi Aif Aii *ᵥ uf = ff` and `Aii` is a unit, then
`Sum.elim uf (-(Aii⁻¹ *ᵥ (Aif *ᵥ uf)))` solves the full block system with right-hand side
`Sum.elim ff 0`. -/
theorem fromBlocks_mulVec_solve_of_schur {Jf Ji : Type*} [Fintype Jf] [Fintype Ji]
    [DecidableEq Ji] {𝕜 : Type*} [Field 𝕜]
    (Aff : Matrix Jf Jf 𝕜) (Afi : Matrix Jf Ji 𝕜) (Aif : Matrix Ji Jf 𝕜)
    {Aii : Matrix Ji Ji 𝕜} (hunit : IsUnit Aii) (uf ff : Jf → 𝕜)
    (hschur : helmholtzSchurComplement Aff Afi Aif Aii *ᵥ uf = ff) :
    Matrix.fromBlocks Aff Afi Aif Aii *ᵥ Sum.elim uf (-(Aii⁻¹ *ᵥ (Aif *ᵥ uf))) =
      Sum.elim ff 0 := by
  rw [fromBlocks_mulVec_elim_internal Aff Afi Aif hunit uf, hschur]

/-- When the internal block `Aii` is a unit, the full slab block matrix
`Matrix.fromBlocks Aff Afi Aif Aii` is a unit if and only if the frontal Schur complement
`helmholtzSchurComplement Aff Afi Aif Aii` is a unit. -/
theorem isUnit_fromBlocks_iff_helmholtzSchurComplement {Jf Ji : Type*} [Fintype Jf] [Fintype Ji]
    [DecidableEq Jf] [DecidableEq Ji] {𝕜 : Type*} [Field 𝕜]
    (Aff : Matrix Jf Jf 𝕜) (Afi : Matrix Jf Ji 𝕜) (Aif : Matrix Ji Jf 𝕜)
    {Aii : Matrix Ji Ji 𝕜} (hunit : IsUnit Aii) :
    IsUnit (Matrix.fromBlocks Aff Afi Aif Aii) ↔
      IsUnit (helmholtzSchurComplement Aff Afi Aif Aii) := by
  cases hunit.nonempty_invertible
  rw [Matrix.isUnit_fromBlocks_iff_of_invertible₂₂, Matrix.invOf_eq_nonsing_inv,
    helmholtzSchurComplement_def]

/-- Schur determinant factorization for the slab block matrix when `Aii` is a unit: the
determinant of `Matrix.fromBlocks Aff Afi Aif Aii` equals
`Aii.det * (helmholtzSchurComplement Aff Afi Aif Aii).det`. -/
theorem det_fromBlocks_eq_det_mul_helmholtzSchurComplement {Jf Ji : Type*}
    [Fintype Jf] [Fintype Ji] [DecidableEq Jf] [DecidableEq Ji] {𝕜 : Type*} [Field 𝕜]
    (Aff : Matrix Jf Jf 𝕜) (Afi : Matrix Jf Ji 𝕜) (Aif : Matrix Ji Jf 𝕜)
    {Aii : Matrix Ji Ji 𝕜} (hunit : IsUnit Aii) :
    (Matrix.fromBlocks Aff Afi Aif Aii).det =
      Aii.det * (helmholtzSchurComplement Aff Afi Aif Aii).det := by
  cases hunit.nonempty_invertible
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, helmholtzSchurComplement_def]

/-- The frontal face of an `n × n × l` slab discretization has `n ^ 2` degrees of freedom. -/
theorem card_slab_front_eq (n : ℕ) : Fintype.card (Fin n × Fin n) = n ^ 2 := by
  simp [sq]

/-- The full `n × n × l` slab discretization has `n ^ 2 * l` degrees of freedom. -/
theorem card_slab_grid_eq (n l : ℕ) : Fintype.card (Fin n × Fin n × Fin l) = n ^ 2 * l := by
  simp [sq, mul_assoc]

/-- For a thin slab of fixed thickness `l = 10` and `n × n` front, the total discretization grid
has `n ^ 2 * 10` degrees of freedom. -/
theorem card_thin_slab_grid_eq (n : ℕ) : Fintype.card (Fin n × Fin n × Fin 10) = n ^ 2 * 10 :=
  card_slab_grid_eq n 10

end HelmholtzSchurComplement

/-! ### 3. Non-Vacuity Witnesses on Benchmark Configurations -/

section BenchmarkWitnesses

/-- Non-vacuity witness for the 2D Laplace kernel on two distinct points in `[0, 1]^2`:
`x₀ = (0, 0)` and `x₁ = (1/2, 0)` have vanishing diagonal entries and strictly negative
off-diagonal entry `Real.log (1 / 2) < 0`. -/
theorem exists_laplaceKernel2D_unitSquare_witness :
    ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 2),
      x 0 ≠ x 1 ∧ laplaceKernel2D x 0 0 = 0 ∧ laplaceKernel2D x 0 1 < 0 := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1 / 2, 0]]
  have hnorm : ‖x 0 - x 1‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [x, Fin.sum_univ_two]
  have hxne : x 0 ≠ x 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hnorm
    norm_num at hnorm
  refine ⟨x, hxne, laplaceKernel2D_diag x 0, ?_⟩
  rw [laplaceKernel2D_offDiag x (by decide), hnorm]
  exact Real.log_neg (by norm_num) (by norm_num)

/-- Non-vacuity witness for the frontal Schur complement on a `1 + 1` block matrix over `ℚ`:
for `Aff = 4`, `Afi = -1`, `Aif = -1`, `Aii = 2`, the internal block `Aii` is a unit and
`helmholtzSchurComplement Aff Afi Aif Aii 0 0 = 7 / 2`. -/
theorem exists_helmholtzSchurComplement_witness :
    ∃ (Aff Afi Aif Aii : Matrix (Fin 1) (Fin 1) ℚ),
      IsUnit Aii ∧ helmholtzSchurComplement Aff Afi Aif Aii 0 0 = 7 / 2 := by
  refine ⟨Matrix.of fun _ _ ↦ 4, Matrix.of fun _ _ ↦ -1, Matrix.of fun _ _ ↦ -1,
    Matrix.of fun _ _ ↦ 2, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det]
    simp
  · have hinv : (Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℚ)))⁻¹ = Matrix.of fun _ _ ↦ 1 / 2 := by
      rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]
      ext i j
      rw [Subsingleton.elim i j]
      simp
    simp [helmholtzSchurComplement_apply, hinv, Matrix.mul_apply]
    norm_num

end BenchmarkWitnesses

end Papers.arxiv_2501_05528

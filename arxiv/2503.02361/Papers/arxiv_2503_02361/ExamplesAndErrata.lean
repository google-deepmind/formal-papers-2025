module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Masoudi, Davod Khojasteh Salkuyeh,
   "Positive semidefinite and positive semidefinite splitting iteration methods for solving
   nonsingular positive semidefinite systems", arXiv:2503.02361,
   https://arxiv.org/abs/2503.02361, DOI: https://doi.org/10.4208/nmtma.OA-2025-0134. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2503_02361.ChoicesAndPreconditioners

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Numerical Examples and Formalization Notes Witnesses for the PPS Method

This module formalizes the algebraic constructions, positive-(semi)definiteness proofs, sparsity
comparisons, and variational equivalences for Examples 6.1, 6.2, and 6.3 of Section 6 in Masoudi
and Salkuyeh (`NMTA0134.tex`, `arXiv:2503.02361v2`), together with compiling counterexamples and
sharp repairs for the formalization notes in `README.md`.

## Main declarations

- `test2W`, `test2T`, `test2W_and_test2T_eq_kronecker`, `posDef_test2W`, `posDef_test2T`,
  `test2BlockA`, `test2RHS`, `complex_system_iff_real_fromBlocks`,
  `isStrictlyAccretive_test2BlockA`, `test2_nnz_diag_eq`: Example 6.1 (complex symmetric linear
  system (32) built on `NumericalAnalysis.dirichletLaplacian2DMatrix` and
  `Matrix.dirichletLaplacian1D`, and its real $2 \times 2$ block reformulation).
- `test5RHS`, `test5_exact_sol`, `isPPSplitting_spps1_skew_saddlePoint`,
  `isPPSplitting_spps2_skew_saddlePoint`: Example 6.2 right-hand side $b = \mathcal{A} e$ and
  SPPS1/SPPS2 splitting validity for generalized saddle-point matrices with skew-symmetric
  off-diagonal blocks.
- `test6BlurK`, `test6BlurK_apply`, `isToeplitz_test6BlurK`, `test6DerivG`, `isSymm_test6BlurK`,
  `isSymm_test6DerivG`, `posDef_id_kronecker_id`,
  `posSemidef_id_kronecker_conjTranspose_mul_self`,
  `posDef_id_kronecker_conjTranspose_mul_self_add_smul`, `rest_saddlePoint_iff_normalEq`,
  `isAccretive_rest_saddlePoint`, `isPPSplitting_spps1_rest`, `nnz_id_kronecker_id`,
  `test6_nnz_diag_lt`, `restObjective`, `restObjective_add_sub`,
  `isMinOn_restObjective_iff_normalEq`, `existsUnique_isMinOn_restObjective`,
  `rest_saddlePoint_iff_isMinOn_restObjective`: Example 6.3 image-restoration Gaussian Toeplitz
  blur, periodic second-difference matrix, sparsity inequality $\mathrm{nnz}(A) < \mathrm{nnz}(D)$
  (using canonical `Matrix.nnz`), and equivalence between Equation (39) and the saddle-point
  system (using canonical `Matrix.vec` and `Matrix.vecLinearEquiv`).
- `erratum1_test1_counterexample`, `erratum1_repair_neither_pd`, `erratum2_rem39_counterexample`,
  `erratum2_spectrum_repair`, `erratum3_saddlePoint_counterexample`, `erratum3_eqqA_repair`,
  `erratum4_nonconvergentPsd_counterexample`, `erratum5_test6_mu_sq_counterexample`: compiling
  counterexamples and repairs for the formalization notes in `README.md#formalization-notes`.

## Source correspondence

- `NMTA0134.tex` (`arXiv:2503.02361v2`):
  - Section 6, Example 6.1, Equation (32): `Test2`.
  - Section 6, Example 6.2, Equation (37) and SPPS2 saddle-point structure: `Test5`.
  - Section 6, Example 6.3, Equation (39) and Table 1: `Test6`, `ImageRestorationFrobenius`.
  - Section 3 & Section 6 formalization notes witnesses and repairs:
    `SourceErrataCounterexamplesAndRepairs`.
-/

public section

noncomputable section

open Filter
open scoped ComplexOrder ENNReal MatrixOrder InnerProductSpace Matrix Kronecker

namespace Papers.arxiv_2503_02361

section SharedHelpers

private lemma real_smul_posDef {r : ℝ} (hr : 0 < r) {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.PosDef) : ((r : ℂ) • A).PosDef := by
  simpa [RCLike.real_smul_eq_coe_smul] using hA.smul hr

private lemma real_smul_posSemidef {r : ℝ} (hr : 0 ≤ r) {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : ((r : ℂ) • A).PosSemidef := by
  simpa [RCLike.real_smul_eq_coe_smul] using hA.smul hr

private lemma posDef_map_ofReal {ι : Type*} [Finite ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (M.map Complex.ofReal).PosDef := by
  let _ := Fintype.ofFinite ι
  have hH : (M.map Complex.ofReal).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply]; simpa using hM.isHermitian.apply i j
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  have hre : (star v ⬝ᵥ (M.map Complex.ofReal) *ᵥ v).re =
      (fun i ↦ (v i).re) ⬝ᵥ M *ᵥ (fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ M *ᵥ (fun i ↦ (v i).im) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.re_sum, Finset.mul_sum,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Pi.star_apply,
      Complex.star_def, Complex.conj_re, Complex.conj_im, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hvr_ne : (fun i ↦ (v i).re) ≠ 0 ∨ (fun i ↦ (v i).im) ≠ 0 := by
    by_contra h; push Not at h
    exact hv (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  have hpos : 0 < (star v ⬝ᵥ (M.map Complex.ofReal) *ᵥ v).re := by
    rw [hre]; rcases hvr_ne with hr | hi
    · exact add_pos_of_pos_of_nonneg (hM.dotProduct_mulVec_pos hr)
        (hM.posSemidef.dotProduct_mulVec_nonneg _)
    · exact add_pos_of_nonneg_of_pos (hM.posSemidef.dotProduct_mulVec_nonneg _)
        (hM.dotProduct_mulVec_pos hi)
  exact Complex.lt_def.mpr ⟨by simpa using hpos,
    (RCLike.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm v v)).symm⟩

private lemma eq_zero_of_add_conjTranspose_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsStrictlyAccretive) {v : ι → ℂ}
    (hv : (X + Xᴴ) *ᵥ v = 0) : v = 0 := by
  by_contra hne
  have hpos :=
    (Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hX).dotProduct_mulVec_pos hne
  rw [hv, dotProduct_zero] at hpos; exact lt_irrefl _ hpos

end SharedHelpers

section NumericalExamples

section Test2

/-- Real part `W = K + ((3 - √3) / τ) I` of the complex linear system in Example `test2`, where
`K = I_m ⊗ V_m + V_m ⊗ I_m` (`NumericalAnalysis.dirichletLaplacian2DMatrix` with mesh size
`h = 1 / (m + 1)`). -/
def test2W (m : ℕ) (τ : ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  NumericalAnalysis.dirichletLaplacian2DMatrix m m (1 / ((m : ℝ) + 1)) (1 / ((m : ℝ) + 1)) +
    ((3 - Real.sqrt 3) / τ) • 1

/-- Imaginary-coefficient part `T = K + ((3 + √3) / τ) I` in Example `test2`, where
`K = I_m ⊗ V_m + V_m ⊗ I_m` (`NumericalAnalysis.dirichletLaplacian2DMatrix` with mesh size
`h = 1 / (m + 1)`). -/
def test2T (m : ℕ) (τ : ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  NumericalAnalysis.dirichletLaplacian2DMatrix m m (1 / ((m : ℝ) + 1)) (1 / ((m : ℝ) + 1)) +
    ((3 + Real.sqrt 3) / τ) • 1

/-- Explicit Kronecker-sum expansion `K = I_m ⊗ V_m + V_m ⊗ I_m` for `test2W` and `test2T` in
terms of the canonical 1D Dirichlet Laplacian `V_m = Matrix.dirichletLaplacian1D m (1 / (m + 1))`
(`NMTA0134.tex`, Example 6.1). -/
theorem test2W_and_test2T_eq_kronecker (m : ℕ) (τ : ℝ) :
    let V := Matrix.dirichletLaplacian1D m (1 / ((m : ℝ) + 1))
    test2W m τ = (1 ⊗ₖ V + V ⊗ₖ 1) + ((3 - Real.sqrt 3) / τ) • 1 ∧
      test2T m τ = (1 ⊗ₖ V + V ⊗ₖ 1) + ((3 + Real.sqrt 3) / τ) • 1 := by
  intro V
  rw [test2W, test2T, NumericalAnalysis.dirichletLaplacian2DMatrix_def, Matrix.kroneckerSum_def,
    show Matrix.dirichletLaplacian1D m (1 / ((m : ℝ) + 1)) = V from rfl, add_comm (V ⊗ₖ 1) (1 ⊗ₖ V)]
  exact ⟨rfl, rfl⟩

/-- `test2W m τ` is symmetric positive definite whenever `0 < τ`. -/
theorem posDef_test2W (m : ℕ) {τ : ℝ} (hτ : 0 < τ) : (test2W m τ).PosDef :=
  (NumericalAnalysis.posDef_dirichletLaplacian2DMatrix m m (by positivity) (by positivity)).add
    (Matrix.PosDef.one.smul (div_pos (by
      nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]) hτ))

/-- `test2T m τ` is symmetric positive definite whenever `0 < τ`. -/
theorem posDef_test2T (m : ℕ) {τ : ℝ} (hτ : 0 < τ) : (test2T m τ).PosDef :=
  (NumericalAnalysis.posDef_dirichletLaplacian2DMatrix m m (by positivity) (by positivity)).add
    (Matrix.PosDef.one.smul (div_pos (by positivity [Real.sqrt_nonneg 3]) hτ))

/-- Real `2 × 2` block matrix `[[W, -T], [T, W]]` corresponding to `W + i T`. -/
def test2BlockA (m : ℕ) (τ : ℝ) :
    Matrix ((Fin m × Fin m) ⊕ (Fin m × Fin m)) ((Fin m × Fin m) ⊕ (Fin m × Fin m)) ℝ :=
  Matrix.fromBlocks (test2W m τ) (-test2T m τ) (test2T m τ) (test2W m τ)

/-- Right-hand side vector `b_j = (1 - i) j / (τ (j + 1)²)` for Example `test2`. -/
def test2RHS (m : ℕ) (τ : ℝ) : (Fin m × Fin m) → ℂ := fun p ↦
  let j : ℂ := ((finProdFinEquiv p).1 : ℂ) + 1
  (1 - Complex.I) * j / ((τ : ℂ) * (j + 1) ^ 2)

/-- Equivalence between `(W + i T) x = b` and the real block system
`[[W, -T], [T, W]] [Re x; Im x] = [Re b; Im b]`. -/
theorem complex_system_iff_real_fromBlocks {ι : Type*} [Fintype ι]
    (W T : Matrix ι ι ℝ) (x b : ι → ℂ) :
    (W.map Complex.ofReal + Complex.I • T.map Complex.ofReal) *ᵥ x = b ↔
      Matrix.fromBlocks W (-T) T W *ᵥ
          Sum.elim (fun i ↦ (x i).re) (fun i ↦ (x i).im) =
        Sum.elim (fun i ↦ (b i).re) (fun i ↦ (b i).im) := by
  simp only [Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  constructor
  · intro h; congr 1 <;> ext i <;> have hi := congrFun h i
    · simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec, dotProduct,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg] using congrArg Complex.re hi
    · simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec, dotProduct,
        Finset.sum_add_distrib, add_comm] using congrArg Complex.im hi
  · intro h; ext i; apply Complex.ext
    · simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec, dotProduct,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg] using
          congrFun (congrArg (fun f ↦ f ∘ Sum.inl) h) i
    · simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec, dotProduct,
        Finset.sum_add_distrib, add_comm] using congrFun (congrArg (fun f ↦ f ∘ Sum.inr) h) i

/-- `test2BlockA m τ` (lifted to `ℂ`) is strictly accretive (PD) for `0 < τ`. -/
theorem isStrictlyAccretive_test2BlockA (m : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ((test2BlockA m τ).map Complex.ofReal).IsStrictlyAccretive := by
  have hW := posDef_map_ofReal (posDef_test2W m hτ)
  have hWsym : ∀ i j, test2W m τ j i = test2W m τ i j := (posDef_test2W m hτ).isHermitian.apply
  have hTsym : ∀ i j, test2T m τ j i = test2T m τ i j := (posDef_test2T m hτ).isHermitian.apply
  have hsum : (test2BlockA m τ).map Complex.ofReal + ((test2BlockA m τ).map Complex.ofReal)ᴴ =
      Matrix.fromBlocks ((2 : ℂ) • (test2W m τ).map Complex.ofReal) 0 0
        ((2 : ℂ) • (test2W m τ).map Complex.ofReal) := by
    ext (i | i) (j | j) <;>
      simp [test2BlockA, Matrix.conjTranspose_apply, hWsym, hTsym, two_mul]
  rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, hsum]
  exact posDef_fromBlocks_diag (real_smul_posDef two_pos hW) (real_smul_posDef two_pos hW)

/-- In Example `test2`, the diagonal blocks have equal nonzero counts: `nnz A = nnz D`. -/
theorem test2_nnz_diag_eq (m : ℕ) (τ : ℝ) :
    (test2BlockA m τ).toBlocks₁₁.nnz = (test2BlockA m τ).toBlocks₂₂.nnz := by rfl

end Test2

section Test5

/-- Manufactured right-hand side `b = M *ᵥ e` with `e = (1, ..., 1)` for Example `test5`. -/
def test5RHS {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : ι → ℂ := M *ᵥ fun _ ↦ 1

/-- When `M` is invertible, `M⁻¹ *ᵥ test5RHS M = (1, ..., 1)`. -/
theorem test5_exact_sol {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : IsUnit M) : M⁻¹ *ᵥ test5RHS M = fun _ ↦ 1 := by
  rw [test5RHS, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM), Matrix.one_mulVec]

/-- For any generalized saddle-point matrix `[[A, B], [-Bᴴ, D]]` with `A` accretive and `D` HPSD,
the SPPS1 pair `(spps1P1 D, spps1P2 A B (-Bᴴ))` is a valid PP splitting. -/
theorem isPPSplitting_spps1_skew_saddlePoint {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} (B : Matrix ι κ ℂ) {D : Matrix κ κ ℂ}
    (hA : A.IsAccretive) (hD : D.PosSemidef) :
    IsPPSplitting (Matrix.fromBlocks A B (-Bᴴ) D) (spps1P1 D) (spps1P2 A B (-Bᴴ)) := by
  refine isPPSplitting_spps1 ((isHermitian_posSemidef_iff_isAccretive hD.isHermitian).mp hD) ?_
  have hS : (Matrix.fromBlocks (0 : Matrix ι ι ℂ) B (-Bᴴ) 0)ᴴ =
      -(Matrix.fromBlocks (0 : Matrix ι ι ℂ) B (-Bᴴ) 0) := by
    ext (i | i) (j | j) <;> simp [Matrix.conjTranspose_apply]
  have hAacc : (Matrix.fromBlocks A 0 0 (0 : Matrix κ κ ℂ)).IsAccretive :=
    isAccretive_fromBlocks_diag hA isAccretive_zero
  rw [show spps1P2 A B (-Bᴴ) = Matrix.fromBlocks A 0 0 (0 : Matrix κ κ ℂ) +
      Matrix.fromBlocks 0 B (-Bᴴ) 0 by rw [spps1P2_def]; ext (i | i) (j | j) <;> simp]
  exact isAccretive_add hAacc (isAccretive_of_skewHermitian hS)

/-- For any generalized saddle-point matrix `[[A, B], [-Bᴴ, D]]` with `A` accretive and `D` HPSD,
the SPPS2 pair `(spps2P1 A, spps2P2 B (-Bᴴ) D)` is a valid PP splitting. -/
theorem isPPSplitting_spps2_skew_saddlePoint {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} (B : Matrix ι κ ℂ) {D : Matrix κ κ ℂ}
    (hA : A.IsAccretive) (hD : D.PosSemidef) :
    IsPPSplitting (Matrix.fromBlocks A B (-Bᴴ) D) (spps2P1 A) (spps2P2 B (-Bᴴ) D) := by
  refine isPPSplitting_spps2 hA ?_
  have hS : (Matrix.fromBlocks (0 : Matrix ι ι ℂ) B (-Bᴴ) 0)ᴴ =
      -(Matrix.fromBlocks (0 : Matrix ι ι ℂ) B (-Bᴴ) 0) := by
    ext (i | i) (j | j) <;> simp [Matrix.conjTranspose_apply]
  have hDacc : (Matrix.fromBlocks (0 : Matrix ι ι ℂ) 0 0 D).IsAccretive :=
    isAccretive_fromBlocks_diag isAccretive_zero
      ((isHermitian_posSemidef_iff_isAccretive hD.isHermitian).mp hD)
  rw [show spps2P2 B (-Bᴴ) D = Matrix.fromBlocks (0 : Matrix ι ι ℂ) 0 0 D +
      Matrix.fromBlocks 0 B (-Bᴴ) 0 by rw [spps2P2_def]; ext (i | i) (j | j) <;> simp]
  exact isAccretive_add hDacc (isAccretive_of_skewHermitian hS)

end Test5

section Test6

/-- Gaussian Toeplitz blur matrix `K` with entries `(σ √(2π))⁻¹ exp(-|i - j|² / (2σ²))`. -/
def test6BlurK (p : ℕ) (σ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.toeplitz p fun d : ℤ ↦
    (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-((d : ℝ) ^ 2) / (2 * σ ^ 2))

/-- Entrywise formula for `test6BlurK`. -/
theorem test6BlurK_apply (p : ℕ) (σ : ℝ) (i j : Fin p) :
    test6BlurK p σ i j =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(((i : ℝ) - j) ^ 2) / (2 * σ ^ 2)) := by
  simp only [test6BlurK, Matrix.toeplitz_apply, Int.cast_sub, Int.cast_natCast]
  rw [show ((j : ℝ) - (i : ℝ)) ^ 2 = ((i : ℝ) - j) ^ 2 by ring]

/-- `test6BlurK p σ` is Toeplitz. -/
theorem isToeplitz_test6BlurK (p : ℕ) (σ : ℝ) : (test6BlurK p σ).IsToeplitz :=
  Matrix.isToeplitz_toeplitz p _

/-- Periodic second-difference regularization matrix `G` in Example `test6`. -/
def test6DerivG (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ if i = j then -2
    else if Int.natAbs ((i : ℤ) - j) = 1 ∨ Int.natAbs ((i : ℤ) - j) = p - 1 then 1 else 0

/-- `test6BlurK p σ` is symmetric. -/
theorem isSymm_test6BlurK (p : ℕ) (σ : ℝ) : (test6BlurK p σ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, test6BlurK_apply,
    show ((j : ℝ) - i) ^ 2 = ((i : ℝ) - j) ^ 2 by ring]

/-- `test6DerivG p` is symmetric. -/
theorem isSymm_test6DerivG (p : ℕ) : (test6DerivG p).IsSymm := by
  ext i j; have h1 : Int.natAbs ((j : ℤ) - i) = Int.natAbs ((i : ℤ) - j) := by
    rw [← Int.natAbs_neg, neg_sub]
  simp [test6DerivG, eq_comm, h1]

/-- Kronecker product `I_q ⊗ I_p` is HPD. -/
theorem posDef_id_kronecker_id (p q : ℕ) :
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).PosDef :=
  Matrix.PosDef.one.kronecker Matrix.PosDef.one

private lemma kronecker_conjTranspose_eq {p q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ)
    (B : Matrix (Fin p) (Fin p) ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

/-- Kronecker product `I_q ⊗ (Gᴴ * G)` is HPSD. -/
theorem posSemidef_id_kronecker_conjTranspose_mul_self {p q : ℕ} (G : Matrix (Fin p) (Fin p) ℂ) :
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Gᴴ * G)).PosSemidef := by
  have h : ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ G)ᴴ * (1 ⊗ₖ G) = 1 ⊗ₖ (Gᴴ * G) := by
    rw [kronecker_conjTranspose_eq, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  rw [← h]; exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Regularized normal operator `I_q ⊗ (Kᴴ K + μ Gᴴ G)` is HPD when `0 < μ` and `IsUnit K`. -/
theorem posDef_id_kronecker_conjTranspose_mul_self_add_smul {p q : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (K G : Matrix (Fin p) (Fin p) ℂ) (hK : IsUnit K) :
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Kᴴ * K + (μ : ℂ) • (Gᴴ * G))).PosDef :=
  Matrix.PosDef.one.kronecker
    ((Matrix.PosDef.conjTranspose_mul_self K
      (Matrix.mulVec_injective_iff_isUnit.mpr hK)).add_posSemidef
      (real_smul_posSemidef hμ.le (Matrix.posSemidef_conjTranspose_mul_self G)))

/-- Equivalence between the block saddle-point system with bottom-right block `μ (I_q ⊗ (Gᴴ G))`
and the normal equations `(Kᴴ K + μ Gᴴ G) X = Kᴴ F` together with `y₁ = (F - K X).vec` for
`X = (Matrix.vecLinearEquiv ℂ (Fin p) (Fin q)).symm y₂`. -/
theorem rest_saddlePoint_iff_normalEq {p q : ℕ} (K G : Matrix (Fin p) (Fin p) ℂ)
    (F : Matrix (Fin p) (Fin q) ℂ) (μ : ℂ) (y₁ y₂ : Fin q × Fin p → ℂ) :
    Matrix.fromBlocks ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ))
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ K) (-((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Kᴴ))
        (μ • ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Gᴴ * G))) *ᵥ Sum.elim y₁ y₂ =
        Sum.elim F.vec 0 ↔
      y₁ = (F - K * (Matrix.vecLinearEquiv ℂ (Fin p) (Fin q)).symm y₂).vec ∧
        (Kᴴ * K + μ • (Gᴴ * G)) * (Matrix.vecLinearEquiv ℂ (Fin p) (Fin q)).symm y₂ = Kᴴ * F := by
  let X : Matrix (Fin p) (Fin q) ℂ := (Matrix.vecLinearEquiv ℂ (Fin p) (Fin q)).symm y₂
  have hX_vec : X.vec = y₂ := by
    rw [← Matrix.coe_vecLinearEquiv, LinearEquiv.apply_symm_apply]
  have h1kron : ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) = 1 := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; by_cases h1 : j₁ = j₂ <;> by_cases h2 : i₁ = i₂ <;>
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h1, h2]
  have hsmul : μ • ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Gᴴ * G)) =
      (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (μ • (Gᴴ * G)) := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; by_cases h1 : j₁ = j₂ <;> simp [Matrix.kroneckerMap_apply, h1]
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, h1kron, Matrix.one_mulVec,
    Matrix.neg_mulVec, hsmul, ← hX_vec, Matrix.vecLinearEquiv_symm_vec X,
    ← Matrix.vec_mul_eq_mulVec K X, ← Matrix.vec_mul_eq_mulVec (μ • (Gᴴ * G)) X]
  constructor
  · intro h
    have h1 := congrArg (fun f ↦ f ∘ Sum.inl) h; have h2 := congrArg (fun f ↦ f ∘ Sum.inr) h
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h1 h2
    have hy₁ : y₁ = (F - K * X).vec := by rw [Matrix.vec_sub]; exact eq_sub_of_add_eq h1
    rw [hy₁, ← Matrix.vec_mul_eq_mulVec Kᴴ (F - K * X), ← Matrix.vec_neg, ← Matrix.vec_add,
      Matrix.vec_eq_zero_iff] at h2
    refine ⟨hy₁, eq_of_sub_eq_zero ?_⟩
    calc (Kᴴ * K + μ • (Gᴴ * G)) * X - Kᴴ * F
        = -(Kᴴ * (F - K * X)) + (μ • (Gᴴ * G)) * X := by
            simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = 0 := h2
  · rintro ⟨hy₁, hnorm⟩
    have hn : -(Kᴴ * (F - K * X)) + (μ • (Gᴴ * G)) * X = 0 := by
      calc -(Kᴴ * (F - K * X)) + (μ • (Gᴴ * G)) * X
          = (Kᴴ * K + μ • (Gᴴ * G)) * X - Kᴴ * F := by
              simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]; abel
        _ = 0 := by rw [hnorm, sub_self]
    rw [hy₁, ← Matrix.vec_mul_eq_mulVec Kᴴ (F - K * X), ← Matrix.vec_neg]
    simp only [← Matrix.vec_add, sub_add_cancel, hn, Matrix.vec_zero]

/-- The image-restoration saddle-point matrix is accretive whenever `0 ≤ μ`. -/
theorem isAccretive_rest_saddlePoint {p q : ℕ} (K G : Matrix (Fin p) (Fin p) ℂ) {μ : ℝ}
    (hμ : 0 ≤ μ) :
    (Matrix.fromBlocks ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ))
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ K) (-((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Kᴴ))
      ((μ : ℂ) • ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Gᴴ * G)))).IsAccretive := by
  let I₁ := (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)
  let B₁ := (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ K
  let B₂ := (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Kᴴ
  let D₁ := (μ : ℂ) • ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Gᴴ * G))
  have hdiag : (Matrix.fromBlocks I₁ 0 0 D₁).IsAccretive := isAccretive_fromBlocks_diag
    (isStrictlyAccretive_of_posDef (posDef_id_kronecker_id p q)).isAccretive
    (isAccretive_smul_of_nonneg hμ ((isHermitian_posSemidef_iff_isAccretive
      (posSemidef_id_kronecker_conjTranspose_mul_self G).isHermitian).mp
      (posSemidef_id_kronecker_conjTranspose_mul_self G)))
  have hskew : (Matrix.fromBlocks (0 : Matrix (Fin q × Fin p) (Fin q × Fin p) ℂ) B₁ (-B₂) 0)ᴴ =
      -(Matrix.fromBlocks 0 B₁ (-B₂) 0) := by
    have heq : B₁ᴴ = B₂ := by
      rw [show B₁ = _ from rfl, kronecker_conjTranspose_eq, Matrix.conjTranspose_one]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_neg, ← heq, Matrix.conjTranspose_conjTranspose, neg_zero, neg_neg]
  rw [show Matrix.fromBlocks I₁ B₁ (-B₂) D₁ =
      Matrix.fromBlocks I₁ 0 0 D₁ + Matrix.fromBlocks 0 B₁ (-B₂) 0 by ext (i | i) (j | j) <;> simp]
  exact isAccretive_add hdiag (isAccretive_of_skewHermitian hskew)

/-- SPPS1 yields a valid PP splitting for the image-restoration saddle-point matrix when `0 ≤ μ`. -/
theorem isPPSplitting_spps1_rest {p q : ℕ} (K G : Matrix (Fin p) (Fin p) ℂ) {μ : ℝ}
    (hμ : 0 ≤ μ) :
    let I₁ : Matrix (Fin q × Fin p) (Fin q × Fin p) ℂ := 1 ⊗ₖ 1
    let B₁ : Matrix (Fin q × Fin p) (Fin q × Fin p) ℂ := 1 ⊗ₖ K
    let C₁ : Matrix (Fin q × Fin p) (Fin q × Fin p) ℂ := -(1 ⊗ₖ Kᴴ)
    let D₁ : Matrix (Fin q × Fin p) (Fin q × Fin p) ℂ := (μ : ℂ) • (1 ⊗ₖ (Gᴴ * G))
    IsPPSplitting (Matrix.fromBlocks I₁ B₁ C₁ D₁) (spps1P1 D₁) (spps1P2 I₁ B₁ C₁) := by
  intro I₁ B₁ C₁ D₁
  have h2 : (spps1P2 I₁ B₁ C₁).IsAccretive := by
    have hdiag :
        (Matrix.fromBlocks I₁ 0 0 (0 : Matrix (Fin q × Fin p) (Fin q × Fin p) ℂ)).IsAccretive :=
      isAccretive_fromBlocks_diag
        (isStrictlyAccretive_of_posDef (posDef_id_kronecker_id p q)).isAccretive isAccretive_zero
    have hskew : (Matrix.fromBlocks (0 : Matrix (Fin q × Fin p) (Fin q × Fin p) ℂ) B₁ C₁ 0)ᴴ =
        -(Matrix.fromBlocks 0 B₁ C₁ 0) := by
      have heq : B₁ᴴ = -C₁ := by
        rw [show B₁ = _ from rfl, show C₁ = _ from rfl, kronecker_conjTranspose_eq,
          Matrix.conjTranspose_one, neg_neg]
      rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, heq,
        show C₁ᴴ = -B₁ by rw [← neg_eq_iff_eq_neg.mpr heq, Matrix.conjTranspose_neg,
          Matrix.conjTranspose_conjTranspose], Matrix.fromBlocks_neg, neg_zero]
    rw [show spps1P2 I₁ B₁ C₁ = Matrix.fromBlocks I₁ 0 0 0 + Matrix.fromBlocks 0 B₁ C₁ 0 by
      rw [spps1P2_def]; ext (i | i) (j | j) <;> simp]
    exact isAccretive_add hdiag (isAccretive_of_skewHermitian hskew)
  have hD : D₁.IsAccretive := isAccretive_smul_of_nonneg hμ
    ((isHermitian_posSemidef_iff_isAccretive
      (posSemidef_id_kronecker_conjTranspose_mul_self G).isHermitian).mp
      (posSemidef_id_kronecker_conjTranspose_mul_self G))
  exact isPPSplitting_spps1 hD h2

/-- Exact nonzero count `nnz (I_q ⊗ I_p) = q * p`. -/
theorem nnz_id_kronecker_id (p q : ℕ) :
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).nnz = q * p := by
  rw [Matrix.nnz_def]
  have hsupp :
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).supportPattern =
        (fun x : Fin q × Fin p ↦ (x, x)) '' Set.univ := by
    ext ⟨a, b⟩
    simp only [Matrix.mem_supportPattern_iff, Matrix.kroneckerMap_apply, Matrix.one_apply, ne_eq,
      Set.mem_image, Set.mem_univ, true_and]
    constructor
    · intro h
      have ha : a.1 = b.1 := by by_contra hne; simp [hne] at h
      have hb : a.2 = b.2 := by by_contra hne; simp [hne] at h
      exact ⟨a, Prod.ext rfl (Prod.ext ha hb)⟩
    · rintro ⟨x, hx⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx; simp
  rw [hsupp, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Sparsity inequality `nnz(A) < nnz(D)` in Example `test6` (`5 ≤ p`, `1 ≤ q`, `μ ≠ 0`). -/
theorem test6_nnz_diag_lt {p q : ℕ} (hp : 5 ≤ p) (hq : 1 ≤ q) {μ : ℝ} (hμ : μ ≠ 0) :
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).nnz <
      ((μ : ℂ) • ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
        (((test6DerivG p).map Complex.ofReal)ᴴ * ((test6DerivG p).map Complex.ofReal)))).nnz := by
  let G : Matrix (Fin p) (Fin p) ℂ := (test6DerivG p).map Complex.ofReal
  let A₁ := (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)
  let D₁ := (μ : ℂ) • ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Gᴴ * G))
  have hG_re : ∀ i j : Fin p, (Gᴴ * G) i j =
      ((∑ k : Fin p, test6DerivG p k i * test6DerivG p k j : ℝ) : ℂ) := fun i j ↦ by
    simp [G, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hdiag_pos : ∀ i : Fin p, (0 : ℝ) < ∑ k : Fin p, test6DerivG p k i * test6DerivG p k i :=
    fun i ↦ Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, by simp [test6DerivG]⟩
  have hsub : A₁.supportPattern ⊂ D₁.supportPattern := by
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨fun ⟨a, b⟩ hab ↦ ?_, fun h_eq ↦ ?_⟩
    · simp only [Matrix.mem_supportPattern_iff, A₁, Matrix.kroneckerMap_apply, Matrix.one_apply,
        ne_eq] at hab ⊢
      have ha : a.1 = b.1 := by by_contra hne; simp [hne] at hab
      have hb : a.2 = b.2 := by by_contra hne; simp [hne] at hab
      rw [Prod.ext ha hb]
      simp only [D₁, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte,
        smul_eq_mul, mul_eq_zero, Complex.ofReal_eq_zero, hμ, false_or, one_ne_zero, hG_re]
      exact (hdiag_pos b.2).ne'
    · let i0 : Fin p := ⟨0, by omega⟩; let i1 : Fin p := ⟨1, by omega⟩
      let q0 : Fin q := ⟨0, by omega⟩
      have hmemD : ((q0, i0), (q0, i1)) ∈ D₁.supportPattern := by
        simp only [Matrix.mem_supportPattern_iff, D₁, Matrix.smul_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, ↓reduceIte, smul_eq_mul, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero,
          hμ, false_or, one_ne_zero, hG_re]
        have hprod_eq : ∀ k : Fin p, test6DerivG p k i0 * test6DerivG p k i1 =
            (if k = i0 then -2 else 0) + (if k = i1 then -2 else 0) := fun k ↦ by
          by_cases hk0 : k = i0
          · subst hk0; simp [test6DerivG, i0, i1, Fin.ext_iff]
          · by_cases hk1 : k = i1
            · subst hk1; simp [test6DerivG, i0, i1, Fin.ext_iff]
            · have hklt : k.1 < p := k.2
              have h0' : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
              have h1' : k.1 ≠ 1 := fun h ↦ hk1 (Fin.ext h)
              by_cases hkp : k.1 = p - 1
              · have hnz : Int.natAbs ((k : ℤ) - 1) ≠ 1 ∧ Int.natAbs ((k : ℤ) - 1) ≠ p - 1 := by
                  rw [show (k : ℤ) - 1 = ((k.1 - 1 : ℕ) : ℤ) by omega, Int.natAbs_natCast]
                  constructor <;> omega
                have hi1 : test6DerivG p k i1 = 0 := by
                  simp only [test6DerivG, Matrix.of_apply, hk1, ↓reduceIte, ite_eq_right_iff]
                  rintro (h | h) <;> exfalso <;>
                    [exact hnz.1 (by simpa [i1] using h); exact hnz.2 (by simpa [i1] using h)]
                simp [hk0, hk1, hi1]
              · have hnz : Int.natAbs ((k : ℤ) - 0) ≠ 1 ∧ Int.natAbs ((k : ℤ) - 0) ≠ p - 1 := by
                  rw [sub_zero, Int.natAbs_natCast]; constructor <;> omega
                have hi0 : test6DerivG p k i0 = 0 := by
                  simp only [test6DerivG, Matrix.of_apply, hk0, ↓reduceIte, ite_eq_right_iff]
                  rintro (h | h) <;> exfalso <;>
                    [exact hnz.1 (by simpa [i0] using h); exact hnz.2 (by simpa [i0] using h)]
                simp [hk0, hk1, hi0]
        simp_rw [hprod_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp
      rw [← h_eq] at hmemD; simp [A₁, i0, i1] at hmemD
  exact Set.ncard_lt_ncard hsub (Set.toFinite _)

section ImageRestorationFrobenius

open scoped Matrix.Norms.Frobenius

/-- Regularized Frobenius-norm objective (Eq. (39)): `‖K X - F‖_F² + μ ‖G X‖_F²`. -/
def restObjective {p q : ℕ} (K G : Matrix (Fin p) (Fin p) ℂ) (F : Matrix (Fin p) (Fin q) ℂ)
    (μ : ℝ) (X : Matrix (Fin p) (Fin q) ℂ) : ℝ := ‖K * X - F‖ ^ 2 + μ * ‖G * X‖ ^ 2

/-- Definitional formula for `restObjective`. -/
theorem restObjective_def {p q : ℕ} (K G : Matrix (Fin p) (Fin p) ℂ)
    (F : Matrix (Fin p) (Fin q) ℂ) (μ : ℝ) (X : Matrix (Fin p) (Fin q) ℂ) :
    restObjective K G F μ X = ‖K * X - F‖ ^ 2 + μ * ‖G * X‖ ^ 2 := by rfl

private lemma frobenius_norm_sq_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    ‖M‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
  simp only [Matrix.frobenius_norm_def, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

private lemma frobenius_inner_re_eq {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    ∑ i : Fin m, ∑ j : Fin n, Complex.re (star (A i j) * B i j) =
      Complex.re (Matrix.trace (Aᴴ * B)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, RCLike.star_def]; rw [Finset.sum_comm]

/-- Quadratic Taylor expansion of `restObjective` around `X` along perturbation `H`. -/
theorem restObjective_add_sub {p q : ℕ} (K G : Matrix (Fin p) (Fin p) ℂ)
    (F : Matrix (Fin p) (Fin q) ℂ) (μ : ℝ) (X H : Matrix (Fin p) (Fin q) ℂ) :
    restObjective K G F μ (X + H) = restObjective K G F μ X +
      2 * Complex.re (Matrix.trace (Hᴴ * ((Kᴴ * K + (μ : ℂ) • (Gᴴ * G)) * X - Kᴴ * F))) +
      (‖K * H‖ ^ 2 + μ * ‖G * H‖ ^ 2) := by
  have hexp : ∀ (A B : Matrix (Fin p) (Fin q) ℂ),
      ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + 2 * Complex.re (Matrix.trace (Bᴴ * A)) + ‖B‖ ^ 2 := fun A B ↦ by
    rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq, frobenius_norm_sq_eq, ← frobenius_inner_re_eq]
    have hpt : ∀ i j, ‖A i j + B i j‖ ^ 2 =
        ‖A i j‖ ^ 2 + 2 * Complex.re (star (B i j) * A i j) + ‖B i j‖ ^ 2 := fun i j ↦ by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    simp_rw [Matrix.add_apply, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htr : Complex.re (Matrix.trace ((K * H)ᴴ * (K * X - F))) +
      μ * Complex.re (Matrix.trace ((G * H)ᴴ * (G * X))) =
      Complex.re (Matrix.trace (Hᴴ * ((Kᴴ * K + (μ : ℂ) • (Gᴴ * G)) * X - Kᴴ * F))) := by
    have htr_eq : (K * H)ᴴ * (K * X - F) + (μ : ℂ) • ((G * H)ᴴ * (G * X)) =
        Hᴴ * ((Kᴴ * K + (μ : ℂ) • (Gᴴ * G)) * X - Kᴴ * F) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]; abel
    simpa [Matrix.trace_add, Matrix.trace_smul, Complex.re_ofReal_mul] using
      congrArg (fun M ↦ Complex.re (Matrix.trace M)) htr_eq
  rw [restObjective_def, restObjective_def, show K * (X + H) - F = (K * X - F) + K * H by
    rw [Matrix.mul_add]; abel, show G * (X + H) = G * X + G * H by rw [Matrix.mul_add],
    hexp (K * X - F) (K * H), hexp (G * X) (G * H)]
  linarith

/-- For `0 < μ`, `X` globally minimizes `restObjective K G F μ` iff
`(Kᴴ K + μ Gᴴ G) X = Kᴴ F`. -/
theorem isMinOn_restObjective_iff_normalEq {p q : ℕ} (K G : Matrix (Fin p) (Fin p) ℂ)
    (F : Matrix (Fin p) (Fin q) ℂ) {μ : ℝ} (hμ : 0 < μ) (X : Matrix (Fin p) (Fin q) ℂ) :
    IsMinOn (restObjective K G F μ) Set.univ X ↔
      (Kᴴ * K + (μ : ℂ) • (Gᴴ * G)) * X = Kᴴ * F := by
  constructor
  · intro hmin; let R := (Kᴴ * K + (μ : ℂ) • (Gᴴ * G)) * X - Kᴴ * F; by_contra hR
    have htr_pos : 0 < Complex.re (Matrix.trace (Rᴴ * R)) := by
      have htr_eq : Complex.re (Matrix.trace (Rᴴ * R)) =
          ∑ i : Fin p, ∑ j : Fin q, ‖R i j‖ ^ 2 := by
        rw [← frobenius_inner_re_eq]; refine Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by
            simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [htr_eq, ← frobenius_norm_sq_eq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hR))
    have hquad_nn : 0 ≤ ‖K * R‖ ^ 2 + μ * ‖G * R‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hμ.le (sq_nonneg _))
    let ε := Complex.re (Matrix.trace (Rᴴ * R)) / (‖K * R‖ ^ 2 + μ * ‖G * R‖ ^ 2 + 1)
    have hε_pos : 0 < ε := div_pos htr_pos (by linarith)
    have hle := hmin (Set.mem_univ (X + ((-ε : ℝ) : ℂ) • R))
    change restObjective K G F μ X ≤ restObjective K G F μ (X + ((-ε : ℝ) : ℂ) • R) at hle
    rw [restObjective_add_sub] at hle
    have htr_smul : Complex.re (Matrix.trace ((((-ε : ℝ) : ℂ) • R)ᴴ * R)) =
        -ε * Complex.re (Matrix.trace (Rᴴ * R)) := by
      simp [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]
    have hsmul_K : ‖K * (((-ε : ℝ) : ℂ) • R)‖ ^ 2 = ε ^ 2 * ‖K * R‖ ^ 2 := by
      rw [Matrix.mul_smul, norm_smul, Complex.norm_real, norm_neg,
        Real.norm_of_nonneg hε_pos.le]; ring
    have hsmul_G : ‖G * (((-ε : ℝ) : ℂ) • R)‖ ^ 2 = ε ^ 2 * ‖G * R‖ ^ 2 := by
      rw [Matrix.mul_smul, norm_smul, Complex.norm_real, norm_neg,
        Real.norm_of_nonneg hε_pos.le]; ring
    rw [htr_smul, hsmul_K, hsmul_G] at hle
    have hbound : ε * (‖K * R‖ ^ 2 + μ * ‖G * R‖ ^ 2) < Complex.re (Matrix.trace (Rᴴ * R)) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    nlinarith
  · intro hnorm Y _; change restObjective K G F μ X ≤ restObjective K G F μ Y
    rw [show Y = X + (Y - X) by abel, restObjective_add_sub, sub_eq_zero.mpr hnorm,
      Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, mul_zero, add_zero]
    exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (mul_nonneg hμ.le (sq_nonneg _)))

/-- Existence and uniqueness of the minimizer of `restObjective K G F μ` when `0 < μ` and
`IsUnit (Kᴴ K + μ Gᴴ G)`. -/
theorem existsUnique_isMinOn_restObjective {p q : ℕ} (K G : Matrix (Fin p) (Fin p) ℂ)
    (F : Matrix (Fin p) (Fin q) ℂ) {μ : ℝ} (hμ : 0 < μ)
    (hU : IsUnit (Kᴴ * K + (μ : ℂ) • (Gᴴ * G))) :
    ∃! X : Matrix (Fin p) (Fin q) ℂ, IsMinOn (restObjective K G F μ) Set.univ X := by
  have hdet := (Kᴴ * K + (μ : ℂ) • (Gᴴ * G)).isUnit_iff_isUnit_det.mp hU
  refine ⟨(Kᴴ * K + (μ : ℂ) • (Gᴴ * G))⁻¹ * (Kᴴ * F),
    (isMinOn_restObjective_iff_normalEq K G F hμ _).mpr
      (by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]), fun Y hY ↦ ?_⟩
  rw [← (isMinOn_restObjective_iff_normalEq K G F hμ Y).mp hY, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Exact equivalence between the saddle-point system with bottom-right block `μ (I_q ⊗ (Gᴴ G))`
(`0 < μ`) and global minimization of `restObjective K G F μ` (Eq. (39)). -/
theorem rest_saddlePoint_iff_isMinOn_restObjective {p q : ℕ} (K G : Matrix (Fin p) (Fin p) ℂ)
    (F : Matrix (Fin p) (Fin q) ℂ) {μ : ℝ} (hμ : 0 < μ) (y₁ y₂ : Fin q × Fin p → ℂ) :
    Matrix.fromBlocks ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ))
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ K) (-((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Kᴴ))
        ((μ : ℂ) • ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Gᴴ * G))) *ᵥ Sum.elim y₁ y₂ =
        Sum.elim F.vec 0 ↔
      y₁ = (F - K * (Matrix.vecLinearEquiv ℂ (Fin p) (Fin q)).symm y₂).vec ∧
        IsMinOn (restObjective K G F μ) Set.univ
          ((Matrix.vecLinearEquiv ℂ (Fin p) (Fin q)).symm y₂) := by
  rw [rest_saddlePoint_iff_normalEq, isMinOn_restObjective_iff_normalEq K G F hμ]

end ImageRestorationFrobenius

end Test6

end NumericalExamples

section SourceErrataCounterexamplesAndRepairs

/-- Earlier preprint draft Example `test1` witness (omitted in `NMTA0134.tex`): for
`1 ≤ m ≤ q` (including `q = 720, m = 80`), `test1A q m` is PD, `test1P2 q m` is skew-Hermitian,
and `test1P1 q m = test1A q m - test1P2 q m` is also PD. -/
theorem erratum1_test1_counterexample {q m : ℕ} (hm : 1 ≤ m) (hmq : m ≤ q) :
    (test1A q m).IsStrictlyAccretive ∧ (test1P1 q m).IsStrictlyAccretive ∧
      (test1P2 q m)ᴴ = -(test1P2 q m) :=
  ⟨test1A_isStrictlyAccretive hm hmq, test1P1_isStrictlyAccretive hm hmq,
    test1P2_skewHermitian q m⟩

/-- Discrepancy 1 repair: genuine `Fin 2` PP splitting of a PD matrix where neither `P₁` nor `P₂`
is strictly accretive yet `ρ(Γ_PPS) < 1`. -/
theorem erratum1_repair_neither_pd :
    ∃ A P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ, IsPPSplitting A P₁ P₂ ∧
      ¬ P₁.IsStrictlyAccretive ∧ ¬ P₂.IsStrictlyAccretive ∧
      spectralRadius ℂ (ppsIterMatrix 1 P₁ P₂) < 1 := by
  let P₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  let P₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
  have h1 : P₁.IsAccretive :=
    isAccretive_of_posSemidef (Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num)
  have h2 : P₂.IsAccretive :=
    isAccretive_of_posSemidef (Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num)
  have hnot1 : ¬ P₁.IsStrictlyAccretive := fun h ↦ by
    have hp := (Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp h).dotProduct_mulVec_pos
      (x := ![0, 1]) (fun h0 ↦ by simpa using congrFun h0 1)
    simp [P₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hp
  have hnot2 : ¬ P₂.IsStrictlyAccretive := fun h ↦ by
    have hp := (Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp h).dotProduct_mulVec_pos
      (x := ![1, 0]) (fun h0 ↦ by simpa using congrFun h0 0)
    simp [P₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hp
  have hinv1 : (1 + P₁)⁻¹ = Matrix.diagonal ![1 / 2, 1] := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₁, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hinv2 : (1 + P₂)⁻¹ = Matrix.diagonal ![1, 1 / 2] := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₂, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hiter0 : ppsIterMatrix 1 P₁ P₂ = 0 := by
    rw [ppsIterMatrix_def, hinv1, hinv2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₁, P₂, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨P₁ + P₂, P₁, P₂, isPPSplitting_iff.mpr ⟨rfl, h1, h2⟩, hnot1, hnot2, by rw [hiter0]; simp⟩

/-- Conditional-similarity counterexample (Remark 3.2 in `NMTA0134.tex` states spectrum equality):
similarity of `(1 + P₁)⁻¹ (1 + P₂)⁻¹ (1 - P₂) (1 - P₁)` to `ppsIterMatrix 1 P₁ P₂` fails in
general even when `A = P₁ + P₂` is PD and `P₁, P₂` are accretive. -/
theorem erratum2_rem39_counterexample :
    ∃ A P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ, IsPPSplitting A P₁ P₂ ∧ A.IsStrictlyAccretive ∧
      ¬ ∃ S : Matrix (Fin 2) (Fin 2) ℂ, IsUnit S ∧
        (1 + P₁)⁻¹ * (1 + P₂)⁻¹ * (1 - P₂) * (1 - P₁) = S⁻¹ * ppsIterMatrix 1 P₁ P₂ * S := by
  let P₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 0 else 1
  let P₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0
  have h2 : P₂.IsAccretive := by
    rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose, show P₂ + P₂ᴴ = Matrix.diagonal ![2, 0]
      by ext i j; fin_cases i <;> fin_cases j <;> simp [P₂, Matrix.conjTranspose_apply]; norm_num]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hP1_pd : P₁.IsStrictlyAccretive := by
    rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P₁, Matrix.conjTranspose_apply]) fun v hv ↦ ?_
    have hre : (star v ⬝ᵥ (P₁ + P₁ᴴ) *ᵥ v).re = ((v 0).re + (v 1).re) ^ 2 + (v 0).re ^ 2 +
        (v 1).re ^ 2 + ((v 0).im + (v 1).im) ^ 2 + (v 0).im ^ 2 + (v 1).im ^ 2 := by
      simp [P₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.conjTranspose_apply]; ring
    have him : (star v ⬝ᵥ (P₁ + P₁ᴴ) *ᵥ v).im = 0 := by
      simp [P₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.conjTranspose_apply]; ring
    rw [Complex.lt_def]; refine ⟨?_, him.symm⟩; rw [Complex.zero_re, hre]; by_contra hle
    have h00 : (v 0).re = 0 := by nlinarith
    have h01 : (v 0).im = 0 := by nlinarith
    have h10 : (v 1).re = 0 := by nlinarith
    have h11 : (v 1).im = 0 := by nlinarith
    exact hv (by ext i; fin_cases i <;> [exact Complex.ext h00 h01; exact Complex.ext h10 h11])
  have hinv2 : (1 + P₂)⁻¹ = Matrix.diagonal ![(1 / 2 : ℂ), 1] := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₂, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hinv1 : (1 + P₁)⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = j then 1 / 2 else if i = 0 then 0 else -1 / 4 := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₁, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hX0 : ppsIterMatrix 1 P₁ P₂ = 0 := by
    rw [ppsIterMatrix_def, hinv1, hinv2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₁, P₂, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hY_ne : ((1 + P₁)⁻¹ * (1 + P₂)⁻¹ * (1 - P₂) * (1 - P₁)) ≠ 0 := by
    rw [hinv1, hinv2]; intro h0; have h10 := congrFun (congrFun h0 1) 0
    simp [P₁, P₂, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two] at h10
  refine ⟨P₁ + P₂, P₁, P₂, isPPSplitting_iff.mpr ⟨rfl, hP1_pd.isAccretive, h2⟩,
    isStrictlyAccretive_add_isAccretive hP1_pd h2, ?_⟩
  rintro ⟨S, _, hS⟩; rw [hX0, Matrix.mul_zero, Matrix.zero_mul] at hS; exact hY_ne hS

/-- Discrepancy 2 repair: swapping `(P₁, P₂)` unconditionally preserves both the spectrum and the
spectral radius of `ppsIterMatrix Sigma P₁ P₂` for any HPD `Sigma` and accretive `P₁, P₂`. -/
theorem erratum2_spectrum_repair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P₁ P₂ Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) (h1 : P₁.IsAccretive)
    (h2 : P₂.IsAccretive) :
    spectrum ℂ (ppsIterMatrix Sigma P₂ P₁) = spectrum ℂ (ppsIterMatrix Sigma P₁ P₂) ∧
      spectralRadius ℂ (ppsIterMatrix Sigma P₂ P₁) =
        spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) :=
  ⟨spectrum_ppsIterMatrix_swap hSigma h2 h1, spectralRadius_ppsIterMatrix_swap hSigma h2 h1⟩

/-- Saddle-point kernel-union counterexample (`NMTA0134.tex`, Section 3, Remark 3.2(iv) and
Equations (20)–(22)): for `A = C = 1` and `B = 1`, the vector `[1, 1]` avoids all four kernels,
so Remark 3.2(iv) fails. -/
theorem erratum3_saddlePoint_counterexample :
    let P₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := Matrix.fromBlocks 0 0 0 1
    let P₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := Matrix.fromBlocks 1 1 (-1) 0
    let v : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)
    P₁ *ᵥ v ≠ 0 ∧ (P₂ + P₂ᴴ) *ᵥ v ≠ 0 ∧ P₂ *ᵥ v ≠ 0 ∧ (P₁ + P₁ᴴ) *ᵥ v ≠ 0 := by
  intro P₁ P₂ v; refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have := congrFun h0 (Sum.inr 0); simp [P₁, v, Matrix.mulVec, dotProduct] at this
  · have := congrFun h0 (Sum.inl 0)
    simp [P₂, v, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] at this
  · have := congrFun h0 (Sum.inl 0); simp [P₂, v, Matrix.mulVec, dotProduct] at this
  · have := congrFun h0 (Sum.inr 0)
    simp [P₁, v, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] at this

/-- Discrepancy 3 repair: convergence `ρ(Γ_PPS) < 1` for Eq. (21) holds unconditionally via
kernel inclusion on the Hermitian part whenever `A₁₁` and `C₂₂` are PD and `Sigma` is HPD. -/
theorem erratum3_eqqA_repair {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A Sigma : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} {A₁₁ : Matrix ι ι ℂ} {B : Matrix ι κ ℂ}
    {C₂₂ : Matrix κ κ ℂ} (hA : A = Matrix.fromBlocks A₁₁ B (-Bᴴ) C₂₂)
    (h11 : A₁₁.IsStrictlyAccretive) (h22 : C₂₂.IsStrictlyAccretive) (hSigma : Sigma.PosDef) :
    spectralRadius ℂ (ppsIterMatrix Sigma (Matrix.fromBlocks 0 0 0 C₂₂)
      (Matrix.fromBlocks A₁₁ B (-Bᴴ) 0)) < 1 := by
  have hP₁ : (Matrix.fromBlocks (0 : Matrix ι ι ℂ) 0 0 C₂₂).IsAccretive :=
    isAccretive_fromBlocks_diag isAccretive_zero h22.isAccretive
  have hP₂ : (Matrix.fromBlocks A₁₁ B (-Bᴴ) (0 : Matrix κ κ ℂ)).IsAccretive := by
    have hS : (Matrix.fromBlocks (0 : Matrix ι ι ℂ) B (-Bᴴ) 0)ᴴ =
        -(Matrix.fromBlocks (0 : Matrix ι ι ℂ) B (-Bᴴ) 0) := by
      ext (i | i) (j | j) <;> simp [Matrix.conjTranspose_apply]
    rw [show Matrix.fromBlocks A₁₁ B (-Bᴴ) (0 : Matrix κ κ ℂ) =
        Matrix.fromBlocks A₁₁ 0 0 0 + Matrix.fromBlocks 0 B (-Bᴴ) 0 by ext (i | i) (j | j) <;> simp]
    exact isAccretive_add (isAccretive_fromBlocks_diag h11.isAccretive isAccretive_zero)
      (isAccretive_of_skewHermitian hS)
  have hsplit : IsPPSplitting A (Matrix.fromBlocks 0 0 0 C₂₂)
      (Matrix.fromBlocks A₁₁ B (-Bᴴ) 0) :=
    isPPSplitting_iff.mpr ⟨by rw [hA]; ext (i | i) (j | j) <;> simp, hP₁, hP₂⟩
  have hA_str : A.IsStrictlyAccretive := by
    rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, hA,
      show Matrix.fromBlocks A₁₁ B (-Bᴴ) C₂₂ + (Matrix.fromBlocks A₁₁ B (-Bᴴ) C₂₂)ᴴ =
        Matrix.fromBlocks (A₁₁ + A₁₁ᴴ) 0 0 (C₂₂ + C₂₂ᴴ) by
          ext (i | i) (j | j) <;> simp [Matrix.conjTranspose_apply]]
    exact posDef_fromBlocks_diag (Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp h11)
      (Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp h22)
  rw [spectralRadius_ppsIterMatrix_swap hSigma hP₁ hP₂]
  refine spectralRadius_lt_one_of_ker_hermitianPart_subset_ker
    (isPPSplitting_iff.mpr ⟨hsplit.eq_add.trans (add_comm _ _), hP₂, hP₁⟩)
    hSigma hA_str fun v _ hv ↦ ?_
  have hsum : Matrix.fromBlocks (0 : Matrix ι ι ℂ) 0 0 C₂₂ +
      (Matrix.fromBlocks (0 : Matrix ι ι ℂ) 0 0 C₂₂)ᴴ = Matrix.fromBlocks 0 0 0 (C₂₂ + C₂₂ᴴ) := by
    ext (i | i) (j | j) <;> simp [Matrix.conjTranspose_apply]
  have hv_eq : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext x; cases x <;> rfl
  have hv2 := eq_zero_of_add_conjTranspose_mulVec h22 (funext fun j ↦ by
    have := congrFun hv (Sum.inr j); rw [hsum, hv_eq, Matrix.fromBlocks_mulVec] at this
    simpa using this)
  rw [hv_eq, hv2, Matrix.fromBlocks_mulVec]; simp

/-- Non-convergent PSD sign counterexample (`NMTA0134.tex`, Section 3, following Equation (22)):
for `A = nonconvergentPsdA`, `ppsIterMatrix 1 A 0 = -A ≠ A` while
`spectralRadius ℂ (ppsIterMatrix 1 A 0) = 1`. -/
theorem erratum4_nonconvergentPsd_counterexample :
    ppsIterMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) nonconvergentPsdA 0 = -nonconvergentPsdA ∧
      ppsIterMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) nonconvergentPsdA 0 ≠ nonconvergentPsdA ∧
      spectralRadius ℂ (ppsIterMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) nonconvergentPsdA 0) = 1 := by
  obtain ⟨_, _, _, _, h1, h2, _, h3, _⟩ := nonconvergentPsd_props
  exact ⟨h1, h2, h3⟩

section Erratum5

open scoped Matrix.Norms.Frobenius

/-- Example 6.3 exponent counterexample (`NMTA0134.tex`, Section 6, Example 6.3 and
Equation (39)): with `K = G = 1`, `F = [1; 1]`, and `μ = 1 / 2`, the saddle-point matrix
displaying `μ² I_q ⊗ (Gᴴ G)` selects `X_sq = (1 + μ²)⁻¹ F`, which has strictly larger
`restObjective` than `X_star = (1 + μ)⁻¹ F`. -/
theorem erratum5_test6_mu_sq_counterexample :
    let K : Matrix (Fin 2) (Fin 2) ℂ := 1
    let G : Matrix (Fin 2) (Fin 2) ℂ := 1
    let F : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let μ : ℝ := 1 / 2
    let X_sq : Matrix (Fin 2) (Fin 1) ℂ := ((1 + μ ^ 2)⁻¹ : ℂ) • F
    let X_star : Matrix (Fin 2) (Fin 1) ℂ := ((1 + μ)⁻¹ : ℂ) • F
    Matrix.fromBlocks ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ K) (-((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ Kᴴ))
        (((μ ^ 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ (Gᴴ * G))) *ᵥ
          Sum.elim (F - K * X_sq).vec X_sq.vec = Sum.elim F.vec 0 ∧
      restObjective K G F μ X_star < restObjective K G F μ X_sq := by
  intro K G F μ X_sq X_star; refine ⟨?_, ?_⟩
  · rw [rest_saddlePoint_iff_normalEq, Matrix.vecLinearEquiv_symm_vec]
    refine ⟨rfl, ?_⟩; ext i j; fin_cases i <;>
      simp [K, G, F, X_sq, μ, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply,
        Fin.sum_univ_two] <;> norm_num
  · have hlt_aux : restObjective K G F μ X_star = 2 / 3 ∧ restObjective K G F μ X_sq = 18 / 25 := by
      simp only [restObjective_def, K, G, F, X_star, X_sq, μ, Matrix.one_mul,
        frobenius_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [Matrix.sub_apply, Matrix.smul_apply]; norm_num
    linarith

end Erratum5

end SourceErrataCounterexamplesAndRepairs

end Papers.arxiv_2503_02361

end

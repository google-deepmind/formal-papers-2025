module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Savostianov, Michael T. Schaub,
   Nicola Guglielmi, Francesco Tudisco, "Efficient Sparsification of Simplicial Complexes via
   Local Densities of States", arXiv:2502.07558 (v2), https://arxiv.org/abs/2502.07558. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2502_07558.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# Hodge Decomposition, GER via Local Densities of States, and Kernel-Ignoring Decomposition (KID)

Formalization of Sections 2.3 and 4.1–4.3 (`ex_article.tex`, lines 189–215 and 303–514) of
`arXiv:2502.07558v2` (Savostianov, Schaub, Guglielmi, Tudisco, *Efficient Sparsification of
Simplicial Complexes via Local Densities of States*) under standard Lean axioms:

1. **Discrete Hodge Decomposition on Euclidean Cochain Spaces** (Section 2.3,
   Eq. `\eqref{eq:hodge_decomposition}` and Definition 2.2): range and kernel characterizations
   of `weightedUpLaplacian`, `weightedDownLaplacian`, and `weightedHodgeLaplacian`, pairwise
   orthogonality and internal direct sum of the three Hodge subspaces, the two cycle/cocycle
   kernel splittings, and the dimension identity
   `K.faceCount k = (weightedDownLaplacian K w k).rank + K.bettiNumber ℝ k +
   (weightedUpLaplacian K w k).rank`.
2. **Spectral Density Histograms, Mollifiers, and Theorem 4.2** (`\label{thm:GER_DOS}`):
   `dosHistogram`, `ldosHistogram`, `ldosMollified`, functional-calculus diagonal identity
   `ldosMollified_eq_cfc_diag`, Theorem 4.2 (`weightedGER_eq_integral_localDensityOfStates` and
   its `w_k = 1` specialization), and a genuine 3-cycle counterexample showing why Section 4's
   `weightedGER` rather than Section 3's `rawGER` is required for non-unit weights.
3. **Kernel-Ignoring Decomposition and Lemma 4.3** (Section 4.3, Eq. `(4.6)`–`(4.9)`):
   `kidScaledOperator`, `kidSymmetrizedMoment`, polynomial continuous functional calculus
   `cfc_polynomial_eval_eq_aeval`, vanishing even Chebyshev moments
   (`kidSymmetrizedMoment_of_even`), odd Chebyshev moments via nonzero eigenpairs and
   `2 [T_m(H)]_{jj}` (`kidSymmetrizedMoment_of_odd` and `kidSymmetrizedMoment_eq_ite`).
4. **Hutchinson Diagonal Estimator, Chebyshev 3-Term Recurrence, and Algorithm 2** (Section 4.3,
   Eq. `(4.11)`–`(4.15)` and `\label{alg:KID}`): `hutchinsonDiagSample`,
   `hutchinsonDiagMatrixEst`, unbiasedness, Rademacher variance, `chebyshevMatMulSeq`,
   `chebyshevMatMulSeq_eq_aeval_T_mul`, the full literal and repaired Algorithm 2 state machines
   (`rowMean`, `Alg2State`, `alg2LiteralRun`, `alg2RepairedRun`, `alg2WeightedSum`), exact moment
   and weighted-sum bridges (`alg2RepairedRun_moments`,
   `hutchinsonDiagMatrixEst_oddChebyshevSum_eq_alg2WeightedSum`), and concrete witnesses for all
   four Algorithm 2 pseudocode discrepancies.

## Main declarations

- `Papers.«arxiv-2502.07558».range_weightedUpLaplacian_eq`,
  `Papers.«arxiv-2502.07558».range_weightedDownLaplacian_succ_eq`,
  `Papers.«arxiv-2502.07558».ker_weightedHodgeLaplacian_eq_inf`,
  `Papers.«arxiv-2502.07558».sup_hodge_subspaces_eq_top`,
  `Papers.«arxiv-2502.07558».finrank_hodge_decomposition`
- `Papers.«arxiv-2502.07558».dosHistogram`, `Papers.«arxiv-2502.07558».ldosHistogram`,
  `Papers.«arxiv-2502.07558».ldosMollified`,
  `Papers.«arxiv-2502.07558».weightedGER_eq_integral_localDensityOfStates`,
  `Papers.«arxiv-2502.07558».counterexample_rawGER_ne_integral_localDensityOfStates`
- `Papers.«arxiv-2502.07558».kidScaledOperator`,
  `Papers.«arxiv-2502.07558».kidSymmetrizedMoment`,
  `Papers.«arxiv-2502.07558».kidSymmetrizedMoment_of_even`,
  `Papers.«arxiv-2502.07558».kidSymmetrizedMoment_of_odd_eigenvalues`,
  `Papers.«arxiv-2502.07558».kidSymmetrizedMoment_of_odd`,
  `Papers.«arxiv-2502.07558».kidSymmetrizedMoment_eq_ite`
- `Papers.«arxiv-2502.07558».hutchinsonDiagSample`,
  `Papers.«arxiv-2502.07558».hutchinsonDiagMatrixEst`,
  `Papers.«arxiv-2502.07558».integral_hutchinsonDiagSample_eq_diag`,
  `Papers.«arxiv-2502.07558».variance_hutchinsonDiagSample_rademacher`,
  `Papers.«arxiv-2502.07558».chebyshevMatMulSeq`,
  `Papers.«arxiv-2502.07558».chebyshevMatMulSeq_eq_aeval_T_mul`,
  `Papers.«arxiv-2502.07558».rowMean`, `Papers.«arxiv-2502.07558».Alg2State`,
  `Papers.«arxiv-2502.07558».alg2LiteralRun`, `Papers.«arxiv-2502.07558».alg2RepairedRun`,
  `Papers.«arxiv-2502.07558».alg2WeightedSum`, `Papers.«arxiv-2502.07558».alg2RepairedRun_moments`,
  `Papers.«arxiv-2502.07558».hutchinsonDiagMatrixEst_oddChebyshevSum_eq_alg2WeightedSum`,
  `Papers.«arxiv-2502.07558».alg2_upLaplacian_dim_mismatch_fig2`,
  `Papers.«arxiv-2502.07558».alg2_omitted_m1_counterexample`,
  `Papers.«arxiv-2502.07558».alg2_missing_factor_two_counterexample`,
  `Papers.«arxiv-2502.07558».alg2_pseudocode_freeze_counterexample`,
  `Papers.«arxiv-2502.07558».alg2_freeze_discrepancy_counterexample`

## Source correspondence

- `ex_article.tex`: Section 2.3 (lines 189–215, Definition 2.2
  and Eq. `\eqref{eq:hodge_decomposition}`), Section 4.1 (lines 310–372, Definition 4.1 and
  Theorem 4.2 `\label{thm:GER_DOS}`), Sections 4.2–4.3 (lines 373–514, Lemma 4.3, Eq. `(4.11)`–
  `(4.15)`, and Algorithm 2 `\label{alg:KID}`).

## Formalization notes

- Section 3 (line 244) defines `r` without `W_{k+1}` (`rawGER`), whereas Theorem 4.2 (line 351)
  requires `weightedGER`; see `counterexample_rawGER_ne_integral_localDensityOfStates` and
  `README.md` (`## Formalization Notes`).
- Algorithm 2 (`\label{alg:KID}`, lines 498–509) has four discrepancies: (1) lines 498–500 pass
  `L_k^↑ : m_k × m_k` against `Z : m_{k+1} × N_z` instead of `L_{k+1}^↓`, (2) line 502 omits
  recording column `m = 1` in `D[:, 1]`, (3) line 506 omits the factor `2` in
  `D[:, m] ← row_mean(T_m ⊙ Z)`, and (4) line 507 indents `T_1 ← T_2, T_2 ← T_m` inside
  `if m is odd`, freezing registers for `m ≥ 4`; see the `alg2_*` discrepancy witnesses and
  `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Finset Matrix MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_2502_07558

attribute [local instance] instFintypeRealizationCell

/-! ### 1. Discrete Hodge Decomposition on Euclidean Cochain Spaces (Section 2.3) -/

section HodgeDecomposition

private lemma toEuclideanLin_transpose_eq_adjoint {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) :
    Mᵀ.toEuclideanLin = M.toEuclideanLin.adjoint := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private lemma range_mul_transpose_toEuclideanLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) :
    LinearMap.range (M * Mᵀ).toEuclideanLin = LinearMap.range M.toEuclideanLin := by
  rw [Matrix.toLpLin_mul_same (p := 2), toEuclideanLin_transpose_eq_adjoint]
  exact LinearMap.range_self_comp_adjoint M.toEuclideanLin

private lemma range_transpose_mul_toEuclideanLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) :
    LinearMap.range (Mᵀ * M).toEuclideanLin = LinearMap.range Mᵀ.toEuclideanLin := by
  simpa only [Matrix.transpose_transpose] using range_mul_transpose_toEuclideanLin Mᵀ

private lemma ker_mul_transpose_toEuclideanLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (M : Matrix m n ℝ) :
    LinearMap.ker (M * Mᵀ).toEuclideanLin = LinearMap.ker Mᵀ.toEuclideanLin := by
  classical
  rw [Matrix.toLpLin_mul_same (p := 2), toEuclideanLin_transpose_eq_adjoint,
    LinearMap.ker_self_comp_adjoint, ← toEuclideanLin_transpose_eq_adjoint]

private lemma ker_transpose_mul_toEuclideanLin {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) :
    LinearMap.ker (Mᵀ * M).toEuclideanLin = LinearMap.ker M.toEuclideanLin := by
  classical
  rw [Matrix.toLpLin_mul_same (p := 2), toEuclideanLin_transpose_eq_adjoint]
  exact LinearMap.ker_adjoint_comp_self M.toEuclideanLin

private lemma inner_posSemidef_toEuclideanLin_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (x : EuclideanSpace ℝ n) :
    0 ≤ inner ℝ (A.toEuclideanLin x) x := by
  simpa [PiLp.inner_apply, RCLike.inner_apply, dotProduct] using hA.dotProduct_mulVec_nonneg x.ofLp

private lemma toEuclideanLin_eq_zero_of_inner_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {x : EuclideanSpace ℝ n}
    (hx : inner ℝ (A.toEuclideanLin x) x = 0) : A.toEuclideanLin x = 0 := by
  have hsym : A.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  set y := A.toEuclideanLin x; set c := inner ℝ y y; set d := inner ℝ (A.toEuclideanLin y) y
  have hd_nn : 0 ≤ d := inner_posSemidef_toEuclideanLin_nonneg hA y
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * c + t ^ 2 * d := fun t ↦ by
    have hnn := inner_posSemidef_toEuclideanLin_nonneg hA (x + t • y)
    have hyx : inner ℝ (A.toEuclideanLin y) x = c := by rw [hsym y x, real_inner_comm]
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right] at hnn
    simp only [conj_trivial, hyx, show inner ℝ (A.toEuclideanLin x) y = c from rfl] at hnn
    linarith
  have ht := hquad (-c / (d + 1))
  have hmul : (2 * (-c / (d + 1)) * c + (-c / (d + 1)) ^ 2 * d) * (d + 1) ^ 2 =
      -(c ^ 2 * (d + 2)) := by field_simp [(show (0 : ℝ) < d + 1 by linarith).ne']; ring
  have hprod : c ^ 2 * (d + 2) = 0 := by
    have hge : 0 ≤ -(c ^ 2 * (d + 2)) := hmul ▸ mul_nonneg ht (sq_nonneg _)
    linarith [show 0 ≤ c ^ 2 * (d + 2) by positivity]
  exact inner_self_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod).resolve_right (by linarith)))

private lemma ker_add_posSemidef_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    LinearMap.ker (A + B).toEuclideanLin =
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker B.toEuclideanLin := by
  ext x; simp only [LinearMap.mem_ker, Submodule.mem_inf, map_add, LinearMap.add_apply]
  refine ⟨fun hsum ↦ ?_, fun ⟨hAx, hBx⟩ ↦ by rw [hAx, hBx, add_zero]⟩
  have h0 : inner ℝ (A.toEuclideanLin x) x + inner ℝ (B.toEuclideanLin x) x = 0 := by
    rw [← inner_add_left, hsum, inner_zero_left]
  exact ⟨toEuclideanLin_eq_zero_of_inner_eq_zero hA
      (by linarith [inner_posSemidef_toEuclideanLin_nonneg hB x,
        inner_posSemidef_toEuclideanLin_nonneg hA x]),
    toEuclideanLin_eq_zero_of_inner_eq_zero hB
      (by linarith [inner_posSemidef_toEuclideanLin_nonneg hA x,
        inner_posSemidef_toEuclideanLin_nonneg hB x])⟩

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Definition 2.2(3) (weighted): the image of the `k`-th weighted up-Laplacian equals the image
of the `(k + 1)`-th weighted boundary operator. -/
theorem range_weightedUpLaplacian_eq (w : SimplexWeight K) (k : ℕ) :
    LinearMap.range (weightedUpLaplacian K w k).toEuclideanLin =
      LinearMap.range (weightedBoundaryMatrix K w k).toEuclideanLin := by
  rw [weightedUpLaplacian_def]; exact range_mul_transpose_toEuclideanLin _

/-- Definition 2.2(3) (unweighted): `im(L_k^↑) = im(B_{k+1})`. -/
theorem range_upLaplacianMatrix_eq (k : ℕ) :
    LinearMap.range (upLaplacianMatrix K k).toEuclideanLin =
      LinearMap.range (boundaryMatrix K k).toEuclideanLin := by
  rw [upLaplacianMatrix_def]; exact range_mul_transpose_toEuclideanLin _

/-- Definition 2.2(2) (weighted): in positive degree `m + 1`, the image of the weighted
down-Laplacian equals the image of the coboundary transpose `(W_m⁻¹ B_{m+1} W_{m+1})ᵀ`. -/
theorem range_weightedDownLaplacian_succ_eq (w : SimplexWeight K) (m : ℕ) :
    LinearMap.range (weightedDownLaplacian K w (m + 1)).toEuclideanLin =
      LinearMap.range (weightedBoundaryMatrix K w m)ᵀ.toEuclideanLin := by
  rw [weightedDownLaplacian_succ]; exact range_transpose_mul_toEuclideanLin _

/-- Definition 2.2(2) (unweighted): `im(L_{m+1}^↓) = im(B_{m+1}ᵀ)`. -/
theorem range_downLaplacianMatrix_succ_eq (m : ℕ) :
    LinearMap.range (downLaplacianMatrix K (m + 1)).toEuclideanLin =
      LinearMap.range (boundaryMatrix K m)ᵀ.toEuclideanLin := by
  rw [downLaplacianMatrix_succ]; exact range_transpose_mul_toEuclideanLin _

/-- Kernel of the `k`-th weighted up-Laplacian equals the kernel of `(W_k⁻¹ B_{k+1} W_{k+1})ᵀ`. -/
theorem ker_weightedUpLaplacian_eq (w : SimplexWeight K) (k : ℕ) :
    LinearMap.ker (weightedUpLaplacian K w k).toEuclideanLin =
      LinearMap.ker (weightedBoundaryMatrix K w k)ᵀ.toEuclideanLin := by
  rw [weightedUpLaplacian_def]; exact ker_mul_transpose_toEuclideanLin _

/-- Kernel of the `(m + 1)`-th weighted down-Laplacian equals the kernel of
`W_m⁻¹ B_{m+1} W_{m+1}`. -/
theorem ker_weightedDownLaplacian_succ_eq (w : SimplexWeight K) (m : ℕ) :
    LinearMap.ker (weightedDownLaplacian K w (m + 1)).toEuclideanLin =
      LinearMap.ker (weightedBoundaryMatrix K w m).toEuclideanLin := by
  rw [weightedDownLaplacian_succ]; exact ker_transpose_mul_toEuclideanLin _

/-- Harmonic intersection identity: `ker L_k = ker L_k^↓ ⊓ ker L_k^↑`. -/
theorem ker_weightedHodgeLaplacian_eq_inf (w : SimplexWeight K) (k : ℕ) :
    LinearMap.ker (weightedHodgeLaplacian K w k).toEuclideanLin =
      LinearMap.ker (weightedDownLaplacian K w k).toEuclideanLin ⊓
        LinearMap.ker (weightedUpLaplacian K w k).toEuclideanLin := by
  rw [weightedHodgeLaplacian_def]
  exact ker_add_posSemidef_toEuclideanLin
    (posSemidef_weightedDownLaplacian K w k) (posSemidef_weightedUpLaplacian K w k)

private lemma orthogonal_range_posSemidef_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (LinearMap.range A.toEuclideanLin)ᗮ = LinearMap.ker A.toEuclideanLin := by
  rw [LinearMap.orthogonal_range,
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian).adjoint_eq]

private lemma range_weightedDownLaplacian_le_ker_weightedUpLaplacian {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    LinearMap.range (weightedDownLaplacian K w k).toEuclideanLin ≤
      LinearMap.ker (weightedUpLaplacian K w k).toEuclideanLin := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same (p := 2)]
  have hsD : (weightedDownLaplacian K w k)ᵀ = weightedDownLaplacian K w k := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_weightedDownLaplacian K w k).isHermitian
  have hsU : (weightedUpLaplacian K w k)ᵀ = weightedUpLaplacian K w k := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_weightedUpLaplacian K w k).isHermitian
  have hmul : weightedUpLaplacian K w k * weightedDownLaplacian K w k = 0 := by
    have h0 := congrArg Matrix.transpose (weightedDownLaplacian_mul_weightedUpLaplacian K hw k)
    rwa [Matrix.transpose_mul, hsU, hsD, Matrix.transpose_zero] at h0
  rw [hmul, map_zero, LinearMap.zero_apply]

/-- Orthogonality of coboundary (`im L_k^↓`) and harmonic (`ker L_k`) subspaces. -/
theorem isOrtho_range_weightedDownLaplacian_ker_weightedHodgeLaplacian (w : SimplexWeight K)
    (k : ℕ) :
    LinearMap.range (weightedDownLaplacian K w k).toEuclideanLin ⟂
      LinearMap.ker (weightedHodgeLaplacian K w k).toEuclideanLin := by
  rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le,
    orthogonal_range_posSemidef_toEuclideanLin (posSemidef_weightedDownLaplacian K w k),
    ker_weightedHodgeLaplacian_eq_inf]
  exact inf_le_left

/-- Orthogonality of harmonic (`ker L_k`) and boundary (`im L_k^↑`) subspaces. -/
theorem isOrtho_ker_weightedHodgeLaplacian_range_weightedUpLaplacian (w : SimplexWeight K)
    (k : ℕ) :
    LinearMap.ker (weightedHodgeLaplacian K w k).toEuclideanLin ⟂
      LinearMap.range (weightedUpLaplacian K w k).toEuclideanLin := by
  rw [Submodule.isOrtho_iff_le,
    orthogonal_range_posSemidef_toEuclideanLin (posSemidef_weightedUpLaplacian K w k),
    ker_weightedHodgeLaplacian_eq_inf]
  exact inf_le_right

/-- Orthogonality of coboundary (`im L_k^↓`) and boundary (`im L_k^↑`) subspaces under positive
weights (`L_k^↓ L_k^↑ = 0`). -/
theorem isOrtho_range_weightedDownLaplacian_range_weightedUpLaplacian {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    LinearMap.range (weightedDownLaplacian K w k).toEuclideanLin ⟂
      LinearMap.range (weightedUpLaplacian K w k).toEuclideanLin := by
  rw [Submodule.isOrtho_iff_le,
    orthogonal_range_posSemidef_toEuclideanLin (posSemidef_weightedUpLaplacian K w k)]
  exact range_weightedDownLaplacian_le_ker_weightedUpLaplacian K hw k

/-- First bracketed splitting in Eq. `(2.1)` (`\eqref{eq:hodge_decomposition}`):
`ker B_{k+1}ᵀ = im L_k^↓ ⊔ ker L_k`. -/
theorem ker_transpose_weightedBoundaryMatrix_eq_sup {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    LinearMap.ker (weightedBoundaryMatrix K w k)ᵀ.toEuclideanLin =
      LinearMap.range (weightedDownLaplacian K w k).toEuclideanLin ⊔
        LinearMap.ker (weightedHodgeLaplacian K w k).toEuclideanLin := by
  rw [← ker_weightedUpLaplacian_eq, ker_weightedHodgeLaplacian_eq_inf,
    ← orthogonal_range_posSemidef_toEuclideanLin (posSemidef_weightedDownLaplacian K w k)]
  exact (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (range_weightedDownLaplacian_le_ker_weightedUpLaplacian K hw k)).symm

/-- Second bracketed splitting in Eq. `(2.1)` (`\eqref{eq:hodge_decomposition}`):
`ker B_{m+1} = ker L_{m+1} ⊔ im L_{m+1}^↑` in positive degree `m + 1`. -/
theorem ker_weightedBoundaryMatrix_eq_sup {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) (m : ℕ) :
    LinearMap.ker (weightedBoundaryMatrix K w m).toEuclideanLin =
      LinearMap.ker (weightedHodgeLaplacian K w (m + 1)).toEuclideanLin ⊔
        LinearMap.range (weightedUpLaplacian K w (m + 1)).toEuclideanLin := by
  have hle : LinearMap.range (weightedUpLaplacian K w (m + 1)).toEuclideanLin ≤
      LinearMap.ker (weightedDownLaplacian K w (m + 1)).toEuclideanLin := by
    rw [← orthogonal_range_posSemidef_toEuclideanLin
      (posSemidef_weightedDownLaplacian K w (m + 1))]
    exact Submodule.isOrtho_iff_le.mp
      (isOrtho_range_weightedDownLaplacian_range_weightedUpLaplacian K hw (m + 1)).symm
  rw [← ker_weightedDownLaplacian_succ_eq, sup_comm, ker_weightedHodgeLaplacian_eq_inf, inf_comm,
    ← orthogonal_range_posSemidef_toEuclideanLin (posSemidef_weightedUpLaplacian K w (m + 1))]
  exact (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle).symm

/-- Three-way Hodge span (Eq. `(2.1)`): `im L_k^↓ ⊔ ker L_k ⊔ im L_k^↑ = ⊤`. -/
theorem sup_hodge_subspaces_eq_top {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    LinearMap.range (weightedDownLaplacian K w k).toEuclideanLin ⊔
      LinearMap.ker (weightedHodgeLaplacian K w k).toEuclideanLin ⊔
        LinearMap.range (weightedUpLaplacian K w k).toEuclideanLin = ⊤ := by
  rw [← ker_transpose_weightedBoundaryMatrix_eq_sup K hw k, ← ker_weightedUpLaplacian_eq,
    ← orthogonal_range_posSemidef_toEuclideanLin (posSemidef_weightedUpLaplacian K w k), sup_comm]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Disjointness giving the internal direct sum `(im L_k^↓ ⊔ ker L_k) ⊓ im L_k^↑ = ⊥` and
`im L_k^↓ ⊓ ker L_k = ⊥` in Eq. `(2.1)`. -/
theorem disjoint_hodge_subspaces {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    Disjoint (LinearMap.range (weightedDownLaplacian K w k).toEuclideanLin)
      (LinearMap.ker (weightedHodgeLaplacian K w k).toEuclideanLin) ∧
    Disjoint
      (LinearMap.range (weightedDownLaplacian K w k).toEuclideanLin ⊔
        LinearMap.ker (weightedHodgeLaplacian K w k).toEuclideanLin)
      (LinearMap.range (weightedUpLaplacian K w k).toEuclideanLin) :=
  ⟨(isOrtho_range_weightedDownLaplacian_ker_weightedHodgeLaplacian K w k).disjoint,
    (Submodule.isOrtho_sup_left.mpr
      ⟨isOrtho_range_weightedDownLaplacian_range_weightedUpLaplacian K hw k,
        isOrtho_ker_weightedHodgeLaplacian_range_weightedUpLaplacian K w k⟩).disjoint⟩

/-- Dimension form of the discrete Hodge decomposition (Eq. `(2.1)`):
`m_k(K) = rank(L_k^↓) + β_k(K) + rank(L_k^↑)`. -/
theorem finrank_hodge_decomposition {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    K.faceCount k =
      (weightedDownLaplacian K w k).rank + K.bettiNumber ℝ k +
        (weightedUpLaplacian K w k).rank := by
  obtain ⟨hd1, hd2⟩ := disjoint_hodge_subspaces K hw k
  set U := LinearMap.range (weightedDownLaplacian K w k).toEuclideanLin
  set H := LinearMap.ker (weightedHodgeLaplacian K w k).toEuclideanLin
  set V := LinearMap.range (weightedUpLaplacian K w k).toEuclideanLin
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U H
  rw [hd1.eq_bot, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (U ⊔ H) V
  rwa [hd2.eq_bot, finrank_bot, add_zero, sup_hodge_subspaces_eq_top K hw k, finrank_top,
    finrank_euclideanSpace, card_realizationCell_eq_faceCount, h1,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin,
    finrank_ker_weightedHodgeLaplacian_eq_bettiNumber K hw k] at h2

end HodgeDecomposition

/-! ### 2. Spectral Density Histograms, Mollifiers, and Theorem 4.2 -/

section SpectralDensityAndGER

private lemma eq_zero_of_transpose_mul_self_eq_zero {m n : Type*} [Fintype m]
    {X : Matrix m n ℝ} (hX : Xᵀ * X = 0) : X = 0 := by
  ext r c; rw [Matrix.zero_apply]; by_contra hrc
  have hdiag : (Xᵀ * X) c c = 0 := by rw [hX, Matrix.zero_apply]
  rw [Matrix.mul_apply] at hdiag; simp only [Matrix.transpose_apply] at hdiag
  linarith [Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (X i c))
    ⟨r, Finset.mem_univ r, mul_self_pos.mpr hrc⟩]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral density (DoS) histogram bin `h_i = ∫_{[x, x + Δx]} dμ(λ | A)`
(`ex_article.tex`, line 330). -/
def dosHistogram (A : Matrix n n ℝ) (x Δx : ℝ) : ℝ :=
  ∫ _lam in Set.Icc x (x + Δx), (1 : ℝ) ∂(spectralDensityMeasure A)

/-- Definitional formula for `dosHistogram`. -/
theorem dosHistogram_def (A : Matrix n n ℝ) (x Δx : ℝ) :
    dosHistogram A x Δx =
      ∫ _lam in Set.Icc x (x + Δx), (1 : ℝ) ∂(spectralDensityMeasure A) := by rfl

/-- Local density of states (LDoS) histogram bin `h_i^{(j)} = ∫_{[x, x + Δx]} dμ_j(λ | A)`
(`ex_article.tex`, line 330). -/
def ldosHistogram (A : Matrix n n ℝ) (j : n) (x Δx : ℝ) : ℝ :=
  ∫ _lam in Set.Icc x (x + Δx), (1 : ℝ) ∂(localDensityOfStates A j)

/-- Definitional formula for `ldosHistogram`. -/
theorem ldosHistogram_def (A : Matrix n n ℝ) (j : n) (x Δx : ℝ) :
    ldosHistogram A j x Δx =
      ∫ _lam in Set.Icc x (x + Δx), (1 : ℝ) ∂(localDensityOfStates A j) := by rfl

/-- Mollified local density of states `h_j(λ) = ∫_ℝ (1 / Δh) K_moll((λ - η) / Δh) dμ_j(η | A)`
(`ex_article.tex`, lines 332–333). -/
def ldosMollified (A : Matrix n n ℝ) (j : n) (K_moll : ℝ → ℝ) (Δh lam : ℝ) : ℝ :=
  ∫ η, (1 / Δh) * K_moll ((lam - η) / Δh) ∂(localDensityOfStates A j)

/-- Definitional formula for `ldosMollified`. -/
theorem ldosMollified_def (A : Matrix n n ℝ) (j : n) (K_moll : ℝ → ℝ) (Δh lam : ℝ) :
    ldosMollified A j K_moll Δh lam =
      ∫ η, (1 / Δh) * K_moll ((lam - η) / Δh) ∂(localDensityOfStates A j) := by rfl

/-- Functional-calculus representation of the mollified LDoS (`ex_article.tex`, line 332):
`h_j(λ)` equals the `(j, j)` diagonal entry of `(1 / Δh) • K_moll((λ I - A) / Δh)`. -/
theorem ldosMollified_eq_cfc_diag {A : Matrix n n ℝ} (hA : A.IsHermitian) (j : n)
    (K_moll : ℝ → ℝ) (Δh lam : ℝ) :
    ldosMollified A j K_moll Δh lam =
      (1 / Δh) * (cfc (fun η : ℝ ↦ K_moll ((lam - η) / Δh)) A) j j := by
  rw [ldosMollified_def, integral_localDensityOfStates hA j,
    cfc_const_mul (1 / Δh) (fun η : ℝ ↦ K_moll ((lam - η) / Δh)) A
      (A.finite_real_spectrum.continuousOn _), Matrix.smul_apply, smul_eq_mul]

private lemma cfc_indicator_compl_zero_transpose_mul_self {m : Type*} [Fintype m]
    (M : Matrix m n ℝ) :
    cfc (Set.indicator ({0}ᶜ : Set ℝ) (1 : ℝ → ℝ)) (Mᵀ * M) = M.pinv * M := by
  set S : Matrix n n ℝ := Mᵀ * M
  have hS_psd : S.PosSemidef := by
    simpa only [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  have hS : S.IsHermitian := hS_psd.isHermitian
  have hS_sa : IsSelfAdjoint S := hS
  set φ : ℝ → ℝ := Set.indicator ({0}ᶜ : Set ℝ) (1 : ℝ → ℝ)
  set P : Matrix n n ℝ := cfc φ S
  have hP_symm : Pᵀ = P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (IsSelfAdjoint.cfc (f := φ) (a := S) : IsSelfAdjoint P)
  have hPM_symm : (M.pinv * M)ᵀ = M.pinv * M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact (Matrix.isHermitian_pinv_mul M).eq
  have hMP_zero : (M * (1 - P))ᵀ * (M * (1 - P)) = 0 := by
    rw [show (M * (1 - P))ᵀ * (M * (1 - P)) = (1 - P) * S * (1 - P) by
      simp only [S, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hP_symm,
        Matrix.mul_assoc]]
    have h1P : (1 : Matrix n n ℝ) - P = cfc (fun x : ℝ ↦ 1 - φ x) S := by
      have h1 : cfc (fun _ : ℝ ↦ (1 : ℝ)) S = 1 := by
        rw [cfc_const (1 : ℝ) S hS_sa, Algebra.algebraMap_eq_smul_one, one_smul]
      rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) φ S (S.finite_real_spectrum.continuousOn _)
        (S.finite_real_spectrum.continuousOn _), h1]
    rw [h1P, hS.cfc_mul,
      ← cfc_mul (fun x : ℝ ↦ (1 - φ x) * x) (fun x : ℝ ↦ 1 - φ x) S
        (S.finite_real_spectrum.continuousOn _) (S.finite_real_spectrum.continuousOn _),
      show (fun x : ℝ ↦ ((1 - φ x) * x) * (1 - φ x)) = 0 from funext fun x ↦ by
        by_cases hx : x = 0 <;> simp [φ, hx], cfc_zero ℝ S]
  have hMP_eq : M * P = M := by
    have hsub := eq_zero_of_transpose_mul_self_eq_zero hMP_zero
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hsub; exact hsub.symm
  have hP_fact : P = cfc (fun x : ℝ ↦ x⁻¹) S * S := by
    rw [hS.cfc_mul]; refine cfc_congr fun x _ ↦ ?_
    by_cases hx : x = 0 <;> simp [φ, hx]
  have hPQ : P * (M.pinv * M) = P := by
    calc P * (M.pinv * M) = (cfc (fun x : ℝ ↦ x⁻¹) S * S) * (M.pinv * M) := by nth_rw 1 [hP_fact]
      _ = cfc (fun x : ℝ ↦ x⁻¹) S * Mᵀ * (M * M.pinv * M) := by simp only [S, Matrix.mul_assoc]
      _ = P := by rw [Matrix.mul_pinv_mul_self, Matrix.mul_assoc, ← hP_fact]
  calc P = P * (M.pinv * M) := hPQ.symm
    _ = ((M.pinv * M) * P)ᵀ := by rw [Matrix.transpose_mul, hP_symm, hPM_symm]
    _ = M.pinv * M := by rw [Matrix.mul_assoc, hMP_eq, hPM_symm]

/-- **Theorem 4.2** (`\label{thm:GER_DOS}`, `ex_article.tex`, lines 335–367):
For every finite simplicial complex `K`, simplicial weight `w`, dimension `k`, and `(k + 1)`-cell
`σ`, the generalized effective resistance `weightedGER K w k σ` equals the integral of `1` against
the local density of states `μ_σ(· | L_{k+1}^↓)` over `ℝ \ {0}`. -/
theorem weightedGER_eq_integral_localDensityOfStates {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (w : SimplexWeight K) (k : ℕ) (σ : K.RealizationCell (k + 1)) :
    weightedGER K w k σ =
      ∫ _lam in ({0}ᶜ : Set ℝ),
        (1 : ℝ) ∂(localDensityOfStates (weightedDownLaplacian K w (k + 1)) σ) := by
  have hD : (weightedDownLaplacian K w (k + 1)).IsHermitian :=
    (posSemidef_weightedDownLaplacian K w (k + 1)).isHermitian
  rw [← MeasureTheory.integral_indicator (measurableSet_singleton (0 : ℝ)).compl,
    integral_localDensityOfStates hD σ, weightedDownLaplacian_succ]
  change weightedGER K w k σ =
    (cfc (Set.indicator ({0}ᶜ : Set ℝ) (1 : ℝ → ℝ))
      ((weightedBoundaryMatrix K w k)ᵀ * weightedBoundaryMatrix K w k)) σ σ
  rw [cfc_indicator_compl_zero_transpose_mul_self, weightedGER_def, weightedUpLaplacian_def,
    transpose_mul_pinv_mul_self_mul]

/-- Measure-evaluation corollary of Theorem 4.2: `weightedGER K w k σ` equals the real mass
`(μ_σ(· | L_{k+1}^↓))({0}ᶜ)` of the nonzero spectrum. -/
theorem weightedGER_eq_localDensityOfStates_compl_zero {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (w : SimplexWeight K) (k : ℕ) (σ : K.RealizationCell (k + 1)) :
    weightedGER K w k σ =
      ((localDensityOfStates (weightedDownLaplacian K w (k + 1)) σ) ({0}ᶜ : Set ℝ)).toReal := by
  rw [weightedGER_eq_integral_localDensityOfStates, MeasureTheory.setIntegral_one_eq_measureReal,
    Measure.real]

/-- Specialization of Theorem 4.2 under Section 3's convention `w_k = 1`, where
`L_k^↑ = B_{k+1} * W_{k+1}² * B_{k+1}ᵀ` (`ex_article.tex`, line 336). -/
theorem weightedGER_unitLower_eq_integral_localDensityOfStates {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {w : SimplexWeight K} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) (hwk : ∀ τ, w k τ = 1)
    (σ : K.RealizationCell (k + 1)) :
    weightedUpLaplacian K w k =
      boundaryMatrix K k * Matrix.diagonal (w (k + 1)) * (boundaryMatrix K k)ᵀ ∧
    weightedGER K w k σ =
      ∫ _lam in ({0}ᶜ : Set ℝ),
        (1 : ℝ) ∂(localDensityOfStates (weightedDownLaplacian K w (k + 1)) σ) :=
  ⟨weightedUpLaplacian_unitLower_eq K hw k hwk,
    weightedGER_eq_integral_localDensityOfStates K w k σ⟩

/-! #### Counterexample Witness: `rawGER` vs `weightedGER` on the 3-Cycle -/

private def c3Faces : Finset (Finset (Fin 3)) :=
  { {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2} }

private def c3Complex : AbstractSimplicialComplex (Fin 3) where
  faces := c3Faces
  isRelLowerSet_faces := by
    have h1 : ∀ σ ∈ c3Faces, σ.Nonempty := by decide
    have h2 : ∀ σ ∈ c3Faces, ∀ τ ∈ σ.powerset, τ.Nonempty → τ ∈ c3Faces := by decide
    exact fun σ hσ ↦ ⟨h1 σ hσ, fun τ hτσ hne ↦ h2 σ hσ τ (Finset.mem_powerset.mpr hτσ) hne⟩
  singleton_mem := by
    have h : ∀ v : Fin 3, ({v} : Finset (Fin 3)) ∈ c3Faces := by decide
    exact h

private lemma c3_edge01_boundary :
    let e01 : c3Complex.RealizationCell 1 :=
      ⟨⟨({0, 1} : Finset (Fin 3)), by change _ ∈ c3Faces; decide⟩, by decide⟩
    let v0 : c3Complex.RealizationCell 0 :=
      ⟨⟨({0} : Finset (Fin 3)), by change _ ∈ c3Faces; decide⟩, by decide⟩
    boundaryMatrix c3Complex 0 v0 e01 ≠ 0 := by
  intro e01 v0
  have hmem0 : e01.vertexEmbedding 0 ∈ ({0, 1} : Finset (Fin 3)) := e01.vertexEmbedding_mem 0
  have hmem1 : e01.vertexEmbedding 1 ∈ ({0, 1} : Finset (Fin 3)) := e01.vertexEmbedding_mem 1
  have hs : (e01.vertexEmbedding 0 : ℕ) < e01.vertexEmbedding 1 :=
    e01.strictMono_vertexEmbedding (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem0 hmem1
  have hv0 : e01.vertexEmbedding 0 = 0 := by ext; omega
  have hv1 : e01.vertexEmbedding 1 = 1 := by ext; omega
  have hf1 : e01.face 1 = v0 := AbstractSimplicialComplex.RealizationCell.ext (by
    rw [AbstractSimplicialComplex.RealizationCell.face_val, hv1]; decide)
  have hf0_ne : e01.face 0 ≠ v0 := fun heq ↦ absurd (by
    have hval := congrArg (fun c : c3Complex.RealizationCell 0 ↦ c.1.1) heq
    rwa [AbstractSimplicialComplex.RealizationCell.face_val, hv0] at hval) (by decide)
  simp only [boundaryMatrix_apply, TauCeti.OrderedSimplicialChain.boundary_single,
    Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  rw [Fin.sum_univ_two, hf1]; simp [hf0_ne]

/-- Genuine counterexample (`README.md`, `## Formalization Notes`): on the 3-cycle `C_3` with
`w_0 = 1` and non-unit positive edge weight `w_1({0, 1}) = 2`, `w_1({0, 2}) = w_1({1, 2}) = 1`,
Section 3's unweighted formula `rawGER` (`[B_1ᵀ (L_0^↑)⁺ B_1]_{ee}`) strictly disagrees with the
LDoS integral of Theorem 4.2, confirming that Section 4's `weightedGER`
(`[W_1 B_1ᵀ (L_0^↑)⁺ B_1 W_1]_{ee}`) is required whenever `w_{k+1}` is non-unit. -/
theorem counterexample_rawGER_ne_integral_localDensityOfStates :
    ∃ (K : AbstractSimplicialComplex (Fin 3)) (_ : Finite (TauCeti.SetLike.Face K))
      (w : SimplexWeight K) (e : K.RealizationCell 1),
      K.IsPositiveSimplicialWeight w ∧ (∀ τ : K.RealizationCell 0, w 0 τ = 1) ∧
      rawGER K w 0 e ≠
        ∫ _lam in ({0}ᶜ : Set ℝ),
          (1 : ℝ) ∂(localDensityOfStates (weightedDownLaplacian K w 1) e) := by
  let e01 : c3Complex.RealizationCell 1 :=
    ⟨⟨({0, 1} : Finset (Fin 3)), by change _ ∈ c3Faces; decide⟩, by decide⟩
  let v0 : c3Complex.RealizationCell 0 :=
    ⟨⟨({0} : Finset (Fin 3)), by change _ ∈ c3Faces; decide⟩, by decide⟩
  let w : SimplexWeight c3Complex := fun k σ ↦
    if k = 1 ∧ σ.1.1 = ({0, 1} : Finset (Fin 3)) then 2 else 1
  have hw : c3Complex.IsPositiveSimplicialWeight w := by
    rw [c3Complex.isPositiveSimplicialWeight_iff]; intro k σ; dsimp only [w]; split_ifs <;> norm_num
  have hw0 : ∀ τ : c3Complex.RealizationCell 0, w 0 τ = 1 := fun τ ↦ by simp [w]
  have hwe : w 1 e01 = 2 := by simp [w, e01]
  refine ⟨c3Complex, inferInstance, w, e01, hw, hw0, ?_⟩
  rw [← weightedGER_eq_integral_localDensityOfStates c3Complex w 0 e01]
  have hrel := weightedGER_eq_weight_mul_rawGER c3Complex hw 0 hw0 e01; rw [hwe] at hrel
  have hger_pos : 0 < weightedGER c3Complex w 0 e01 := by
    set M := weightedBoundaryMatrix c3Complex w 0; set P := M.pinv * M
    have hger_eq : weightedGER c3Complex w 0 e01 = P e01 e01 := by
      rw [weightedGER_def, weightedUpLaplacian_def, transpose_mul_pinv_mul_self_mul]
    have hP_symm : Pᵀ = P := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact (Matrix.isHermitian_pinv_mul M).eq
    have hP_sq : P * P = P := by
      calc P * P = M.pinv * (M * M.pinv * M) := by simp only [P, Matrix.mul_assoc]
        _ = P := by rw [Matrix.mul_pinv_mul_self]
    have hdiag_sum : P e01 e01 = ∑ c, (P c e01) ^ 2 := by
      calc P e01 e01 = (Pᵀ * P) e01 e01 := by rw [hP_symm, hP_sq]
        _ = ∑ c, (P c e01) ^ 2 := by simp [Matrix.mul_apply, sq]
    have hM_ne : M v0 e01 ≠ 0 := by
      have hW0 : weightDiagMatrix c3Complex w 0 = 1 := by
        rw [weightDiagMatrix_def]; convert Matrix.diagonal_one with τ; simp [hw0 τ]
      simp only [M, weightedBoundaryMatrix_def, hW0, inv_one, Matrix.one_mul,
        weightDiagMatrix_def, Matrix.mul_diagonal]
      exact mul_ne_zero c3_edge01_boundary (Real.sqrt_pos.mpr (by rw [hwe]; norm_num)).ne'
    have hPcol : ∃ c, P c e01 ≠ 0 := by
      by_contra hall; apply hM_ne
      have hMP : M * P = M := by dsimp only [P]; rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
      calc M v0 e01 = ∑ c, M v0 c * P c e01 := by rw [← Matrix.mul_apply, hMP]
        _ = 0 := Finset.sum_eq_zero fun c _ ↦ by
            have : P c e01 = 0 := not_not.mp fun hc ↦ hall ⟨c, hc⟩
            rw [this, mul_zero]
    obtain ⟨c, hc⟩ := hPcol
    rw [hger_eq, hdiag_sum]
    exact Finset.sum_pos' (fun d _ ↦ sq_nonneg (P d e01))
      ⟨c, Finset.mem_univ c, sq_pos_of_ne_zero hc⟩
  linarith

end SpectralDensityAndGER

/-! ### 3. Kernel-Ignoring Decomposition and Lemma 4.3 (Chebyshev Moments) -/

section KernelIgnoringDecomposition

/-- Rescaled KID operator `H = (1 / λ_max) L_{k+1}^↓` (`ex_article.tex`, line 407). -/
def kidScaledOperator {n : Type*} (L_down : Matrix n n ℝ) (lamMax : ℝ) : Matrix n n ℝ :=
  lamMax⁻¹ • L_down

/-- Definitional formula for `kidScaledOperator`. -/
theorem kidScaledOperator_def {n : Type*} (L_down : Matrix n n ℝ) (lamMax : ℝ) :
    kidScaledOperator L_down lamMax = lamMax⁻¹ • L_down := by rfl

/-- `kidScaledOperator L_down lamMax` is positive semidefinite when `L_down` is positive
semidefinite and `0 ≤ lamMax`. -/
theorem posSemidef_kidScaledOperator {n : Type*} {L_down : Matrix n n ℝ} (hL : L_down.PosSemidef)
    {lamMax : ℝ} (hlam : 0 ≤ lamMax) :
    (kidScaledOperator L_down lamMax).PosSemidef := by
  rw [kidScaledOperator_def]
  exact hL.smul (inv_nonneg.mpr hlam)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Symmetrized LDoS Chebyshev moment `d_{mj} = ⟨μ̃_j(· | H), T_m⟩` (`ex_article.tex`,
lines 424–460), defined via `symmetrizedLDoSPos H j` minus `symmetrizedLDoSNeg H j`. -/
def kidSymmetrizedMoment (H : Matrix n n ℝ) (j : n) (m : ℕ) : ℝ :=
  (∫ x, (Polynomial.Chebyshev.T ℝ m).eval x ∂(symmetrizedLDoSPos H j)) -
    (∫ x, (Polynomial.Chebyshev.T ℝ m).eval x ∂(symmetrizedLDoSNeg H j))

/-- Definitional formula for `kidSymmetrizedMoment`. -/
theorem kidSymmetrizedMoment_def (H : Matrix n n ℝ) (j : n) (m : ℕ) :
    kidSymmetrizedMoment H j m =
      (∫ x, (Polynomial.Chebyshev.T ℝ m).eval x ∂(symmetrizedLDoSPos H j)) -
        (∫ x, (Polynomial.Chebyshev.T ℝ m).eval x ∂(symmetrizedLDoSNeg H j)) := by rfl

/-- Continuous functional calculus of a real polynomial on a symmetric matrix agrees with
`Polynomial.aeval` (`ex_article.tex`, lines 451–453). -/
theorem cfc_polynomial_eval_eq_aeval {H : Matrix n n ℝ} (hH : H.IsHermitian)
    (P : Polynomial ℝ) :
    cfc (fun x : ℝ ↦ P.eval x) H = Polynomial.aeval H P := by
  have hsa : IsSelfAdjoint H := hH
  exact cfc_polynomial P H hsa

/-- Pairing of `localDensityOfStates H j` with any polynomial `P` equals the `(j, j)` diagonal
entry of `P(H)` (`ex_article.tex`, Eq. `(4.11)`). -/
theorem integral_localDensityOfStates_polynomial {H : Matrix n n ℝ} (hH : H.IsHermitian)
    (j : n) (P : Polynomial ℝ) :
    ∫ x, P.eval x ∂(localDensityOfStates H j) = (Polynomial.aeval H P) j j := by
  rw [integral_localDensityOfStates hH j, cfc_polynomial_eval_eq_aeval hH P]

/-- **Lemma 4.3 (even case)** (`ex_article.tex`, line 435): for every even order `m`, the
symmetrized LDoS Chebyshev moment vanishes (`d_{mj} = 0`). -/
theorem kidSymmetrizedMoment_of_even (H : Matrix n n ℝ) (j : n) {m : ℕ} (hm : Even m) :
    kidSymmetrizedMoment H j m = 0 := by
  have hmZ : Even (m : ℤ) := by obtain ⟨r, rfl⟩ := hm; exact ⟨r, by push_cast; ring⟩
  have hneg : ∀ x : ℝ, (Polynomial.Chebyshev.T ℝ m).eval (-x) =
      (Polynomial.Chebyshev.T ℝ m).eval x := fun x ↦ by
    rw [Polynomial.Chebyshev.T_eval_neg (R := ℝ) (m : ℤ) x, Int.negOnePow_even (m : ℤ) hmZ]; simp
  rw [kidSymmetrizedMoment_def, integral_symmetrizedLDoS]
  simp_rw [hneg, sub_self, integral_zero]

private lemma unitary_conj_diagonal_diag (U : Matrix n n ℝ) (d : n → ℝ) (j : n) :
    ((U * Matrix.diagonal (RCLike.ofReal ∘ d) * star U) : Matrix n n ℝ) j j =
      ∑ i : n, U j i ^ 2 * d i := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, RCLike.star_def,
    conj_trivial, Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, RCLike.ofReal_real_eq_id, id_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Lemma 4.3 (odd eigenvalue-sum form)** (`ex_article.tex`, line 436): for any positive
semidefinite matrix `H` and odd order `m`, `d_{mj}` equals twice the weighted sum of `T_m(λ_i)`
over all nonzero eigenvalues `λ_i` of `H`. -/
theorem kidSymmetrizedMoment_of_odd_eigenvalues {H : Matrix n n ℝ} (hH : H.PosSemidef)
    (j : n) {m : ℕ} (hm : Odd m) :
    kidSymmetrizedMoment H j m =
      2 * ∑ i ∈ Finset.univ.filter (fun i : n ↦ hH.isHermitian.eigenvalues i ≠ 0),
        ((hH.isHermitian.eigenvectorUnitary : Matrix n n ℝ) j i ^ 2) *
          (Polynomial.Chebyshev.T ℝ m).eval (hH.isHermitian.eigenvalues i) := by
  have hmZ : Odd (m : ℤ) := by obtain ⟨r, rfl⟩ := hm; exact ⟨r, by push_cast; ring⟩
  have hodd : ∀ x : ℝ, (Polynomial.Chebyshev.T ℝ m).eval (-x) =
      -(Polynomial.Chebyshev.T ℝ m).eval x := fun x ↦ by
    rw [Polynomial.Chebyshev.T_eval_neg (R := ℝ) (m : ℤ) x, Int.negOnePow_odd (m : ℤ) hmZ]; simp
  have hfn : Set.indicator (Set.Ioi (0 : ℝ))
      (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ m).eval x -
        (Polynomial.Chebyshev.T ℝ m).eval (-x)) =
      Set.indicator (Set.Ioi (0 : ℝ))
        (fun x : ℝ ↦ 2 * (Polynomial.Chebyshev.T ℝ m).eval x) := by
    funext x; by_cases hx : x ∈ Set.Ioi (0 : ℝ)
    · simp only [Set.indicator_of_mem hx, hodd x]; ring
    · simp [Set.indicator_of_notMem hx]
  rw [kidSymmetrizedMoment_def, integral_symmetrizedLDoS,
    ← MeasureTheory.integral_indicator measurableSet_Ioi, hfn,
    integral_localDensityOfStates hH.isHermitian j,
    hH.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    unitary_conj_diagonal_diag, Finset.sum_filter, Finset.mul_sum]
  set lam : n → ℝ := hH.isHermitian.eigenvalues
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : lam i = 0
  · simp [hi]
  · have hpos : lam i ∈ Set.Ioi (0 : ℝ) := lt_of_le_of_ne (hH.eigenvalues_nonneg i) (Ne.symm hi)
    simp [Function.comp_apply, hi, Set.indicator_of_mem hpos]; ring

/-- **Lemma 4.3 (odd matrix-polynomial diagonal form)** (`ex_article.tex`, line 437): for any
positive semidefinite matrix `H` and odd order `m`, `d_{mj} = 2 [T_m(H)]_{jj}`. -/
theorem kidSymmetrizedMoment_of_odd {H : Matrix n n ℝ} (hH : H.PosSemidef)
    (j : n) {m : ℕ} (hm : Odd m) :
    kidSymmetrizedMoment H j m = 2 * (Polynomial.aeval H (Polynomial.Chebyshev.T ℝ m)) j j := by
  have hmZ : Odd (m : ℤ) := by obtain ⟨r, rfl⟩ := hm; exact ⟨r, by push_cast; ring⟩
  have hT0 : (Polynomial.Chebyshev.T ℝ m).eval (0 : ℝ) = 0 := by
    simpa using Polynomial.Chebyshev.T_eval_zero_of_odd (R := ℝ) hmZ
  rw [kidSymmetrizedMoment_of_odd_eigenvalues hH j hm]
  congr 1
  rw [← integral_localDensityOfStates_polynomial hH.isHermitian j (Polynomial.Chebyshev.T ℝ m),
    integral_localDensityOfStates hH.isHermitian j, hH.isHermitian.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, unitary_conj_diagonal_diag, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : hH.isHermitian.eigenvalues i = 0 <;> simp [hi, hT0]

/-- **Lemma 4.3 (combined piecewise formula)** (`ex_article.tex`, Eq. `(4.9)`):
`d_{mj} = 0` if `m` is even, and `2 [T_m(H)]_{jj}` if `m` is odd. -/
theorem kidSymmetrizedMoment_eq_ite {H : Matrix n n ℝ} (hH : H.PosSemidef) (j : n) (m : ℕ) :
    kidSymmetrizedMoment H j m =
      if Even m then 0 else 2 * (Polynomial.aeval H (Polynomial.Chebyshev.T ℝ m)) j j := by
  split_ifs with hm
  · exact kidSymmetrizedMoment_of_even H j hm
  · exact kidSymmetrizedMoment_of_odd hH j (Nat.not_even_iff_odd.mp hm)

end KernelIgnoringDecomposition

/-! ### 4. Hutchinson Diagonal Estimator and Chebyshev 3-Term Recurrence (Algorithm 2) -/

section HutchinsonAndChebyshevRecurrence

/-- Single-sample Hutchinson diagonal estimator `z ⊙ (X z)` (`ex_article.tex`, Eq. `(4.14)`). -/
def hutchinsonDiagSample {n : Type*} [Fintype n] (X : Matrix n n ℝ) (z : n → ℝ) : n → ℝ :=
  fun i ↦ z i * (X *ᵥ z) i

/-- Definitional formula for `hutchinsonDiagSample`. -/
theorem hutchinsonDiagSample_def {n : Type*} [Fintype n] (X : Matrix n n ℝ) (z : n → ℝ) (i : n) :
    hutchinsonDiagSample X z i = z i * (X *ᵥ z) i := by rfl

/-- `N_z`-sample Monte-Carlo matrix diagonal estimator `(1 / N_z) ((Z ⊙ (X Z)) 1)`
(`ex_article.tex`, Eq. `(4.15)`), expressed both entrywise and via Mathlib's Hadamard product
`Z ⊙ (X * Z)`. -/
def hutchinsonDiagMatrixEst {n : Type*} [Fintype n] (X : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) : n → ℝ :=
  (Nz : ℝ)⁻¹ • (Matrix.hadamard Z (X * Z) *ᵥ fun _ ↦ 1)

/-- Definitional formula for `hutchinsonDiagMatrixEst`. -/
theorem hutchinsonDiagMatrixEst_def {n : Type*} [Fintype n] (X : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) :
    hutchinsonDiagMatrixEst X Z =
      (Nz : ℝ)⁻¹ • (Matrix.hadamard Z (X * Z) *ᵥ fun _ ↦ 1) := by rfl

/-- Entrywise expansion of `hutchinsonDiagMatrixEst` as the sample average of
`hutchinsonDiagSample` across columns of `Z`. -/
theorem hutchinsonDiagMatrixEst_apply {n : Type*} [Fintype n] (X : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) (i : n) :
    hutchinsonDiagMatrixEst X Z i =
      (Nz : ℝ)⁻¹ * ∑ s : Fin Nz, hutchinsonDiagSample X (fun k ↦ Z k s) i := by
  simp only [hutchinsonDiagMatrixEst_def, hutchinsonDiagSample_def, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.hadamard_apply, mul_one, Matrix.mul_apply]

/-- **Unbiasedness of Hutchinson's diagonal estimator** (`ex_article.tex`, Eq. `(4.14)`): if `z`
has square-integrable coordinates with unit second moment and pairwise zero cross-moments, then
`𝔼[z ⊙ (X z)]_i = X_{ii}`. -/
theorem integral_hutchinsonDiagSample_eq_diag {n Ω : Type*} [Fintype n] [MeasurableSpace Ω]
    {P : Measure Ω} (X : Matrix n n ℝ) {z : n → Ω → ℝ}
    (hL2 : ∀ k : n, MemLp (z k) 2 P)
    (hvar : ∀ k : n, ∫ ω, (z k ω) ^ 2 ∂P = 1)
    (huncorr : ∀ j k : n, j ≠ k → ∫ ω, z j ω * z k ω ∂P = 0) (i : n) :
    ∫ ω, hutchinsonDiagSample X (fun k ↦ z k ω) i ∂P = X i i := by
  classical
  have hint_prod : ∀ k : n, Integrable (fun ω ↦ X i k * (z i ω * z k ω)) P := fun k ↦
    ((hL2 i).integrable_mul (hL2 k)).const_mul (X i k)
  have hrew : (fun ω ↦ hutchinsonDiagSample X (fun k ↦ z k ω) i) =
      fun ω ↦ ∑ k : n, X i k * (z i ω * z k ω) := by
    funext ω; simp only [hutchinsonDiagSample_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew, MeasureTheory.integral_finsetSum Finset.univ (fun k _ ↦ hint_prod k),
    Finset.sum_eq_single i
      (fun k _ hki ↦ by rw [integral_const_mul, huncorr i k hki.symm, mul_zero])
      (fun habs ↦ absurd (Finset.mem_univ i) habs)]
  simp_rw [integral_const_mul, ← sq, hvar i, mul_one]

/-- Specialization of Eq. `(4.14)` to mutually independent zero-mean unit-variance coordinates. -/
theorem integral_hutchinsonDiagSample_of_iIndepFun {n Ω : Type*} [Fintype n]
    [MeasurableSpace Ω] {P : Measure Ω} (X : Matrix n n ℝ)
    {z : n → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun z P) (hL2 : ∀ k : n, MemLp (z k) 2 P)
    (hmean : ∀ k : n, ∫ ω, z k ω ∂P = 0) (hvar : ∀ k : n, ∫ ω, (z k ω) ^ 2 ∂P = 1) (i : n) :
    ∫ ω, hutchinsonDiagSample X (fun k ↦ z k ω) i ∂P = X i i := by
  refine integral_hutchinsonDiagSample_eq_diag X hL2 hvar (fun j k hjk ↦ ?_) i
  have hij := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral
    (ProbabilityTheory.iIndepFun.indepFun hindep hjk)
    (hL2 j).aestronglyMeasurable (hL2 k).aestronglyMeasurable
  change ∫ ω, (z j * z k) ω ∂P = 0
  rw [hij, hmean j, zero_mul]

/-- Unbiasedness of the `N_z`-sample matrix estimator `hutchinsonDiagMatrixEst` (`0 < Nz`). -/
theorem integral_hutchinsonDiagMatrixEst_eq_diag {n Ω : Type*} [Fintype n]
    [MeasurableSpace Ω] {P : Measure Ω} (X : Matrix n n ℝ) {Nz : ℕ} (hNz : 0 < Nz)
    {Z : Ω → Matrix n (Fin Nz) ℝ}
    (hL2 : ∀ (s : Fin Nz) (k : n), MemLp (fun ω ↦ Z ω k s) 2 P)
    (hvar : ∀ (s : Fin Nz) (k : n), ∫ ω, (Z ω k s) ^ 2 ∂P = 1)
    (huncorr : ∀ (s : Fin Nz) (j k : n), j ≠ k → ∫ ω, Z ω j s * Z ω k s ∂P = 0) (i : n) :
    ∫ ω, hutchinsonDiagMatrixEst X (Z ω) i ∂P = X i i := by
  simp_rw [hutchinsonDiagMatrixEst_apply]; rw [integral_const_mul]
  have hint_col : ∀ s : Fin Nz,
      Integrable (fun ω ↦ hutchinsonDiagSample X (fun k ↦ Z ω k s) i) P := fun s ↦ by
    have hrew : (fun ω ↦ hutchinsonDiagSample X (fun k ↦ Z ω k s) i) =
        fun ω ↦ ∑ k : n, X i k * (Z ω i s * Z ω k s) := by
      funext ω; simp only [hutchinsonDiagSample_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦
      (((hL2 s i).integrable_mul (hL2 s k)).const_mul (X i k))
  rw [MeasureTheory.integral_finsetSum Finset.univ fun s _ ↦ hint_col s]
  have hcol : ∀ s : Fin Nz,
      ∫ ω, hutchinsonDiagSample X (fun k ↦ Z ω k s) i ∂P = X i i := fun s ↦
    integral_hutchinsonDiagSample_eq_diag X (hL2 s) (hvar s) (huncorr s) i
  simp_rw [hcol]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hNz.ne'), one_mul]

/-- Exact variance of a Rademacher (`±1` independent zero-mean) Hutchinson diagonal sample:
`Var(z_i (X z)_i) = ∑_{k ≠ i} X_{ik}²` (used in Algorithm 2's random-sign estimator, line 500). -/
theorem variance_hutchinsonDiagSample_rademacher {n Ω : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X : Matrix n n ℝ)
    {z : n → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun z P) (hmeas : ∀ k : n, Measurable (z k))
    (hmean : ∀ k : n, ∫ ω, z k ω ∂P = 0) (hrad : ∀ k : n, ∀ᵐ ω ∂P, (z k ω) ^ 2 = 1) (i : n) :
    ProbabilityTheory.variance (fun ω ↦ hutchinsonDiagSample X (fun k ↦ z k ω) i) P =
      ∑ k ∈ Finset.univ.erase i, (X i k) ^ 2 := by
  have h1 : ∀ {x : ℝ}, x ^ 2 = 1 → |x| = 1 := fun hx ↦
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, hx, one_pow])
  have hL2 : ∀ k : n, MemLp (z k) 2 P := fun k ↦ memLp_of_bounded
    (by filter_upwards [hrad k] with ω hω; exact abs_le.mp (h1 hω).le)
    (hmeas k).aestronglyMeasurable 2
  set Y : n → Ω → ℝ := fun k ω ↦ X i k * (z i ω * z k ω)
  have hY_meas : ∀ k : n, Measurable (Y k) := fun k ↦
    measurable_const.mul ((hmeas i).mul (hmeas k))
  have hY_L2 : ∀ k : n, MemLp (Y k) 2 P := fun k ↦ by
    have hbd : ∀ᵐ ω ∂P, Y k ω ∈ Set.Icc (-|X i k|) |X i k| := by
      filter_upwards [hrad i, hrad k] with ω hi hk
      have hp : |z i ω * z k ω| = 1 := h1 (by rw [mul_pow, hi, hk, mul_one])
      exact abs_le.mp (by dsimp only [Y]; rw [abs_mul, hp, mul_one])
    exact memLp_of_bounded hbd (hY_meas k).aestronglyMeasurable 2
  have hae : (fun ω ↦ hutchinsonDiagSample X (fun k ↦ z k ω) i) =ᵐ[P]
      fun ω ↦ X i i + ∑ k ∈ Finset.univ.erase i, Y k ω := by
    filter_upwards [hrad i] with ω hi
    simp only [hutchinsonDiagSample_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine congrArg₂ (· + ·) (by linear_combination X i i * hi)
      (Finset.sum_congr rfl fun k _ ↦ by dsimp only [Y]; ring)
  rw [ProbabilityTheory.variance_congr hae,
    ProbabilityTheory.variance_const_add
      ((Finset.measurable_sum _ fun k _ ↦ hY_meas k).aestronglyMeasurable) (X i i),
    ProbabilityTheory.variance_fun_sum' fun k _ ↦ hY_L2 k]
  have hY_mean : ∀ k ∈ Finset.univ.erase i, ∫ ω, Y k ω ∂P = 0 := fun k hk ↦ by
    dsimp only [Y]; rw [integral_const_mul]
    have hij := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral
      (ProbabilityTheory.iIndepFun.indepFun hindep (Finset.ne_of_mem_erase hk).symm)
      (hL2 i).aestronglyMeasurable (hL2 k).aestronglyMeasurable
    change X i k * ∫ ω, (z i * z k) ω ∂P = 0; rw [hij, hmean i, zero_mul, mul_zero]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_eq_single k (fun l _ hlk ↦ ?_)
    (fun habs ↦ absurd hk habs) |>.trans ?_
  · rw [ProbabilityTheory.covariance_eq_sub (hY_L2 k) (hY_L2 l), hY_mean k hk, zero_mul, sub_zero]
    have hprod_ae : (Y k * Y l) =ᵐ[P] fun ω ↦ (X i k * X i l) * (z k ω * z l ω) := by
      filter_upwards [hrad i] with ω hi
      simp only [Pi.mul_apply, Y]; linear_combination (X i k * X i l * (z k ω * z l ω)) * hi
    rw [integral_congr_ae hprod_ae, integral_const_mul]
    have hkl := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral
      (ProbabilityTheory.iIndepFun.indepFun hindep hlk.symm)
      (hL2 k).aestronglyMeasurable (hL2 l).aestronglyMeasurable
    change (X i k * X i l) * ∫ ω, (z k * z l) ω ∂P = 0; rw [hkl, hmean k, zero_mul, mul_zero]
  · rw [ProbabilityTheory.covariance_self (hY_meas k).aemeasurable,
      ProbabilityTheory.variance_of_integral_eq_zero (hY_meas k).aemeasurable (hY_mean k hk)]
    have hsq_ae : (fun ω ↦ (Y k ω) ^ 2) =ᵐ[P] fun _ ↦ (X i k) ^ 2 := by
      filter_upwards [hrad i, hrad k] with ω hi hk'
      dsimp only [Y]; calc (X i k * (z i ω * z k ω)) ^ 2
          = (X i k) ^ 2 * (z i ω) ^ 2 * (z k ω) ^ 2 := by ring
        _ = (X i k) ^ 2 := by rw [hi, hk', mul_one, mul_one]
    rw [integral_congr_ae hsq_ae, integral_const, probReal_univ, one_smul]

/-- Chebyshev 3-term matrix-multiplication sequence (`ex_article.tex`, lines 490–491):
`T_0(H) Z = Z`, `T_1(H) Z = H Z`, and `T_{k+2}(H) Z = 2 H (T_{k+1}(H) Z) - T_k(H) Z`. -/
def chebyshevMatMulSeq {n m : Type*} [Fintype n] (H : Matrix n n ℝ) (Z : Matrix n m ℝ) :
    ℕ → Matrix n m ℝ
  | 0 => Z
  | 1 => H * Z
  | k + 2 => (2 : ℝ) • (H * chebyshevMatMulSeq H Z (k + 1)) - chebyshevMatMulSeq H Z k

/-- Base step `k = 0` of `chebyshevMatMulSeq`. -/
@[simp, grind =] theorem chebyshevMatMulSeq_zero {n m : Type*} [Fintype n] (H : Matrix n n ℝ)
    (Z : Matrix n m ℝ) : chebyshevMatMulSeq H Z 0 = Z := by rfl

/-- First step `k = 1` of `chebyshevMatMulSeq`. -/
@[simp, grind =] theorem chebyshevMatMulSeq_one {n m : Type*} [Fintype n] (H : Matrix n n ℝ)
    (Z : Matrix n m ℝ) : chebyshevMatMulSeq H Z 1 = H * Z := by rfl

/-- Three-term recurrence step `k + 2` of `chebyshevMatMulSeq`. -/
theorem chebyshevMatMulSeq_add_two {n m : Type*} [Fintype n] (H : Matrix n n ℝ)
    (Z : Matrix n m ℝ) (k : ℕ) : chebyshevMatMulSeq H Z (k + 2) =
      (2 : ℝ) • (H * chebyshevMatMulSeq H Z (k + 1)) - chebyshevMatMulSeq H Z k := by rfl

/-- **Exactness of the Chebyshev 3-term matrix-vector recurrence** (`ex_article.tex`, line 491):
for every `k : ℕ`, `chebyshevMatMulSeq H Z k = T_k(H) * Z`. -/
theorem chebyshevMatMulSeq_eq_aeval_T_mul {n m : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (Z : Matrix n m ℝ) :
    ∀ k : ℕ, chebyshevMatMulSeq H Z k = Polynomial.aeval H (Polynomial.Chebyshev.T ℝ k) * Z
  | 0 => by simp [Polynomial.Chebyshev.T_zero]
  | 1 => by simp [Polynomial.Chebyshev.T_one]
  | k + 2 => by
    rw [chebyshevMatMulSeq_add_two, chebyshevMatMulSeq_eq_aeval_T_mul H Z (k + 1),
      chebyshevMatMulSeq_eq_aeval_T_mul H Z k,
      show Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) = 2 * Polynomial.X *
        Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.T ℝ (k : ℤ) by
          simp [Nat.cast_add, Polynomial.Chebyshev.T_add_two],
      map_sub, Matrix.sub_mul]
    congr 1
    have h2 : Polynomial.aeval H (2 * Polynomial.X *
        Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)) =
        (2 : ℝ) • (H * Polynomial.aeval H (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ))) := by
      rw [mul_assoc, two_mul, map_add, map_mul, Polynomial.aeval_X, two_smul]
    rw [h2, Matrix.smul_mul, Matrix.mul_assoc]

/-- Literal step-by-step execution of Algorithm 2's loop (`\label{alg:KID}`, `ex_article.tex`,
lines 502–509), where `T_1 ← Z, T_2 ← H Z` and the state shift `T_1 ← T_2, T_2 ← T_m` is
placed inside `if m is odd`. -/
def alg2LiteralLoopState {n m : Type*} [Fintype n] (H : Matrix n n ℝ) (Z : Matrix n m ℝ) :
    ℕ → Matrix n m ℝ × Matrix n m ℝ
  | 0 => (Z, H * Z)
  | s + 1 =>
    let prev := alg2LiteralLoopState H Z s
    let Tm := (2 : ℝ) • (H * prev.2) - prev.1
    if Odd (s + 3) then (prev.2, Tm) else prev

/-- Genuine `1 × 1` counterexample (`README.md`, `## Formalization Notes`) on Algorithm 2
(`\label{alg:KID}`, lines 502–509): for `H = !![1/2]` and `Z = !![1]`, placing
`T_1 ← T_2, T_2 ← T_m` inside `if m is odd` causes the `m = 5` iterate (`s = 2`, `m = s + 3 = 5`)
to repeat `T_3(H) Z = !![-1]` instead of computing `T_5(H) Z = !![1/2]`
(or `T_4(H) Z = !![-1/2]`). -/
theorem alg2_pseudocode_freeze_counterexample :
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 1
    let st4 := alg2LiteralLoopState H Z 2
    let Tm5 := (2 : ℝ) • (H * st4.2) - st4.1
    Tm5 ≠ chebyshevMatMulSeq H Z 5 ∧ Tm5 ≠ chebyshevMatMulSeq H Z 4 := by
  intro H Z st4 Tm5
  have hst : Tm5 0 0 = -1 := by
    simp only [Tm5, st4, alg2LiteralLoopState, Nat.reduceAdd, (by decide : Odd 3), ↓reduceIte,
      (by decide : ¬ Odd 4), Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, H, Z, Matrix.of_apply,
      Matrix.one_apply_eq, smul_eq_mul]; norm_num
  have hc4 : chebyshevMatMulSeq H Z 4 0 0 = -1 / 2 := by
    simp [chebyshevMatMulSeq, H, Z, Matrix.mul_apply]; norm_num
  have hc5 : chebyshevMatMulSeq H Z 5 0 0 = 1 / 2 := by
    simp [chebyshevMatMulSeq, H, Z, Matrix.mul_apply]; norm_num
  exact ⟨fun h5 ↦ by have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h5; linarith,
    fun h4 ↦ by have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h4; linarith⟩

/-- Sample row mean `(1 / N_z) ∑ s, A i s` (`ex_article.tex`, line 506, `row_mean`). -/
def rowMean {n : Type*} {Nz : ℕ} (A : Matrix n (Fin Nz) ℝ) (i : n) : ℝ :=
  (Nz : ℝ)⁻¹ * ∑ s : Fin Nz, A i s

/-- Definitional formula for `rowMean`. -/
theorem rowMean_def {n : Type*} {Nz : ℕ} (A : Matrix n (Fin Nz) ℝ) :
    rowMean A = fun i ↦ (Nz : ℝ)⁻¹ * ∑ s : Fin Nz, A i s := by rfl

/-- Entry evaluation of `rowMean`. -/
@[simp, grind =] theorem rowMean_apply {n : Type*} {Nz : ℕ} (A : Matrix n (Fin Nz) ℝ)
    (i : n) : rowMean A i = (Nz : ℝ)⁻¹ * ∑ s : Fin Nz, A i s := by rfl

/-- Bridging `rowMean ((X * Z) ⊙ Z)` in Algorithm 2 to `hutchinsonDiagMatrixEst X Z`. -/
theorem rowMean_hadamard_mul_eq_hutchinsonDiagMatrixEst {n : Type*} [Fintype n]
    (X : Matrix n n ℝ) {Nz : ℕ} (Z : Matrix n (Fin Nz) ℝ) :
    rowMean (Matrix.hadamard (X * Z) Z) = hutchinsonDiagMatrixEst X Z := by
  ext j; rw [rowMean_apply, hutchinsonDiagMatrixEst_apply]; congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Matrix.hadamard_apply, hutchinsonDiagSample_def, Matrix.mulVec, dotProduct,
    Matrix.mul_apply]; ring

/-- State of Algorithm 2 (`\label{alg:KID}`, `ex_article.tex`, lines 494–513). -/
@[ext]
structure Alg2State (n : Type*) (Nz : ℕ) where
  /-- Previous Chebyshev register `T_1`. -/
  t1 : Matrix n (Fin Nz) ℝ
  /-- Current Chebyshev register `T_2`. -/
  t2 : Matrix n (Fin Nz) ℝ
  /-- Moment table `D j m` (`j : n`, `m : ℕ`). -/
  D : n → ℕ → ℝ

/-- Initial state before Algorithm 2's loop (`D ← 0`, `T_1 ← Z`, `T_2 ← H Z`). -/
def alg2LiteralInit {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) : Alg2State n Nz := ⟨Z, H * Z, fun _ _ ↦ 0⟩

/-- Definitional formula for `alg2LiteralInit`. -/
theorem alg2LiteralInit_def {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) : alg2LiteralInit H Z = ⟨Z, H * Z, fun _ _ ↦ 0⟩ := by rfl

/-- Literal loop step `m` of Algorithm 2 (`ex_article.tex`, lines 504–508): computes
`T_m ← 2 H T_2 - T_1`, and only when `m` is odd stores `rowMean (T_m ⊙ Z)` in `D[:, m]`
(missing factor `2`) and advances `(T_1, T_2) ← (T_2, T_m)`. Because `T_1 ← Z, T_2 ← H Z`
1-indexes `(T_0(H) Z, T_1(H) Z)`, odd `m = 3` evaluates `T_2(H) Z`. -/
def alg2LiteralStep {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) (st : Alg2State n Nz) (m : ℕ) : Alg2State n Nz :=
  let Tm := (2 : ℝ) • (H * st.t2) - st.t1
  if Odd m then
    ⟨st.t2, Tm, fun j k ↦ if k = m then rowMean (Matrix.hadamard Tm Z) j else st.D j k⟩
  else st

/-- Definitional formula for `alg2LiteralStep`. -/
theorem alg2LiteralStep_def {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) (st : Alg2State n Nz) (m : ℕ) : alg2LiteralStep H Z st m =
      let Tm := (2 : ℝ) • (H * st.t2) - st.t1
      if Odd m then
        ⟨st.t2, Tm, fun j k ↦ if k = m then rowMean (Matrix.hadamard Tm Z) j else st.D j k⟩
      else st := by rfl

/-- Odd step reduction for `alg2LiteralStep`. -/
theorem alg2LiteralStep_of_odd {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) (st : Alg2State n Nz) {m : ℕ} (hm : Odd m) :
    alg2LiteralStep H Z st m = let Tm := (2 : ℝ) • (H * st.t2) - st.t1
      ⟨st.t2, Tm, fun j k ↦ if k = m then rowMean (Matrix.hadamard Tm Z) j else st.D j k⟩ :=
  (alg2LiteralStep_def H Z st m).trans (ite_eq_left_iff.mpr fun h ↦ absurd hm h)

/-- Even step reduction for `alg2LiteralStep` (no register shift, freezing the loop). -/
@[simp] theorem alg2LiteralStep_of_even {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) (st : Alg2State n Nz) {m : ℕ} (hm : Even m) :
    alg2LiteralStep H Z st m = st :=
  (alg2LiteralStep_def H Z st m).trans
    (ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hm))

/-- Literal execution of Algorithm 2 (`ex_article.tex`, lines 501–509) for budget `M`. -/
def alg2LiteralRun {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) : ℕ → Alg2State n Nz
  | 0 | 1 | 2 => alg2LiteralInit H Z
  | m + 3 => alg2LiteralStep H Z (alg2LiteralRun H Z (m + 2)) (m + 3)

/-- Base `M = 0` of `alg2LiteralRun`. -/
@[simp, grind =] theorem alg2LiteralRun_zero {n : Type*} [Fintype n] (H : Matrix n n ℝ)
    {Nz : ℕ} (Z : Matrix n (Fin Nz) ℝ) : alg2LiteralRun H Z 0 = alg2LiteralInit H Z := by rfl

/-- Base `M = 1` of `alg2LiteralRun`. -/
@[simp, grind =] theorem alg2LiteralRun_one {n : Type*} [Fintype n] (H : Matrix n n ℝ)
    {Nz : ℕ} (Z : Matrix n (Fin Nz) ℝ) : alg2LiteralRun H Z 1 = alg2LiteralInit H Z := by rfl

/-- Base `M = 2` of `alg2LiteralRun`. -/
@[simp, grind =] theorem alg2LiteralRun_two {n : Type*} [Fintype n] (H : Matrix n n ℝ)
    {Nz : ℕ} (Z : Matrix n (Fin Nz) ℝ) : alg2LiteralRun H Z 2 = alg2LiteralInit H Z := by rfl

/-- Loop step `m + 3` of `alg2LiteralRun`. -/
theorem alg2LiteralRun_add_three {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) (m : ℕ) : alg2LiteralRun H Z (m + 3) =
      alg2LiteralStep H Z (alg2LiteralRun H Z (m + 2)) (m + 3) := by rfl

/-- The `(t1, t2)` registers of `alg2LiteralRun H Z (s + 2)` match `alg2LiteralLoopState`. -/
theorem alg2LiteralRun_t1_t2_eq_alg2LiteralLoopState {n : Type*} [Fintype n]
    (H : Matrix n n ℝ) {Nz : ℕ} (Z : Matrix n (Fin Nz) ℝ) : ∀ s : ℕ,
    ((alg2LiteralRun H Z (s + 2)).t1, (alg2LiteralRun H Z (s + 2)).t2) =
      alg2LiteralLoopState H Z s
  | 0 => rfl
  | s + 1 => by
    have ih := alg2LiteralRun_t1_t2_eq_alg2LiteralLoopState H Z s
    have ht1 : (alg2LiteralRun H Z (s + 2)).t1 = (alg2LiteralLoopState H Z s).1 :=
      congrArg Prod.fst ih
    have ht2 : (alg2LiteralRun H Z (s + 2)).t2 = (alg2LiteralLoopState H Z s).2 :=
      congrArg Prod.snd ih
    rw [alg2LiteralRun_add_three, alg2LiteralStep_def]
    by_cases hodd : Odd (s + 3) <;> simp [hodd, ht1, ht2, alg2LiteralLoopState]

private lemma alg2LiteralRun_D_eq_zero_of {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) (j : n) {k : ℕ} (hk : k < 3 ∨ Even k) :
    ∀ M : ℕ, (alg2LiteralRun H Z M).D j k = 0
  | 0 | 1 | 2 => rfl
  | m + 3 => by
    rw [alg2LiteralRun_add_three, alg2LiteralStep_def]; split_ifs with hodd
    · have hne : k ≠ m + 3 := by
        rcases hk with hk3 | hke
        · omega
        · rintro rfl; exact (Nat.not_odd_iff_even.mpr hke) hodd
      dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      exact alg2LiteralRun_D_eq_zero_of H Z j hk (m + 2)
    · exact alg2LiteralRun_D_eq_zero_of H Z j hk (m + 2)

/-- Literal Algorithm 2 always leaves column `m = 1` at `0`. -/
theorem alg2LiteralRun_col_one_eq_zero {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) (M : ℕ) (j : n) : (alg2LiteralRun H Z M).D j 1 = 0 :=
  alg2LiteralRun_D_eq_zero_of H Z j (Or.inl (by omega)) M

/-- Literal Algorithm 2 leaves all even-order columns `D j m` (`Even m`) at `0`. -/
theorem alg2LiteralRun_even_eq {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) (M : ℕ) (j : n) {m : ℕ} (hm : Even m) :
    (alg2LiteralRun H Z M).D j m = 0 :=
  alg2LiteralRun_D_eq_zero_of H Z j (Or.inr hm) M

/-- Initial state of repaired Algorithm 2 (`(T_0(H) Z, T_1(H) Z) = (Z, H Z)`, `D = 0`). -/
def alg2RepairedInit {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) : Alg2State n Nz := ⟨Z, H * Z, fun _ _ ↦ 0⟩

/-- Definitional formula for `alg2RepairedInit`. -/
theorem alg2RepairedInit_def {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) : alg2RepairedInit H Z = ⟨Z, H * Z, fun _ _ ↦ 0⟩ := by rfl

/-- Repaired step `m` of Algorithm 2 (0-based Chebyshev degree `m`): records `D[:, 1]` at
`m = 1` with factor `2`, advances `(t1, t2)` unconditionally for `m ≥ 2`, and records
`2 * rowMean` at odd `m`. -/
def alg2RepairedStep {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) (st : Alg2State n Nz) : ℕ → Alg2State n Nz
  | 0 => st
  | 1 => ⟨st.t1, st.t2,
      fun j k ↦ if k = 1 then 2 * rowMean (Matrix.hadamard st.t2 Z) j else st.D j k⟩
  | m + 2 =>
    let Tm := (2 : ℝ) • (H * st.t2) - st.t1
    let D' := if Odd (m + 2) then
      fun j k ↦ if k = m + 2 then 2 * rowMean (Matrix.hadamard Tm Z) j else st.D j k else st.D
    ⟨st.t2, Tm, D'⟩

/-- Definitional reduction for `alg2RepairedStep` at `m = 0`. -/
@[simp, grind =] theorem alg2RepairedStep_zero {n : Type*} [Fintype n] (H : Matrix n n ℝ)
    {Nz : ℕ} (Z : Matrix n (Fin Nz) ℝ) (st : Alg2State n Nz) :
    alg2RepairedStep H Z st 0 = st := by rfl

/-- Definitional reduction for `alg2RepairedStep` at `m = 1`. -/
@[simp, grind =] theorem alg2RepairedStep_one {n : Type*} [Fintype n] (H : Matrix n n ℝ)
    {Nz : ℕ} (Z : Matrix n (Fin Nz) ℝ) (st : Alg2State n Nz) : alg2RepairedStep H Z st 1 =
      ⟨st.t1, st.t2,
        fun j k ↦ if k = 1 then 2 * rowMean (Matrix.hadamard st.t2 Z) j else st.D j k⟩ := by rfl

/-- Definitional formula for `alg2RepairedStep` at `m + 2`. -/
theorem alg2RepairedStep_add_two {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) (st : Alg2State n Nz) (m : ℕ) : alg2RepairedStep H Z st (m + 2) =
      let Tm := (2 : ℝ) • (H * st.t2) - st.t1
      let D' := if Odd (m + 2) then
        fun j k ↦ if k = m + 2 then 2 * rowMean (Matrix.hadamard Tm Z) j else st.D j k else st.D
      ⟨st.t2, Tm, D'⟩ := by rfl

/-- Repaired execution of Algorithm 2 for budget `M : ℕ` (0-based Chebyshev degree `m`). -/
def alg2RepairedRun {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) : ℕ → Alg2State n Nz
  | 0 => alg2RepairedInit H Z
  | M + 1 => alg2RepairedStep H Z (alg2RepairedRun H Z M) (M + 1)

/-- Base `M = 0` of `alg2RepairedRun`. -/
@[simp, grind =] theorem alg2RepairedRun_zero {n : Type*} [Fintype n] (H : Matrix n n ℝ)
    {Nz : ℕ} (Z : Matrix n (Fin Nz) ℝ) : alg2RepairedRun H Z 0 = alg2RepairedInit H Z := by rfl

/-- Successor step of `alg2RepairedRun`. -/
theorem alg2RepairedRun_succ {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) (M : ℕ) : alg2RepairedRun H Z (M + 1) =
      alg2RepairedStep H Z (alg2RepairedRun H Z M) (M + 1) := by rfl

private lemma alg2RepairedRun_registers_succ {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) : ∀ k : ℕ, (alg2RepairedRun H Z (k + 1)).t1 =
      chebyshevMatMulSeq H Z k ∧ (alg2RepairedRun H Z (k + 1)).t2 = chebyshevMatMulSeq H Z (k + 1)
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨ht1, ht2⟩ := alg2RepairedRun_registers_succ H Z k
    rw [alg2RepairedRun_succ, alg2RepairedStep_add_two]
    exact ⟨ht2, by dsimp only; rw [ht1, ht2, chebyshevMatMulSeq_add_two]⟩

/-- Register invariant of `alg2RepairedRun`: for `1 ≤ M`, `(t1, t2) = (T_{M-1}(H) Z, T_M(H) Z)`.
-/
theorem alg2RepairedRun_registers {n : Type*} [Fintype n] (H : Matrix n n ℝ) {Nz : ℕ}
    (Z : Matrix n (Fin Nz) ℝ) {M : ℕ} (hM : 1 ≤ M) :
    (alg2RepairedRun H Z M).t1 = chebyshevMatMulSeq H Z (M - 1) ∧
    (alg2RepairedRun H Z M).t2 = chebyshevMatMulSeq H Z M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM; exact alg2RepairedRun_registers_succ H Z k

/-- Exact moment characterization of `alg2RepairedRun`: `(alg2RepairedRun H Z M).D j m` equals
`2 * hutchinsonDiagMatrixEst (T_m(H)) Z j` if `1 ≤ m ≤ M` and `Odd m`, and `0` otherwise. -/
theorem alg2RepairedRun_moments {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ)
    {Nz : ℕ} (Z : Matrix n (Fin Nz) ℝ) :
    ∀ (M m : ℕ) (j : n), (alg2RepairedRun H Z M).D j m = if 1 ≤ m ∧ m ≤ M ∧ Odd m then
      2 * hutchinsonDiagMatrixEst (Polynomial.aeval H (Polynomial.Chebyshev.T ℝ m)) Z j else 0
  | 0, m, j => (ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)).symm
  | 1, m, j => by
    rw [alg2RepairedRun_succ, alg2RepairedStep_one, alg2RepairedRun_zero, alg2RepairedInit_def]
    dsimp only; by_cases hm : m = 1
    · subst hm
      have h1 : Polynomial.aeval H (Polynomial.Chebyshev.T ℝ (1 : ℕ)) * Z = H * Z := by
        rw [← chebyshevMatMulSeq_eq_aeval_T_mul, chebyshevMatMulSeq_one]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨le_rfl, le_rfl, (by decide : Odd 1)⟩ h),
        ← h1, rowMean_hadamard_mul_eq_hutchinsonDiagMatrixEst]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
        ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : m = 1) hm)]
  | k + 2, m, j => by
    have ih := alg2RepairedRun_moments H Z (k + 1) m j
    obtain ⟨ht1, ht2⟩ := alg2RepairedRun_registers_succ H Z k
    have hTm : (2 : ℝ) • (H * (alg2RepairedRun H Z (k + 1)).t2) -
        (alg2RepairedRun H Z (k + 1)).t1 =
        Polynomial.aeval H (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)) * Z := by
      rw [ht1, ht2, ← chebyshevMatMulSeq_add_two, chebyshevMatMulSeq_eq_aeval_T_mul]
    rw [alg2RepairedRun_succ, alg2RepairedStep_add_two]; dsimp only
    by_cases hodd : Odd (k + 2)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h), hTm,
        rowMean_hadamard_mul_eq_hutchinsonDiagMatrixEst]
      by_cases hm : m = k + 2
      · subst hm; simp [hodd]
      · have hle : m ≤ k + 2 ↔ m ≤ k + 1 := by omega
        simp [hm, ih, hle]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd), ih]
      have hiff : (1 ≤ m ∧ m ≤ k + 2 ∧ Odd m) ↔ (1 ≤ m ∧ m ≤ k + 1 ∧ Odd m) :=
        ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, Nat.lt_succ_iff.mp (lt_of_le_of_ne h2
          (by rintro rfl; exact hodd h3)), h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩⟩
      simp [hiff]

/-- Vector form of `alg2RepairedRun_moments` for odd `1 ≤ m ≤ M`. -/
theorem alg2RepairedRun_moments_of_odd {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) {Nz M m : ℕ} (Z : Matrix n (Fin Nz) ℝ) (hm1 : 1 ≤ m) (hmM : m ≤ M)
    (hmodd : Odd m) : (fun j ↦ (alg2RepairedRun H Z M).D j m) =
      (2 : ℝ) • hutchinsonDiagMatrixEst (Polynomial.aeval H (Polynomial.Chebyshev.T ℝ m)) Z := by
  ext j; rw [alg2RepairedRun_moments, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hm1, hmM, hmodd⟩ h),
    Pi.smul_apply, smul_eq_mul]

/-- Unbiasedness of Algorithm 2's repaired moment table for `H` positive semidefinite and
`0 < Nz`, `m ≤ M`: `𝔼[(alg2RepairedRun H (Z ω) M).D j m] = kidSymmetrizedMoment H j m`. -/
theorem integral_alg2RepairedRun_D_eq_kidSymmetrizedMoment {n Ω : Type*} [Fintype n]
    [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω} {H : Matrix n n ℝ} (hH : H.PosSemidef)
    {Nz M m : ℕ} (hNz : 0 < Nz) (hmM : m ≤ M) {Z : Ω → Matrix n (Fin Nz) ℝ}
    (hL2 : ∀ (s : Fin Nz) (k : n), MemLp (fun ω ↦ Z ω k s) 2 P)
    (hvar : ∀ (s : Fin Nz) (k : n), ∫ ω, (Z ω k s) ^ 2 ∂P = 1)
    (huncorr : ∀ (s : Fin Nz) (j k : n), j ≠ k → ∫ ω, Z ω j s * Z ω k s ∂P = 0) (j : n) :
    ∫ ω, (alg2RepairedRun H (Z ω) M).D j m ∂P = kidSymmetrizedMoment H j m := by
  simp_rw [alg2RepairedRun_moments]; by_cases hm : 1 ≤ m ∧ m ≤ M ∧ Odd m
  · simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
    rw [integral_const_mul, integral_hutchinsonDiagMatrixEst_eq_diag _ hNz hL2 hvar huncorr j,
      kidSymmetrizedMoment_of_odd hH j hm.2.2]
  · simp_rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]; rw [integral_zero]
    have heven : Even m := by
      by_contra hne
      exact hm ⟨Nat.pos_of_ne_zero (fun h0 ↦ hne (h0 ▸ Even.zero)),
        hmM, Nat.not_even_iff_odd.mp hne⟩
    exact (kidSymmetrizedMoment_of_even H j heven).symm

/-- Chebyshev-weighted linear functional (Eq. `(4.11)`–`(4.12)` / Algorithm 2 line 510)
aggregating columns `1..M` of a moment table `D : n → ℕ → ℝ`. -/
def alg2WeightedSum {n : Type*} (c : ℕ → ℝ) (M : ℕ) (D : n → ℕ → ℝ) (j : n) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, c m * D j m

/-- Definitional formula for `alg2WeightedSum`. -/
theorem alg2WeightedSum_def {n : Type*} (c : ℕ → ℝ) (M : ℕ) (D : n → ℕ → ℝ) :
    alg2WeightedSum c M D = fun j ↦ ∑ m ∈ Finset.Icc 1 M, c m * D j m := by rfl

/-- Entry evaluation of `alg2WeightedSum`. -/
@[simp, grind =] theorem alg2WeightedSum_apply {n : Type*} (c : ℕ → ℝ) (M : ℕ) (D : n → ℕ → ℝ)
    (j : n) : alg2WeightedSum c M D j = ∑ m ∈ Finset.Icc 1 M, c m * D j m := by rfl

/-- Evaluation of `alg2WeightedSum c M` on `(alg2RepairedRun H Z M).D`. -/
theorem alg2WeightedSum_alg2RepairedRun_eq {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℕ → ℝ) (M Nz : ℕ) (H : Matrix n n ℝ) (Z : Matrix n (Fin Nz) ℝ) (j : n) :
    alg2WeightedSum c M (alg2RepairedRun H Z M).D j = ∑ m ∈ (Finset.Icc 1 M).filter Odd,
      2 * c m * hutchinsonDiagMatrixEst (Polynomial.aeval H (Polynomial.Chebyshev.T ℝ m)) Z j := by
  rw [alg2WeightedSum_apply]; simp_rw [alg2RepairedRun_moments]; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; have hm_icc := Finset.mem_Icc.mp hm
  by_cases hodd : Odd m
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hm_icc.1, hm_icc.2, hodd⟩ h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hodd h)]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.2 hodd),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hodd), mul_zero]

/-- Bridging any odd-Chebyshev Hutchinson moment sum to `alg2WeightedSum` on
`(alg2RepairedRun H Z M).D` with halved weights `(1 / 2 : ℝ) * a m`. -/
theorem hutchinsonDiagMatrixEst_oddChebyshevSum_eq_alg2WeightedSum
    {n : Type*} [Fintype n] [DecidableEq n] (a : ℕ → ℝ) (M Nz : ℕ)
    (H : Matrix n n ℝ) (Z : Matrix n (Fin Nz) ℝ) (j : n) :
    (∑ m ∈ (Finset.Icc 1 M).filter Odd,
        a m * hutchinsonDiagMatrixEst (Polynomial.aeval H (Polynomial.Chebyshev.T ℝ m)) Z j) =
      alg2WeightedSum (fun m ↦ (1 / 2 : ℝ) * a m) M (alg2RepairedRun H Z M).D j := by
  rw [alg2WeightedSum_alg2RepairedRun_eq]; refine Finset.sum_congr rfl fun m _ ↦ by ring

private lemma hutchinsonDiag_chebyshevT_fin1 (H : Matrix (Fin 1) (Fin 1) ℝ) (m : ℕ) :
    hutchinsonDiagMatrixEst (Polynomial.aeval H (Polynomial.Chebyshev.T ℝ m))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 =
      chebyshevMatMulSeq H (1 : Matrix (Fin 1) (Fin 1) ℝ) m 0 0 := by
  rw [hutchinsonDiagMatrixEst_apply]
  simp only [hutchinsonDiagSample_def, Matrix.mulVec, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq, one_mul, mul_one, Nat.cast_one,
    inv_one]
  rw [← Matrix.mul_one (Polynomial.aeval H _), ← chebyshevMatMulSeq_eq_aeval_T_mul]

private lemma alg2RepairedRun_fin1_of_odd {H : Matrix (Fin 1) (Fin 1) ℝ} {M m : ℕ}
    (h1 : 1 ≤ m) (hm : m ≤ M) (ho : Odd m) :
    (alg2RepairedRun H (1 : Matrix (Fin 1) (Fin 1) ℝ) M).D 0 m =
      2 * chebyshevMatMulSeq H (1 : Matrix (Fin 1) (Fin 1) ℝ) m 0 0 := by
  rw [alg2RepairedRun_moments, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1, hm, ho⟩ h),
    hutchinsonDiag_chebyshevT_fin1]

private lemma kidSymm_fin1_of_odd {H : Matrix (Fin 1) (Fin 1) ℝ} (hH : H.PosSemidef) {m : ℕ}
    (ho : Odd m) : kidSymmetrizedMoment H 0 m =
      2 * chebyshevMatMulSeq H (1 : Matrix (Fin 1) (Fin 1) ℝ) m 0 0 := by
  rw [kidSymmetrizedMoment_of_odd hH 0 ho, ← Matrix.mul_one (Polynomial.aeval H _),
    ← chebyshevMatMulSeq_eq_aeval_T_mul]

private lemma rowMean_hadamard_fin1_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    rowMean (Matrix.hadamard A (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 = A 0 0 := by
  simp [rowMean_apply, Matrix.hadamard_apply]

private lemma posSemidef_fin1_of_nonneg {H : Matrix (Fin 1) (Fin 1) ℝ} (hH : 0 ≤ H 0 0) :
    H.PosSemidef := by
  rw [show H = H 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) by ext i j; fin_cases i; fin_cases j; simp]
  exact Matrix.PosSemidef.one.smul hH

/-- **Discrepancy 1 for Algorithm 2 (`\label{alg:KID}`, `ex_article.tex`, lines 498–500)**:
Lines 1–2 form `H ← (1 / λ) L_k^↑` (`m_k × m_k`) while drawing `Z ← getRandomSigns(m_{k+1}, N_z)`
(`m_{k+1} × N_z`), causing a dimension mismatch whenever `m_k ≠ m_{k+1}` (Theorem 4.2 uses
`L_{k+1}^↓ : m_{k+1} × m_{k+1}`). Witnessed on `fig2Complex` at `k = 1`. -/
theorem alg2_upLaplacian_dim_mismatch_fig2 :
    fig2Complex.faceCount 1 = 7 ∧ fig2Complex.faceCount 2 = 2 ∧
    fig2Complex.faceCount 1 ≠ fig2Complex.faceCount 2 ∧
    Fintype.card (fig2Complex.RealizationCell 1) ≠
      Fintype.card (fig2Complex.RealizationCell 2) := by
  obtain ⟨_, h1, h2, _⟩ := faceCount_fig2Complex
  rw [card_realizationCell_eq_faceCount, card_realizationCell_eq_faceCount]
  exact ⟨h1, h2, by omega, by omega⟩

/-- **Discrepancy 2 for Algorithm 2 (`\label{alg:KID}`, `ex_article.tex`, lines 501–503)**:
Initializing `D ← 0`, `T_1 ← Z`, `T_2 ← H Z` and starting at `m = 3` omits `D[:, 1]`, leaving
`D[:, 1] = 0` for every `M ≥ 1` while `alg2RepairedRun` and `kidSymmetrizedMoment` give `1`
on `H = !![1/2]`, `Z = !![1]`. -/
theorem alg2_omitted_m1_counterexample :
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 1
    (∀ M : ℕ, 1 ≤ M → (alg2LiteralRun H Z M).D 0 1 = 0 ∧ (alg2RepairedRun H Z M).D 0 1 = 1 ∧
      (alg2LiteralRun H Z M).D 0 1 ≠ (alg2RepairedRun H Z M).D 0 1) ∧
    kidSymmetrizedMoment H 0 1 = 1 ∧
    alg2WeightedSum (fun _ ↦ 1) 1 (alg2LiteralRun H Z 1).D 0 = 0 ∧
    alg2WeightedSum (fun _ ↦ 1) 1 (alg2RepairedRun H Z 1).D 0 = 1 := by
  intro H Z
  have hT1 : chebyshevMatMulSeq H Z 1 0 0 = 1 / 2 := by simp [chebyshevMatMulSeq, H, Z]
  have hM : ∀ M, 1 ≤ M → (alg2LiteralRun H Z M).D 0 1 = 0 ∧ (alg2RepairedRun H Z M).D 0 1 = 1 ∧
      (alg2LiteralRun H Z M).D 0 1 ≠ (alg2RepairedRun H Z M).D 0 1 := fun M hM ↦ by
    have h1 := alg2LiteralRun_col_one_eq_zero H Z M 0
    have h2 : (alg2RepairedRun H Z M).D 0 1 = 1 := by
      rw [alg2RepairedRun_fin1_of_odd le_rfl hM (by decide), hT1]; norm_num
    exact ⟨h1, h2, by linarith⟩
  refine ⟨hM, ?_, by simp [alg2WeightedSum_apply, Finset.Icc_self, alg2LiteralInit_def], ?_⟩
  · rw [kidSymm_fin1_of_odd (posSemidef_fin1_of_nonneg (by simp [H])) (by decide), hT1]; norm_num
  · rw [alg2WeightedSum_apply, Finset.Icc_self, Finset.sum_singleton, one_mul, (hM 1 le_rfl).2.1]

/-- Universal `m = 3` relation for `alg2LiteralRun`: column `3` of `alg2LiteralRun H Z 3`
equals `hutchinsonDiagMatrixEst (T_2(H)) Z j`. -/
theorem alg2LiteralRun_three_col_three {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) {Nz : ℕ} (Z : Matrix n (Fin Nz) ℝ) (j : n) :
    (alg2LiteralRun H Z 3).D j 3 =
      hutchinsonDiagMatrixEst (Polynomial.aeval H (Polynomial.Chebyshev.T ℝ 2)) Z j := by
  rw [alg2LiteralRun_add_three, alg2LiteralRun_two, alg2LiteralStep_of_odd _ _ _ (by decide)]
  dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), alg2LiteralInit_def]
  have h2 : (2 : ℝ) • (H * (H * Z)) - Z =
      Polynomial.aeval H (Polynomial.Chebyshev.T ℝ (2 : ℤ)) * Z := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← chebyshevMatMulSeq_eq_aeval_T_mul]; rfl
  rw [h2, rowMean_hadamard_mul_eq_hutchinsonDiagMatrixEst]

/-- **Discrepancy 3 for Algorithm 2 (`\label{alg:KID}`, `ex_article.tex`, line 506)**:
Line 8 writes `D[:, m] ← row_mean(T_m ⊙ Z)` without factor `2` from Lemma 4.3. On `H = !![1]`,
`Z = !![1]` (where `T_2(1) = T_3(1) = 1`), literal `D 0 3 = 1` vs repaired `2`. -/
theorem alg2_missing_factor_two_counterexample :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 1
    (alg2LiteralRun H Z 3).D 0 3 = 1 ∧ (alg2RepairedRun H Z 3).D 0 3 = 2 ∧
    kidSymmetrizedMoment H 0 3 = 2 ∧
    2 * (alg2LiteralRun H Z 3).D 0 3 = (alg2RepairedRun H Z 3).D 0 3 ∧
    (alg2LiteralRun H Z 3).D 0 3 ≠ (alg2RepairedRun H Z 3).D 0 3 ∧
    (alg2LiteralRun H Z 3).D 0 3 ≠ kidSymmetrizedMoment H 0 3 := by
  intro H Z
  have hT2 : chebyshevMatMulSeq H Z 2 0 0 = 1 := by simp [chebyshevMatMulSeq, H, Z]; norm_num
  have hT3 : chebyshevMatMulSeq H Z 3 0 0 = 1 := by simp [chebyshevMatMulSeq, H, Z]; norm_num
  have hlit : (alg2LiteralRun H Z 3).D 0 3 = 1 := by
    rw [alg2LiteralRun_three_col_three, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      hutchinsonDiag_chebyshevT_fin1, hT2]
  have hrep : (alg2RepairedRun H Z 3).D 0 3 = 2 := by
    rw [alg2RepairedRun_fin1_of_odd (by omega) le_rfl (by decide), hT3]; norm_num
  have hmom : kidSymmetrizedMoment H 0 3 = 2 := by
    rw [kidSymm_fin1_of_odd Matrix.PosSemidef.one (by decide), hT3]; norm_num
  exact ⟨hlit, hrep, hmom, by linarith, by linarith, by linarith⟩

/-- **Discrepancy 4 for Algorithm 2 (`\label{alg:KID}`, `ex_article.tex`, lines 505–508)**:
Placing `T_1 ← T_2, T_2 ← T_m` inside `if m is odd` freezes registers at `m = 4`, yielding
wrong moments and weighted sum on `H = !![1/2]`, `Z = !![1]` at `M = 5` (`-3 / 2 ≠ 0`). -/
theorem alg2_freeze_discrepancy_counterexample :
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 1
    (alg2LiteralRun H Z 4).t1 = (alg2LiteralRun H Z 3).t1 ∧
    (alg2LiteralRun H Z 4).t2 = (alg2LiteralRun H Z 3).t2 ∧
    (alg2LiteralRun H Z 5).D 0 5 = -1 ∧ (alg2RepairedRun H Z 5).D 0 5 = 1 ∧
    kidSymmetrizedMoment H 0 5 = 1 ∧
    (alg2LiteralRun H Z 5).D 0 5 ≠ (alg2RepairedRun H Z 5).D 0 5 ∧
    alg2WeightedSum (fun _ ↦ 1) 5 (alg2LiteralRun H Z 5).D 0 = -3 / 2 ∧
    alg2WeightedSum (fun _ ↦ 1) 5 (alg2RepairedRun H Z 5).D 0 = 0 ∧
    alg2WeightedSum (fun _ ↦ 1) 5 (alg2LiteralRun H Z 5).D 0 ≠
      alg2WeightedSum (fun _ ↦ 1) 5 (alg2RepairedRun H Z 5).D 0 := by
  intro H Z
  have h4eq3 : alg2LiteralRun H Z 4 = alg2LiteralRun H Z 3 := by
    rw [alg2LiteralRun_add_three, alg2LiteralStep_of_even _ _ _ (by decide)]
  have h3_eq : alg2LiteralRun H Z 3 = let Tm := (2 : ℝ) • (H * (H * Z)) - Z
      ⟨H * Z, Tm, fun j k ↦ if k = 3 then rowMean (Matrix.hadamard Tm Z) j else 0⟩ := by
    rw [alg2LiteralRun_add_three, alg2LiteralRun_two, alg2LiteralStep_of_odd _ _ _ (by decide),
      alg2LiteralInit_def]
  have ht3_1 : (alg2LiteralRun H Z 3).t1 0 0 = 1 / 2 := by rw [h3_eq]; simp [H, Z]
  have ht3_2 : (alg2LiteralRun H Z 3).t2 0 0 = -1 / 2 := by
    rw [h3_eq]; simp [H, Z, Matrix.mul_apply]; norm_num
  have hlit3 : (alg2LiteralRun H Z 3).D 0 3 = -1 / 2 := by
    rw [h3_eq]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), rowMean_hadamard_fin1_one]
    simp [H, Z, Matrix.mul_apply]; norm_num
  have h5eq : alg2LiteralRun H Z 5 = alg2LiteralStep H Z (alg2LiteralRun H Z 3) 5 := by
    rw [alg2LiteralRun_add_three, h4eq3]
  have hlit5 : (alg2LiteralRun H Z 5).D 0 5 = -1 := by
    rw [h5eq, alg2LiteralStep_of_odd _ _ _ (by decide)]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), rowMean_hadamard_fin1_one,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul,
      ht3_1, ht3_2]; simp [H]; norm_num
  have hlit3' : (alg2LiteralRun H Z 5).D 0 3 = -1 / 2 := by
    rw [h5eq, alg2LiteralStep_of_odd _ _ _ (by decide)]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), hlit3]
  have hT1 : chebyshevMatMulSeq H Z 1 0 0 = 1 / 2 := by simp [chebyshevMatMulSeq, H, Z]
  have hT3 : chebyshevMatMulSeq H Z 3 0 0 = -1 := by
    simp [chebyshevMatMulSeq, H, Z, Matrix.mul_apply]
  have hT5 : chebyshevMatMulSeq H Z 5 0 0 = 1 / 2 := by
    simp [chebyshevMatMulSeq, H, Z, Matrix.mul_apply]; norm_num
  have hrep5 : (alg2RepairedRun H Z 5).D 0 5 = 1 := by
    rw [alg2RepairedRun_fin1_of_odd (by omega) le_rfl (by decide), hT5]; norm_num
  have hmom5 : kidSymmetrizedMoment H 0 5 = 1 := by
    rw [kidSymm_fin1_of_odd (posSemidef_fin1_of_nonneg (by simp [H])) (by decide), hT5]; norm_num
  have hws_lit : alg2WeightedSum (fun _ ↦ 1) 5 (alg2LiteralRun H Z 5).D 0 = -3 / 2 := by
    rw [alg2WeightedSum_apply, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} from by decide]
    simp [alg2LiteralRun_col_one_eq_zero, alg2LiteralRun_even_eq H Z 5 0 (by decide : Even 2),
      alg2LiteralRun_even_eq H Z 5 0 (by decide : Even 4), hlit3', hlit5]; norm_num
  have hws_rep : alg2WeightedSum (fun _ ↦ 1) 5 (alg2RepairedRun H Z 5).D 0 = 0 := by
    rw [alg2WeightedSum_alg2RepairedRun_eq,
      show (Finset.Icc 1 5).filter Odd = {1, 3, 5} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hutchinsonDiag_chebyshevT_fin1 H 1, hutchinsonDiag_chebyshevT_fin1 H 3,
      hutchinsonDiag_chebyshevT_fin1 H 5, hT1, hT3, hT5]; norm_num
  exact ⟨congrArg Alg2State.t1 h4eq3, congrArg Alg2State.t2 h4eq3, hlit5, hrep5, hmom5,
    by linarith, hws_lit, hws_rep, by linarith⟩

end HutchinsonAndChebyshevRecurrence

end Papers.arxiv_2502_07558

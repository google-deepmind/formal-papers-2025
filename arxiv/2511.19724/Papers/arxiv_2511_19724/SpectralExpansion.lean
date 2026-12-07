module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabia Asghar, Qiyao Peng, Fred Vermolen,
   Cornelis Vuik, "On the Inversion of Polynomials of Discrete Laplace Matrices",
   arXiv:2511.19724 (arXiv:2511.19724v2), https://arxiv.org/abs/2511.19724, DOI:
   https://doi.org/10.1016/j.rinam.2026.100686. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ZPow

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Orthogonal Eigenvector Expansions and Matrix Polynomial Inversion

This module formalizes the general spectral expansion and matrix-polynomial inversion framework
from Sections 2 and 3 of `Manuscript.tex` (`arXiv:2511.19724v2`), working on canonical `Mathlib`
and `TauCeti` matrix, spectral, and polynomial types inside `Papers.arxiv_2511_19724`:

1. **Weighted inner products and orthogonal eigenvector expansions**: the weighted vector inner
   product `weightedDot w` and dimension-scaled inner product `meanDot = weightedDot |n|`,
   arbitrary orthogonal eigenbasis expansions with explicit coefficients `betaCoeff`, unique
   linear-system solution `A *ᵥ x = b`, and existence of a `meanDot`-orthonormal eigenbasis for
   every real symmetric nonsingular matrix via `Matrix.IsHermitian.eigenvectorBasis`.
2. **Orthonormal spectral expansion, matrix inverses, and integer powers**: unique solutions for
   `weightedDot`-orthonormal eigenbases, columnwise entrywise inverse formula `(A⁻¹)_{ik}` and
   symmetry `Gᵀ = G = A⁻¹`, positive definiteness of `A ^ m` for `m : ℤ` when `A.PosDef`, and
   explicit spectral solution and entrywise inverse formulas for `A ^ m *ᵥ x = b`.
3. **Matrix polynomial spectral mapping and inversion**: eigenvalue/eigenvector preservation for
   powers `A ^ m` and general polynomials `aeval A P`, full characteristic polynomial spectral
   mapping when `charpoly` splits (and unconditionally over `ℂ`), unconditional algebraic
   multiplicity lower bound `charpoly.rootMultiplicity`, diagonalizable conjugate diagonalization,
   complex root existence and linear factorization for positive-degree polynomials, positive
   definiteness of `aeval A P` for positive-coefficient polynomials evaluated on SPD matrices, and
   closed-form inversion of `aeval A P`.
4. **Non-vacuity witnesses**: an explicit `2 × 2` symmetric positive definite tridiagonal matrix and
   polynomial `X ^ 2 + X + 1`, plus a `2 × 2` algebraic-multiplicity increase witness.

## Main declarations

* `weightedDot`, `meanDot`, `betaCoeff`: weighted vector inner products and orthogonal expansion
  coefficients.
* `eq_sum_betaCoeff_smul`, `mulVec_sum_betaCoeff_div_eq`,
  `eq_of_mulVec_eq_of_orthogonalEigenvectors`, `isUnit_of_orthogonalEigenvectors`,
  `symm_nonsing_exists_orthogonal_eigenvectors`: orthogonal eigenvector expansion, uniqueness, and
  symmetric Principal Axis existence.
* `mulVec_sum_weightedDot_div_eq`, `solve_eq_iff_of_weightedDot_orthonormal`,
  `isUnit_of_weightedDot_orthonormal`, `inv_apply_eq_sum_of_weightedDot_orthonormal`,
  `isSymm_inv_of_weightedDot_orthonormal`, `inv_apply_eq_sum_of_meanDot_orthonormal`, `posDef_zpow`,
  `mulVec_zpow_of_mulVec_eq_smul`, `zpow_solve_iff`, `zpow_inv_apply_eq_sum`: orthonormal eigenbasis
  solutions, symmetric entrywise inverses, and integer powers.
* `mulVec_pow_of_mulVec_eq_smul`, `mulVec_aeval_of_mulVec_eq_smul`,
  `mem_spectrum_aeval_of_mem_spectrum`, `charpoly_aeval_eq_prod_of_charpoly_eq`,
  `charpoly_aeval_map_complex`, `rootMultiplicity_le_rootMultiplicity_aeval`,
  `aeval_eq_conj_diagonal`, `exists_complex_root_and_splits_of_pos_natDegree`, `isSymm_aeval`,
  `posDef_aeval_iff_eigenvalues_pos`, `posDef_aeval_of_coeff_nonneg`, `aeval_sum_C_mul_X_pow`,
  `posDef_aeval_of_pos_coeffs`, `isUnit_aeval_of_weightedDot_orthonormal`, `aeval_solve_iff`,
  `aeval_inv_apply_eq_sum`: polynomial eigenvalue mapping, diagonalization, complex factorization,
  SPD preservation, and inversion.
* `tridiag2Mat`, `tridiag2Mat_def`, `tridiag2Mat_apply`, `tridiag2Mode`, `tridiag2Mode_def`,
  `tridiag2Mode_apply`, `tridiag2_posDef`, `tridiag2_poly_posDef`, `tridiag2_poly_inv_apply`,
  `diag_sq_rootMultiplicity_witness`: concrete non-vacuity and multiplicity-increase witnesses.

## Source correspondence

* `Manuscript.tex` (`arXiv:2511.19724v2`):
  * Section 2 (`L99–163`): `weightedDot`,
    `meanDot`, `betaCoeff`, `eq_sum_betaCoeff_smul`, `mulVec_sum_betaCoeff_div_eq`,
    `eq_of_mulVec_eq_of_orthogonalEigenvectors`, `symm_nonsing_exists_orthogonal_eigenvectors`.
  * Section 3 (`L165–198`, `\label{gen-sol}` and `A^m` formulas):
    `solve_eq_iff_of_weightedDot_orthonormal`, `inv_apply_eq_sum_of_weightedDot_orthonormal`,
    `isSymm_inv_of_weightedDot_orthonormal`, `inv_apply_eq_sum_of_meanDot_orthonormal`,
    `posDef_zpow`, `mulVec_zpow_of_mulVec_eq_smul`, `zpow_solve_iff`, `zpow_inv_apply_eq_sum`.
  * Section 3 (`L200–228`): `mulVec_pow_of_mulVec_eq_smul`,
    `mulVec_aeval_of_mulVec_eq_smul`, `charpoly_aeval_eq_prod_of_charpoly_eq`,
    `charpoly_aeval_map_complex`, `rootMultiplicity_le_rootMultiplicity_aeval`.
  * Section 3 (`L229–236`, Corollary on Diagonalizable Matrices): `aeval_eq_conj_diagonal`.
  * Section 3 (`L238–256`, complex root factorization, SPD criterion, and polynomial inversion):
    `exists_complex_root_and_splits_of_pos_natDegree`, `posDef_aeval_iff_eigenvalues_pos`,
    `posDef_aeval_of_coeff_nonneg`, `posDef_aeval_of_pos_coeffs`, `aeval_solve_iff`,
    `aeval_inv_apply_eq_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_19724

open Matrix Polynomial

/-! ### 1. Weighted Vector Inner Products -/

section WeightedDot

variable {ι : Type*} [Fintype ι]

/-- Weighted vector inner product `(x, y)_w = (1 / w) * (x ⬝ᵥ y)` on `ι → ℝ`. -/
noncomputable def weightedDot (w : ℝ) (x y : ι → ℝ) : ℝ :=
  (1 / w) * dotProduct x y

/-- Definitional unfolding of `weightedDot`. -/
theorem weightedDot_def (w : ℝ) (x y : ι → ℝ) :
    weightedDot w x y = (1 / w) * dotProduct x y := by
  rfl

/-- Evaluation formula for `weightedDot`. -/
@[simp, grind =]
theorem weightedDot_apply (w : ℝ) (x y : ι → ℝ) :
    weightedDot w x y = (1 / w) * ∑ k : ι, x k * y k := by
  rfl

/-- Symmetry of `weightedDot`. -/
theorem weightedDot_comm (w : ℝ) (x y : ι → ℝ) :
    weightedDot w x y = weightedDot w y x := by
  rw [weightedDot_def, weightedDot_def, dotProduct_comm]

/-- Left additivity of `weightedDot`. -/
theorem weightedDot_add_left (w : ℝ) (x y z : ι → ℝ) :
    weightedDot w (x + y) z = weightedDot w x z + weightedDot w y z := by
  rw [weightedDot_def, add_dotProduct, mul_add, weightedDot_def, weightedDot_def]

/-- Left scalar linearity of `weightedDot`. -/
theorem weightedDot_smul_left (w c : ℝ) (x y : ι → ℝ) :
    weightedDot w (c • x) y = c * weightedDot w x y := by
  rw [weightedDot_def, smul_dotProduct, smul_eq_mul, weightedDot_def]
  ring

/-- Right scalar linearity of `weightedDot`. -/
theorem weightedDot_smul_right (w c : ℝ) (x y : ι → ℝ) :
    weightedDot w x (c • y) = c * weightedDot w x y := by
  rw [weightedDot_comm, weightedDot_smul_left, weightedDot_comm]

/-- Left finite-sum linearity of `weightedDot`. -/
theorem weightedDot_sum_left {κ : Type*} (s : Finset κ) (w : ℝ) (f : κ → ι → ℝ) (y : ι → ℝ) :
    weightedDot w (∑ k ∈ s, f k) y = ∑ k ∈ s, weightedDot w (f k) y := by
  rw [weightedDot_def, sum_dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (weightedDot_def _ _ _).symm

/-- Strict positivity of `weightedDot w x x` for `0 < w` and `x ≠ 0`. -/
theorem weightedDot_self_pos {w : ℝ} (hw : 0 < w) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < weightedDot w x x := by
  rw [weightedDot_def]
  have hpos : 0 < dotProduct x x := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := x)).mpr hx
  exact mul_pos (by positivity) hpos

/-- Left evaluation against a standard basis vector `Pi.single k 1`. -/
theorem weightedDot_single_left [DecidableEq ι] (w : ℝ) (k : ι) (y : ι → ℝ) :
    weightedDot w (Pi.single k 1) y = y k / w := by
  rw [weightedDot_def, single_dotProduct, one_mul, one_div, mul_comm, div_eq_mul_inv]

/-- Dimension-normalized inner product `(x, y) = (1 / |n|) * (x ⬝ᵥ y)` on `ι → ℝ`. -/
noncomputable def meanDot (x y : ι → ℝ) : ℝ :=
  weightedDot (Fintype.card ι : ℝ) x y

/-- Definitional unfolding of `meanDot`. -/
theorem meanDot_def (x y : ι → ℝ) :
    meanDot x y = weightedDot (Fintype.card ι : ℝ) x y := by
  rfl

/-- Entry formula for `meanDot`. -/
@[simp, grind =]
theorem meanDot_apply (x y : ι → ℝ) :
    meanDot x y = (1 / (Fintype.card ι : ℝ)) * ∑ k : ι, x k * y k := by
  rfl

end WeightedDot

/-! ### 2. Orthogonal Eigenvector Expansion and Existence -/

section OrthogonalExpansion

variable {n : Type*} [Fintype n]

/-- Orthogonal expansion coefficient `β_j = (b, v_j)_w / (v_j, v_j)_w`. -/
noncomputable def betaCoeff (w : ℝ) (v : n → n → ℝ) (b : n → ℝ) (j : n) : ℝ :=
  weightedDot w b (v j) / weightedDot w (v j) (v j)

/-- Definitional unfolding of `betaCoeff`. -/
theorem betaCoeff_def (w : ℝ) (v : n → n → ℝ) (b : n → ℝ) (j : n) :
    betaCoeff w v b j = weightedDot w b (v j) / weightedDot w (v j) (v j) := by
  rfl

/-- Component formula for `betaCoeff`. -/
@[simp, grind =]
theorem betaCoeff_apply (w : ℝ) (v : n → n → ℝ) (b : n → ℝ) (j : n) :
    betaCoeff w v b j = weightedDot w b (v j) / weightedDot w (v j) (v j) := by
  rfl

private noncomputable def orthogonalBasis [Nonempty n] {w : ℝ} (hw : 0 < w) {v : n → n → ℝ}
    (hv_ne : ∀ j, v j ≠ 0) (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) :
    Module.Basis n ℝ (EuclideanSpace ℝ n) :=
  let u : n → EuclideanSpace ℝ n := fun j ↦ WithLp.toLp 2 (v j)
  have hu_ne : ∀ j, u j ≠ 0 := fun j h0 ↦ hv_ne j (congr_arg WithLp.ofLp h0)
  have hu_orth : Pairwise fun i j ↦ @inner ℝ (EuclideanSpace ℝ n) _ (u i) (u j) = 0 := by
    intro i j hij
    have hdot : dotProduct (v i) (v j) = 0 := by
      have h : weightedDot w (v i) (v j) = 0 := hv_orth hij
      rw [weightedDot_def] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity : (1 / w) ≠ 0)
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    exact hdot
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_of_ne_zero_of_inner_eq_zero hu_ne hu_orth) (by simp)

/-- **Orthogonal basis expansion**: any nonzero `weightedDot w`-orthogonal family `{v_k}` indexed by
`n` spans `n → ℝ` with exact coefficients `betaCoeff w v b k`. -/
theorem eq_sum_betaCoeff_smul {w : ℝ} (hw : 0 < w) {v : n → n → ℝ} (hv_ne : ∀ j, v j ≠ 0)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) (b : n → ℝ) :
    b = ∑ k : n, betaCoeff w v b k • v k := by
  by_cases hn : Nonempty n
  swap
  · have hEmpty : IsEmpty n := not_nonempty_iff.mp hn
    ext i
    exact hEmpty.elim i
  let B := orthogonalBasis hw hv_ne hv_orth
  let c : n → ℝ := B.repr (WithLp.toLp 2 b)
  have hc_sum : b = ∑ k : n, c k • v k := by
    have hx : WithLp.toLp 2 b = ∑ k : n, c k • WithLp.toLp 2 (v k) := by
      simpa only [c, B, orthogonalBasis, coe_basisOfLinearIndependentOfCardEqFinrank] using
        (B.sum_repr (WithLp.toLp 2 b)).symm
    ext i
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul,
      WithLp.ofLp_toLp] using congr_fun (congr_arg WithLp.ofLp hx) i
  have hc_eq : ∀ j : n, c j = betaCoeff w v b j := fun j ↦ by
    have hdot := congr_arg (fun y : n → ℝ ↦ weightedDot w y (v j)) hc_sum
    rw [weightedDot_sum_left] at hdot
    have hsingle : (∑ k : n, weightedDot w (c k • v k) (v j)) =
        c j * weightedDot w (v j) (v j) := by
      rw [Finset.sum_eq_single j]
      · rw [weightedDot_smul_left]
      · intro k _ hkj
        rw [weightedDot_smul_left, hv_orth hkj, mul_zero]
      · intro hj_abs
        exact (hj_abs (Finset.mem_univ j)).elim
    rw [hsingle] at hdot
    have hvv : weightedDot w (v j) (v j) ≠ 0 := (weightedDot_self_pos hw (hv_ne j)).ne'
    rw [betaCoeff_def, eq_div_iff hvv]
    exact hdot.symm
  calc
    b = ∑ k : n, c k • v k := hc_sum
    _ = ∑ k : n, betaCoeff w v b k • v k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hc_eq k]

/-- **Orthogonal eigenvector expansion solution**: given a `weightedDot w`-orthogonal eigenbasis
`A *ᵥ v k = lam k • v k` with nonzero eigenvalues `lam k ≠ 0`, the vector
`x = ∑ k, (betaCoeff w v b k / lam k) • v k` solves `A *ᵥ x = b`. -/
theorem mulVec_sum_betaCoeff_div_eq {A : Matrix n n ℝ} {w : ℝ} (hw : 0 < w) {v : n → n → ℝ}
    (hv_ne : ∀ j, v j ≠ 0) (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0))
    {lam : n → ℝ} (heig : ∀ k, A *ᵥ v k = lam k • v k) (hlam : ∀ k, lam k ≠ 0) (b : n → ℝ) :
    A *ᵥ (∑ k : n, (betaCoeff w v b k / lam k) • v k) = b := by
  rw [mulVec_sum]
  calc
    ∑ k : n, A *ᵥ ((betaCoeff w v b k / lam k) • v k)
        = ∑ k : n, betaCoeff w v b k • v k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mulVec_smul, heig k, smul_smul, div_mul_cancel₀ _ (hlam k)]
    _ = b := (eq_sum_betaCoeff_smul hw hv_ne hv_orth b).symm

/-- **Uniqueness of the orthogonal eigenvector expansion**: any solution `x` to `A *ᵥ x = b` equals
`∑ k, (betaCoeff w v b k / lam k) • v k`. -/
theorem eq_of_mulVec_eq_of_orthogonalEigenvectors {A : Matrix n n ℝ} {w : ℝ} (hw : 0 < w)
    {v : n → n → ℝ} (hv_ne : ∀ j, v j ≠ 0)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) {lam : n → ℝ}
    (heig : ∀ k, A *ᵥ v k = lam k • v k) (hlam : ∀ k, lam k ≠ 0) {b x : n → ℝ}
    (hx : A *ᵥ x = b) :
    x = ∑ k : n, (betaCoeff w v b k / lam k) • v k := by
  have hx_exp : x = ∑ k : n, betaCoeff w v x k • v k := eq_sum_betaCoeff_smul hw hv_ne hv_orth x
  have hAx_eq :
      (∑ k : n, (betaCoeff w v x k * lam k) • v k) = ∑ k : n, betaCoeff w v b k • v k := by
    calc
      ∑ k : n, (betaCoeff w v x k * lam k) • v k
          = ∑ k : n, A *ᵥ (betaCoeff w v x k • v k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mulVec_smul, heig k, smul_smul]
      _ = A *ᵥ (∑ k : n, betaCoeff w v x k • v k) := (mulVec_sum _ _ _).symm
      _ = b := by rw [← hx_exp, hx]
      _ = ∑ k : n, betaCoeff w v b k • v k := eq_sum_betaCoeff_smul hw hv_ne hv_orth b
  refine hx_exp.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hdot := congr_arg (fun y : n → ℝ ↦ weightedDot w y (v j)) hAx_eq
  rw [weightedDot_sum_left, weightedDot_sum_left] at hdot
  have hL : (∑ k : n, weightedDot w ((betaCoeff w v x k * lam k) • v k) (v j)) =
      (betaCoeff w v x j * lam j) * weightedDot w (v j) (v j) := by
    rw [Finset.sum_eq_single j]
    · rw [weightedDot_smul_left]
    · intro k _ hkj
      rw [weightedDot_smul_left, hv_orth hkj, mul_zero]
    · intro hj_abs
      exact (hj_abs (Finset.mem_univ j)).elim
  have hR : (∑ k : n, weightedDot w (betaCoeff w v b k • v k) (v j)) =
      betaCoeff w v b j * weightedDot w (v j) (v j) := by
    rw [Finset.sum_eq_single j]
    · rw [weightedDot_smul_left]
    · intro k _ hkj
      rw [weightedDot_smul_left, hv_orth hkj, mul_zero]
    · intro hj_abs
      exact (hj_abs (Finset.mem_univ j)).elim
  rw [hL, hR] at hdot
  have hvv : weightedDot w (v j) (v j) ≠ 0 := (weightedDot_self_pos hw (hv_ne j)).ne'
  have hmul : betaCoeff w v x j * lam j = betaCoeff w v b j := mul_right_cancel₀ hvv hdot
  rw [← hmul, mul_div_cancel_right₀ _ (hlam j)]

/-- A square matrix admitting a `weightedDot w`-orthogonal eigenbasis with nonzero eigenvalues is
invertible (`IsUnit`). -/
theorem isUnit_of_orthogonalEigenvectors [DecidableEq n] {A : Matrix n n ℝ} {w : ℝ} (hw : 0 < w)
    {v : n → n → ℝ} (hv_ne : ∀ j, v j ≠ 0)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) {lam : n → ℝ}
    (heig : ∀ k, A *ᵥ v k = lam k • v k) (hlam : ∀ k, lam k ≠ 0) :
    IsUnit A := by
  refine mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
  have hx := eq_of_mulVec_eq_of_orthogonalEigenvectors hw hv_ne hv_orth heig hlam hxy
  have hy := eq_of_mulVec_eq_of_orthogonalEigenvectors hw hv_ne hv_orth heig hlam (b := A *ᵥ y) rfl
  exact hx.trans hy.symm

/-- **Principal Axis existence for nonsingular symmetric matrices**: on any nonempty finite index
type `n`, a nonsingular symmetric real matrix possesses `n` `meanDot`-orthonormal eigenvectors with
nonzero real eigenvalues. -/
theorem symm_nonsing_exists_orthogonal_eigenvectors [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hAsymm : A.IsSymm) (hAunit : IsUnit A) :
    ∃ (v : n → n → ℝ) (lam : n → ℝ),
      (∀ k, meanDot (v k) (v k) = 1) ∧
      Pairwise (fun i j ↦ meanDot (v i) (v j) = 0) ∧
      (∀ k, lam k ≠ 0) ∧
      (∀ k, A *ᵥ v k = lam k • v k) := by
  have hHerm : A.IsHermitian := isHermitian_iff_isSymm.mpr hAsymm
  let c : ℝ := Real.sqrt (Fintype.card n : ℝ)
  have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := by positivity
  have hc_ne : c ≠ 0 := by dsimp [c]; positivity
  have hc_sq : c * c = (Fintype.card n : ℝ) := Real.mul_self_sqrt hn_pos.le
  refine ⟨fun k ↦ c • ⇑(hHerm.eigenvectorBasis k), hHerm.eigenvalues, ?_, ?_, ?_, ?_⟩
  · intro k
    have hnorm : dotProduct ⇑(hHerm.eigenvectorBasis k) ⇑(hHerm.eigenvectorBasis k) = 1 := by
      have hi := (orthonormal_iff_ite.mp hHerm.eigenvectorBasis.orthonormal) k k
      simpa only [ite_true, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hi
    rw [meanDot_def, weightedDot_smul_left, weightedDot_smul_right, weightedDot_def, hnorm, mul_one]
    have hn_ne : (Fintype.card n : ℝ) ≠ 0 := hn_pos.ne'
    calc
      c * (c * (1 / (Fintype.card n : ℝ))) = (c * c) / (Fintype.card n : ℝ) := by ring
      _ = 1 := by rw [hc_sq, div_self hn_ne]
  · intro i j hij
    have horth : dotProduct ⇑(hHerm.eigenvectorBasis i) ⇑(hHerm.eigenvectorBasis j) = 0 := by
      have h := (orthonormal_iff_ite.mp hHerm.eigenvectorBasis.orthonormal) j i
      simpa only [hij.symm, ite_false, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial] using h
    rw [meanDot_def, weightedDot_smul_left, weightedDot_smul_right, weightedDot_def, horth]
    ring
  · intro k hk
    have heig := hHerm.mulVec_eigenvectorBasis k
    rw [hk, zero_smul] at heig
    have hveig_ne : ⇑(hHerm.eigenvectorBasis k) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hHerm.eigenvectorBasis.orthonormal.ne_zero k)
    exact hveig_ne (mulVec_injective_of_isUnit hAunit (heig.trans (mulVec_zero A).symm))
  · intro k
    rw [mulVec_smul, hHerm.mulVec_eigenvectorBasis k, smul_comm]

end OrthogonalExpansion

/-! ### 3. Orthonormal Solutions, Entrywise Inverses, and Integer Powers `A ^ m` -/

section InverseAndZPow

variable {n : Type*} [Fintype n]

/-- With a `weightedDot w`-orthonormal eigenbasis of `A`, the solution to `A *ᵥ x = b` has
coefficients `weightedDot w b (v j) / lam j`. -/
theorem mulVec_sum_weightedDot_div_eq {A : Matrix n n ℝ} {w : ℝ} (hw : 0 < w) {v : n → n → ℝ}
    (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) {lam : n → ℝ}
    (heig : ∀ k, A *ᵥ v k = lam k • v k) (hlam : ∀ k, lam k ≠ 0) (b : n → ℝ) :
    A *ᵥ (∑ j : n, (weightedDot w b (v j) / lam j) • v j) = b := by
  have hv_ne : ∀ j, v j ≠ 0 := fun j hj0 ↦ by
    have h1 := hv_norm j
    rw [hj0, weightedDot_def, dotProduct_zero, mul_zero] at h1
    exact zero_ne_one h1
  have hbeta : ∀ j, betaCoeff w v b j = weightedDot w b (v j) := fun j ↦ by
    rw [betaCoeff_def, hv_norm j, div_one]
  simpa only [hbeta] using mulVec_sum_betaCoeff_div_eq hw hv_ne hv_orth heig hlam b

/-- Equivalence characterizing solutions to `A *ᵥ x = b` via the `weightedDot w`-orthonormal
eigenvector expansion. -/
theorem solve_eq_iff_of_weightedDot_orthonormal {A : Matrix n n ℝ} {w : ℝ} (hw : 0 < w)
    {v : n → n → ℝ} (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) {lam : n → ℝ}
    (heig : ∀ k, A *ᵥ v k = lam k • v k) (hlam : ∀ k, lam k ≠ 0) (b x : n → ℝ) :
    A *ᵥ x = b ↔ x = ∑ j : n, (weightedDot w b (v j) / lam j) • v j := by
  have hv_ne : ∀ j, v j ≠ 0 := fun j hj0 ↦ by
    have h1 := hv_norm j
    rw [hj0, weightedDot_def, dotProduct_zero, mul_zero] at h1
    exact zero_ne_one h1
  have hbeta : ∀ j, betaCoeff w v b j = weightedDot w b (v j) := fun j ↦ by
    rw [betaCoeff_def, hv_norm j, div_one]
  constructor
  · intro hx
    simpa only [hbeta] using
      eq_of_mulVec_eq_of_orthogonalEigenvectors hw hv_ne hv_orth heig hlam hx
  · rintro rfl
    exact mulVec_sum_weightedDot_div_eq hw hv_norm hv_orth heig hlam b

/-- Invertibility (`IsUnit A`) from a `weightedDot w`-orthonormal eigenbasis with nonzero
eigenvalues. -/
theorem isUnit_of_weightedDot_orthonormal [DecidableEq n] {A : Matrix n n ℝ} {w : ℝ} (hw : 0 < w)
    {v : n → n → ℝ} (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) {lam : n → ℝ}
    (heig : ∀ k, A *ᵥ v k = lam k • v k) (hlam : ∀ k, lam k ≠ 0) :
    IsUnit A := by
  have hv_ne : ∀ j, v j ≠ 0 := fun j hj0 ↦ by
    have h1 := hv_norm j
    rw [hj0, weightedDot_def, dotProduct_zero, mul_zero] at h1
    exact zero_ne_one h1
  exact isUnit_of_orthogonalEigenvectors hw hv_ne hv_orth heig hlam

/-- Columnwise matrix inverse formula `(A⁻¹)_{ik} = ∑_j (v_{jk} / (w λ_j)) v_{ji}` for any
`weightedDot w`-orthonormal eigenbasis `{v_j}` of `A`. -/
theorem inv_apply_eq_sum_of_weightedDot_orthonormal [DecidableEq n] {A : Matrix n n ℝ} {w : ℝ}
    (hw : 0 < w) {v : n → n → ℝ} (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) {lam : n → ℝ}
    (heig : ∀ k, A *ᵥ v k = lam k • v k) (hlam : ∀ k, lam k ≠ 0) (i k : n) :
    A⁻¹ i k = ∑ j : n, (v j k / (w * lam j)) * v j i := by
  have hunit : IsUnit A := isUnit_of_weightedDot_orthonormal hw hv_norm hv_orth heig hlam
  have hmul : A *ᵥ (fun r ↦ A⁻¹ r k) = Pi.single k 1 := by
    ext r
    have hprod := congrFun
      (congrFun (mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hunit)) r) k
    simpa only [mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hprod
  have hcol :=
    (solve_eq_iff_of_weightedDot_orthonormal hw hv_norm hv_orth heig hlam (Pi.single k 1)
      (fun r ↦ A⁻¹ r k)).mp hmul
  have hi := congr_fun hcol i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, weightedDot_single_left] at hi
  refine hi.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [div_div]

/-- Symmetry of the columnwise inverse `A⁻¹` (`Gᵀ = G = A⁻¹`) for any matrix admitting a
`weightedDot w`-orthonormal eigenbasis with nonzero real eigenvalues. -/
theorem isSymm_inv_of_weightedDot_orthonormal [DecidableEq n] {A : Matrix n n ℝ} {w : ℝ}
    (hw : 0 < w) {v : n → n → ℝ} (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) {lam : n → ℝ}
    (heig : ∀ k, A *ᵥ v k = lam k • v k) (hlam : ∀ k, lam k ≠ 0) :
    A⁻¹.IsSymm := by
  ext i k
  rw [transpose_apply, inv_apply_eq_sum_of_weightedDot_orthonormal hw hv_norm hv_orth heig hlam k i,
    inv_apply_eq_sum_of_weightedDot_orthonormal hw hv_norm hv_orth heig hlam i k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Specialization of `inv_apply_eq_sum_of_weightedDot_orthonormal` to `meanDot` (`w = |n|`). -/
theorem inv_apply_eq_sum_of_meanDot_orthonormal [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ}
    {v : n → n → ℝ} (hv_norm : ∀ j, meanDot (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ meanDot (v i) (v j) = 0)) {lam : n → ℝ}
    (heig : ∀ k, A *ᵥ v k = lam k • v k) (hlam : ∀ k, lam k ≠ 0) (i k : n) :
    A⁻¹ i k = ∑ j : n, (v j k / ((Fintype.card n : ℝ) * lam j)) * v j i :=
  inv_apply_eq_sum_of_weightedDot_orthonormal (by positivity) hv_norm hv_orth heig hlam i k

/-- Every integer power `A ^ m` (`m : ℤ`) of a real symmetric positive definite matrix `A` is
symmetric positive definite. -/
theorem posDef_zpow [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef) (m : ℤ) :
    (A ^ m).PosDef := by
  have hdet : IsUnit (A ^ m).det := ((isUnit_iff_isUnit_det A).mp hA.isUnit).det_zpow m
  exact (hA.posSemidef.zpow m).posDef_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hdet)

/-- Eigenvector preservation for arbitrary integer powers `A ^ m` (`m : ℤ`) when `A` is
invertible (`IsUnit A`) and `lam ≠ 0`. -/
theorem mulVec_zpow_of_mulVec_eq_smul [DecidableEq n] {A : Matrix n n ℝ} (hA : IsUnit A)
    {v : n → ℝ} {lam : ℝ} (hlam : lam ≠ 0) (heig : A *ᵥ v = lam • v) :
    ∀ m : ℤ, (A ^ m) *ᵥ v = (lam ^ m) • v := by
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = (lam ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, heig, smul_smul, ← pow_succ]
  have hinv_eig : A⁻¹ *ᵥ v = lam⁻¹ • v := by
    apply mulVec_injective_of_isUnit hA
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA), one_mulVec,
      mulVec_smul, heig, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  have hinv_pow : ∀ k : ℕ, (A⁻¹ ^ k) *ᵥ v = ((lam⁻¹) ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hinv_eig, smul_smul,
        ← pow_succ]
  intro m
  rcases m with k | k
  · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow k
  · simp only [zpow_negSucc, ← Matrix.inv_pow', hinv_pow (k + 1), inv_pow]

/-- Spectral solution formula for `A ^ m *ᵥ x = b` (`m : ℤ`) with a `weightedDot w`-orthonormal
eigenbasis `{v_j}` and nonzero eigenvalues `lam_j`. -/
theorem zpow_solve_iff [DecidableEq n] {A : Matrix n n ℝ} {w : ℝ} (hw : 0 < w) {v : n → n → ℝ}
    (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) {lam : n → ℝ}
    (heig : ∀ k, A *ᵥ v k = lam k • v k) (hlam : ∀ k, lam k ≠ 0) (m : ℤ) (b x : n → ℝ) :
    (A ^ m) *ᵥ x = b ↔ x = ∑ j : n, (weightedDot w b (v j) / lam j ^ m) • v j := by
  have hA : IsUnit A := isUnit_of_weightedDot_orthonormal hw hv_norm hv_orth heig hlam
  have heig_m : ∀ k, (A ^ m) *ᵥ v k = (lam k ^ m) • v k := fun k ↦
    mulVec_zpow_of_mulVec_eq_smul hA (hlam k) (heig k) m
  have hlam_m : ∀ k, lam k ^ m ≠ 0 := fun k ↦ zpow_ne_zero m (hlam k)
  exact solve_eq_iff_of_weightedDot_orthonormal hw hv_norm hv_orth heig_m hlam_m b x

/-- Entrywise inverse formula for `A ^ m` (`m : ℤ`):
`(A ^ (-m))_{ik} = ∑_j (v_{jk} / (w λ_j^m)) v_{ji}`. -/
theorem zpow_inv_apply_eq_sum [DecidableEq n] {A : Matrix n n ℝ} {w : ℝ} (hw : 0 < w)
    {v : n → n → ℝ} (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) {lam : n → ℝ}
    (heig : ∀ k, A *ᵥ v k = lam k • v k) (hlam : ∀ k, lam k ≠ 0) (m : ℤ) (i k : n) :
    (A ^ (-m)) i k = ∑ j : n, (v j k / (w * lam j ^ m)) * v j i := by
  have hA : IsUnit A := isUnit_of_weightedDot_orthonormal hw hv_norm hv_orth heig hlam
  have heig_m : ∀ r, (A ^ m) *ᵥ v r = (lam r ^ m) • v r := fun r ↦
    mulVec_zpow_of_mulVec_eq_smul hA (hlam r) (heig r) m
  have hlam_m : ∀ r, lam r ^ m ≠ 0 := fun r ↦ zpow_ne_zero m (hlam r)
  rw [zpow_neg ((isUnit_iff_isUnit_det _).mp hA) m]
  exact inv_apply_eq_sum_of_weightedDot_orthonormal hw hv_norm hv_orth heig_m hlam_m i k

end InverseAndZPow

/-! ### 4. Polynomial Spectral Mapping and Matrix Polynomial Inversion -/

section PolynomialInversion

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma aeval_diagonal {R : Type*} [CommRing R] (lam : n → R) (P : Polynomial R) :
    Polynomial.aeval (diagonal lam) P = diagonal fun i ↦ P.eval (lam i) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, hp, hq, eval_add, ← diagonal_add]
  | monomial k a =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul,
        diagonal_pow, ← diagonal_smul]
      refine congrArg diagonal (funext fun i ↦ ?_)
      rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, eval_monomial]

/-- Power eigenvector preservation: if `A *ᵥ v = lam • v`, then `(A ^ m) *ᵥ v = (lam ^ m) • v` for
every `m : ℕ`. -/
theorem mulVec_pow_of_mulVec_eq_smul {R : Type*} [CommRing R] {A : Matrix n n R} {v : n → R}
    {lam : R} (heig : A *ᵥ v = lam • v) (m : ℕ) :
    (A ^ m) *ᵥ v = (lam ^ m) • v := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, heig, smul_smul, ← pow_succ]

/-- Polynomial eigenvector preservation: if `A *ᵥ v = lam • v`, then `P(A) *ᵥ v = P(lam) • v` for
any polynomial `P`. -/
theorem mulVec_aeval_of_mulVec_eq_smul {R : Type*} [CommRing R] {A : Matrix n n R} {v : n → R}
    {lam : R} (heig : A *ᵥ v = lam • v) (P : Polynomial R) :
    Polynomial.aeval A P *ᵥ v = (P.eval lam) • v := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul,
        smul_mulVec, mulVec_pow_of_mulVec_eq_smul heig k, smul_smul, eval_monomial]

/-- Spectral image for `aeval A P`: if `r` lies in the spectrum of `A` over a field `K`, then
`P(r)` lies in the spectrum of `P(A)`. -/
theorem mem_spectrum_aeval_of_mem_spectrum {K : Type*} [Field K] (A : Matrix n n K)
    (P : Polynomial K) {r : K} (hr : r ∈ spectrum K A) :
    P.eval r ∈ spectrum K (Polynomial.aeval A P) :=
  spectrum.subset_polynomial_aeval A P ⟨r, hr, rfl⟩

/-- Characteristic polynomial with algebraic multiplicities when `charpoly` splits: if `A` has
eigenvalues `lam i` counted with algebraic multiplicity (`A.charpoly = ∏ i, (X - C (lam i))`), then
`P(A)` has characteristic polynomial `∏ i, (X - C (P.eval (lam i)))`. -/
theorem charpoly_aeval_eq_prod_of_charpoly_eq {R : Type*} [CommRing R] [IsDomain R]
    {A : Matrix n n R} {lam : n → R}
    (hchar : A.charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (lam i))) (P : Polynomial R) :
    (Polynomial.aeval A P).charpoly =
      ∏ i : n, (Polynomial.X - Polynomial.C (P.eval (lam i))) := by
  have hsplit : A.charpoly.Splits := by
    rw [hchar]
    exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C (lam i)
  have hprod : (∏ i : n, (Polynomial.X - Polynomial.C (lam i))) =
      ((Finset.univ.val.map lam).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    simp only [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_apply]
  have hroots : A.charpoly.roots = Finset.univ.val.map lam := by
    rw [hchar, hprod, Polynomial.roots_multiset_prod_X_sub_C]
  rw [Matrix.charpoly_aeval_eq_prod_roots_charpoly_of_splits hsplit P, hroots, Multiset.map_map]
  rfl

/-- Unconditional complexified algebraic-multiplicity formula: for every `A : Matrix n n ℝ` and
`P : Polynomial ℝ`, the complexified characteristic polynomial of `P(A)` equals `∏ (X - P(μ))` over
the complex characteristic roots `μ` of `A` counted with algebraic multiplicity. -/
theorem charpoly_aeval_map_complex (A : Matrix n n ℝ) (P : Polynomial ℝ) :
    (Polynomial.aeval A P).charpoly.map Complex.ofRealHom =
      ((A.map Complex.ofRealHom).charpoly.roots.map fun μ : ℂ ↦
        Polynomial.X - Polynomial.C ((P.map Complex.ofRealHom).eval μ)).prod := by
  rw [← Matrix.charpoly_map (Polynomial.aeval A P) Complex.ofRealHom,
    ← Matrix.aeval_map A Complex.ofRealHom P]
  exact Matrix.charpoly_aeval_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)
    (P.map Complex.ofRealHom)

private lemma le_count_multiset_map {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (s : Multiset α) (x : α) :
    Multiset.count x s ≤ Multiset.count (f x) (Multiset.map f s) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
      by_cases hax : a = x
      · subst hax
        simp only [Multiset.map_cons, Multiset.count_cons_self]
        exact Nat.succ_le_succ ih
      · rw [Multiset.map_cons, Multiset.count_cons_of_ne (Ne.symm hax), Multiset.count_cons]
        exact ih.trans (Nat.le_add_right _ _)

/-- Algebraic multiplicity monotonicity under polynomial evaluation: for any `A : Matrix n n ℝ`,
polynomial `P`, and scalar `lam : ℝ`, the algebraic multiplicity of `P(lam)` in `P(A)` is at least
the algebraic multiplicity of `lam` in `A`. -/
theorem rootMultiplicity_le_rootMultiplicity_aeval (A : Matrix n n ℝ) (P : Polynomial ℝ)
    (lam : ℝ) :
    A.charpoly.rootMultiplicity lam ≤
      (Polynomial.aeval A P).charpoly.rootMultiplicity (P.eval lam) := by
  have h_eval : Complex.ofRealHom (P.eval lam) =
      (P.map Complex.ofRealHom).eval (Complex.ofRealHom lam) := by
    rw [Polynomial.eval_map_apply]
  rw [Polynomial.eq_rootMultiplicity_map Complex.ofRealHom.injective lam,
    Polynomial.eq_rootMultiplicity_map Complex.ofRealHom.injective (P.eval lam)]
  change (A.charpoly.map Complex.ofRealHom).rootMultiplicity (Complex.ofRealHom lam) ≤
    ((Polynomial.aeval A P).charpoly.map Complex.ofRealHom).rootMultiplicity
      (Complex.ofRealHom (P.eval lam))
  rw [← Matrix.charpoly_map A Complex.ofRealHom, h_eval, charpoly_aeval_map_complex,
    ← Polynomial.count_roots, ← Polynomial.count_roots]
  have hmap :
      ((A.map Complex.ofRealHom).charpoly.roots.map fun μ : ℂ ↦
          Polynomial.X - Polynomial.C ((P.map Complex.ofRealHom).eval μ)) =
        ((A.map Complex.ofRealHom).charpoly.roots.map (P.map Complex.ofRealHom).eval).map
          fun x ↦ Polynomial.X - Polynomial.C x := by
    rw [Multiset.map_map]
    rfl
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]
  exact le_count_multiset_map (P.map Complex.ofRealHom).eval _ _

/-- Diagonalizable matrix polynomial conjugation: if `A = Q * diagonal lam * Q⁻¹` with `IsUnit Q`,
then `P(A) = Q * diagonal (fun i ↦ P.eval (lam i)) * Q⁻¹` for any polynomial `P`. -/
theorem aeval_eq_conj_diagonal {R : Type*} [CommRing R] {A Q : Matrix n n R} {lam : n → R}
    (hQ : IsUnit Q) (hA : A = Q * diagonal lam * Q⁻¹) (P : Polynomial R) :
    Polynomial.aeval A P = Q * diagonal (fun i ↦ P.eval (lam i)) * Q⁻¹ := by
  have hQ_det : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ
  have hAQ : A * Q = Q * diagonal lam := by
    calc
      A * Q = Q * diagonal lam * Q⁻¹ * Q := by rw [hA]
      _ = Q * diagonal lam * (Q⁻¹ * Q) := by simp only [Matrix.mul_assoc]
      _ = Q * diagonal lam := by rw [nonsing_inv_mul Q hQ_det, Matrix.mul_one]
  have hPA : Polynomial.aeval A P * Q = Q * diagonal (fun i ↦ P.eval (lam i)) := by
    rw [Matrix.aeval_mul_eq_mul_aeval hAQ P, aeval_diagonal]
  calc
    Polynomial.aeval A P = (Polynomial.aeval A P * Q) * Q⁻¹ := by
      rw [Matrix.mul_assoc, mul_nonsing_inv Q hQ_det, Matrix.mul_one]
    _ = Q * diagonal (fun i ↦ P.eval (lam i)) * Q⁻¹ := by rw [hPA]

/-- Complex zero existence and linear factorization for positive-degree real polynomials: any
`P : Polynomial ℝ` with `0 < P.natDegree` has at least one complex zero and factors over `ℂ` into
linear factors across its complex roots. -/
theorem exists_complex_root_and_splits_of_pos_natDegree {P : Polynomial ℝ}
    (hdeg : 0 < P.natDegree) :
    (∃ z : ℂ, (P.map Complex.ofRealHom).IsRoot z) ∧
      P.map Complex.ofRealHom =
        Polynomial.C (P.map Complex.ofRealHom).leadingCoeff *
          ((P.map Complex.ofRealHom).roots.map fun z : ℂ ↦ Polynomial.X - Polynomial.C z).prod := by
  have hmap_nat : (P.map Complex.ofRealHom).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective P
  have hmap_deg : 0 < (P.map Complex.ofRealHom).degree := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt
      (hmap_nat.symm ▸ hdeg))]
    exact_mod_cast hmap_nat.symm ▸ hdeg
  exact ⟨Complex.exists_root hmap_deg,
    (IsAlgClosed.splits (P.map Complex.ofRealHom)).eq_prod_roots⟩

/-- A matrix polynomial `P(A)` in a real symmetric matrix `A` is symmetric. -/
theorem isSymm_aeval {A : Matrix n n ℝ} (hA : A.IsSymm) (P : Polynomial ℝ) :
    (Polynomial.aeval A P).IsSymm := by
  rw [IsSymm]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, transpose_add, hp, hq]
  | monomial k a =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul,
        transpose_smul, transpose_pow, hA.eq]

/-- Spectral characterization of positive definiteness for matrix polynomials: for a real symmetric
matrix `A`, `P(A)` is positive definite if and only if `P` is strictly positive at every
eigenvalue of `A`. -/
theorem posDef_aeval_iff_eigenvalues_pos {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (P : Polynomial ℝ) :
    (Polynomial.aeval A P).PosDef ↔ ∀ i : n, 0 < P.eval (hA.eigenvalues i) := by
  let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  have hU_unit : IsUnit U := Unitary.isUnit_coe (U := hA.eigenvectorUnitary)
  have hU_inv : U⁻¹ = Uᵀ := by
    have hmul : U * Uᵀ = 1 := by
      have hstar : (↑(star hA.eigenvectorUnitary) : Matrix n n ℝ) = Uᵀ := by
        rw [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      simpa only [U, hstar] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
    exact inv_eq_right_inv hmul
  have hA_eq : A = U * diagonal hA.eigenvalues * U⁻¹ := by
    have hspec := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at hspec
    simpa only [U, hU_inv, RCLike.ofReal_real_eq_id, Function.id_comp] using hspec
  have hPA : Polynomial.aeval A P = U * diagonal (fun i ↦ P.eval (hA.eigenvalues i)) * U⁻¹ :=
    aeval_eq_conj_diagonal hU_unit hA_eq P
  rw [hPA, hU_inv]
  have hconj := hU_unit.posDef_star_right_conjugate_iff
    (x := diagonal (fun i : n ↦ P.eval (hA.eigenvalues i)))
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hconj
  exact hconj.trans posDef_diagonal_iff

/-- **SPD preservation for nonnegative-coefficient polynomials**: if `A` is symmetric positive
definite and `P ≠ 0` has nonnegative coefficients, then `P(A)` is symmetric positive definite. -/
theorem posDef_aeval_of_coeff_nonneg {A : Matrix n n ℝ} (hA : A.PosDef) {P : Polynomial ℝ}
    (hP_ne : P ≠ 0) (hP_nn : ∀ k, 0 ≤ P.coeff k) :
    (Polynomial.aeval A P).PosDef := by
  refine (posDef_aeval_iff_eigenvalues_pos hA.isHermitian P).mpr fun i ↦ ?_
  have hlam : 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
  obtain ⟨k₀, hk₀_mem⟩ := Polynomial.support_nonempty.mpr hP_ne
  have hk₀_pos : 0 < P.coeff k₀ :=
    lt_of_le_of_ne (hP_nn k₀) (Ne.symm (Polynomial.mem_support_iff.mp hk₀_mem))
  rw [Polynomial.eval_eq_sum]
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hP_nn k) (pow_nonneg hlam.le k))
    ⟨k₀, hk₀_mem, mul_pos hk₀_pos (pow_pos hlam k₀)⟩

/-- Expansion of `Polynomial.aeval A` on an explicit coefficient sum
`∑ j ≤ m, C (β j) * X ^ j`. -/
theorem aeval_sum_C_mul_X_pow {R : Type*} [CommRing R] (A : Matrix n n R) (m : ℕ) (β : ℕ → R) :
    Polynomial.aeval A (∑ j ∈ Finset.range (m + 1), Polynomial.C (β j) * Polynomial.X ^ j) =
      ∑ j ∈ Finset.range (m + 1), β j • A ^ j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, Matrix.one_mul]

/-- Positive definiteness of explicit positive-coefficient matrix polynomials (`β_0, …, β_m > 0`):
if `A` is symmetric positive definite and `β j > 0` for all `j ≤ m`, then `∑ j ≤ m, β j • A ^ j` is
symmetric positive definite. -/
theorem posDef_aeval_of_pos_coeffs {A : Matrix n n ℝ} (hA : A.PosDef) (m : ℕ) {β : ℕ → ℝ}
    (hβ : ∀ j ≤ m, 0 < β j) :
    (Polynomial.aeval A
      (∑ j ∈ Finset.range (m + 1), Polynomial.C (β j) * Polynomial.X ^ j)).PosDef := by
  refine (posDef_aeval_iff_eigenvalues_pos hA.isHermitian _).mpr fun i ↦ ?_
  have hlam : 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_pos (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  exact mul_pos (hβ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (pow_pos hlam j)

/-- Invertibility of `P(A)` when `A` has a `weightedDot w`-orthonormal eigenbasis `{v_j}` and
`P(lam_j) ≠ 0` for every mode `j`. -/
theorem isUnit_aeval_of_weightedDot_orthonormal {A : Matrix n n ℝ} {w : ℝ} (hw : 0 < w)
    {v : n → n → ℝ} (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) {lam : n → ℝ}
    (heig : ∀ k, A *ᵥ v k = lam k • v k) {P : Polynomial ℝ} (hP : ∀ k, P.eval (lam k) ≠ 0) :
    IsUnit (Polynomial.aeval A P) :=
  isUnit_of_weightedDot_orthonormal hw hv_norm hv_orth
    (fun k ↦ mulVec_aeval_of_mulVec_eq_smul (heig k) P) hP

/-- Spectral solution formula for `P(A) *ᵥ x = b`: with a `weightedDot w`-orthonormal eigenbasis
`{v_j}` of `A` such that `P(lam_j) ≠ 0`,
`P(A) *ᵥ x = b ↔ x = ∑ j, ((b, v_j)_w / P(lam_j)) • v_j`. -/
theorem aeval_solve_iff {A : Matrix n n ℝ} {w : ℝ} (hw : 0 < w) {v : n → n → ℝ}
    (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) {lam : n → ℝ}
    (heig : ∀ k, A *ᵥ v k = lam k • v k) {P : Polynomial ℝ} (hP : ∀ k, P.eval (lam k) ≠ 0)
    (b x : n → ℝ) :
    Polynomial.aeval A P *ᵥ x = b ↔ x = ∑ j : n, (weightedDot w b (v j) / P.eval (lam j)) • v j :=
  solve_eq_iff_of_weightedDot_orthonormal hw hv_norm hv_orth
    (fun k ↦ mulVec_aeval_of_mulVec_eq_smul (heig k) P) hP b x

/-- Entrywise inverse of a matrix polynomial:
`(P(A)⁻¹)_{ik} = ∑_j (v_{jk} / (w P(lam_j))) v_{ji}`. -/
theorem aeval_inv_apply_eq_sum {A : Matrix n n ℝ} {w : ℝ} (hw : 0 < w) {v : n → n → ℝ}
    (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) {lam : n → ℝ}
    (heig : ∀ k, A *ᵥ v k = lam k • v k) {P : Polynomial ℝ} (hP : ∀ k, P.eval (lam k) ≠ 0)
    (i k : n) :
    (Polynomial.aeval A P)⁻¹ i k = ∑ j : n, (v j k / (w * P.eval (lam j))) * v j i :=
  inv_apply_eq_sum_of_weightedDot_orthonormal hw hv_norm hv_orth
    (fun r ↦ mulVec_aeval_of_mulVec_eq_smul (heig r) P) hP i k

end PolynomialInversion

/-! ### 5. Non-Vacuity and Multiplicity Witnesses -/

section Witnesses

/-- Concrete `2 × 2` symmetric positive definite tridiagonal matrix `![![2, -1], ![-1, 2]]`. -/
def tridiag2Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else -1

/-- Definitional unfolding of `tridiag2Mat`. -/
theorem tridiag2Mat_def :
    tridiag2Mat = Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else -1 := by
  rfl

/-- Entry formula for `tridiag2Mat`. -/
@[simp, grind =]
theorem tridiag2Mat_apply (i j : Fin 2) :
    tridiag2Mat i j = if i = j then 2 else -1 := by
  rfl

/-- Concrete `meanDot`-orthonormal eigenmodes `(1, 1)` and `(1, -1)` on `Fin 2`. -/
def tridiag2Mode (j : Fin 2) : Fin 2 → ℝ :=
  fun i ↦ if j = 0 then 1 else if i = 0 then 1 else -1

/-- Definitional unfolding of `tridiag2Mode`. -/
theorem tridiag2Mode_def (j : Fin 2) :
    tridiag2Mode j = fun i ↦ if j = 0 then 1 else if i = 0 then 1 else -1 := by
  rfl

/-- Component formula for `tridiag2Mode`. -/
@[simp, grind =]
theorem tridiag2Mode_apply (j i : Fin 2) :
    tridiag2Mode j i = if j = 0 then 1 else if i = 0 then 1 else -1 := by
  rfl

/-- Non-vacuity witness on `Fin 2`: the symmetric tridiagonal matrix `![![2, -1], ![-1, 2]]` is
positive definite, and its `meanDot`-orthonormal modes `(1, 1)` and `(1, -1)` have eigenvalues
`1` and `3`. -/
theorem tridiag2_posDef :
    tridiag2Mat.PosDef ∧
      (∀ j, meanDot (tridiag2Mode j) (tridiag2Mode j) = 1) ∧
      Pairwise (fun i j ↦ meanDot (tridiag2Mode i) (tridiag2Mode j) = 0) ∧
      (∀ j, tridiag2Mat *ᵥ tridiag2Mode j = (if j = 0 then (1 : ℝ) else 3) • tridiag2Mode j) := by
  have hsymm : tridiag2Mat.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tridiag2Mat_apply]
  have hpd : tridiag2Mat.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsymm) fun x hx ↦ ?_
    rw [star_trivial]
    have hquad : dotProduct x (tridiag2Mat *ᵥ x) = x 0 ^ 2 + (x 0 - x 1) ^ 2 + x 1 ^ 2 := by
      simp only [dotProduct, mulVec, tridiag2Mat_apply, Fin.sum_univ_two, Fin.isValue]
      norm_num
      ring
    rw [hquad]
    have hnn0 : 0 ≤ x 0 ^ 2 := sq_nonneg (x 0)
    have hnn1 : 0 ≤ (x 0 - x 1) ^ 2 := sq_nonneg (x 0 - x 1)
    have hnn2 : 0 ≤ x 1 ^ 2 := sq_nonneg (x 1)
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  refine ⟨hpd, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;>
      · simp only [meanDot_apply, tridiag2Mode_apply, Fin.sum_univ_two, Fin.isValue,
          ite_true, Fin.reduceEq, ite_false, Fintype.card_fin]
        norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals simp [meanDot_apply, tridiag2Mode_apply, Fin.sum_univ_two, Fin.isValue]
  · intro j
    ext i
    fin_cases j <;> fin_cases i <;>
      norm_num [mulVec, dotProduct, Fin.sum_univ_two, tridiag2Mat_apply, tridiag2Mode_apply]

/-- Non-vacuity witness for matrix-polynomial SPD preservation: `A ^ 2 + A + 1` is positive
definite for `A = ![![2, -1], ![-1, 2]]`. -/
theorem tridiag2_poly_posDef :
    (Polynomial.aeval tridiag2Mat
      (Polynomial.X ^ 2 + Polynomial.X + (1 : Polynomial ℝ))).PosDef := by
  have hP : Polynomial.X ^ 2 + Polynomial.X + (1 : Polynomial ℝ) =
      ∑ j ∈ Finset.range 3, Polynomial.C (1 : ℝ) * Polynomial.X ^ j := by
    simp [Finset.sum_range_succ]
    ring
  rw [hP]
  exact posDef_aeval_of_pos_coeffs tridiag2_posDef.1 2 fun _ _ ↦ zero_lt_one

/-- Non-vacuity check for `aeval_inv_apply_eq_sum`: the `(0, 1)` entry of `(A^2 + A + 1)⁻¹` for
`A = ![![2, -1], ![-1, 2]]` equals `(1/3 - 1/13) / 2 = 5 / 39`. -/
theorem tridiag2_poly_inv_apply :
    (Polynomial.aeval tridiag2Mat (Polynomial.X ^ 2 + Polynomial.X + (1 : Polynomial ℝ)))⁻¹ 0 1 =
      5 / 39 := by
  obtain ⟨_, hv_norm, hv_orth, heig⟩ := tridiag2_posDef
  have hw_norm : ∀ j, weightedDot (Fintype.card (Fin 2) : ℝ) (tridiag2Mode j)
      (tridiag2Mode j) = 1 := fun j ↦ by
    simpa only [meanDot_def] using hv_norm j
  have hw_orth : Pairwise (fun i j ↦
      weightedDot (Fintype.card (Fin 2) : ℝ) (tridiag2Mode i) (tridiag2Mode j) = 0) :=
    hv_orth
  have hP : ∀ j : Fin 2, (Polynomial.X ^ 2 + Polynomial.X + (1 : Polynomial ℝ)).eval
      (if j = 0 then (1 : ℝ) else 3) ≠ 0 := fun j ↦ by
    fin_cases j <;> norm_num
  rw [aeval_inv_apply_eq_sum (by positivity) hw_norm hw_orth heig hP 0 1]
  simp only [Fin.sum_univ_two, tridiag2Mode_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false,
    Fintype.card_fin]
  norm_num

/-- Concrete multiplicity-increase witness under polynomial evaluation: for `A = diagonal ![1, -1]`
and `P = X ^ 2`, eigenvalue `1` has algebraic multiplicity `1` in `A` and `P(1) = 1` has algebraic
multiplicity `2` in `P(A) = 1`. -/
theorem diag_sq_rootMultiplicity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
    let P : Polynomial ℝ := Polynomial.X ^ 2
    A.charpoly.rootMultiplicity 1 = 1 ∧
      (Polynomial.aeval A P).charpoly.rootMultiplicity (P.eval 1) = 2 := by
  intro A P
  have hAchar : A.charpoly = (Polynomial.X - 1) * (Polynomial.X + 1) := by
    have hdiag :
        A.charpoly = ∏ i : Fin 2, (Polynomial.X - Polynomial.C ((![1, -1] : Fin 2 → ℝ) i)) :=
      Matrix.charpoly_diagonal (![1, -1] : Fin 2 → ℝ)
    rw [hdiag, Fin.prod_univ_two]
    simp [sub_neg_eq_add]
  have hPA : Polynomial.aeval A P = 1 := by
    dsimp [A, P]
    rw [map_pow, Polynomial.aeval_X, diagonal_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hPAchar : (Polynomial.aeval A P).charpoly = (Polynomial.X - 1) ^ 2 := by
    rw [hPA, ← Matrix.diagonal_one, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp [pow_two]
  have hPeval : P.eval 1 = 1 := by simp [P]
  constructor
  · rw [hAchar, mul_comm]
    have hne : (Polynomial.X + (1 : Polynomial ℝ)) ≠ 0 := fun h0 ↦ by
      have := congr_arg (fun q : Polynomial ℝ ↦ q.eval 0) h0
      norm_num at this
    have hndvd : ¬ (Polynomial.X - Polynomial.C (1 : ℝ)) ∣ (Polynomial.X + 1) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      norm_num
    have h1 : (Polynomial.X + (1 : Polynomial ℝ)) * (Polynomial.X - 1) =
        (Polynomial.X + 1) * (Polynomial.X - Polynomial.C 1) ^ 1 := by simp
    rw [h1, Polynomial.rootMultiplicity_mul_X_sub_C_pow hne,
      Polynomial.rootMultiplicity_eq_zero (mt Polynomial.dvd_iff_isRoot.mpr hndvd), zero_add]
  · rw [hPAchar, hPeval]
    have h2 : (Polynomial.X - (1 : Polynomial ℝ)) ^ 2 =
        (1 : Polynomial ℝ) * (Polynomial.X - Polynomial.C 1) ^ 2 := by simp
    have hnot1 : ¬ Polynomial.IsRoot (1 : Polynomial ℝ) 1 := by simp
    rw [h2, Polynomial.rootMultiplicity_mul_X_sub_C_pow one_ne_zero,
      Polynomial.rootMultiplicity_eq_zero hnot1, zero_add]

end Witnesses

end Papers.arxiv_2511_19724

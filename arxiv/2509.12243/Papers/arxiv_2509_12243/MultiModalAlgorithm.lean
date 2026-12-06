module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Cutforth, Tiffany Fan, Tony Zahtila,
   Alireza Doostan, Eric Darve, "Bi-fidelity Interpolative Decomposition for Multimodal Data",
   arXiv:2509.12243 (v1), https://arxiv.org/abs/2509.12243. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12243.MultiModalBasisSelection

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import Papers.arxiv_2509_12243.LinearOperatorID
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Multi-Modal Bi-Fidelity ID: Ridge Regularization & Mode-Matched Resampling

This module formalizes under standard Lean axioms the regularized interpolation-weight computation
and mode-matched resampling stages of the stochastic multi-modal bi-fidelity interpolative
decomposition (ID) algorithm from Cutforth, Fan, Zahtila, Doostan, and Darve
(`arXiv:2509.12243v1`), building on the basis-selection, SAA, bootstrapping, and vertical-stacking
theory in `Papers.«arxiv-2509.12243».MultiModalBasisSelection`:

- **Tikhonov matrix ridge regression** (`sections/3-method.tex`, §3.3, Eq. (18) and `λ = 1`
  specialization): `ridgeMatrixObjective`, `ridgeInterpWeights`, exact quadratic excess identity,
  global uniqueness for `0 < lam` and `lam = 1`, and zero-damping limit `lam → 0⁺` recovering
  `leastSquaresInterpMatrix`.
- **Bayes MAP mode classification & mode-matched resampling** (`sections/A-appendix.tex`, App. C,
  Algorithms 2 and 3): `matchingSampleIndices` with existence of valid basis sample
  selections, Bayes MAP classifier `bayesModeLabel` (`bayesModeLabel_spec`), `resampleMatrix`,
  `resampledModeLabel`, `multiModalIDRealization`, `multiModalIDUnregRealization`, exact
  mode-matched recovery under a linear operator
  (`multiModalIDRealization_exact_of_mode_linear_op`), and a concrete non-degenerate `3 × 4`
  witness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_12243

open Filter
open scoped Matrix Matrix.Norms.Frobenius Topology

section TikhonovAndResampling

private lemma toEuclideanLin_col_sub_idApprox {mL n r : Type*} [Fintype r] [DecidableEq r]
    (L : Matrix mL n ℝ) (J : r → n) (C : Matrix r n ℝ) (j : n) :
    WithLp.toLp 2 (fun i : mL ↦ (idApprox L J C - L) i j) =
      (skeletonMatrix L J).toEuclideanLin (WithLp.toLp 2 (C.col j)) -
        WithLp.toLp 2 (L.col j) := by
  apply WithLp.ofLp_injective 2; ext i; rw [idApprox_def]
  simpa [Matrix.toLpLin_apply, Matrix.col_apply] using
    congrArg (· - L i j)
      (congrFun (Matrix.col_mul_eq_mulVec_col (M := skeletonMatrix L J) (N := C) (i := j)) i)

/-- Matrix Tikhonov ridge objective `‖L - idApprox L J C‖_F^2 + lam * ‖C‖_F^2` for regularized
interpolation weights `C : Matrix r n ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ridgeMatrixObjective {mL n r : Type*} [Fintype mL] [Fintype n]
  [Fintype r]
    (L : Matrix mL n ℝ) (J : r → n) (lam : ℝ) (C : Matrix r n ℝ) : ℝ :=
  ‖L - idApprox L J C‖ ^ 2 + lam * ‖C‖ ^ 2

/-- Definitional formula for `ridgeMatrixObjective`. -/
theorem ridgeMatrixObjective_def {mL n r : Type*} [Fintype mL] [Fintype n] [Fintype r]
    (L : Matrix mL n ℝ) (J : r → n) (lam : ℝ) (C : Matrix r n ℝ) :
    ridgeMatrixObjective L J lam C = ‖L - idApprox L J C‖ ^ 2 + lam * ‖C‖ ^ 2 := rfl

/-- At `lam = 0`, `ridgeMatrixObjective` reduces to `‖L - idApprox L J C‖_F^2`. -/
@[simp, grind =]
theorem ridgeMatrixObjective_zero_lam {mL n r : Type*} [Fintype mL] [Fintype n] [Fintype r]
    (L : Matrix mL n ℝ) (J : r → n) (C : Matrix r n ℝ) :
    ridgeMatrixObjective L J 0 C = ‖L - idApprox L J C‖ ^ 2 := by simp [ridgeMatrixObjective_def]

/-- Evaluating `ridgeMatrixObjective` at `C = 0` yields `‖L‖_F^2`. -/
@[simp, grind =]
theorem ridgeMatrixObjective_zero_right {mL n r : Type*} [Fintype mL] [Fintype n] [Fintype r]
    (L : Matrix mL n ℝ) (J : r → n) (lam : ℝ) :
    ridgeMatrixObjective L J lam 0 = ‖L‖ ^ 2 := by simp [ridgeMatrixObjective_def, idApprox_def]

/-- Columnwise decomposition of `ridgeMatrixObjective` into Euclidean vector Tikhonov objectives. -/
theorem ridgeMatrixObjective_eq_sum_col_tikhonovObjective {mL n r : Type*} [Fintype mL]
    [Fintype n] [Fintype r] [DecidableEq r] (L : Matrix mL n ℝ) (J : r → n) (lam : ℝ)
    (C : Matrix r n ℝ) :
    ridgeMatrixObjective L J lam C =
      ∑ j : n, (skeletonMatrix L J).tikhonovObjective
        (WithLp.toLp 2 (L.col j)) lam (WithLp.toLp 2 (C.col j)) := by
  rw [ridgeMatrixObjective_def, norm_sub_rev L, Matrix.frobenius_norm_sq_eq_sum_col_norm_sq,
    Matrix.frobenius_norm_sq_eq_sum_col_norm_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toEuclideanLin_col_sub_idApprox, Matrix.tikhonovObjective_def]
  rfl

/-- Tikhonov-regularized interpolation weight matrix `(skeletonMatrix L J).tikhonovMatrix lam * L`.
-/
@[expose, nolint defsWithUnderscore]
noncomputable def ridgeInterpWeights {mL n r : Type*} [Fintype mL] [Fintype r]
    [DecidableEq r] (L : Matrix mL n ℝ) (J : r → n) (lam : ℝ) : Matrix r n ℝ :=
  (skeletonMatrix L J).tikhonovMatrix lam * L

/-- Definitional formula for `ridgeInterpWeights`. -/
theorem ridgeInterpWeights_def {mL n r : Type*} [Fintype mL] [Fintype r] [DecidableEq r]
    (L : Matrix mL n ℝ) (J : r → n) (lam : ℝ) :
    ridgeInterpWeights L J lam = (skeletonMatrix L J).tikhonovMatrix lam * L := rfl

/-- Explicit damped normal-equation formula
`((skeletonMatrix L J)ᵀ * skeletonMatrix L J + lam • 1)⁻¹ * (skeletonMatrix L J)ᵀ * L`. -/
theorem ridgeInterpWeights_eq_inv_gram {mL n r : Type*} [Fintype mL] [Fintype r] [DecidableEq r]
    (L : Matrix mL n ℝ) (J : r → n) (lam : ℝ) :
    ridgeInterpWeights L J lam =
      ((skeletonMatrix L J)ᵀ * skeletonMatrix L J + lam • 1)⁻¹ * (skeletonMatrix L J)ᵀ * L := by
  simp [ridgeInterpWeights_def, Matrix.tikhonovMatrix_def,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- `ridgeInterpWeights` on the zero matrix is zero. -/
@[simp, grind =]
theorem ridgeInterpWeights_zero_left {mL n r : Type*} [Fintype mL] [Fintype r] [DecidableEq r]
    (J : r → n) (lam : ℝ) : ridgeInterpWeights (0 : Matrix mL n ℝ) J lam = 0 := by
  rw [ridgeInterpWeights_def, Matrix.mul_zero]

/-- Exact quadratic excess identity for matrix ridge regression when `0 < lam`. -/
theorem ridgeMatrixObjective_sub_ridgeInterpWeights {mL n r : Type*} [Fintype mL] [Fintype n]
    [Fintype r] [DecidableEq r] (L : Matrix mL n ℝ) (J : r → n) {lam : ℝ} (hlam : 0 < lam)
    (C : Matrix r n ℝ) :
    ridgeMatrixObjective L J lam C -
        ridgeMatrixObjective L J lam (ridgeInterpWeights L J lam) =
      ‖idApprox L J (C - ridgeInterpWeights L J lam)‖ ^ 2 +
        lam * ‖C - ridgeInterpWeights L J lam‖ ^ 2 := by
  classical
  set C_opt := ridgeInterpWeights L J lam
  have hcol_opt (j : n) :
      WithLp.toLp 2 (C_opt.col j) =
        ((skeletonMatrix L J).tikhonovMatrix lam).toEuclideanLin (WithLp.toLp 2 (L.col j)) := by
    apply WithLp.ofLp_injective 2
    simpa [C_opt, ridgeInterpWeights_def, Matrix.toLpLin_apply] using
      Matrix.col_mul_eq_mulVec_col (M := (skeletonMatrix L J).tikhonovMatrix lam) (N := L) (i := j)
  have hcol_diff (j : n) :
      WithLp.toLp 2 (fun i : mL ↦ idApprox L J (C - C_opt) i j) =
        (skeletonMatrix L J).toEuclideanLin
          (WithLp.toLp 2 (C.col j) - WithLp.toLp 2 (C_opt.col j)) := by
    apply WithLp.ofLp_injective 2
    rw [idApprox_def]
    change (skeletonMatrix L J * (C - C_opt)).col j =
      skeletonMatrix L J *ᵥ (C.col j - C_opt.col j)
    rw [Matrix.col_mul_eq_mulVec_col]
    rfl
  rw [ridgeMatrixObjective_eq_sum_col_tikhonovObjective L J lam C,
    ridgeMatrixObjective_eq_sum_col_tikhonovObjective L J lam C_opt, ← Finset.sum_sub_distrib,
    Matrix.frobenius_norm_sq_eq_sum_col_norm_sq, Matrix.frobenius_norm_sq_eq_sum_col_norm_sq,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcol_opt j]
  have hex := Matrix.tikhonovObjective_sub_tikhonovMatrix (skeletonMatrix L J)
    (WithLp.toLp 2 (L.col j)) hlam (WithLp.toLp 2 (C.col j))
  dsimp only at hex
  rw [hex, hcol_diff j, hcol_opt j]
  rfl

/-- For `0 < lam`, `ridgeInterpWeights L J lam` is the unique global minimizer of
`ridgeMatrixObjective L J lam` over `Matrix r n ℝ`. -/
theorem isLeast_and_unique_ridgeMatrixObjective {mL n r : Type*} [Fintype mL] [Fintype n]
    [Fintype r] [DecidableEq r] (L : Matrix mL n ℝ) (J : r → n) {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (ridgeMatrixObjective L J lam))
        (ridgeMatrixObjective L J lam (ridgeInterpWeights L J lam)) ∧
      ∀ C : Matrix r n ℝ,
        ridgeMatrixObjective L J lam C =
          ridgeMatrixObjective L J lam (ridgeInterpWeights L J lam) ↔
          C = ridgeInterpWeights L J lam := by
  refine ⟨⟨⟨ridgeInterpWeights L J lam, rfl⟩, ?_⟩, fun C ↦ ?_⟩
  · rintro _ ⟨C, rfl⟩
    have hid := ridgeMatrixObjective_sub_ridgeInterpWeights L J hlam C
    have hnn : 0 ≤ ‖idApprox L J (C - ridgeInterpWeights L J lam)‖ ^ 2 +
        lam * ‖C - ridgeInterpWeights L J lam‖ ^ 2 := by positivity
    linarith
  · refine ⟨fun heq ↦ ?_, fun hC ↦ congrArg (ridgeMatrixObjective L J lam) hC⟩
    have hid := ridgeMatrixObjective_sub_ridgeInterpWeights L J hlam C
    rw [heq, sub_self] at hid
    have h1 : 0 ≤ ‖idApprox L J (C - ridgeInterpWeights L J lam)‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖C - ridgeInterpWeights L J lam‖ ^ 2 := sq_nonneg _
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))

/-- Experiment specialization (`sections/3-method.tex`, §3.3, `λ = 1`): `ridgeInterpWeights L J 1`
is the unique global minimizer of `ridgeMatrixObjective L J 1` over `Matrix r n ℝ`. -/
theorem isLeast_and_unique_ridgeMatrixObjective_one {mL n r : Type*} [Fintype mL] [Fintype n]
    [Fintype r] [DecidableEq r] (L : Matrix mL n ℝ) (J : r → n) :
    IsLeast (Set.range (ridgeMatrixObjective L J 1))
        (ridgeMatrixObjective L J 1 (ridgeInterpWeights L J 1)) ∧
      ∀ C : Matrix r n ℝ,
        ridgeMatrixObjective L J 1 C =
          ridgeMatrixObjective L J 1 (ridgeInterpWeights L J 1) ↔
          C = ridgeInterpWeights L J 1 :=
  isLeast_and_unique_ridgeMatrixObjective L J one_pos

/-- Zero-damping limit: as `lam → 0⁺`, `ridgeInterpWeights L J lam` converges to
`leastSquaresInterpMatrix L J`. -/
theorem tendsto_ridgeInterpWeights_zero {mL n r : Type*} [Fintype mL] [Fintype r]
    [DecidableEq r] (L : Matrix mL n ℝ) (J : r → n) :
    Tendsto (fun lam : ℝ ↦ ridgeInterpWeights L J lam)
      (𝓝[>] 0) (𝓝 (leastSquaresInterpMatrix L J)) := by
  have hcont : Continuous (fun M : Matrix r mL ℝ ↦ M * L) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_finsetSum Finset.univ fun k _ ↦
        Continuous.mul (by fun_prop : Continuous fun M : Matrix r mL ℝ ↦ M i k) continuous_const
  simp_rw [ridgeInterpWeights_def, leastSquaresInterpMatrix_def]
  exact (hcont.tendsto (skeletonMatrix L J).pinv).comp
    (Matrix.tendsto_tikhonovMatrix_nhdsWithin_zero (skeletonMatrix L J))

/-- Finite set of low-fidelity sample indices `i : Fin N_S` whose cluster label at column `j`
matches `target`. -/
@[expose, nolint defsWithUnderscore]
def matchingSampleIndices {N_S : ℕ} {n K : Type*} [DecidableEq K] (χL : Fin N_S → n → K)
    (j : n) (target : K) : Finset (Fin N_S) :=
  Finset.univ.filter fun i ↦ χL i j = target

/-- Definitional formula for `matchingSampleIndices`. -/
theorem matchingSampleIndices_def {N_S : ℕ} {n K : Type*} [DecidableEq K]
    (χL : Fin N_S → n → K) (j : n) (target : K) :
    matchingSampleIndices χL j target = Finset.univ.filter fun i ↦ χL i j = target := rfl

/-- Membership characterization for `matchingSampleIndices`. -/
@[simp, grind =]
theorem mem_matchingSampleIndices_iff {N_S : ℕ} {n K : Type*} [DecidableEq K]
    {χL : Fin N_S → n → K} {j : n} {target : K} {i : Fin N_S} :
    i ∈ matchingSampleIndices χL j target ↔ χL i j = target := by
  simp [matchingSampleIndices_def]

/-- `matchingSampleIndices χL j target` is nonempty iff some sample attains `target` at `j`. -/
theorem matchingSampleIndices_nonempty_iff {N_S : ℕ} {n K : Type*} [DecidableEq K]
    (χL : Fin N_S → n → K) (j : n) (target : K) :
    (matchingSampleIndices χL j target).Nonempty ↔ ∃ i : Fin N_S, χL i j = target := by
  simp [Finset.Nonempty]

/-- Whenever every basis column `J l` has at least one low-fidelity sample matching the
high-fidelity mode `χH l`, there exists a valid mode-matched sample selection `basisChoice`
with `basisChoice l ∈ matchingSampleIndices χL (J l) (χH l)` for all `l`, so
`resampledModeLabel_basis` and `resampleMatrix_basis_cluster_match` apply. -/
theorem exists_basisChoice_matchingSampleIndices {N_S : ℕ} {n r K : Type*} [DecidableEq K]
    (χL : Fin N_S → n → K) (J : r → n) (χH : r → K)
    (hne : ∀ l : r, (matchingSampleIndices χL (J l) (χH l)).Nonempty) :
    ∃ basisChoice : r → Fin N_S,
      ∀ l : r, basisChoice l ∈ matchingSampleIndices χL (J l) (χH l) :=
  ⟨fun l ↦ (hne l).choose, fun l ↦ (hne l).choose_spec⟩

/-- Bayes MAP cluster mode classifier `argmax_χ P(χ | v_H(ξ_j))` (Algorithm 2, Step 3),
selecting a mode in `K` that maximizes the posterior weight `post : K → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def bayesModeLabel {K : Type*} [Fintype K] [Nonempty K] (post : K → ℝ) : K :=
  (Finset.exists_max_image Finset.univ post Finset.univ_nonempty).choose

/-- Optimality of `bayesModeLabel`: every cluster mode `k : K` satisfies
`post k ≤ post (bayesModeLabel post)`. -/
theorem bayesModeLabel_spec {K : Type*} [Fintype K] [Nonempty K] (post : K → ℝ) (k : K) :
    post k ≤ post (bayesModeLabel post) :=
  (Finset.exists_max_image Finset.univ post Finset.univ_nonempty).choose_spec.2 k
    (Finset.mem_univ k)

/-- If `k₀ : K` strictly maximizes `post`, then `bayesModeLabel post = k₀`. -/
theorem bayesModeLabel_eq_of_strictMax {K : Type*} [Fintype K] [Nonempty K] (post : K → ℝ)
    {k₀ : K} (hmax : ∀ k : K, k ≠ k₀ → post k < post k₀) :
    bayesModeLabel post = k₀ := by
  by_contra hne
  exact absurd (bayesModeLabel_spec post k₀) (not_le.mpr (hmax _ hne))

/-- Resampled low-fidelity data matrix selecting sample `basisChoice l` on basis columns `j = J l`
and `nonBasisChoice j` on non-basis columns. -/
@[expose, nolint defsWithUnderscore]
noncomputable def resampleMatrix {N_S : ℕ} {mL n r : Type*} [Fintype r] [DecidableEq n]
    (J : r → n) (samples : Fin N_S → Matrix mL n ℝ) (basisChoice : r → Fin N_S)
    (nonBasisChoice : n → Fin N_S) : Matrix mL n ℝ :=
  Matrix.of fun i j ↦
    if h : ∃ l : r, J l = j then samples (basisChoice h.choose) i j
    else samples (nonBasisChoice j) i j

/-- Definitional formula for `resampleMatrix`. -/
theorem resampleMatrix_def {N_S : ℕ} {mL n r : Type*} [Fintype r] [DecidableEq n] (J : r → n)
    (samples : Fin N_S → Matrix mL n ℝ) (basisChoice : r → Fin N_S)
    (nonBasisChoice : n → Fin N_S) :
    resampleMatrix J samples basisChoice nonBasisChoice =
      Matrix.of fun i j ↦
        if h : ∃ l : r, J l = j then samples (basisChoice h.choose) i j
        else samples (nonBasisChoice j) i j := rfl

/-- Entrywise evaluation of `resampleMatrix`. -/
@[simp, grind =]
theorem resampleMatrix_apply {N_S : ℕ} {mL n r : Type*} [Fintype r] [DecidableEq n] (J : r → n)
    (samples : Fin N_S → Matrix mL n ℝ) (basisChoice : r → Fin N_S)
    (nonBasisChoice : n → Fin N_S) (i : mL) (j : n) :
    resampleMatrix J samples basisChoice nonBasisChoice i j =
      if h : ∃ l : r, J l = j then samples (basisChoice h.choose) i j
      else samples (nonBasisChoice j) i j := rfl

/-- When `J` is injective, column `J l` of `resampleMatrix` equals column `J l` of sample
`basisChoice l`. -/
theorem resampleMatrix_col_basis {N_S : ℕ} {mL n r : Type*} [Fintype r] [DecidableEq n]
    {J : r → n} (hJ : Function.Injective J) (samples : Fin N_S → Matrix mL n ℝ)
    (basisChoice : r → Fin N_S) (nonBasisChoice : n → Fin N_S) (l : r) :
    (resampleMatrix J samples basisChoice nonBasisChoice).col (J l) =
      (samples (basisChoice l)).col (J l) := by
  ext i
  rw [Matrix.col_apply, Matrix.col_apply, resampleMatrix_apply]
  split_ifs with hex
  · rw [hJ hex.choose_spec]
  · exact False.elim (hex ⟨l, rfl⟩)

/-- On every non-basis column `j` (`∀ l, J l ≠ j`), column `j` of `resampleMatrix` equals column
`j` of sample `nonBasisChoice j`. -/
@[simp, grind =]
theorem resampleMatrix_col_nonBasis {N_S : ℕ} {mL n r : Type*} [Fintype r] [DecidableEq n]
    {J : r → n} (samples : Fin N_S → Matrix mL n ℝ) (basisChoice : r → Fin N_S)
    (nonBasisChoice : n → Fin N_S) {j : n} (hj : ∀ l : r, J l ≠ j) :
    (resampleMatrix J samples basisChoice nonBasisChoice).col j =
      (samples (nonBasisChoice j)).col j := by
  ext i
  have hno : ¬ ∃ l : r, J l = j := fun ⟨l, hl⟩ ↦ hj l hl
  simp [hno]

/-- For injective `J`, `skeletonMatrix (resampleMatrix ...) J` collects the mode-selected columns
`(samples (basisChoice l)).col (J l)`. -/
theorem skeletonMatrix_resampleMatrix {N_S : ℕ} {mL n r : Type*} [Fintype r] [DecidableEq n]
    {J : r → n} (hJ : Function.Injective J) (samples : Fin N_S → Matrix mL n ℝ)
    (basisChoice : r → Fin N_S) (nonBasisChoice : n → Fin N_S) :
    skeletonMatrix (resampleMatrix J samples basisChoice nonBasisChoice) J =
      Matrix.of fun i l ↦ samples (basisChoice l) i (J l) := by
  ext i l
  simpa only [skeletonMatrix_apply, Matrix.of_apply, Matrix.col_apply] using
    congrFun (resampleMatrix_col_basis hJ samples basisChoice nonBasisChoice l) i

/-- Guaranteed basis cluster matching: when `J` is injective and `basisChoice l` belongs to
`matchingSampleIndices χL (J l) (χH l)`, every resampled basis column `J l` has cluster label
`χH l`. -/
theorem resampleMatrix_basis_cluster_match {N_S : ℕ} {mL n r K : Type*} [Fintype r]
    [DecidableEq n] [DecidableEq K] {J : r → n} (hJ : Function.Injective J)
    (samples : Fin N_S → Matrix mL n ℝ) (χL : Fin N_S → n → K) (χH : r → K)
    {basisChoice : r → Fin N_S} (nonBasisChoice : n → Fin N_S)
    (hmatch : ∀ l : r, basisChoice l ∈ matchingSampleIndices χL (J l) (χH l)) (l : r) :
    (resampleMatrix J samples basisChoice nonBasisChoice).col (J l) =
        (samples (basisChoice l)).col (J l) ∧
      χL (basisChoice l) (J l) = χH l :=
  ⟨resampleMatrix_col_basis hJ samples basisChoice nonBasisChoice l,
    mem_matchingSampleIndices_iff.mp (hmatch l)⟩

/-- Columnwise cluster label trace induced on `n` by `basisChoice` and `nonBasisChoice`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def resampledModeLabel {N_S : ℕ} {n r K : Type*} [Fintype r] [DecidableEq n]
    (J : r → n) (χL : Fin N_S → n → K) (basisChoice : r → Fin N_S)
    (nonBasisChoice : n → Fin N_S) (j : n) : K :=
  if h : ∃ l : r, J l = j then χL (basisChoice h.choose) j
  else χL (nonBasisChoice j) j

/-- Definitional formula for `resampledModeLabel`. -/
theorem resampledModeLabel_def {N_S : ℕ} {n r K : Type*} [Fintype r] [DecidableEq n]
    (J : r → n) (χL : Fin N_S → n → K) (basisChoice : r → Fin N_S)
    (nonBasisChoice : n → Fin N_S) (j : n) :
    resampledModeLabel J χL basisChoice nonBasisChoice j =
      if h : ∃ l : r, J l = j then χL (basisChoice h.choose) j
      else χL (nonBasisChoice j) j := rfl

/-- When `J` is injective and `basisChoice l ∈ matchingSampleIndices χL (J l) (χH l)`,
`resampledModeLabel` equals `χH l` at basis index `J l`. -/
theorem resampledModeLabel_basis {N_S : ℕ} {n r K : Type*} [Fintype r] [DecidableEq n]
    [DecidableEq K] {J : r → n} (hJ : Function.Injective J) (χL : Fin N_S → n → K) (χH : r → K)
    {basisChoice : r → Fin N_S} (nonBasisChoice : n → Fin N_S)
    (hmatch : ∀ l : r, basisChoice l ∈ matchingSampleIndices χL (J l) (χH l)) (l : r) :
    resampledModeLabel J χL basisChoice nonBasisChoice (J l) = χH l := by
  rw [resampledModeLabel_def]
  split_ifs with hex
  · rw [hJ hex.choose_spec]
    exact mem_matchingSampleIndices_iff.mp (hmatch l)
  · exact False.elim (hex ⟨l, rfl⟩)

/-- On non-basis columns `j` (`∀ l, J l ≠ j`), `resampledModeLabel` equals
`χL (nonBasisChoice j) j`. -/
@[simp, grind =]
theorem resampledModeLabel_nonBasis {N_S : ℕ} {n r K : Type*} [Fintype r] [DecidableEq n]
    {J : r → n} (χL : Fin N_S → n → K) (basisChoice : r → Fin N_S)
    (nonBasisChoice : n → Fin N_S) {j : n} (hj : ∀ l : r, J l ≠ j) :
    resampledModeLabel J χL basisChoice nonBasisChoice j = χL (nonBasisChoice j) j := by
  have hno : ¬ ∃ l : r, J l = j := fun ⟨l, hl⟩ ↦ hj l hl
  simp [resampledModeLabel_def, hno]

/-- Tikhonov-regularized multi-modal ID realization synthesized from `H_r` and `resampleMatrix`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def multiModalIDRealization {N_S : ℕ} {mH mL n r : Type*} [Fintype mL]
    [Fintype r] [DecidableEq r] [DecidableEq n] (H_r : Matrix mH r ℝ) (J : r → n)
    (samples : Fin N_S → Matrix mL n ℝ) (basisChoice : r → Fin N_S)
    (nonBasisChoice : n → Fin N_S) (lam : ℝ) : Matrix mH n ℝ :=
  bifidelityApprox H_r
    (ridgeInterpWeights (resampleMatrix J samples basisChoice nonBasisChoice) J lam)

/-- Definitional formula for `multiModalIDRealization`. -/
theorem multiModalIDRealization_def {N_S : ℕ} {mH mL n r : Type*} [Fintype mL] [Fintype r]
    [DecidableEq r] [DecidableEq n] (H_r : Matrix mH r ℝ) (J : r → n)
    (samples : Fin N_S → Matrix mL n ℝ) (basisChoice : r → Fin N_S)
    (nonBasisChoice : n → Fin N_S) (lam : ℝ) :
    multiModalIDRealization H_r J samples basisChoice nonBasisChoice lam =
      bifidelityApprox H_r
        (ridgeInterpWeights (resampleMatrix J samples basisChoice nonBasisChoice) J lam) := rfl

/-- Zero-damping multi-modal ID realization synthesized via `leastSquaresInterpMatrix` on
`resampleMatrix`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def multiModalIDUnregRealization {N_S : ℕ} {mH mL n r : Type*}
    [Fintype mL] [Fintype r] [DecidableEq n] (H_r : Matrix mH r ℝ) (J : r → n)
    (samples : Fin N_S → Matrix mL n ℝ) (basisChoice : r → Fin N_S)
    (nonBasisChoice : n → Fin N_S) : Matrix mH n ℝ :=
  bifidelityApprox H_r
    (leastSquaresInterpMatrix (resampleMatrix J samples basisChoice nonBasisChoice) J)

/-- Definitional formula for `multiModalIDUnregRealization`. -/
theorem multiModalIDUnregRealization_def {N_S : ℕ} {mH mL n r : Type*} [Fintype mL]
    [Fintype r] [DecidableEq n] (H_r : Matrix mH r ℝ) (J : r → n)
    (samples : Fin N_S → Matrix mL n ℝ) (basisChoice : r → Fin N_S)
    (nonBasisChoice : n → Fin N_S) :
    multiModalIDUnregRealization H_r J samples basisChoice nonBasisChoice =
      bifidelityApprox H_r
        (leastSquaresInterpMatrix (resampleMatrix J samples basisChoice nonBasisChoice) J) := rfl

/-- As `lam → 0⁺`, `multiModalIDRealization` converges to `multiModalIDUnregRealization`. -/
theorem tendsto_multiModalIDRealization_zero {N_S : ℕ} {mH mL n r : Type*} [Fintype mL]
    [Fintype r] [DecidableEq r] [DecidableEq n] (H_r : Matrix mH r ℝ) (J : r → n)
    (samples : Fin N_S → Matrix mL n ℝ) (basisChoice : r → Fin N_S)
    (nonBasisChoice : n → Fin N_S) :
    Tendsto (fun lam : ℝ ↦ multiModalIDRealization H_r J samples basisChoice nonBasisChoice lam)
      (𝓝[>] 0) (𝓝 (multiModalIDUnregRealization H_r J samples basisChoice nonBasisChoice)) := by
  have hcont : Continuous (fun C : Matrix r n ℝ ↦ bifidelityApprox H_r C) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous (fun C : Matrix r n ℝ ↦ ∑ l : r, H_r i l * C l j)
    exact continuous_finsetSum _ fun l _ ↦
      continuous_const.mul ((continuous_apply j).comp (continuous_apply l))
  simp_rw [multiModalIDRealization_def, multiModalIDUnregRealization_def]
  exact (hcont.tendsto _).comp
    (tendsto_ridgeInterpWeights_zero (resampleMatrix J samples basisChoice nonBasisChoice) J)

/-- Exact mode-matched multi-modal ID recovery: when low-fidelity columns satisfy
`(samples i).col j = T *ᵥ vH_mode (pts j) (χL i j)`, high-fidelity basis columns satisfy
`H_r.col l = vH_mode (pts (J l)) (χH l)`, `basisChoice` selects matching cluster labels on `J`,
and the resampled latent high-fidelity matrix `H_tilde` has rank `r` with a full-column-rank
low-fidelity skeleton, `multiModalIDUnregRealization` recovers `H_tilde` without error. -/
theorem multiModalIDRealization_exact_of_mode_linear_op {N_S r : ℕ} {Ξ K mH mL n : Type*}
    [Fintype mH] [Fintype mL] [Fintype n] [DecidableEq n] [DecidableEq K]
    (T : Matrix mL mH ℝ) (vH_mode : Ξ → K → mH → ℝ) (pts : n → Ξ)
    (χL : Fin N_S → n → K) (χH : Fin r → K) (samples : Fin N_S → Matrix mL n ℝ)
    (H_r : Matrix mH (Fin r) ℝ) {J : Fin r → n} (hJ : Function.Injective J)
    {basisChoice : Fin r → Fin N_S} (nonBasisChoice : n → Fin N_S)
    (hL_op : ∀ (i : Fin N_S) (j : n), (samples i).col j = T *ᵥ vH_mode (pts j) (χL i j))
    (hHr : ∀ l : Fin r, H_r.col l = vH_mode (pts (J l)) (χH l))
    (hmatch : ∀ l : Fin r, basisChoice l ∈ matchingSampleIndices χL (J l) (χH l))
    (hRank : (Matrix.of fun k j ↦
      vH_mode (pts j) (resampledModeLabel J χL basisChoice nonBasisChoice j) k).rank = r)
    (hSkelL : (skeletonMatrix (resampleMatrix J samples basisChoice nonBasisChoice) J).rank = r) :
    multiModalIDUnregRealization H_r J samples basisChoice nonBasisChoice =
      Matrix.of fun k j ↦
        vH_mode (pts j) (resampledModeLabel J χL basisChoice nonBasisChoice j) k := by
  let H_tilde : Matrix mH n ℝ :=
    Matrix.of fun k j ↦ vH_mode (pts j) (resampledModeLabel J χL basisChoice nonBasisChoice j) k
  let L_tilde : Matrix mL n ℝ := resampleMatrix J samples basisChoice nonBasisChoice
  have hH_col (j : n) :
      H_tilde.col j = vH_mode (pts j) (resampledModeLabel J χL basisChoice nonBasisChoice j) := rfl
  have hL_eq : L_tilde = T * H_tilde := by
    ext i j
    have hmul : (T * H_tilde) i j = (T *ᵥ H_tilde.col j) i :=
      congrFun (Matrix.col_mul_eq_mulVec_col (M := T) (N := H_tilde) (i := j)) i
    rw [hmul, hH_col j]
    dsimp only [L_tilde]
    rw [resampleMatrix_apply, resampledModeLabel_def]
    split_ifs with hex
    · exact congrFun (hL_op (basisChoice hex.choose) j) i
    · exact congrFun (hL_op (nonBasisChoice j) j) i
  have hSkelH_eq : skeletonMatrix H_tilde J = H_r := by
    ext k l
    have h1 := resampledModeLabel_basis hJ χL χH nonBasisChoice hmatch l
    have h2 := congrFun (hHr l) k
    simpa [H_tilde, skeletonMatrix_apply, h1, Matrix.col_apply] using h2.symm
  rw [multiModalIDUnregRealization_def, leastSquaresInterpMatrix_def, ← hSkelH_eq]
  exact bifidelityApprox_pinv_eq_of_linear_op_full_col_rank hL_eq hRank hSkelL

private lemma frobenius_sq_eq_sum_entries {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : ‖M‖ ^ 2 = ∑ i : α, ∑ j : β, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Concrete non-degenerate `3 × 4` rank-`2` witness for exact mode-matched multi-modal ID
recovery, Bayes MAP classification, non-trivial cross-sample mode resampling, and unique `λ = 1`
Tikhonov ridge minimization. -/
theorem exists_multiModalID_exact_mode_matched_witness_fin_four :
    ∃ (T : Matrix (Fin 3) (Fin 3) ℝ) (vH_mode : Fin 4 → Fin 2 → Fin 3 → ℝ)
      (pts : Fin 4 → Fin 4) (χL : Fin 2 → Fin 4 → Fin 2) (χH : Fin 2 → Fin 2)
      (post : Fin 2 → Fin 2 → ℝ) (samples : Fin 2 → Matrix (Fin 3) (Fin 4) ℝ)
      (H_r : Matrix (Fin 3) (Fin 2) ℝ) (J : Fin 2 → Fin 4)
      (basisChoice : Fin 2 → Fin 2) (nonBasisChoice : Fin 4 → Fin 2),
      T ≠ 1 ∧ Function.Injective J ∧
        (∀ l : Fin 2, bayesModeLabel (post l) = χH l) ∧
        χL 0 (J 1) ≠ χH 1 ∧ χL 1 (J 0) ≠ χH 0 ∧
        (∀ l : Fin 2, basisChoice l ∈ matchingSampleIndices χL (J l) (χH l)) ∧
        (∀ (i : Fin 2) (j : Fin 4), (samples i).col j = T *ᵥ vH_mode (pts j) (χL i j)) ∧
        (∀ l : Fin 2, H_r.col l = vH_mode (pts (J l)) (χH l)) ∧
        (Matrix.of fun k j ↦
          vH_mode (pts j) (resampledModeLabel J χL basisChoice nonBasisChoice j) k).rank = 2 ∧
        (skeletonMatrix (resampleMatrix J samples basisChoice nonBasisChoice) J).rank = 2 ∧
        multiModalIDUnregRealization H_r J samples basisChoice nonBasisChoice =
          (Matrix.of fun k j ↦
            vH_mode (pts j) (resampledModeLabel J χL basisChoice nonBasisChoice j) k) ∧
        ridgeInterpWeights (resampleMatrix J samples basisChoice nonBasisChoice) J 1 ≠ 0 ∧
        IsLeast
          (Set.range
            (ridgeMatrixObjective (resampleMatrix J samples basisChoice nonBasisChoice) J 1))
          (ridgeMatrixObjective (resampleMatrix J samples basisChoice nonBasisChoice) J 1
            (ridgeInterpWeights (resampleMatrix J samples basisChoice nonBasisChoice) J 1)) ∧
        ∀ C : Matrix (Fin 2) (Fin 4) ℝ,
          ridgeMatrixObjective (resampleMatrix J samples basisChoice nonBasisChoice) J 1 C =
            ridgeMatrixObjective (resampleMatrix J samples basisChoice nonBasisChoice) J 1
              (ridgeInterpWeights (resampleMatrix J samples basisChoice nonBasisChoice) J 1) ↔
            C = ridgeInterpWeights (resampleMatrix J samples basisChoice nonBasisChoice) J 1 := by
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(2 : ℝ), 3, 1]
  let vH_mode : Fin 4 → Fin 2 → Fin 3 → ℝ :=
    ![ ![ ![1, 0, 0], ![2, 0, 0] ],
       ![ ![1, 2, 0], ![0, 1, 0] ],
       ![ ![1, 1, 0], ![0, 2, 0] ],
       ![ ![2, 1, 0], ![1, 3, 0] ] ]
  let pts : Fin 4 → Fin 4 := id
  let χL : Fin 2 → Fin 4 → Fin 2 := ![ ![0, 0, 0, 1], ![1, 1, 1, 0] ]
  let χH : Fin 2 → Fin 2 := ![0, 1]
  let post : Fin 2 → Fin 2 → ℝ := ![ ![4 / 5, 1 / 5], ![3 / 10, 7 / 10] ]
  let J : Fin 2 → Fin 4 := Fin.castLE (by decide : 2 ≤ 4)
  let basisChoice : Fin 2 → Fin 2 := ![0, 1]
  let nonBasisChoice : Fin 4 → Fin 2 := fun _ ↦ 0
  let samples : Fin 2 → Matrix (Fin 3) (Fin 4) ℝ :=
    fun i ↦ Matrix.of fun k j ↦ (T *ᵥ vH_mode (pts j) (χL i j)) k
  let H_r : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun k l ↦ vH_mode (pts (J l)) (χH l) k
  have hT_ne_one : T ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [T] at h00
  have hJ : Function.Injective J := Fin.castLE_injective (by decide : 2 ≤ 4)
  have hbayes : ∀ l : Fin 2, bayesModeLabel (post l) = χH l := by
    intro l
    refine bayesModeLabel_eq_of_strictMax (post l) fun k hk ↦ ?_
    fin_cases l <;> fin_cases k <;> simp [post, χH] at hk ⊢ <;> norm_num
  have hmis0 : χL 0 (J 1) ≠ χH 1 := by simp [χL, J, χH]
  have hmis1 : χL 1 (J 0) ≠ χH 0 := by simp [χL, J, χH]
  have hmatch : ∀ l : Fin 2, basisChoice l ∈ matchingSampleIndices χL (J l) (χH l) := by
    intro l
    rw [mem_matchingSampleIndices_iff]
    fin_cases l <;> simp [basisChoice, χL, J, χH]
  have hL_op : ∀ (i : Fin 2) (j : Fin 4), (samples i).col j = T *ᵥ vH_mode (pts j) (χL i j) :=
    fun _ _ ↦ rfl
  have hHr : ∀ l : Fin 2, H_r.col l = vH_mode (pts (J l)) (χH l) := fun _ ↦ rfl
  have hlab0 : resampledModeLabel J χL basisChoice nonBasisChoice 0 = 0 := by
    simpa [J, χH] using resampledModeLabel_basis hJ χL χH nonBasisChoice hmatch 0
  have hlab1 : resampledModeLabel J χL basisChoice nonBasisChoice 1 = 1 := by
    simpa [J, χH] using resampledModeLabel_basis hJ χL χH nonBasisChoice hmatch 1
  have hlab2 : resampledModeLabel J χL basisChoice nonBasisChoice 2 = 0 := by
    have hno : ∀ l : Fin 2, J l ≠ 2 := fun l ↦ by fin_cases l <;> simp [J]
    simp [resampledModeLabel_nonBasis χL basisChoice nonBasisChoice hno, nonBasisChoice, χL]
  have hlab3 : resampledModeLabel J χL basisChoice nonBasisChoice 3 = 1 := by
    have hno : ∀ l : Fin 2, J l ≠ 3 := fun l ↦ by fin_cases l <;> simp [J]
    simp [resampledModeLabel_nonBasis χL basisChoice nonBasisChoice hno, nonBasisChoice, χL]
  let H_tilde : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of fun k j ↦ vH_mode (pts j) (resampledModeLabel J χL basisChoice nonBasisChoice j) k
  have hH_tilde_eq :
      H_tilde = Matrix.of ![![(1 : ℝ), 0, 1, 1], ![0, 1, 1, 3], ![0, 0, 0, 0]] := by
    ext k j
    fin_cases j
    · dsimp [H_tilde, pts]; rw [hlab0]; fin_cases k <;> simp [vH_mode]
    · dsimp [H_tilde, pts]; rw [hlab1]; fin_cases k <;> simp [vH_mode]
    · dsimp [H_tilde, pts]; rw [hlab2]; fin_cases k <;> simp [vH_mode]
    · dsimp [H_tilde, pts]; rw [hlab3]; fin_cases k <;> simp [vH_mode]
  have hH_fac : H_tilde = Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]] *
      Matrix.of ![![(1 : ℝ), 0, 1, 1], ![0, 1, 1, 3]] := by
    rw [hH_tilde_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hRank_le : H_tilde.rank ≤ 2 := (H_tilde.rank_le_iff_exists_eq_mul 2).mpr ⟨_, _, hH_fac⟩
  have hRank_ge : 2 ≤ H_tilde.rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    let embR : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide : 2 ≤ 3)
    let embC : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by decide : 2 ≤ 4)
    refine ⟨embR, embC, ?_⟩
    have hsub : H_tilde.submatrix embR embC = 1 := by
      rw [hH_tilde_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [embR, embC]
    rw [hsub, Matrix.det_one]
    exact one_ne_zero
  have hRank : H_tilde.rank = 2 := le_antisymm hRank_le hRank_ge
  let L_tilde : Matrix (Fin 3) (Fin 4) ℝ := resampleMatrix J samples basisChoice nonBasisChoice
  have hSkelL_eq :
      skeletonMatrix L_tilde J = Matrix.of ![![(2 : ℝ), 0], ![0, 3], ![0, 0]] := by
    rw [skeletonMatrix_resampleMatrix hJ]
    ext i l
    fin_cases l <;> fin_cases i <;>
      simp [samples, basisChoice, pts, J, χL, T, vH_mode, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hSkelL_le : (skeletonMatrix L_tilde J).rank ≤ 2 := by
    simpa using (skeletonMatrix L_tilde J).rank_le_card_width
  have hSkelL_ge : 2 ≤ (skeletonMatrix L_tilde J).rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    let embR : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide : 2 ≤ 3)
    refine ⟨embR, Function.Embedding.refl (Fin 2), ?_⟩
    have hsub :
        (skeletonMatrix L_tilde J).submatrix embR (Function.Embedding.refl (Fin 2)) =
          Matrix.diagonal ![(2 : ℝ), 3] := by
      rw [hSkelL_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [embR]
    rw [hsub, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hSkelL : (skeletonMatrix L_tilde J).rank = 2 := le_antisymm hSkelL_le hSkelL_ge
  have hExact :
      multiModalIDUnregRealization H_r J samples basisChoice nonBasisChoice = H_tilde :=
    multiModalIDRealization_exact_of_mode_linear_op T vH_mode pts χL χH samples H_r hJ
      nonBasisChoice hL_op hHr hmatch hRank hSkelL
  obtain ⟨hLeast, hUniq⟩ := isLeast_and_unique_ridgeMatrixObjective_one L_tilde J
  have hL_tilde_eq :
      L_tilde = Matrix.of ![![(2 : ℝ), 0, 2, 2], ![0, 3, 3, 9], ![0, 0, 0, 0]] := by
    ext i j
    fin_cases j <;> dsimp
    · have h0 : L_tilde i (J 0) = samples (basisChoice 0) i (J 0) :=
        congrFun (resampleMatrix_col_basis hJ samples basisChoice nonBasisChoice 0) i
      have h0' : L_tilde i 0 = samples (basisChoice 0) i 0 := h0
      rw [h0']
      fin_cases i <;>
        simp [samples, basisChoice, pts, χL, T, vH_mode, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
    · have h1 : L_tilde i (J 1) = samples (basisChoice 1) i (J 1) :=
        congrFun (resampleMatrix_col_basis hJ samples basisChoice nonBasisChoice 1) i
      have h1' : L_tilde i 1 = samples (basisChoice 1) i 1 := h1
      rw [h1']
      fin_cases i <;>
        simp [samples, basisChoice, pts, χL, T, vH_mode, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
    · have hno : ∀ l : Fin 2, J l ≠ 2 := fun l ↦ by fin_cases l <;> simp [J]
      have h2 : L_tilde i 2 = samples (nonBasisChoice 2) i 2 :=
        congrFun (resampleMatrix_col_nonBasis samples basisChoice nonBasisChoice hno) i
      rw [h2]
      fin_cases i <;>
        simp [samples, nonBasisChoice, pts, χL, T, vH_mode, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
    · have hno : ∀ l : Fin 2, J l ≠ 3 := fun l ↦ by fin_cases l <;> simp [J]
      have h3 : L_tilde i 3 = samples (nonBasisChoice 3) i 3 :=
        congrFun (resampleMatrix_col_nonBasis samples basisChoice nonBasisChoice hno) i
      rw [h3]
      fin_cases i <;>
        simp [samples, nonBasisChoice, pts, χL, T, vH_mode, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
      norm_num
  have hRidge_ne : ridgeInterpWeights L_tilde J 1 ≠ 0 := by
    intro hzero
    let C_test : Matrix (Fin 2) (Fin 4) ℝ :=
      Matrix.of ![![(1 / 2 : ℝ), 0, 0, 0], ![0, 0, 0, 0]]
    have hle : ridgeMatrixObjective L_tilde J 1 (ridgeInterpWeights L_tilde J 1) ≤
        ridgeMatrixObjective L_tilde J 1 C_test := hLeast.2 ⟨C_test, rfl⟩
    rw [hzero, ridgeMatrixObjective_zero_right] at hle
    have hnormL : ‖L_tilde‖ ^ 2 = 111 := by
      rw [frobenius_sq_eq_sum_entries, hL_tilde_eq]
      simp [Fin.sum_univ_three, Fin.sum_univ_four]
      norm_num
    have hres_eq : L_tilde - idApprox L_tilde J C_test =
        Matrix.of ![![(1 : ℝ), 0, 2, 2], ![0, 3, 3, 9], ![0, 0, 0, 0]] := by
      rw [idApprox_def, hSkelL_eq, hL_tilde_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [C_test]
      norm_num
    have hnormRes : ‖L_tilde - idApprox L_tilde J C_test‖ ^ 2 = 108 := by
      rw [frobenius_sq_eq_sum_entries, hres_eq]
      simp [Fin.sum_univ_three, Fin.sum_univ_four]
      norm_num
    have hnormC : ‖C_test‖ ^ 2 = 1 / 4 := by
      rw [frobenius_sq_eq_sum_entries]
      simp [C_test, Fin.sum_univ_two, Fin.sum_univ_four]
      norm_num
    rw [ridgeMatrixObjective_def, hnormL, hnormRes, hnormC] at hle
    linarith
  exact ⟨T, vH_mode, pts, χL, χH, post, samples, H_r, J, basisChoice, nonBasisChoice,
    hT_ne_one, hJ, hbayes, hmis0, hmis1, hmatch, hL_op, hHr, hRank, hSkelL, hExact,
    hRidge_ne, hLeast, hUniq⟩

end TikhonovAndResampling

end Papers.arxiv_2509_12243

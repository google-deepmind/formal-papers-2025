module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall Vyas, Disha Hegde, Jon Cockayne,
   "Randomised Postiterations for Calibrated BayesCG", arXiv:2504.04247 (v2),
   https://arxiv.org/abs/2504.04247. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04247.BayesCG
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef

/-!
# BayesCG Search Directions, Conjugate Gradient Recurrence, and Posterior Support

This module formalizes the BayesCG search directions under general and inverse priors, the
Conjugate Gradient (CG) three-term recurrence, the equivalence of inverse-prior BayesCG directions
and posterior means with CG directions and iterates, $A$-orthogonality and Krylov-subspace span of
the search directions, and the rank and null space of the inverse-prior posterior covariance.

## Main declarations

- `dirMatrixOfSeq`, `bayesDir`, `invPriorDir`, `bayesDir_inv_eq_invPriorDir`: BayesCG search
  directions under general and inverse priors and their agreement when $\Sigma_0 = A^{-1}$.
- `cgIterateSeq`, `cgResidualSeq`, `cgDirSeq`, `cgAlpha`, `cgBeta`, `cgStopIndex`, `cgAlgorithm`,
  `cgDirSeq_aOrtho`, `cgDirSeq_aNorm_pos`, `cgResidualSeq_ortho`, `cgResidualSeq_norm_sq_pos`,
  `cgResidualSeq_eq`, `span_cgDirSeq_eq_krylovSubspace`, `cgIterateSeq_eq_cgIterate`,
  `invPriorPosteriorMean_eq_cgIterateSeq`, `invPriorDir_eq_cgDirSeq`, `invPriorDir_aOrtho`,
  `span_invPriorDir_eq_krylovSubspace`, `cgAlgorithm_residual_lt`: Conjugate Gradient algorithm,
  $A$-orthogonality, Krylov span, and equivalence with inverse-prior BayesCG.
- `rank_invPriorPosteriorCov`, `ker_invPriorPosteriorCov`,
  `exists_ker_invPriorPosteriorCov_ne_krylovSubspace`: rank $d - m$ and exact null space
  $A K_m(A, r_0)$ of the inverse-prior posterior covariance, together with a concrete counterexample
  showing that the null space differs from $K_m(A, r_0)$.

## Source correspondence

- `randomised_postiterations.tex`, Section `\label{sec:bayescg}`:
  - Definitions `\label{def:directions}` and `\label{def:directions_invprior}`: `dirMatrixOfSeq`,
    `bayesDir`, `invPriorDir`, `bayesDir_inv_eq_invPriorDir`.
  - Algorithm `\label{alg:cg}` and Theorem `\label{thm:direction_properties}`: `cgIterateSeq`,
    `cgResidualSeq`, `cgDirSeq`, `cgAlpha`, `cgBeta`, `cgStopIndex`, `cgAlgorithm`,
    `cgDirSeq_aOrtho`, `cgDirSeq_aNorm_pos`, `cgResidualSeq_ortho`, `cgResidualSeq_norm_sq_pos`,
    `cgResidualSeq_eq`, `span_cgDirSeq_eq_krylovSubspace`, `cgIterateSeq_eq_cgIterate`,
    `invPriorPosteriorMean_eq_cgIterateSeq`, `invPriorDir_eq_cgDirSeq`, `invPriorDir_aOrtho`,
    `span_invPriorDir_eq_krylovSubspace`, `cgAlgorithm_residual_lt`.
  - Theorem `\label{thm:posterior_support}`: `rank_invPriorPosteriorCov`,
    `ker_invPriorPosteriorCov`, `exists_ker_invPriorPosteriorCov_ne_krylovSubspace`.

## Formalization notes

- In Theorem 2.5 (`thm:posterior_support`) of `arXiv:2504.04247v2`, the null space of the
  inverse-prior posterior covariance $\Sigma_m = A^{-1} - S_m (S_m^\top A S_m)^{-1} S_m^\top$ is
  stated as $K_m(A, r_0)$. Because $\Sigma_m A S_m = S_m - S_m = 0$ and $A$ is invertible, the exact
  null space is $A K_m(A, r_0)$ (`ker_invPriorPosteriorCov`), which differs from $K_m(A, r_0)$
  whenever $K_m(A, r_0)$ is not $A$-invariant, as witnessed by
  `exists_ker_invPriorPosteriorCov_ne_krylovSubspace`.
-/

public section

open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2504_04247

/-! ### Local Matrix and Inner-Product Helpers -/

private lemma toEuclideanLin_mul {d m n : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma toEuclideanLin_mul_apply {d m n : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  DFunLike.congr_fun (toEuclideanLin_mul A B) x

private lemma inv_toEuclideanLin_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ (Fin d)) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧ A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul A hdet, Matrix.toLpLin_one, LinearMap.id_apply],
    by simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv A hdet, Matrix.toLpLin_one, LinearMap.id_apply]⟩

private lemma inner_symm_toEuclideanLin {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]

private lemma posDef_inner_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < ⟪v, A.toEuclideanLin v⟫_ℝ := by
  have hne : A.energyNorm v ≠ 0 := (Matrix.energyNorm_eq_zero_iff hA).not.mpr hv
  have hsq : 0 < A.energyNorm v ^ 2 := sq_pos_of_ne_zero hne
  have hnn : 0 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm] using hA.posSemidef.dotProduct_mulVec_nonneg v.ofLp
  simpa [Matrix.energyNorm_def, Real.sq_sqrt hnn] using hsq

/-! ### BayesCG Search Directions and Conjugate Gradient Recurrence -/

/-- The $d \times m$ matrix whose columns are the first $m$ vectors of a sequence
$s : \mathbb{N} \to \mathbb{R}^d$. -/
def dirMatrixOfSeq {d : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i (j : Fin m) ↦ (s j.1).ofLp i

/-- Definitional expansion of `dirMatrixOfSeq`. -/
theorem dirMatrixOfSeq_def {d : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    dirMatrixOfSeq s m = Matrix.of fun i (j : Fin m) ↦ (s j.1).ofLp i := by rfl

/-- Entry formula for `dirMatrixOfSeq`. -/
@[simp, grind =]
theorem dirMatrixOfSeq_apply {d : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ)
    (i : Fin d) (j : Fin m) : dirMatrixOfSeq s m i j = (s j.1) i := by rfl

private lemma dirMatrixOfSeq_congr {d : ℕ} {s₁ s₂ : ℕ → EuclideanSpace ℝ (Fin d)} {m : ℕ}
    (h : ∀ j < m, s₁ j = s₂ j) : dirMatrixOfSeq s₁ m = dirMatrixOfSeq s₂ m := by
  ext i j; simp [h j.1 j.isLt]

/-- Action of `dirMatrixOfSeq s m` on a coordinate vector $y \in \mathbb{R}^m$. -/
theorem dirMatrixOfSeq_toEuclideanLin_apply {d m : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) :
    (dirMatrixOfSeq s m).toEuclideanLin y = ∑ j : Fin m, y j • s j.1 := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Action of `(dirMatrixOfSeq s m)ᵀ` on $x \in \mathbb{R}^d$ in coordinate $j$. -/
theorem dirMatrixOfSeq_transpose_toEuclideanLin_apply {d m : ℕ}
    (s : ℕ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    ((dirMatrixOfSeq s m)ᵀ.toEuclideanLin x) j = ⟪s j.1, x⟫_ℝ := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, mul_comm]

private lemma range_dirMatrixOfSeq {d m : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin d)) :
    LinearMap.range (dirMatrixOfSeq s m).toEuclideanLin =
      Submodule.span ℝ (Set.range fun j : Fin m ↦ s j.1) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    rw [dirMatrixOfSeq_toEuclideanLin_apply]
    exact Submodule.sum_mem _ fun j _hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨EuclideanSpace.single j 1, by rw [dirMatrixOfSeq_toEuclideanLin_apply]; simp⟩

/-- Entry $(i, j)$ of $(S_m^\top A S_m)$ for $S_m = \mathrm{dirMatrixOfSeq}(s, m)$. -/
theorem dirMatrixOfSeq_transpose_mul_mul {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d)) (i j : Fin m) :
    ((dirMatrixOfSeq s m)ᵀ * A * dirMatrixOfSeq s m) i j =
      ⟪s i.1, A.toEuclideanLin (s j.1)⟫_ℝ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dirMatrixOfSeq_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _hp ↦ Finset.sum_congr rfl fun q _hq ↦ by ring

private lemma span_range_fin_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℕ → E) (m : ℕ) :
    Submodule.span ℝ (Set.range fun j : Fin (m + 1) ↦ f j.1) =
      Submodule.span ℝ (Set.range fun j : Fin m ↦ f j.1) ⊔ (ℝ ∙ f m) := by
  have h : (Set.range fun j : Fin (m + 1) ↦ f j.1) =
      insert (f m) (Set.range fun j : Fin m ↦ f j.1) := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j.1 < m
      · exact Or.inr ⟨⟨j.1, hj⟩, rfl⟩
      · have hjm : j.1 = m := by omega
        exact Or.inl (by rw [hjm])
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨Fin.last m, rfl⟩
      · exact ⟨i.castSucc, rfl⟩
  rw [h, Submodule.span_insert, sup_comm]

private lemma natRec_prefix_castLE {α : Type*} (a₀ : α)
    (step : ∀ k : ℕ, (Fin (k + 1) → α) → α) :
    ∀ {m k : ℕ} (h : m ≤ k) (j : Fin (m + 1)),
      (Nat.rec (motive := fun n ↦ Fin (n + 1) → α) (fun _ ↦ a₀)
          (fun n prev ↦ Fin.snoc (α := fun _ ↦ α) prev (step n prev)) k)
        (Fin.castLE (Nat.succ_le_succ h) j) =
      (Nat.rec (motive := fun n ↦ Fin (n + 1) → α) (fun _ ↦ a₀)
          (fun n prev ↦ Fin.snoc (α := fun _ ↦ α) prev (step n prev)) m) j
  | m, 0, h, j => by
    obtain rfl : m = 0 := Nat.le_zero.mp h
    have hj : Fin.castLE (Nat.succ_le_succ h) j = j := Fin.ext rfl
    rw [hj]
  | m, k + 1, h, j => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · have hj : Fin.castLE (Nat.succ_le_succ h) j = j := Fin.ext rfl
      rw [hj]
    · have hm : m ≤ k := Nat.lt_succ_iff.mp hlt
      have hj : Fin.castLE (Nat.succ_le_succ h) j =
          (Fin.castLE (Nat.succ_le_succ hm) j).castSucc := Fin.ext rfl
      rw [hj]
      change Fin.snoc (α := fun _ ↦ α) _ _ (Fin.castLE (Nat.succ_le_succ hm) j).castSucc = _
      rw [Fin.snoc_castSucc]
      exact natRec_prefix_castLE a₀ step hm j

private lemma natRec_prefix_succ {α : Type*} (a₀ : α)
    (step : ∀ k : ℕ, (Fin (k + 1) → α) → α) (k : ℕ) :
    (Nat.rec (motive := fun n ↦ Fin (n + 1) → α) (fun _ ↦ a₀)
        (fun n prev ↦ Fin.snoc (α := fun _ ↦ α) prev (step n prev)) (k + 1))
      ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ =
    step k (fun j : Fin (k + 1) ↦
      (Nat.rec (motive := fun n ↦ Fin (n + 1) → α) (fun _ ↦ a₀)
          (fun n prev ↦ Fin.snoc (α := fun _ ↦ α) prev (step n prev)) j.1)
        ⟨j.1, Nat.lt_succ_self j.1⟩) := by
  let F : ∀ n : ℕ, Fin (n + 1) → α := Nat.rec (motive := fun n ↦ Fin (n + 1) → α)
    (fun _ ↦ a₀) (fun n prev ↦ Fin.snoc (α := fun _ ↦ α) prev (step n prev))
  have hfun : F k = fun j : Fin (k + 1) ↦ F j.1 ⟨j.1, Nat.lt_succ_self j.1⟩ := by
    funext j
    have hm : j.1 ≤ k := Nat.lt_succ_iff.mp j.isLt
    have hj : j = Fin.castLE (Nat.succ_le_succ hm) ⟨j.1, Nat.lt_succ_self j.1⟩ := Fin.ext rfl
    conv_lhs => rw [hj]
    exact natRec_prefix_castLE a₀ step hm ⟨j.1, Nat.lt_succ_self j.1⟩
  have hlast : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
  change Fin.snoc (α := fun _ ↦ α) (F k) (step k (F k))
    ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = _
  rw [hlast, Fin.snoc_last, hfun]

/-- The general BayesCG search directions $s_0, s_1, \dots$ under prior
$\mathcal{N}(x_0, \Sigma_0)$, indexed from `0` (so `bayesDir A b x₀ Sigma₀ k` corresponds to
$s_{k+1}$ in 1-indexed paper notation). -/
noncomputable def bayesDir {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (Sigma₀ : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (Nat.rec (motive := fun n ↦ Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (fun _ ↦ b - A.toEuclideanLin x₀)
    (fun n prev ↦
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) prev
        ((b - A.toEuclideanLin (bayesPosteriorMean A b x₀ Sigma₀
            (Matrix.of fun i (j : Fin (n + 1)) ↦ (prev j).ofLp i))) -
          (⟪prev ⟨n, Nat.lt_succ_self n⟩, (A * Sigma₀ * Aᵀ).toEuclideanLin
              (b - A.toEuclideanLin (bayesPosteriorMean A b x₀ Sigma₀
                (Matrix.of fun i (j : Fin (n + 1)) ↦ (prev j).ofLp i)))⟫_ℝ /
            ⟪prev ⟨n, Nat.lt_succ_self n⟩,
              (A * Sigma₀ * Aᵀ).toEuclideanLin (prev ⟨n, Nat.lt_succ_self n⟩)⟫_ℝ) •
            prev ⟨n, Nat.lt_succ_self n⟩))
    k) ⟨k, Nat.lt_succ_self k⟩

/-- The initial BayesCG direction equals the initial residual $b - A x_0$. -/
@[simp, grind =]
theorem bayesDir_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (Sigma₀ : Matrix (Fin d) (Fin d) ℝ) :
    bayesDir A b x₀ Sigma₀ 0 = b - A.toEuclideanLin x₀ := by rfl

/-- Recurrence relation for the BayesCG directions `bayesDir`. -/
@[simp, grind =]
theorem bayesDir_succ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (Sigma₀ : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    bayesDir A b x₀ Sigma₀ (k + 1) =
      (b - A.toEuclideanLin
          (bayesPosteriorMean A b x₀ Sigma₀ (dirMatrixOfSeq (bayesDir A b x₀ Sigma₀) (k + 1)))) -
        (⟪bayesDir A b x₀ Sigma₀ k, (A * Sigma₀ * Aᵀ).toEuclideanLin
            (b - A.toEuclideanLin (bayesPosteriorMean A b x₀ Sigma₀
              (dirMatrixOfSeq (bayesDir A b x₀ Sigma₀) (k + 1))))⟫_ℝ /
          ⟪bayesDir A b x₀ Sigma₀ k,
            (A * Sigma₀ * Aᵀ).toEuclideanLin (bayesDir A b x₀ Sigma₀ k)⟫_ℝ) •
          bayesDir A b x₀ Sigma₀ k :=
  natRec_prefix_succ (b - A.toEuclideanLin x₀)
    (fun n prev ↦
      (b - A.toEuclideanLin (bayesPosteriorMean A b x₀ Sigma₀
          (Matrix.of fun i (j : Fin (n + 1)) ↦ (prev j).ofLp i))) -
        (⟪prev ⟨n, Nat.lt_succ_self n⟩, (A * Sigma₀ * Aᵀ).toEuclideanLin
            (b - A.toEuclideanLin (bayesPosteriorMean A b x₀ Sigma₀
              (Matrix.of fun i (j : Fin (n + 1)) ↦ (prev j).ofLp i)))⟫_ℝ /
          ⟪prev ⟨n, Nat.lt_succ_self n⟩,
            (A * Sigma₀ * Aᵀ).toEuclideanLin (prev ⟨n, Nat.lt_succ_self n⟩)⟫_ℝ) •
          prev ⟨n, Nat.lt_succ_self n⟩) k

/-- The BayesCG search directions under the inverse prior $\Sigma_0 = A^{-1}$, indexed from `0`. -/
noncomputable def invPriorDir {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (Nat.rec (motive := fun n ↦ Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (fun _ ↦ b - A.toEuclideanLin x₀)
    (fun n prev ↦
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) prev
        ((b - A.toEuclideanLin (invPriorPosteriorMean A b x₀
            (Matrix.of fun i (j : Fin (n + 1)) ↦ (prev j).ofLp i))) -
          (⟪prev ⟨n, Nat.lt_succ_self n⟩, A.toEuclideanLin
              (b - A.toEuclideanLin (invPriorPosteriorMean A b x₀
                (Matrix.of fun i (j : Fin (n + 1)) ↦ (prev j).ofLp i)))⟫_ℝ /
            ⟪prev ⟨n, Nat.lt_succ_self n⟩,
              A.toEuclideanLin (prev ⟨n, Nat.lt_succ_self n⟩)⟫_ℝ) •
            prev ⟨n, Nat.lt_succ_self n⟩))
    k) ⟨k, Nat.lt_succ_self k⟩

/-- The initial inverse-prior BayesCG direction equals the initial residual $b - A x_0$. -/
@[simp, grind =]
theorem invPriorDir_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b x₀ : EuclideanSpace ℝ (Fin d)) :
    invPriorDir A b x₀ 0 = b - A.toEuclideanLin x₀ := by rfl

/-- Recurrence relation for the inverse-prior BayesCG directions `invPriorDir`. -/
@[simp, grind =]
theorem invPriorDir_succ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    invPriorDir A b x₀ (k + 1) =
      (b - A.toEuclideanLin
          (invPriorPosteriorMean A b x₀ (dirMatrixOfSeq (invPriorDir A b x₀) (k + 1)))) -
        (⟪invPriorDir A b x₀ k, A.toEuclideanLin
            (b - A.toEuclideanLin (invPriorPosteriorMean A b x₀
              (dirMatrixOfSeq (invPriorDir A b x₀) (k + 1))))⟫_ℝ /
          ⟪invPriorDir A b x₀ k, A.toEuclideanLin (invPriorDir A b x₀ k)⟫_ℝ) •
          invPriorDir A b x₀ k :=
  natRec_prefix_succ (b - A.toEuclideanLin x₀)
    (fun n prev ↦
      (b - A.toEuclideanLin (invPriorPosteriorMean A b x₀
          (Matrix.of fun i (j : Fin (n + 1)) ↦ (prev j).ofLp i))) -
        (⟪prev ⟨n, Nat.lt_succ_self n⟩, A.toEuclideanLin
            (b - A.toEuclideanLin (invPriorPosteriorMean A b x₀
              (Matrix.of fun i (j : Fin (n + 1)) ↦ (prev j).ofLp i)))⟫_ℝ /
          ⟪prev ⟨n, Nat.lt_succ_self n⟩,
            A.toEuclideanLin (prev ⟨n, Nat.lt_succ_self n⟩)⟫_ℝ) •
          prev ⟨n, Nat.lt_succ_self n⟩) k

/-- When $A$ is positive definite, `bayesDir` with prior covariance $\Sigma_0 = A^{-1}$ coincides
with `invPriorDir`. -/
theorem bayesDir_inv_eq_invPriorDir {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    bayesDir A b x₀ A⁻¹ k = invPriorDir A b x₀ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hS : dirMatrixOfSeq (bayesDir A b x₀ A⁻¹) (m + 1) =
          dirMatrixOfSeq (invPriorDir A b x₀) (m + 1) :=
        dirMatrixOfSeq_congr fun j hj ↦ ih j hj
      have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
      have hAT : Aᵀ = A := hA.isHermitian.eq
      have hASA : A * A⁻¹ * Aᵀ = A := by rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_mul, hAT]
      rw [bayesDir_succ, invPriorDir_succ, hS, bayesPosteriorMean_inv hA, hASA,
        ih m (Nat.lt_succ_self m)]

/-- The sequence of iterates $x_0, x_1, \dots$ produced by the Conjugate Gradient algorithm. -/
noncomputable def cgIterateSeq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (Nat.rec (motive := fun _ ↦ EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (x₀, b - A.toEuclideanLin x₀, b - A.toEuclideanLin x₀) (fun _ st ↦
      let alpha := ⟪st.2.1, st.2.1⟫_ℝ / ⟪st.2.2, A.toEuclideanLin st.2.2⟫_ℝ
      let rNext := st.2.1 - alpha • A.toEuclideanLin st.2.2
      (st.1 + alpha • st.2.2, rNext,
        rNext + (⟪rNext, rNext⟫_ℝ / ⟪st.2.1, st.2.1⟫_ℝ) • st.2.2)) k).1

/-- The sequence of residuals $r_0, r_1, \dots$ produced by the Conjugate Gradient algorithm. -/
noncomputable def cgResidualSeq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (Nat.rec (motive := fun _ ↦ EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (x₀, b - A.toEuclideanLin x₀, b - A.toEuclideanLin x₀) (fun _ st ↦
      let alpha := ⟪st.2.1, st.2.1⟫_ℝ / ⟪st.2.2, A.toEuclideanLin st.2.2⟫_ℝ
      let rNext := st.2.1 - alpha • A.toEuclideanLin st.2.2
      (st.1 + alpha • st.2.2, rNext,
        rNext + (⟪rNext, rNext⟫_ℝ / ⟪st.2.1, st.2.1⟫_ℝ) • st.2.2)) k).2.1

/-- The sequence of search directions $s_0, s_1, \dots$ produced by the Conjugate Gradient
algorithm. -/
noncomputable def cgDirSeq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (Nat.rec (motive := fun _ ↦ EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (x₀, b - A.toEuclideanLin x₀, b - A.toEuclideanLin x₀) (fun _ st ↦
      let alpha := ⟪st.2.1, st.2.1⟫_ℝ / ⟪st.2.2, A.toEuclideanLin st.2.2⟫_ℝ
      let rNext := st.2.1 - alpha • A.toEuclideanLin st.2.2
      (st.1 + alpha • st.2.2, rNext,
        rNext + (⟪rNext, rNext⟫_ℝ / ⟪st.2.1, st.2.1⟫_ℝ) • st.2.2)) k).2.2

/-- The step size $\alpha_k = \frac{\langle r_k, r_k \rangle}{\langle s_k, A s_k \rangle}$ in the
Conjugate Gradient algorithm (`\label{alg:cg}`, indexed from `0`). -/
noncomputable def cgAlpha {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b x₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : ℝ :=
  ⟪cgResidualSeq A b x₀ k, cgResidualSeq A b x₀ k⟫_ℝ /
    ⟪cgDirSeq A b x₀ k, A.toEuclideanLin (cgDirSeq A b x₀ k)⟫_ℝ

/-- Definitional expansion of `cgAlpha`. -/
theorem cgAlpha_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b x₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    cgAlpha A b x₀ k =
      ⟪cgResidualSeq A b x₀ k, cgResidualSeq A b x₀ k⟫_ℝ /
        ⟪cgDirSeq A b x₀ k, A.toEuclideanLin (cgDirSeq A b x₀ k)⟫_ℝ := by rfl

/-- The direction update coefficient
$\beta_k = \frac{\langle r_{k+1}, r_{k+1} \rangle}{\langle r_k, r_k \rangle}$ in the Conjugate
Gradient algorithm (`\label{alg:cg}`, indexed from `0`). -/
noncomputable def cgBeta {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b x₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : ℝ :=
  ⟪cgResidualSeq A b x₀ (k + 1), cgResidualSeq A b x₀ (k + 1)⟫_ℝ /
    ⟪cgResidualSeq A b x₀ k, cgResidualSeq A b x₀ k⟫_ℝ

/-- Definitional expansion of `cgBeta`. -/
theorem cgBeta_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b x₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    cgBeta A b x₀ k =
      ⟪cgResidualSeq A b x₀ (k + 1), cgResidualSeq A b x₀ (k + 1)⟫_ℝ /
        ⟪cgResidualSeq A b x₀ k, cgResidualSeq A b x₀ k⟫_ℝ := by rfl

/-- Initial iterate of the Conjugate Gradient sequence. -/
@[simp, grind =]
theorem cgIterateSeq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b x₀ : EuclideanSpace ℝ (Fin d)) :
    cgIterateSeq A b x₀ 0 = x₀ := by rfl

/-- Initial residual of the Conjugate Gradient sequence. -/
@[simp, grind =]
theorem cgResidualSeq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) : cgResidualSeq A b x₀ 0 = b - A.toEuclideanLin x₀ := by rfl

/-- Initial search direction of the Conjugate Gradient sequence. -/
@[simp, grind =]
theorem cgDirSeq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b x₀ : EuclideanSpace ℝ (Fin d)) :
    cgDirSeq A b x₀ 0 = b - A.toEuclideanLin x₀ := by rfl

/-- Recurrence update for `cgIterateSeq`. -/
@[simp, grind =]
theorem cgIterateSeq_succ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    cgIterateSeq A b x₀ (k + 1) = cgIterateSeq A b x₀ k + cgAlpha A b x₀ k • cgDirSeq A b x₀ k :=
  by rfl

/-- Recurrence update for `cgResidualSeq`. -/
@[simp, grind =]
theorem cgResidualSeq_succ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    cgResidualSeq A b x₀ (k + 1) =
      cgResidualSeq A b x₀ k - cgAlpha A b x₀ k • A.toEuclideanLin (cgDirSeq A b x₀ k) := by rfl

/-- Recurrence update for `cgDirSeq`. -/
@[simp, grind =]
theorem cgDirSeq_succ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    cgDirSeq A b x₀ (k + 1) =
      cgResidualSeq A b x₀ (k + 1) + cgBeta A b x₀ k • cgDirSeq A b x₀ k := by rfl

private lemma cgResidualSeq_eq_all {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    cgResidualSeq A b x₀ k = b - A.toEuclideanLin (cgIterateSeq A b x₀ k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cgResidualSeq_succ, cgIterateSeq_succ, map_add, map_smul, ih]; abel

/-- At every step $k$, the Conjugate Gradient residual equals $b - A x_k$. -/
theorem cgResidualSeq_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b x₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    cgResidualSeq A b x₀ k = b - A.toEuclideanLin (cgIterateSeq A b x₀ k) :=
  cgResidualSeq_eq_all A b x₀ k

/-- Expansion of `cgIterateSeq A b x₀ m - x₀` as $\sum_{j=0}^{m-1} \alpha_j s_j$. -/
theorem cgIterateSeq_sub_eq_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    cgIterateSeq A b x₀ m - x₀ = ∑ j : Fin m, cgAlpha A b x₀ j.1 • cgDirSeq A b x₀ j.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [cgIterateSeq_succ, Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [add_sub_right_comm, ih]

private structure CGInvariant {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) : Prop where
  span_r : Submodule.span ℝ (Set.range fun j : Fin m ↦ cgResidualSeq A b x₀ j.1) =
    Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m
  span_s : Submodule.span ℝ (Set.range fun j : Fin m ↦ cgDirSeq A b x₀ j.1) =
    Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m
  r_ortho : ∀ i j : Fin m, i ≠ j → ⟪cgResidualSeq A b x₀ i.1, cgResidualSeq A b x₀ j.1⟫_ℝ = 0
  s_aOrtho : ∀ i j : Fin m, i ≠ j →
    ⟪cgDirSeq A b x₀ i.1, A.toEuclideanLin (cgDirSeq A b x₀ j.1)⟫_ℝ = 0
  r_mem : cgResidualSeq A b x₀ m ∈
    Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) (m + 1)
  r_orth_Km : ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m,
    ⟪cgResidualSeq A b x₀ m, w⟫_ℝ = 0
  r_ne_zero : m < d → cgResidualSeq A b x₀ m ≠ 0
  s_ne_zero : m < d → cgDirSeq A b x₀ m ≠ 0
  s_mem : m < d → cgDirSeq A b x₀ m ∈
    Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) (m + 1)
  s_not_mem : m < d → cgDirSeq A b x₀ m ∉
    Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m

private lemma cgInvariant_of_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d) :
    ∀ m ≤ d, CGInvariant A b x₀ m := by
  let r₀ := b - A.toEuclideanLin x₀
  let r := cgResidualSeq A b x₀
  let s := cgDirSeq A b x₀
  let α := cgAlpha A b x₀
  let β := cgBeta A b x₀
  let K := Module.End.krylovSubspace A.toEuclideanLin r₀
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · have h0d : 0 < d → r₀ ≠ 0 := fun hd hr0 ↦ by
        have hg : Module.End.krylovGrade A.toEuclideanLin r₀ = d := hgrade
        rw [hr0, Module.End.krylovGrade_zero] at hg
        omega
      refine ⟨by simp, by simp, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        Module.End.mem_krylovSubspace_self (Nat.succ_pos 0),
        fun w hw ↦ ?_, h0d, h0d,
        fun _hd ↦ Module.End.mem_krylovSubspace_self (Nat.succ_pos 0),
        fun hd hw ↦ ?_⟩
      · rw [Module.End.krylovSubspace_zero, Submodule.mem_bot] at hw; rw [hw, inner_zero_right]
      · rw [Module.End.krylovSubspace_zero, Submodule.mem_bot] at hw; exact h0d hd hw
    · have hm_le : m ≤ d := Nat.le_of_succ_le hm
      have hm_lt : m < d := hm
      have ihM := ih m (Nat.lt_succ_self m) hm_le
      have hrm_ne : r m ≠ 0 := ihM.r_ne_zero hm_lt
      have hsm_ne : s m ≠ 0 := ihM.s_ne_zero hm_lt
      have hsm_mem : s m ∈ K (m + 1) := ihM.s_mem hm_lt
      have hsm_not_mem : s m ∉ K m := ihM.s_not_mem hm_lt
      have hsms_pos : 0 < ⟪s m, A.toEuclideanLin (s m)⟫_ℝ := posDef_inner_pos hA hsm_ne
      have hrm_pos : 0 < ⟪r m, r m⟫_ℝ := real_inner_self_pos.mpr hrm_ne
      have hαm_ne : α m ≠ 0 := div_ne_zero hrm_pos.ne' hsms_pos.ne'
      have hinner_sm_rm : ⟪s m, r m⟫_ℝ = ⟪r m, r m⟫_ℝ := by
        cases m with
        | zero => rfl
        | succ k =>
          have hsk_mem : s k ∈ K (k + 1) := by
            change cgDirSeq A b x₀ k ∈
              Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) (k + 1)
            rw [← ihM.span_s]; exact Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
          have hsk_orth : ⟪r (k + 1), s k⟫_ℝ = 0 := ihM.r_orth_Km (s k) hsk_mem
          change ⟪r (k + 1) + β k • s k, r (k + 1)⟫_ℝ = ⟪r (k + 1), r (k + 1)⟫_ℝ
          rw [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
            real_inner_comm (r (k + 1)) (s k), hsk_orth, mul_zero, add_zero]
      have hfin_m : Module.finrank ℝ (K m) = m :=
        finrank_krylovSubspace_of_krylovGrade_eq hgrade m hm_le
      have hfin_m1 : Module.finrank ℝ (K (m + 1)) = m + 1 :=
        finrank_krylovSubspace_of_krylovGrade_eq hgrade (m + 1) hm
      have hKm1_eq_sup_sm : K (m + 1) = K m ⊔ (ℝ ∙ s m) := by
        have hlt_sub : K m < K m ⊔ (ℝ ∙ s m) :=
          left_lt_sup.mpr ((Submodule.span_singleton_le_iff_mem (s m) (K m)).not.mpr hsm_not_mem)
        have hle_sub : K m ⊔ (ℝ ∙ s m) ≤ K (m + 1) :=
          sup_le (Module.End.krylovSubspace_mono A.toEuclideanLin r₀ (Nat.le_succ m))
            ((Submodule.span_singleton_le_iff_mem (s m) (K (m + 1))).mpr hsm_mem)
        have hfin_lt := Submodule.finrank_strictMono hlt_sub
        have hfin_le := Submodule.finrank_mono hle_sub
        dsimp only at hfin_lt hfin_le
        rw [hfin_m] at hfin_lt
        rw [hfin_m1] at hfin_le
        exact (Submodule.eq_of_le_of_finrank_eq hle_sub (by omega)).symm
      have hspan_s_succ : Submodule.span ℝ (Set.range fun j : Fin (m + 1) ↦ s j.1) = K (m + 1) := by
        rw [span_range_fin_succ s m]
        change Submodule.span ℝ (Set.range fun j : Fin m ↦ cgDirSeq A b x₀ j.1) ⊔ (ℝ ∙ s m) =
          K (m + 1)
        rw [ihM.span_s, ← hKm1_eq_sup_sm]
      have hs_aOrtho_new : ∀ j < m, ⟪s m, A.toEuclideanLin (s j)⟫_ℝ = 0 := by
        intro j hj
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        have ihK := ih k (by omega) (by omega)
        have hsk_ne : s k ≠ 0 := ihK.s_ne_zero (by omega)
        have hrk_ne : r k ≠ 0 := ihK.r_ne_zero (by omega)
        have hsks_pos : 0 < ⟪s k, A.toEuclideanLin (s k)⟫_ℝ := posDef_inner_pos hA hsk_ne
        have hrk_pos : 0 < ⟪r k, r k⟫_ℝ := real_inner_self_pos.mpr hrk_ne
        have hαk_ne : α k ≠ 0 := div_ne_zero hrk_pos.ne' hsks_pos.ne'
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj_lt
        · have hAsk : A.toEuclideanLin (s j) = (α j)⁻¹ • (r j - r (j + 1)) := by
            have hr_succ : r (j + 1) = r j - α j • A.toEuclideanLin (s j) :=
              cgResidualSeq_succ A b x₀ j
            rw [show r j - r (j + 1) = α j • A.toEuclideanLin (s j) by rw [hr_succ]; abel,
              smul_smul, inv_mul_cancel₀ hαk_ne, one_smul]
          have hr_orth : ⟪r (j + 1), r j⟫_ℝ = 0 := by
            refine ihM.r_orth_Km (r j) ?_
            change cgResidualSeq A b x₀ j ∈
              Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) (j + 1)
            rw [← ihM.span_r]; exact Submodule.subset_span ⟨⟨j, Nat.lt_succ_self j⟩, rfl⟩
          have h1 : ⟪r (j + 1), A.toEuclideanLin (s j)⟫_ℝ =
              -(⟪r (j + 1), r (j + 1)⟫_ℝ / α j) := by
            rw [hAsk, inner_smul_right, inner_sub_right, hr_orth, zero_sub, mul_neg,
              ← div_eq_inv_mul]
          have h2 : β j * ⟪s j, A.toEuclideanLin (s j)⟫_ℝ = ⟪r (j + 1), r (j + 1)⟫_ℝ / α j := by
            dsimp [β, α]; rw [cgBeta_def, cgAlpha_def, div_mul_eq_mul_div, div_div_eq_mul_div]
          change ⟪r (j + 1) + β j • s j, A.toEuclideanLin (s j)⟫_ℝ = 0
          rw [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial, h1, h2,
            neg_add_cancel]
        · have hsj_mem : s j ∈ K (j + 1) := by
            change cgDirSeq A b x₀ j ∈
              Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) (j + 1)
            rw [← (ih (j + 1) (by omega) (by omega)).span_s]
            exact Submodule.subset_span ⟨⟨j, Nat.lt_succ_self j⟩, rfl⟩
          have hAsj_mem : A.toEuclideanLin (s j) ∈ K (k + 1) :=
            Module.End.krylovSubspace_mono A.toEuclideanLin r₀ (by omega)
              (map_krylovSubspace_le A r₀ (j + 1) (Submodule.mem_map_of_mem hsj_mem))
          have h1 : ⟪r (k + 1), A.toEuclideanLin (s j)⟫_ℝ = 0 := ihM.r_orth_Km _ hAsj_mem
          have h2 : ⟪s k, A.toEuclideanLin (s j)⟫_ℝ = 0 :=
            ihM.s_aOrtho ⟨k, Nat.lt_succ_self k⟩ ⟨j, hj⟩ (by simp [hj_lt.ne'])
          change ⟪r (k + 1) + β k • s k, A.toEuclideanLin (s j)⟫_ℝ = 0
          rw [inner_add_left, inner_smul_left, h1, h2, mul_zero, add_zero]
      have hs_aOrtho_succ : ∀ i j : Fin (m + 1), i ≠ j →
          ⟪s i.1, A.toEuclideanLin (s j.1)⟫_ℝ = 0 := by
        intro i j hij
        by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
        · exact ihM.s_aOrtho ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))
        · have hj_eq : j.1 = m := by omega
          rw [hj_eq, inner_symm_toEuclideanLin hA.isHermitian, real_inner_comm]
          exact hs_aOrtho_new i.1 hi
        · have hi_eq : i.1 = m := by omega
          rw [hi_eq]; exact hs_aOrtho_new j.1 hj
        · exact False.elim (hij (Fin.ext (by omega)))
      have hr_orth_Km1 : ∀ w ∈ K (m + 1), ⟪r (m + 1), w⟫_ℝ = 0 := by
        intro w hw
        rw [hKm1_eq_sup_sm, Submodule.mem_sup] at hw
        rcases hw with ⟨u, hu, z, hz, rfl⟩
        rw [Submodule.mem_span_singleton] at hz
        rcases hz with ⟨c, rfl⟩
        rw [inner_add_right, inner_smul_right]
        have hu_orth : ⟪r (m + 1), u⟫_ℝ = 0 := by
          change ⟪r m - α m • A.toEuclideanLin (s m), u⟫_ℝ = 0
          rw [inner_sub_left, inner_smul_left, ihM.r_orth_Km u hu, zero_sub]
          have hu_span : u ∈ Submodule.span ℝ (Set.range fun j : Fin m ↦ cgDirSeq A b x₀ j.1) := by
            rw [ihM.span_s]; exact hu
          have hsmu : ⟪A.toEuclideanLin (s m), u⟫_ℝ = 0 := by
            refine Submodule.span_induction (p := fun x _ ↦ ⟪A.toEuclideanLin (s m), x⟫_ℝ = 0)
              ?_ (by simp) (fun x y _hx _hy hx' hy' ↦ by rw [inner_add_right, hx', hy', add_zero])
              (fun a x _hx hx' ↦ by rw [inner_smul_right, hx', mul_zero]) hu_span
            rintro x ⟨j, rfl⟩
            rw [← inner_symm_toEuclideanLin hA.isHermitian]
            exact hs_aOrtho_new j.1 j.isLt
          rw [hsmu, mul_zero, neg_zero]
        have hsm_orth : ⟪r (m + 1), s m⟫_ℝ = 0 := by
          change ⟪r m - α m • A.toEuclideanLin (s m), s m⟫_ℝ = 0
          rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
          have h1 : ⟪r m, s m⟫_ℝ = ⟪r m, r m⟫_ℝ := (real_inner_comm (s m) (r m)).trans hinner_sm_rm
          have h2 : ⟪A.toEuclideanLin (s m), s m⟫_ℝ = ⟪s m, A.toEuclideanLin (s m)⟫_ℝ :=
            real_inner_comm (s m) (A.toEuclideanLin (s m))
          rw [h1, h2]
          change ⟪r m, r m⟫_ℝ - (⟪r m, r m⟫_ℝ / ⟪s m, A.toEuclideanLin (s m)⟫_ℝ) *
            ⟪s m, A.toEuclideanLin (s m)⟫_ℝ = 0
          rw [div_mul_cancel₀ _ hsms_pos.ne', sub_self]
        rw [hu_orth, hsm_orth, mul_zero, add_zero]
      have hr_ortho_succ : ∀ i j : Fin (m + 1), i ≠ j → ⟪r i.1, r j.1⟫_ℝ = 0 := by
        intro i j hij
        by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
        · exact ihM.r_ortho ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))
        · have hj_eq : j.1 = m := by omega
          have hri_mem : r i.1 ∈ K m := by
            change cgResidualSeq A b x₀ i.1 ∈
              Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m
            rw [← ihM.span_r]; exact Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩
          rw [hj_eq, real_inner_comm]; exact ihM.r_orth_Km (r i.1) hri_mem
        · have hi_eq : i.1 = m := by omega
          have hrj_mem : r j.1 ∈ K m := by
            change cgResidualSeq A b x₀ j.1 ∈
              Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m
            rw [← ihM.span_r]; exact Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩
          rw [hi_eq]; exact ihM.r_orth_Km (r j.1) hrj_mem
        · exact False.elim (hij (Fin.ext (by omega)))
      have hr_mem_succ : r (m + 1) ∈ K (m + 2) := by
        change r m - α m • A.toEuclideanLin (s m) ∈ K (m + 2)
        have hrm_next : r m ∈ K (m + 2) :=
          Module.End.krylovSubspace_mono A.toEuclideanLin r₀ (Nat.le_succ (m + 1)) ihM.r_mem
        exact Submodule.sub_mem _ hrm_next
          (Submodule.smul_mem _ _ (map_krylovSubspace_le A r₀ (m + 1)
            (Submodule.mem_map_of_mem hsm_mem)))
      have hrm_not_mem : r m ∉ K m := fun hrm_mem ↦
        hrm_ne (inner_self_eq_zero.mp (ihM.r_orth_Km (r m) hrm_mem))
      have hspan_r_succ : Submodule.span ℝ (Set.range fun j : Fin (m + 1) ↦ r j.1) = K (m + 1) := by
        rw [span_range_fin_succ r m]
        change Submodule.span ℝ (Set.range fun j : Fin m ↦ cgResidualSeq A b x₀ j.1) ⊔ (ℝ ∙ r m) =
          K (m + 1)
        rw [ihM.span_r]
        have hlt_sub : K m < K m ⊔ (ℝ ∙ r m) :=
          left_lt_sup.mpr ((Submodule.span_singleton_le_iff_mem (r m) (K m)).not.mpr hrm_not_mem)
        have hle_sub : K m ⊔ (ℝ ∙ r m) ≤ K (m + 1) :=
          sup_le (Module.End.krylovSubspace_mono A.toEuclideanLin r₀ (Nat.le_succ m))
            ((Submodule.span_singleton_le_iff_mem (r m) (K (m + 1))).mpr ihM.r_mem)
        have hfin_lt : Module.finrank ℝ ↥(K m) < Module.finrank ℝ ↥(K m ⊔ (ℝ ∙ r m)) :=
          Submodule.finrank_strictMono hlt_sub
        have hfin_le : Module.finrank ℝ ↥(K m ⊔ (ℝ ∙ r m)) ≤ Module.finrank ℝ ↥(K (m + 1)) :=
          Submodule.finrank_mono hle_sub
        have hm_eq : Module.finrank ℝ ↥(K m) = m := hfin_m
        have hm1_eq : Module.finrank ℝ ↥(K (m + 1)) = m + 1 := hfin_m1
        rw [hm_eq] at hfin_lt
        rw [hm1_eq] at hfin_le
        exact Submodule.eq_of_le_of_finrank_eq hle_sub
          ((by omega : Module.finrank ℝ ↥(K m ⊔ (ℝ ∙ r m)) = m + 1).trans hm1_eq.symm)
      have hr_succ_ne : m + 1 < d → r (m + 1) ≠ 0 := by
        intro hm1_lt hr_zero
        have hrm_eq : α m • A.toEuclideanLin (s m) = r m := by
          have hr_eq : r (m + 1) = r m - α m • A.toEuclideanLin (s m) :=
            cgResidualSeq_succ A b x₀ m
          rw [hr_zero] at hr_eq
          exact (sub_eq_zero.mp hr_eq.symm).symm
        have hm1_grade : m + 1 < Module.End.krylovGrade A.toEuclideanLin r₀ := by
          simpa [r₀, hgrade] using hm1_lt
        have hAsm_not_mem := apply_not_mem_krylovSubspace hm1_grade hsm_mem hsm_not_mem
        have hAsm_mem : A.toEuclideanLin (s m) ∈ K (m + 1) := by
          rw [← one_smul ℝ (A.toEuclideanLin (s m)), ← inv_mul_cancel₀ hαm_ne, mul_smul, hrm_eq]
          exact Submodule.smul_mem (K (m + 1)) (α m)⁻¹ ihM.r_mem
        exact hAsm_not_mem hAsm_mem
      have hs_succ_not_mem : m + 1 < d → s (m + 1) ∉ K (m + 1) := by
        intro hm1_lt hs_mem1
        have hr1_not_mem : r (m + 1) ∉ K (m + 1) := fun hr1_mem ↦
          hr_succ_ne hm1_lt (inner_self_eq_zero.mp (hr_orth_Km1 (r (m + 1)) hr1_mem))
        have hs_eq : s (m + 1) = r (m + 1) + β m • s m := cgDirSeq_succ A b x₀ m
        have hr1_mem : r (m + 1) ∈ K (m + 1) := by
          rw [show r (m + 1) = s (m + 1) - β m • s m by rw [hs_eq]; abel]
          exact Submodule.sub_mem _ hs_mem1 (Submodule.smul_mem _ _ hsm_mem)
        exact hr1_not_mem hr1_mem
      have hs_succ_ne : m + 1 < d → s (m + 1) ≠ 0 := fun hm1_lt hs_zero ↦
        hs_succ_not_mem hm1_lt (hs_zero ▸ zero_mem _)
      have hs_succ_mem : m + 1 < d → s (m + 1) ∈ K (m + 2) := fun _hm1_lt ↦
        Submodule.add_mem _ hr_mem_succ (Submodule.smul_mem _ _
          (Module.End.krylovSubspace_mono A.toEuclideanLin r₀ (Nat.le_succ (m + 1)) hsm_mem))
      exact ⟨hspan_r_succ, hspan_s_succ, hr_ortho_succ, hs_aOrtho_succ, hr_mem_succ, hr_orth_Km1,
        hr_succ_ne, hs_succ_ne, hs_succ_mem, hs_succ_not_mem⟩

/-- The Conjugate Gradient search directions $s_0, \dots, s_{d-1}$ are mutually $A$-orthogonal. -/
theorem cgDirSeq_aOrtho {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d) :
    ∀ i < d, ∀ j < d, i ≠ j →
      ⟪cgDirSeq A b x₀ i, A.toEuclideanLin (cgDirSeq A b x₀ j)⟫_ℝ = 0 := fun i hi j hj hij ↦
  (cgInvariant_of_le hA b x₀ hgrade d le_rfl).s_aOrtho ⟨i, hi⟩ ⟨j, hj⟩
    (fun h ↦ hij (Fin.ext_iff.mp h))

/-- Every Conjugate Gradient search direction $s_i$ for $i < d$ has strictly positive $A$-norm
squared $\langle s_i, A s_i \rangle > 0$. -/
theorem cgDirSeq_aNorm_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d) :
    ∀ i < d, 0 < ⟪cgDirSeq A b x₀ i, A.toEuclideanLin (cgDirSeq A b x₀ i)⟫_ℝ := fun i hi ↦
  posDef_inner_pos hA ((cgInvariant_of_le hA b x₀ hgrade i hi.le).s_ne_zero hi)

/-- For every $i < d$, $\langle s_i, r_i \rangle = \langle r_i, r_i \rangle$. -/
theorem cgDirSeq_inner_cgResidualSeq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    {i : ℕ} (hi : i < d) :
    ⟪cgDirSeq A b x₀ i, cgResidualSeq A b x₀ i⟫_ℝ =
      ⟪cgResidualSeq A b x₀ i, cgResidualSeq A b x₀ i⟫_ℝ := by
  cases i with
  | zero => rfl
  | succ k =>
    have ihM := cgInvariant_of_le hA b x₀ hgrade (k + 1) hi.le
    have hsk_mem : cgDirSeq A b x₀ k ∈
        Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) (k + 1) := by
      rw [← ihM.span_s]; exact Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
    have hsk_orth : ⟪cgResidualSeq A b x₀ (k + 1), cgDirSeq A b x₀ k⟫_ℝ = 0 :=
      ihM.r_orth_Km (cgDirSeq A b x₀ k) hsk_mem
    rw [cgDirSeq_succ, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_comm (cgResidualSeq A b x₀ (k + 1)) (cgDirSeq A b x₀ k), hsk_orth, mul_zero,
      add_zero]

/-- For every $i < d$, $\langle s_i, r_0 \rangle = \langle r_i, r_i \rangle$. -/
theorem cgDirSeq_inner_r0 {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    {i : ℕ} (hi : i < d) :
    ⟪cgDirSeq A b x₀ i, b - A.toEuclideanLin x₀⟫_ℝ =
      ⟪cgResidualSeq A b x₀ i, cgResidualSeq A b x₀ i⟫_ℝ := by
  have hdiff : (b - A.toEuclideanLin x₀) - cgResidualSeq A b x₀ i =
      ∑ j : Fin i, cgAlpha A b x₀ j.1 • A.toEuclideanLin (cgDirSeq A b x₀ j.1) := by
    rw [cgResidualSeq_eq_all, show b - A.toEuclideanLin x₀ -
        (b - A.toEuclideanLin (cgIterateSeq A b x₀ i)) =
        A.toEuclideanLin (cgIterateSeq A b x₀ i - x₀) by rw [map_sub]; abel,
      cgIterateSeq_sub_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
  have horth : ⟪cgDirSeq A b x₀ i, (b - A.toEuclideanLin x₀) - cgResidualSeq A b x₀ i⟫_ℝ = 0 := by
    rw [hdiff, inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_right, cgDirSeq_aOrtho hA b x₀ hgrade i hi j.1 (lt_of_lt_of_le j.isLt hi.le)
      (Nat.ne_of_gt j.isLt), mul_zero]
  rw [inner_sub_right, sub_eq_zero] at horth
  exact horth.trans (cgDirSeq_inner_cgResidualSeq hA b x₀ hgrade hi)

/-- The Conjugate Gradient residuals $r_0, \dots, r_d$ are mutually orthogonal. -/
theorem cgResidualSeq_ortho {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d) :
    ∀ i ≤ d, ∀ j ≤ d, i ≠ j → ⟪cgResidualSeq A b x₀ i, cgResidualSeq A b x₀ j⟫_ℝ = 0 := by
  intro i hi j hj hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hlt).ne'
    have hri : cgResidualSeq A b x₀ i ∈
        Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) (m + 1) := by
      rw [← (cgInvariant_of_le hA b x₀ hgrade (m + 1) hj).span_r]
      exact Submodule.subset_span ⟨⟨i, hlt⟩, rfl⟩
    rw [real_inner_comm]
    exact (cgInvariant_of_le hA b x₀ hgrade (m + 1) hj).r_orth_Km _ hri
  · exact False.elim (hij rfl)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hgt).ne'
    have hrj : cgResidualSeq A b x₀ j ∈
        Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) (m + 1) := by
      rw [← (cgInvariant_of_le hA b x₀ hgrade (m + 1) hi).span_r]
      exact Submodule.subset_span ⟨⟨j, hgt⟩, rfl⟩
    exact (cgInvariant_of_le hA b x₀ hgrade (m + 1) hi).r_orth_Km _ hrj

/-- Every Conjugate Gradient residual $r_i$ for $i < d$ has strictly positive squared norm
$\langle r_i, r_i \rangle > 0$. -/
theorem cgResidualSeq_norm_sq_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d) :
    ∀ i < d, 0 < ⟪cgResidualSeq A b x₀ i, cgResidualSeq A b x₀ i⟫_ℝ := fun i hi ↦
  real_inner_self_pos.mpr ((cgInvariant_of_le hA b x₀ hgrade i hi.le).r_ne_zero hi)

/-- For every $m \le d$, the first $m$ Conjugate Gradient directions span $K_m(A, b - A x_0)$. -/
theorem span_cgDirSeq_eq_krylovSubspace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d) :
    ∀ m ≤ d, Submodule.span ℝ (Set.range fun j : Fin m ↦ cgDirSeq A b x₀ j.1) =
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m :=
  fun m hm ↦ (cgInvariant_of_le hA b x₀ hgrade m hm).span_s

/-- For every $m \le d$, the Conjugate Gradient sequence iterate `cgIterateSeq A b x₀ m` equals
the variational iterate `A.cgIterate b x₀ m`. -/
theorem cgIterateSeq_eq_cgIterate {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d) :
    ∀ m ≤ d, cgIterateSeq A b x₀ m = A.cgIterate b x₀ m := by
  intro m hm
  have hmem : cgIterateSeq A b x₀ m - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m := by
    rw [cgIterateSeq_sub_eq_sum, ← span_cgDirSeq_eq_krylovSubspace hA b x₀ hgrade m hm]
    exact Submodule.sum_mem _ fun j _hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have horth : ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m,
      ⟪b - A.toEuclideanLin (cgIterateSeq A b x₀ m), w⟫_ℝ = 0 := by
    intro w hw; rw [← cgResidualSeq_eq_all]
    exact (cgInvariant_of_le hA b x₀ hgrade m hm).r_orth_Km w hw
  exact ((Matrix.existsUnique_cgIterate_orthog hA b x₀ m).2
    (cgIterateSeq A b x₀ m) hmem).2.mp horth

/-- At step $d$, the Conjugate Gradient iterate `cgIterateSeq A b x₀ d` equals the exact solution
$A^{-1} b$ and the residual `cgResidualSeq A b x₀ d` vanishes. -/
theorem cgIterateSeq_eq_exact {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d) :
    cgIterateSeq A b x₀ d = A⁻¹.toEuclideanLin b ∧ cgResidualSeq A b x₀ d = 0 := by
  have hx : cgIterateSeq A b x₀ d = A⁻¹.toEuclideanLin b :=
    (cgIterateSeq_eq_cgIterate hA b x₀ hgrade d le_rfl).trans
      (Matrix.cgIterate_eq_of_card_le hA b x₀ (by simp))
  refine ⟨hx, ?_⟩
  rw [cgResidualSeq_eq_all, hx, (inv_toEuclideanLin_apply hA.isUnit b).2, sub_self]

/-- Stopping iteration $k \ge 1$ of Algorithm 1 (`\label{alg:cg}`): the smallest $k \ge 1$ such
that $\|r_k\| < \epsilon \|b\|$ (or `d` if no earlier iterate satisfies the tolerance). -/
noncomputable def cgStopIndex {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ ‖cgResidualSeq A b x₀ k‖ < ε * ‖b‖ then Nat.find h else d

/-- Output iterate of Algorithm 1 (`\label{alg:cg}`). -/
noncomputable def cgAlgorithm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : EuclideanSpace ℝ (Fin d) :=
  cgIterateSeq A b x₀ (cgStopIndex A b x₀ ε)

/-- Definitional expansion of `cgAlgorithm`. -/
theorem cgAlgorithm_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    cgAlgorithm A b x₀ ε = cgIterateSeq A b x₀ (cgStopIndex A b x₀ ε) := by rfl

/-- Under full Krylov grade, positive tolerance $\epsilon > 0$, $b \neq 0$, and $d \ge 1$,
Algorithm 1 (`\label{alg:cg}`) terminates in $1 \le k \le d$ steps with
$\|b - A x_k\| < \epsilon \|b\|$. -/
theorem cgAlgorithm_residual_lt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {b : EuclideanSpace ℝ (Fin d)} (hb : b ≠ 0) (x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    {ε : ℝ} (hε : 0 < ε) (hd : 1 ≤ d) :
    1 ≤ cgStopIndex A b x₀ ε ∧ cgStopIndex A b x₀ ε ≤ d ∧
      ‖b - A.toEuclideanLin (cgAlgorithm A b x₀ ε)‖ < ε * ‖b‖ := by
  have hrd0 : cgResidualSeq A b x₀ d = 0 := (cgIterateSeq_eq_exact hA b x₀ hgrade).2
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hex : ∃ k : ℕ, 1 ≤ k ∧ ‖cgResidualSeq A b x₀ k‖ < ε * ‖b‖ :=
    ⟨d, hd, by rw [hrd0, norm_zero]; positivity⟩
  have hstop : cgStopIndex A b x₀ ε =
      @Nat.find _ (fun a ↦ by classical exact inferInstance) hex := by
    classical
    dsimp [cgStopIndex]
    exact dite_eq_left_of_eq_true (eq_true hex)
  have hspec := @Nat.find_spec _ (fun a ↦ by classical exact inferInstance) hex
  have hle_d : @Nat.find _ (fun a ↦ by classical exact inferInstance) hex ≤ d :=
    @Nat.find_min' _ (fun a ↦ by classical exact inferInstance) hex d
      ⟨hd, by rw [hrd0, norm_zero]; positivity⟩
  refine ⟨hstop ▸ hspec.1, hstop ▸ hle_d, ?_⟩
  rw [cgAlgorithm, ← cgResidualSeq_eq_all, hstop]
  exact hspec.2

/-- For $m \le d$, the $A$-Gram matrix $S_m^\top A S_m$ of the first $m$ CG directions is diagonal
with positive diagonal entries $\langle s_j, A s_j \rangle$. -/
theorem cgDirSeq_gram_eq_diagonal {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    (hm : m ≤ d) :
    let S := dirMatrixOfSeq (cgDirSeq A b x₀) m
    Sᵀ * A * S = Matrix.diagonal (fun j : Fin m ↦
      ⟪cgDirSeq A b x₀ j.1, A.toEuclideanLin (cgDirSeq A b x₀ j.1)⟫_ℝ) := by
  ext i j; rw [dirMatrixOfSeq_transpose_mul_mul, Matrix.diagonal_apply]
  split_ifs with hij
  · rw [hij]
  · exact cgDirSeq_aOrtho hA b x₀ hgrade i.1 (lt_of_lt_of_le i.isLt hm)
      j.1 (lt_of_lt_of_le j.isLt hm) (fun h ↦ hij (Fin.ext h))

/-- For $m \le d$, the $A$-Gram matrix $S_m^\top A S_m$ of the first $m$ CG directions is positive
definite. -/
theorem cgDirSeq_gram_posDef {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    (hm : m ≤ d) :
    ((dirMatrixOfSeq (cgDirSeq A b x₀) m)ᵀ * A * dirMatrixOfSeq (cgDirSeq A b x₀) m).PosDef := by
  rw [cgDirSeq_gram_eq_diagonal hA b x₀ hgrade hm, Matrix.posDef_diagonal_iff]
  intro j; exact cgDirSeq_aNorm_pos hA b x₀ hgrade j.1 (lt_of_lt_of_le j.isLt hm)

/-- For every $m \le d$, the inverse-prior BayesCG posterior mean using the first $m$ Conjugate
Gradient directions equals the $m$-th Conjugate Gradient iterate. -/
theorem invPriorPosteriorMean_eq_cgIterateSeq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d) :
    ∀ m ≤ d,
      invPriorPosteriorMean A b x₀ (dirMatrixOfSeq (cgDirSeq A b x₀) m) =
        cgIterateSeq A b x₀ m := by
  intro m hm
  let S := dirMatrixOfSeq (cgDirSeq A b x₀) m
  let r₀ := b - A.toEuclideanLin x₀
  let G := Sᵀ * A * S
  have hG : G.PosDef := cgDirSeq_gram_posDef hA b x₀ hgrade hm
  have hG_det : IsUnit G.det := G.isUnit_iff_isUnit_det.mp hG.isUnit
  let y : EuclideanSpace ℝ (Fin m) := (G⁻¹ * Sᵀ).toEuclideanLin r₀
  have hmean : invPriorPosteriorMean A b x₀ S = x₀ + S.toEuclideanLin y := by
    rw [invPriorPosteriorMean_def]; dsimp only [y, G, r₀]
    simp only [← toEuclideanLin_mul_apply, Matrix.mul_assoc]
  have hmem : invPriorPosteriorMean A b x₀ S - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin r₀ m := by
    rw [hmean, add_sub_cancel_left, ← span_cgDirSeq_eq_krylovSubspace hA b x₀ hgrade m hm,
      ← range_dirMatrixOfSeq]
    exact ⟨y, rfl⟩
  have hS_res : Sᵀ.toEuclideanLin (b - A.toEuclideanLin (invPriorPosteriorMean A b x₀ S)) = 0 := by
    have hres : b - A.toEuclideanLin (invPriorPosteriorMean A b x₀ S) =
        r₀ - (A * S).toEuclideanLin y := by
      rw [hmean, map_add, toEuclideanLin_mul_apply]; dsimp [r₀]; abel
    rw [hres, map_sub, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc Sᵀ A S]
    change Sᵀ.toEuclideanLin r₀ - G.toEuclideanLin ((G⁻¹ * Sᵀ).toEuclideanLin r₀) = 0
    rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc G G⁻¹ Sᵀ, Matrix.mul_nonsing_inv G hG_det,
      Matrix.one_mul, sub_self]
  have horth : ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ m,
      ⟪b - A.toEuclideanLin (invPriorPosteriorMean A b x₀ S), w⟫_ℝ = 0 := by
    intro w hw
    rw [← span_cgDirSeq_eq_krylovSubspace hA b x₀ hgrade m hm] at hw
    refine Submodule.span_induction
      (p := fun w _ ↦ ⟪b - A.toEuclideanLin (invPriorPosteriorMean A b x₀ S), w⟫_ℝ = 0)
      ?_ (by simp) (fun x y _hx _hy hx' hy' ↦ by rw [inner_add_right, hx', hy', add_zero])
      (fun a x _hx hx' ↦ by rw [inner_smul_right, hx', mul_zero]) hw
    rintro x ⟨j, rfl⟩
    rw [real_inner_comm, ← dirMatrixOfSeq_transpose_toEuclideanLin_apply (cgDirSeq A b x₀) _ j,
      hS_res]
    rfl
  exact (((Matrix.existsUnique_cgIterate_orthog hA b x₀ m).2
    (invPriorPosteriorMean A b x₀ S) hmem).2.mp horth).trans
    (cgIterateSeq_eq_cgIterate hA b x₀ hgrade m hm).symm

/-- For every $k < d$, the inverse-prior BayesCG direction `invPriorDir A b x₀ k` coincides with
the Conjugate Gradient direction `cgDirSeq A b x₀ k`. -/
theorem invPriorDir_eq_cgDirSeq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d) :
    ∀ k < d, invPriorDir A b x₀ k = cgDirSeq A b x₀ k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm_lt : m < d := Nat.lt_of_succ_lt hk
      have hm1_le : m + 1 ≤ d := hk.le
      have hS : dirMatrixOfSeq (invPriorDir A b x₀) (m + 1) =
          dirMatrixOfSeq (cgDirSeq A b x₀) (m + 1) :=
        dirMatrixOfSeq_congr fun j hj ↦ ih j (by omega) (by omega)
      have hsm : invPriorDir A b x₀ m = cgDirSeq A b x₀ m := ih m (by omega) hm_lt
      have hmean : invPriorPosteriorMean A b x₀ (dirMatrixOfSeq (cgDirSeq A b x₀) (m + 1)) =
          cgIterateSeq A b x₀ (m + 1) :=
        invPriorPosteriorMean_eq_cgIterateSeq hA b x₀ hgrade (m + 1) hm1_le
      have hrk : b - A.toEuclideanLin
          (invPriorPosteriorMean A b x₀ (dirMatrixOfSeq (invPriorDir A b x₀) (m + 1))) =
          cgResidualSeq A b x₀ (m + 1) := by rw [hS, hmean, ← cgResidualSeq_eq_all]
      have hsms_pos : 0 < ⟪cgDirSeq A b x₀ m, A.toEuclideanLin (cgDirSeq A b x₀ m)⟫_ℝ :=
        cgDirSeq_aNorm_pos hA b x₀ hgrade m hm_lt
      have hrm_pos : 0 < ⟪cgResidualSeq A b x₀ m, cgResidualSeq A b x₀ m⟫_ℝ :=
        cgResidualSeq_norm_sq_pos hA b x₀ hgrade m hm_lt
      have hαm_ne : cgAlpha A b x₀ m ≠ 0 := div_ne_zero hrm_pos.ne' hsms_pos.ne'
      have hAsm : A.toEuclideanLin (cgDirSeq A b x₀ m) =
          (cgAlpha A b x₀ m)⁻¹ • (cgResidualSeq A b x₀ m - cgResidualSeq A b x₀ (m + 1)) := by
        have hr_succ : cgResidualSeq A b x₀ (m + 1) =
            cgResidualSeq A b x₀ m - cgAlpha A b x₀ m • A.toEuclideanLin (cgDirSeq A b x₀ m) :=
          cgResidualSeq_succ A b x₀ m
        rw [show cgResidualSeq A b x₀ m - cgResidualSeq A b x₀ (m + 1) =
          cgAlpha A b x₀ m • A.toEuclideanLin (cgDirSeq A b x₀ m) by rw [hr_succ]; abel,
          smul_smul, inv_mul_cancel₀ hαm_ne, one_smul]
      have hrm_orth : ⟪cgResidualSeq A b x₀ m, cgResidualSeq A b x₀ (m + 1)⟫_ℝ = 0 :=
        cgResidualSeq_ortho hA b x₀ hgrade m hm_lt.le (m + 1) hm1_le (Nat.lt_succ_self m).ne
      have hinner : ⟪cgDirSeq A b x₀ m, A.toEuclideanLin (cgResidualSeq A b x₀ (m + 1))⟫_ℝ =
          -(⟪cgResidualSeq A b x₀ (m + 1), cgResidualSeq A b x₀ (m + 1)⟫_ℝ / cgAlpha A b x₀ m) := by
        rw [inner_symm_toEuclideanLin hA.isHermitian, hAsm, inner_smul_left, inner_sub_left,
          hrm_orth, zero_sub, starRingEnd_apply, star_trivial, mul_neg, ← div_eq_inv_mul]
      have hcoeff : -(⟪cgDirSeq A b x₀ m, A.toEuclideanLin (cgResidualSeq A b x₀ (m + 1))⟫_ℝ /
          ⟪cgDirSeq A b x₀ m, A.toEuclideanLin (cgDirSeq A b x₀ m)⟫_ℝ) = cgBeta A b x₀ m := by
        rw [hinner, cgAlpha_def, cgBeta_def, neg_div, neg_neg, div_div_eq_mul_div,
          div_right_comm, mul_div_cancel_right₀ _ hsms_pos.ne']
      rw [invPriorDir_succ, hrk, hsm, sub_eq_add_neg, ← neg_smul, hcoeff, cgDirSeq_succ]

/-- The inverse-prior BayesCG directions $s_0, \dots, s_{d-1}$ are mutually $A$-orthogonal
(Theorem `\label{thm:direction_properties}`, part 1). -/
theorem invPriorDir_aOrtho {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d) :
    ∀ i < d, ∀ j < d, i ≠ j →
      ⟪invPriorDir A b x₀ i, A.toEuclideanLin (invPriorDir A b x₀ j)⟫_ℝ = 0 := by
  intro i hi j hj hij
  rw [invPriorDir_eq_cgDirSeq hA b x₀ hgrade i hi, invPriorDir_eq_cgDirSeq hA b x₀ hgrade j hj]
  exact cgDirSeq_aOrtho hA b x₀ hgrade i hi j hj hij

/-- For every $m \le d$, the first $m$ inverse-prior BayesCG directions span $K_m(A, b - A x_0)$
(Theorem `\label{thm:direction_properties}`, part 2). -/
theorem span_invPriorDir_eq_krylovSubspace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d) :
    ∀ m ≤ d, Submodule.span ℝ (Set.range fun j : Fin m ↦ invPriorDir A b x₀ j.1) =
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m := by
  intro m hm
  have hcongr : (fun j : Fin m ↦ invPriorDir A b x₀ j.1) =
      (fun j : Fin m ↦ cgDirSeq A b x₀ j.1) := by
    funext j; exact invPriorDir_eq_cgDirSeq hA b x₀ hgrade j.1 (lt_of_lt_of_le j.isLt hm)
  rw [hcongr]
  exact span_cgDirSeq_eq_krylovSubspace hA b x₀ hgrade m hm

/-! ### Support and Rank of the Inverse-Prior Posterior Covariance -/

/-- Under the inverse prior and full Krylov grade, the null space of the posterior covariance
$\Sigma_m = A^{-1} - S_m (S_m^\top A S_m)^{-1} S_m^\top$ is $A K_m(A, b - A x_0)$
(repaired null-space statement of Theorem `\label{thm:posterior_support}`). -/
theorem ker_invPriorPosteriorCov {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    (hm : m ≤ d) :
    LinearMap.ker
        (invPriorPosteriorCov A (dirMatrixOfSeq (invPriorDir A b x₀) m)).toEuclideanLin =
      (Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m).map
        A.toEuclideanLin := by
  have hS_eq : dirMatrixOfSeq (invPriorDir A b x₀) m = dirMatrixOfSeq (cgDirSeq A b x₀) m :=
    dirMatrixOfSeq_congr fun j hj ↦ invPriorDir_eq_cgDirSeq hA b x₀ hgrade j (lt_of_lt_of_le hj hm)
  rw [hS_eq]
  let S := dirMatrixOfSeq (cgDirSeq A b x₀) m
  let G := Sᵀ * A * S
  have hG : G.PosDef := cgDirSeq_gram_posDef hA b x₀ hgrade hm
  have hG_det : IsUnit G.det := G.isUnit_iff_isUnit_det.mp hG.isUnit
  have hA_det : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hrangeS : LinearMap.range S.toEuclideanLin =
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m := by
    rw [range_dirMatrixOfSeq, span_cgDirSeq_eq_krylovSubspace hA b x₀ hgrade m hm]
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_map]
  constructor
  · intro hv
    let u := A⁻¹.toEuclideanLin v
    have hAu : A.toEuclideanLin u = v := (inv_toEuclideanLin_apply hA.isUnit v).2
    have hcov_u : (invPriorPosteriorCov A S).toEuclideanLin (A.toEuclideanLin u) =
        u - S.toEuclideanLin ((G⁻¹ * Sᵀ * A).toEuclideanLin u) := by
      rw [invPriorPosteriorCov_def, map_sub, LinearMap.sub_apply,
        (inv_toEuclideanLin_apply hA.isUnit u).1]
      simp only [G, Matrix.mul_assoc, toEuclideanLin_mul_apply]
    have hu_eq : u = S.toEuclideanLin ((G⁻¹ * Sᵀ * A).toEuclideanLin u) := by
      rw [hAu, hv] at hcov_u; exact sub_eq_zero.mp hcov_u.symm
    have hu_mem : u ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m := by
      rw [← hrangeS, hu_eq]; exact ⟨_, rfl⟩
    exact ⟨u, hu_mem, hAu⟩
  · rintro ⟨u, hu, rfl⟩
    rw [← hrangeS] at hu; rcases hu with ⟨y, rfl⟩
    have hmul : invPriorPosteriorCov A S * A * S = (0 : Matrix (Fin d) (Fin m) ℝ) := by
      rw [invPriorPosteriorCov_def, Matrix.sub_mul, Matrix.sub_mul, Matrix.nonsing_inv_mul A hA_det,
        Matrix.one_mul]
      have h2 : S * (Sᵀ * A * S)⁻¹ * Sᵀ * A * S = S := by
        calc S * (Sᵀ * A * S)⁻¹ * Sᵀ * A * S = S * (G⁻¹ * G) := by simp only [G, Matrix.mul_assoc]
          _ = S * (1 : Matrix (Fin m) (Fin m) ℝ) := by rw [Matrix.nonsing_inv_mul G hG_det]
          _ = S := Matrix.mul_one S
      rw [h2, sub_self]
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hmul]; simp

/-- Under the inverse prior and full Krylov grade, the posterior covariance
$\Sigma_m = A^{-1} - S_m (S_m^\top A S_m)^{-1} S_m^\top$ has rank $d - m$
(Theorem `\label{thm:posterior_support}`, rank part). -/
theorem rank_invPriorPosteriorCov {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    (hm : m ≤ d) :
    (invPriorPosteriorCov A (dirMatrixOfSeq (invPriorDir A b x₀) m)).rank = d - m := by
  have hrank :
      (invPriorPosteriorCov A (dirMatrixOfSeq (invPriorDir A b x₀) m)).rank +
        Module.finrank ℝ (LinearMap.ker (invPriorPosteriorCov A
          (dirMatrixOfSeq (invPriorDir A b x₀) m)).toEuclideanLin) = d := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    simpa using LinearMap.finrank_range_add_finrank_ker
      (invPriorPosteriorCov A (dirMatrixOfSeq (invPriorDir A b x₀) m)).toEuclideanLin
  have hker_fin :
      Module.finrank ℝ (LinearMap.ker (invPriorPosteriorCov A
        (dirMatrixOfSeq (invPriorDir A b x₀) m)).toEuclideanLin) = m := by
    rw [ker_invPriorPosteriorCov hA b x₀ hgrade hm]
    let eA : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearEquiv.ofLinearMap A.toEuclideanLin A⁻¹.toEuclideanLin
        (by ext v i; simp [inv_toEuclideanLin_apply hA.isUnit v])
        (by ext v i; simp [inv_toEuclideanLin_apply hA.isUnit v])
    have hmap :
        (Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m).map
            A.toEuclideanLin =
          (Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m).map
            (eA : _ →ₗ[ℝ] _) := rfl
    rw [hmap, eA.finrank_map_eq, finrank_krylovSubspace_of_krylovGrade_eq hgrade m hm]
  rw [hker_fin] at hrank; exact Nat.eq_sub_of_add_eq hrank

/-- Counterexample showing that for $d = 2$, $m = 1$, $A = \mathrm{diag}(1, 2)$, $b = (1, 2)^\top$,
and $x_0 = 0$, the matrix $A$ is positive definite with Krylov grade $2$, yet the null space of
$\Sigma_1$ is not $K_1(A, r_0)$. -/
theorem exists_ker_invPriorPosteriorCov_ne_krylovSubspace :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x₀ : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = 2 ∧
        LinearMap.ker
            (invPriorPosteriorCov A (dirMatrixOfSeq (invPriorDir A b x₀) 1)).toEuclideanLin ≠
          Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2)
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hr₀ : b - A.toEuclideanLin x₀ = b := by simp [x₀]
  have hAb : A.toEuclideanLin b = WithLp.toLp 2 ![1, 4] := by
    ext i; fin_cases i
    · simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    · simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]; norm_num
  have hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = 2 := by
    rw [hr₀, krylovGrade_eq_iff_linearIndependent, Fintype.linearIndependent_iff]
    intro c hc i
    have hc0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have hc1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    rw [Fin.sum_univ_two] at hc0 hc1
    simp only [Fin.val_zero, pow_zero, one_apply_eq_self, Fin.val_one, pow_one, hAb,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc0 hc1
    have h0 : c 0 = 0 := by linarith
    have h1 : c 1 = 0 := by linarith
    fin_cases i <;> [exact h0; exact h1]
  have hker_ne : LinearMap.ker
      (invPriorPosteriorCov A (dirMatrixOfSeq (invPriorDir A b x₀) 1)).toEuclideanLin ≠
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) 1 := by
    intro heq
    have hker_eq := ker_invPriorPosteriorCov hA b x₀ hgrade (by norm_num : 1 ≤ 2)
    have hAb_mem : A.toEuclideanLin b ∈
        (Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) 1).map
          A.toEuclideanLin := by
      refine Submodule.mem_map_of_mem ?_
      rw [hr₀]
      exact Module.End.mem_krylovSubspace_self (le_rfl : 1 ≤ 1)
    rw [← hker_eq, heq, hr₀, Module.End.krylovSubspace_one, Submodule.mem_span_singleton] at hAb_mem
    rcases hAb_mem with ⟨c, hc⟩
    have hc0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have hc1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    rw [hAb] at hc0 hc1
    simp only [PiLp.smul_apply, smul_eq_mul, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hc0 hc1
    linarith
  exact ⟨A, b, x₀, hA, hgrade, hker_ne⟩

end Papers.arxiv_2504_04247

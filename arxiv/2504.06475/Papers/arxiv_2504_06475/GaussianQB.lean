module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Camaño, Ethan N. Epperly, Joel A.
   Tropp, "Successive randomized compression: A randomized algorithm for the compressed MPO-MPS
   product", arXiv:2504.06475 (v2), https://arxiv.org/abs/2504.06475, DOI:
   https://doi.org/10.22331/q-2026-03-10-2022. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06475.Defs

import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Theorem 1: Gaussian Randomized QB Approximation (`arXiv:2504.06475v2`)

This module formalizes Theorem 1 (`thm:gaussian`) of Camaño–Epperly–Tropp (*Successive randomized
compression: A randomized algorithm for the compressed MPO-MPS product*, `arXiv:2504.06475v2`,
Section 2.1, citing Halko–Martinsson–Tropp Theorem 10.5 and Tropp–Yurtsever–Udell–Cevher Fact A.2)
under standard Lean axioms:

1. **Deterministic structural bound (HMT Theorem 9.1)** over `[RCLike 𝕜]` (`ℝ` and `ℂ`), built from
   `LinearMap.rightSingularBasis` and `Matrix.bestRankApprox`.
2. **Complex Gaussian Theorem 1 (`α = 0`)**: almost sure exact recovery when `A.rank ≤ p`, and the
   expected squared Frobenius error bound `(1 + r / (p - r)) * ‖A - A_r‖_F²` for `r + 1 ≤ p`.
3. **Real Gaussian Theorem 1 (`α = 1`)**: almost sure exact recovery for both real matrices under
   `TauCeti.Probability.stdGaussianMatrix` and complex matrices under `realGaussianComplexMatrix`,
   plus the expected squared Frobenius error bound `(1 + r / (p - r - 1)) * ‖A - A_r‖_F²` for
   real `A` (`r + 2 ≤ p`, matching the cited references `[HMT11, Thm 10.5]` and
   `[TYUC17a, Fact A.2]`).
4. **Joint non-vacuity witness** on `Fin 3 × Fin 4` (`r = 1, p = 3`) with `A ≠ 0` and
   `A - Matrix.bestRankApprox 1 A ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06475

open scoped BigOperators ComplexOrder Matrix
open Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

/-! ### 1. Right Singular Vector Splitting and Deterministic HMT Theorem 9.1 -/

section DeterministicHMT

private def finSplitEquiv {N r : ℕ} (hr : r ≤ N) : Fin r ⊕ Fin (N - r) ≃ Fin N :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))

private lemma finSplitEquiv_inl {N r : ℕ} (hr : r ≤ N) (j : Fin r) :
    finSplitEquiv hr (Sum.inl j) = Fin.castLE hr j := by ext; simp [finSplitEquiv]

private lemma finSplitEquiv_inr {N r : ℕ} (hr : r ≤ N) (k : Fin (N - r)) :
    finSplitEquiv hr (Sum.inr k) = ⟨r + k.1, by omega⟩ := by ext; simp [finSplitEquiv]

/-- Unitary matrix whose columns are the ordered right singular basis vectors of
`A : Matrix (Fin M) (Fin N) 𝕜`. -/
def rightSingularUnitary {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ} (A : Matrix (Fin M) (Fin N) 𝕜) :
    Matrix (Fin N) (Fin N) 𝕜 :=
  let v := A.toEuclideanLin.rightSingularBasis.reindex (finCongr finrank_euclideanSpace_fin)
  Matrix.of fun i j ↦ (v j).ofLp i

/-- Definitional unfolding of `rightSingularUnitary`. -/
theorem rightSingularUnitary_def {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) 𝕜) :
    rightSingularUnitary A =
      let v := A.toEuclideanLin.rightSingularBasis.reindex (finCongr finrank_euclideanSpace_fin)
      Matrix.of fun i j ↦ (v j).ofLp i := by rfl

/-- The columns of `rightSingularUnitary A` are orthonormal: `Vᴴ * V = 1`. -/
theorem rightSingularUnitary_conjTranspose_mul_self {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) 𝕜) :
    (rightSingularUnitary A)ᴴ * rightSingularUnitary A = 1 := by
  let v := A.toEuclideanLin.rightSingularBasis.reindex (finCongr finrank_euclideanSpace_fin)
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp v.orthonormal j₁ j₂,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [rightSingularUnitary_def, v, mul_comm]

/-- `rightSingularUnitary A` is unitary on both sides: `V * Vᴴ = 1`. -/
theorem mul_conjTranspose_rightSingularUnitary {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) 𝕜) :
    rightSingularUnitary A * (rightSingularUnitary A)ᴴ = 1 :=
  mul_eq_one_comm.mp (rightSingularUnitary_conjTranspose_mul_self A)

/-- The top `r` right singular vectors `V₁ : Matrix (Fin N) (Fin r) 𝕜` of `A` when `r ≤ N`. -/
def topRightSingularVecs {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ} (A : Matrix (Fin M) (Fin N) 𝕜)
    (r : ℕ) (hr : r ≤ N) : Matrix (Fin N) (Fin r) 𝕜 :=
  Matrix.of fun i j ↦ rightSingularUnitary A i (Fin.castLE hr j)

/-- Definitional unfolding of `topRightSingularVecs`. -/
theorem topRightSingularVecs_def {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) 𝕜) (r : ℕ) (hr : r ≤ N) :
    topRightSingularVecs A r hr =
      Matrix.of fun i j ↦ rightSingularUnitary A i (Fin.castLE hr j) := by rfl

/-- Entrywise evaluation of `topRightSingularVecs`. -/
@[simp] theorem topRightSingularVecs_apply {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) 𝕜) (r : ℕ) (hr : r ≤ N) (i : Fin N) (j : Fin r) :
    topRightSingularVecs A r hr i j = rightSingularUnitary A i (Fin.castLE hr j) := by rfl

/-- The remaining `N - r` right singular vectors `V₂ : Matrix (Fin N) (Fin (N - r)) 𝕜` of `A`. -/
def tailRightSingularVecs {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ} (A : Matrix (Fin M) (Fin N) 𝕜)
    (r : ℕ) (hr : r ≤ N) : Matrix (Fin N) (Fin (N - r)) 𝕜 :=
  Matrix.of fun i k ↦ rightSingularUnitary A i ⟨r + k.1, by omega⟩

/-- Definitional unfolding of `tailRightSingularVecs`. -/
theorem tailRightSingularVecs_def {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) 𝕜) (r : ℕ) (hr : r ≤ N) :
    tailRightSingularVecs A r hr =
      Matrix.of fun i k ↦ rightSingularUnitary A i ⟨r + k.1, by omega⟩ := by rfl

/-- Entrywise evaluation of `tailRightSingularVecs`. -/
@[simp] theorem tailRightSingularVecs_apply {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) 𝕜) (r : ℕ) (hr : r ≤ N) (i : Fin N) (k : Fin (N - r)) :
    tailRightSingularVecs A r hr i k = rightSingularUnitary A i ⟨r + k.1, by omega⟩ := by rfl

/-- `topRightSingularVecs` has orthonormal columns: `V₁ᴴ * V₁ = 1`. -/
theorem topRightSingularVecs_conjTranspose_mul_self {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) 𝕜) (r : ℕ) (hr : r ≤ N) :
    (topRightSingularVecs A r hr)ᴴ * topRightSingularVecs A r hr = 1 := by
  ext j₁ j₂
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using congrFun (congrFun
    (rightSingularUnitary_conjTranspose_mul_self A) (Fin.castLE hr j₁)) (Fin.castLE hr j₂)

/-- `tailRightSingularVecs` has orthonormal columns: `V₂ᴴ * V₂ = 1`. -/
theorem tailRightSingularVecs_conjTranspose_mul_self {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) 𝕜) (r : ℕ) (hr : r ≤ N) :
    (tailRightSingularVecs A r hr)ᴴ * tailRightSingularVecs A r hr = 1 := by
  ext k₁ k₂
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using congrFun (congrFun
    (rightSingularUnitary_conjTranspose_mul_self A) ⟨r + k₁.1, by omega⟩) ⟨r + k₂.1, by omega⟩

/-- Orthogonality of top and tail right singular vectors: `V₁ᴴ * V₂ = 0`. -/
theorem topRightSingularVecs_conjTranspose_mul_tailRightSingularVecs {𝕜 : Type*} [RCLike 𝕜]
    {M N : ℕ} (A : Matrix (Fin M) (Fin N) 𝕜) (r : ℕ) (hr : r ≤ N) :
    (topRightSingularVecs A r hr)ᴴ * tailRightSingularVecs A r hr = 0 := by
  ext j k
  have hne : (Fin.castLE hr j : Fin N) ≠ ⟨r + k.1, by omega⟩ := fun heq ↦ by
    have hv := congrArg Fin.val heq; dsimp at hv; omega
  simpa [Matrix.mul_apply, Matrix.one_apply, hne] using congrFun (congrFun
    (rightSingularUnitary_conjTranspose_mul_self A) (Fin.castLE hr j)) ⟨r + k.1, by omega⟩

/-- Orthogonality of tail and top right singular vectors: `V₂ᴴ * V₁ = 0`. -/
theorem tailRightSingularVecs_conjTranspose_mul_topRightSingularVecs {𝕜 : Type*} [RCLike 𝕜]
    {M N : ℕ} (A : Matrix (Fin M) (Fin N) 𝕜) (r : ℕ) (hr : r ≤ N) :
    (tailRightSingularVecs A r hr)ᴴ * topRightSingularVecs A r hr = 0 := by
  simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose
    (topRightSingularVecs_conjTranspose_mul_tailRightSingularVecs A r hr)

/-- Completeness of the right singular splitting: `V₁ * V₁ᴴ + V₂ * V₂ᴴ = 1`. -/
theorem topRightSingularVecs_mul_add_tailRightSingularVecs_mul {𝕜 : Type*} [RCLike 𝕜]
    {M N : ℕ} (A : Matrix (Fin M) (Fin N) 𝕜) (r : ℕ) (hr : r ≤ N) :
    topRightSingularVecs A r hr * (topRightSingularVecs A r hr)ᴴ +
        tailRightSingularVecs A r hr * (tailRightSingularVecs A r hr)ᴴ = 1 := by
  ext i₁ i₂
  rw [← congrFun (congrFun (mul_conjTranspose_rightSingularUnitary A) i₁) i₂, Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    (Fintype.sum_equiv (finSplitEquiv hr)
      (fun x ↦ rightSingularUnitary A i₁ (finSplitEquiv hr x) *
        (rightSingularUnitary A)ᴴ (finSplitEquiv hr x) i₂)
      (fun j ↦ rightSingularUnitary A i₁ j * (rightSingularUnitary A)ᴴ j i₂)
      fun _ ↦ rfl).symm,
    Fintype.sum_sum_type]
  simp [finSplitEquiv_inl, finSplitEquiv_inr]

/-- Exact Frobenius norm of the tail singular block `A * V₂`:
`matrixFrobNorm (A * V₂) ^ 2 = matrixFrobNorm (A - Matrix.bestRankApprox r A) ^ 2`. -/
theorem matrixFrobNorm_mul_tailRightSingularVecs_sq {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) 𝕜) (r : ℕ) (hr : r ≤ N) :
    Matrix.matrixFrobNorm (A * tailRightSingularVecs A r hr) ^ 2 =
      Matrix.matrixFrobNorm (A - Matrix.bestRankApprox r A) ^ 2 := by
  let e : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin N))) ≃ Fin N :=
    finCongr finrank_euclideanSpace_fin
  have hcol (k : Fin (N - r)) :
      ∑ i : Fin M, ‖(A * tailRightSingularVecs A r hr) i k‖ ^ 2 =
        A.toEuclideanLin.singularValues (r + k.1) ^ 2 := by
    have hvec (i : Fin M) : (A * tailRightSingularVecs A r hr) i k =
        (A.toEuclideanLin (A.toEuclideanLin.rightSingularBasis
          (e.symm ⟨r + k.1, by omega⟩))).ofLp i := by
      simp [Matrix.mul_apply, rightSingularUnitary_def, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, e]
    simp_rw [hvec]; rw [← EuclideanSpace.norm_sq_eq (𝕜 := 𝕜),
      A.toEuclideanLin.norm_apply_rightSingularBasis (e.symm ⟨r + k.1, by omega⟩)]
    simp [e]
  rw [Matrix.matrixFrobNorm_sq, Finset.sum_comm]; simp_rw [hcol]
  rw [← Matrix.matrixFrobNorm_neg (A - Matrix.bestRankApprox r A), neg_sub,
    Matrix.matrixFrobNorm_bestRankApprox_sub_sq, Fintype.card_fin, Fintype.card_fin]
  symm
  refine Finset.sum_bij_ne_zero (fun j hj _ ↦ ⟨j.1 - r, by
    have hlt := Nat.lt_of_lt_of_le j.2 (min_le_left N M)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ _ j₂ hj₂ _ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      ext; have hv := congrArg Fin.val h; dsimp at hv; omega)
    (fun k _ hne ↦ by
      have hltM : r + k.1 < M := by
        by_contra hge; push Not at hge
        exact hne (by simp [A.toEuclideanLin.singularValues_of_finrank_le_right
          (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := M) ▸ hge)])
      refine ⟨⟨r + k.1, lt_min (by omega) hltM⟩, ?_, hne, by ext; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun j hj _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      congr 1; exact congrArg A.toEuclideanLin.singularValues (by dsimp; omega))

private lemma matrixFrobNorm_add_sq_of_mul_conjTranspose_eq_zero {𝕜 : Type*} [RCLike 𝕜]
    {m n : Type*} [Fintype m] [Fintype n] {P Q : Matrix m n 𝕜} (h : P * Qᴴ = 0) :
    Matrix.matrixFrobNorm (P + Q) ^ 2 =
      Matrix.matrixFrobNorm P ^ 2 + Matrix.matrixFrobNorm Q ^ 2 := by
  simpa [← Matrix.conjTranspose_add] using
    matrixFrobNorm_add_sq_of_conjTranspose_mul_eq_zero (by simpa using h : (Pᴴ)ᴴ * Qᴴ = 0)

/-- **Deterministic structural bound (Halko–Martinsson–Tropp Theorem 9.1)**:
for any `A : Matrix (Fin M) (Fin N) 𝕜`, `Ω : Matrix (Fin N) (Fin p) 𝕜`, and `r ≤ N`, if
`Ω₁ = V₁ᴴ * Ω` has invertible Gram matrix `Ω₁ * Ω₁ᴴ`, then the squared Frobenius error is at
most `‖A - bestRankApprox r A‖_F² + ‖A * V₂ * Ω₂ * Ω₁ᴴ * (Ω₁ * Ω₁ᴴ)⁻¹‖_F²`. -/
theorem hmt_deterministic_frob_bound {𝕜 : Type*} [RCLike 𝕜] {M N p r : ℕ}
    (A : Matrix (Fin M) (Fin N) 𝕜) (Ω : Matrix (Fin N) (Fin p) 𝕜) (hr : r ≤ N)
    (hΩ₁ : IsUnit ((topRightSingularVecs A r hr)ᴴ * Ω *
      ((topRightSingularVecs A r hr)ᴴ * Ω)ᴴ).det) :
    Matrix.matrixFrobNorm (A - randomizedQB A Ω) ^ 2 ≤
      Matrix.matrixFrobNorm (A - Matrix.bestRankApprox r A) ^ 2 +
        Matrix.matrixFrobNorm
          (A * tailRightSingularVecs A r hr * ((tailRightSingularVecs A r hr)ᴴ * Ω) *
            ((topRightSingularVecs A r hr)ᴴ * Ω)ᴴ *
            (((topRightSingularVecs A r hr)ᴴ * Ω) *
              ((topRightSingularVecs A r hr)ᴴ * Ω)ᴴ)⁻¹) ^ 2 := by
  let V₁ := topRightSingularVecs A r hr; let V₂ := tailRightSingularVecs A r hr
  let Ω₁ := V₁ᴴ * Ω; let Ω₂ := V₂ᴴ * Ω
  let F := Ω₂ * Ω₁ᴴ * (Ω₁ * Ω₁ᴴ)⁻¹; let X := Ω₁ᴴ * (Ω₁ * Ω₁ᴴ)⁻¹ * V₁ᴴ
  have hsplit := topRightSingularVecs_mul_add_tailRightSingularVecs_mul A r hr
  have hAΩX : A * Ω * X = A * V₁ * V₁ᴴ + A * V₂ * F * V₁ᴴ := by
    calc A * Ω * X = A * ((V₁ * V₁ᴴ + V₂ * V₂ᴴ) * Ω) * X := by rw [hsplit, Matrix.one_mul]
      _ = A * V₁ * ((Ω₁ * Ω₁ᴴ) * (Ω₁ * Ω₁ᴴ)⁻¹) * V₁ᴴ +
            A * V₂ * (Ω₂ * Ω₁ᴴ * (Ω₁ * Ω₁ᴴ)⁻¹) * V₁ᴴ := by
          simp only [Ω₁, Ω₂, X, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      _ = A * V₁ * V₁ᴴ + A * V₂ * F * V₁ᴴ := by rw [Matrix.mul_nonsing_inv _ hΩ₁, Matrix.mul_one]
  have hsub : A - A * Ω * X = A * V₂ * V₂ᴴ + -(A * V₂ * F * V₁ᴴ) := by
    have hA : A = A * V₁ * V₁ᴴ + A * V₂ * V₂ᴴ := by
      calc A = A * (V₁ * V₁ᴴ + V₂ * V₂ᴴ) := by rw [hsplit, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_add, Matrix.mul_assoc]
    calc A - A * Ω * X
        = (A * V₁ * V₁ᴴ + A * V₂ * V₂ᴴ) - (A * V₁ * V₁ᴴ + A * V₂ * F * V₁ᴴ) := by
            rw [hAΩX]; exact congrArg (· - _) hA
      _ = A * V₂ * V₂ᴴ + -(A * V₂ * F * V₁ᴴ) := by abel
  have horth : (A * V₂ * V₂ᴴ) * (-(A * V₂ * F * V₁ᴴ))ᴴ = 0 := by
    simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.mul_assoc]
    rw [show A * (V₂ * (V₂ᴴ * (V₁ * (Fᴴ * (V₂ᴴ * Aᴴ))))) =
        A * V₂ * (V₂ᴴ * V₁) * (Fᴴ * (V₂ᴴ * Aᴴ)) by simp only [Matrix.mul_assoc],
      tailRightSingularVecs_conjTranspose_mul_topRightSingularVecs, Matrix.mul_zero,
      Matrix.zero_mul, neg_zero]
  have hP := matrixFrobNorm_mul_right_coisometry (A * V₂)
    (by simpa using tailRightSingularVecs_conjTranspose_mul_self A r hr : V₂ᴴ * (V₂ᴴ)ᴴ = 1)
  have hQ : Matrix.matrixFrobNorm (-(A * V₂ * F * V₁ᴴ)) = Matrix.matrixFrobNorm (A * V₂ * F) := by
    rw [Matrix.matrixFrobNorm_neg]; exact matrixFrobNorm_mul_right_coisometry (A * V₂ * F)
      (by simpa using topRightSingularVecs_conjTranspose_mul_self A r hr : V₁ᴴ * (V₁ᴴ)ᴴ = 1)
  calc Matrix.matrixFrobNorm (A - randomizedQB A Ω) ^ 2
      ≤ Matrix.matrixFrobNorm (A - A * Ω * X) ^ 2 := matrixFrobNorm_sub_randomizedQB_sq_le A Ω X
    _ = Matrix.matrixFrobNorm (A * V₂ * V₂ᴴ) ^ 2 +
          Matrix.matrixFrobNorm (-(A * V₂ * F * V₁ᴴ)) ^ 2 := by
        rw [hsub, matrixFrobNorm_add_sq_of_mul_conjTranspose_eq_zero horth]
    _ = Matrix.matrixFrobNorm (A - Matrix.bestRankApprox r A) ^ 2 +
          Matrix.matrixFrobNorm (A * V₂ * F) ^ 2 := by
        rw [hP, hQ, matrixFrobNorm_mul_tailRightSingularVecs_sq A r hr]
    _ = _ := by simp only [F, Ω₁, Ω₂, V₁, V₂, Matrix.mul_assoc]

/-- Exact recovery criterion from top-`A.rank` right singular vectors: if `Ω₁ = V₁ᴴ * Ω` has
invertible `Ω₁ * Ω₁ᴴ`, then `randomizedQB A Ω = A`. -/
theorem randomizedQB_eq_self_of_topRightSingularVecs_gram_isUnit {𝕜 : Type*} [RCLike 𝕜]
    {M N p : ℕ} (A : Matrix (Fin M) (Fin N) 𝕜) (Ω : Matrix (Fin N) (Fin p) 𝕜)
    (hΩ₁ : IsUnit ((topRightSingularVecs A A.rank (A.rank_le_card_width.trans_eq
      (Fintype.card_fin N)))ᴴ * Ω *
      ((topRightSingularVecs A A.rank (A.rank_le_card_width.trans_eq
        (Fintype.card_fin N)))ᴴ * Ω)ᴴ).det) :
    randomizedQB A Ω = A := by
  have hrN : A.rank ≤ N := A.rank_le_card_width.trans_eq (Fintype.card_fin N)
  have hAV₂ : A * tailRightSingularVecs A A.rank hrN = 0 :=
    Matrix.matrixFrobNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp (by
      rw [matrixFrobNorm_mul_tailRightSingularVecs_sq,
        Matrix.bestRankApprox_eq_self_of_rank_le le_rfl, sub_self, Matrix.matrixFrobNorm_zero,
        zero_pow two_ne_zero]))
  have hle := hmt_deterministic_frob_bound A Ω hrN hΩ₁
  rw [Matrix.bestRankApprox_eq_self_of_rank_le le_rfl, sub_self, Matrix.matrixFrobNorm_zero,
    zero_pow two_ne_zero, zero_add, hAV₂, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
    Matrix.matrixFrobNorm_zero, zero_pow two_ne_zero] at hle
  exact (sub_eq_zero.mp (Matrix.matrixFrobNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp
    (le_antisymm hle (sq_nonneg _))))).symm

end DeterministicHMT

/-! ### 2. Shared Fubini-Projection Expectation Pipeline -/

section SharedExpectation

private lemma measurable_conjTranspose_rclike {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} :
    Measurable (Matrix.conjTranspose : Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin n) (Fin m) 𝕜) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ continuous_star.measurable.comp Matrix.measurable_apply

private lemma ae_prod_isUnit_det_mul_conjTranspose {𝕜 : Type*} [RCLike 𝕜] {r p K : ℕ}
    {μ₁ : Measure (Matrix (Fin r) (Fin p) 𝕜)} (μ₂ : Measure (Matrix (Fin K) (Fin p) 𝕜))
    [SFinite μ₂] (h : ∀ᵐ Ω₁ ∂μ₁, IsUnit (Ω₁ * Ω₁ᴴ).det) :
    ∀ᵐ q ∂(μ₁.prod μ₂), IsUnit (q.1 * q.1ᴴ).det := by
  have hdet : Measurable (fun q : Matrix (Fin r) (Fin p) 𝕜 × Matrix (Fin K) (Fin p) 𝕜 ↦
      (q.1 * q.1ᴴ).det) :=
    (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_det.measurable.comp
      measurable_fst
  have hms : MeasurableSet
      {q : Matrix (Fin r) (Fin p) 𝕜 × Matrix (Fin K) (Fin p) 𝕜 | IsUnit (q.1 * q.1ᴴ).det} :=
    ((measurableSet_singleton (0 : 𝕜)).compl.preimage hdet).congr (by
      ext q; simp [isUnit_iff_ne_zero])
  rw [Measure.ae_prod_iff_ae_ae hms]
  filter_upwards [h] with Ω₁ hΩ₁; exact Filter.Eventually.of_forall fun _ ↦ hΩ₁

private lemma expected_frob_error_le_of_split {𝕜 : Type*} [RCLike 𝕜] {M N p r : ℕ}
    (A : Matrix (Fin M) (Fin N) 𝕜) (hrN : r ≤ N)
    {μ : Measure (Matrix (Fin N) (Fin p) 𝕜)} [IsProbabilityMeasure μ]
    {μ₁ : Measure (Matrix (Fin r) (Fin p) 𝕜)} [IsProbabilityMeasure μ₁]
    {μ₂ : Measure (Matrix (Fin (N - r)) (Fin p) 𝕜)} [IsProbabilityMeasure μ₂]
    (hmp : MeasurePreserving
      (fun Ω : Matrix (Fin N) (Fin p) 𝕜 ↦
        ((topRightSingularVecs A r hrN)ᴴ * Ω, (tailRightSingularVecs A r hrN)ᴴ * Ω))
      μ (μ₁.prod μ₂))
    (hae_Ω₁ : ∀ᵐ Ω₁ ∂μ₁, IsUnit (Ω₁ * Ω₁ᴴ).det)
    (hint_tr : Integrable (fun Ω₁ : Matrix (Fin r) (Fin p) 𝕜 ↦
      RCLike.re ((Ω₁ * Ω₁ᴴ)⁻¹).trace) μ₁)
    {c : ℝ}
    (hval_tr : ∫ Ω₁ : Matrix (Fin r) (Fin p) 𝕜, RCLike.re ((Ω₁ * Ω₁ᴴ)⁻¹).trace ∂μ₁ = c)
    (hfiber_base : ∀ (T : Matrix (Fin M) (Fin (N - r)) 𝕜) (C : Matrix (Fin p) (Fin r) 𝕜),
      Integrable (fun Ω₂ : Matrix (Fin (N - r)) (Fin p) 𝕜 ↦
        Matrix.matrixFrobNorm (T * Ω₂ * C) ^ 2) μ₂ ∧
      ∫ Ω₂ : Matrix (Fin (N - r)) (Fin p) 𝕜,
        Matrix.matrixFrobNorm (T * Ω₂ * C) ^ 2 ∂μ₂ =
          Matrix.matrixFrobNorm T ^ 2 * Matrix.matrixFrobNorm C ^ 2) :
    ∫ Ω, Matrix.matrixFrobNorm (A - randomizedQB A Ω) ^ 2 ∂μ ≤
      (1 + c) * Matrix.matrixFrobNorm (A - Matrix.bestRankApprox r A) ^ 2 := by
  have hint_lhs : Integrable (fun Ω ↦ Matrix.matrixFrobNorm (A - randomizedQB A Ω) ^ 2) μ :=
    (integrable_const (Matrix.matrixFrobNorm A ^ 2)).mono'
      (measurable_matrixFrobNorm_sub_randomizedQB_sq A).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact matrixFrobNorm_sub_randomizedQB_sq_le_self A Ω)
  let V₁ := topRightSingularVecs A r hrN; let V₂ := tailRightSingularVecs A r hrN
  let T := A * V₂
  let g : Matrix (Fin r) (Fin p) 𝕜 × Matrix (Fin (N - r)) (Fin p) 𝕜 → ℝ := fun q ↦
    Matrix.matrixFrobNorm (T * q.2 * q.1ᴴ * (q.1 * q.1ᴴ)⁻¹) ^ 2
  have hg_meas : Measurable g := by
    let P := Matrix (Fin r) (Fin p) 𝕜 × Matrix (Fin (N - r)) (Fin p) 𝕜
    have hfst : Measurable (Prod.fst : P → _) := measurable_fst
    have hsnd : Measurable (Prod.snd : P → _) := measurable_snd
    have hct : Measurable (Matrix.conjTranspose :
        Matrix (Fin r) (Fin p) 𝕜 → Matrix (Fin p) (Fin r) 𝕜) :=
      measurable_conjTranspose_rclike
    exact (Matrix.continuous_matrixFrobNorm.measurable.comp (measurable_matrix_mul.comp
      ((measurable_matrix_mul.comp ((measurable_matrix_mul.comp
        ((measurable_const (a := T)).prodMk hsnd)).prodMk (hct.comp hfst))).prodMk
        (measurable_matrix_inv.comp (measurable_matrix_mul.comp
          (hfst.prodMk (hct.comp hfst))))))).pow_const 2
  have hfiber (Ω₁ : Matrix (Fin r) (Fin p) 𝕜) (hΩ₁ : IsUnit (Ω₁ * Ω₁ᴴ).det) :
      Integrable (fun Ω₂ ↦ g (Ω₁, Ω₂)) μ₂ ∧
      ∫ Ω₂, g (Ω₁, Ω₂) ∂μ₂ = Matrix.matrixFrobNorm T ^ 2 * RCLike.re ((Ω₁ * Ω₁ᴴ)⁻¹).trace := by
    let C := Ω₁ᴴ * (Ω₁ * Ω₁ᴴ)⁻¹
    rw [show (fun Ω₂ ↦ g (Ω₁, Ω₂)) = fun Ω₂ ↦ Matrix.matrixFrobNorm (T * Ω₂ * C) ^ 2 from
      funext fun Ω₂ ↦ by simp [g, C, Matrix.mul_assoc]]
    obtain ⟨hi, hv⟩ := hfiber_base T C; refine ⟨hi, hv.trans ?_⟩
    rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul C, show Cᴴ * C = (Ω₁ * Ω₁ᴴ)⁻¹ by
      have hW_herm : (Ω₁ * Ω₁ᴴ)ᴴ = Ω₁ * Ω₁ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Cᴴ * C = (Ω₁ * Ω₁ᴴ)⁻¹ * ((Ω₁ * Ω₁ᴴ) * (Ω₁ * Ω₁ᴴ)⁻¹) := by
            simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.conjTranspose_nonsing_inv, hW_herm, Matrix.mul_assoc]
        _ = (Ω₁ * Ω₁ᴴ)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hΩ₁, Matrix.mul_one]]
  have hint_g : Integrable g (μ₁.prod μ₂) := by
    rw [integrable_prod_iff hg_meas.aestronglyMeasurable]
    refine ⟨by filter_upwards [hae_Ω₁] with Ω₁ hΩ₁; exact (hfiber Ω₁ hΩ₁).1, ?_⟩
    refine (hint_tr.const_mul (Matrix.matrixFrobNorm T ^ 2)).congr ?_
    filter_upwards [hae_Ω₁] with Ω₁ hΩ₁
    rw [show (fun Ω₂ : Matrix (Fin (N - r)) (Fin p) 𝕜 ↦ ‖g (Ω₁, Ω₂)‖) = fun Ω₂ ↦ g (Ω₁, Ω₂) from
      funext fun _ ↦ Real.norm_of_nonneg (sq_nonneg _), (hfiber Ω₁ hΩ₁).2]
  have hval_g : ∫ q, g q ∂(μ₁.prod μ₂) = Matrix.matrixFrobNorm T ^ 2 * c := by
    rw [integral_prod g hint_g]
    have hae_int : (fun Ω₁ ↦ ∫ Ω₂, g (Ω₁, Ω₂) ∂μ₂) =ᵐ[μ₁]
        fun Ω₁ ↦ Matrix.matrixFrobNorm T ^ 2 * RCLike.re ((Ω₁ * Ω₁ᴴ)⁻¹).trace := by
      filter_upwards [hae_Ω₁] with Ω₁ hΩ₁; exact (hfiber Ω₁ hΩ₁).2
    rw [integral_congr_ae hae_int, integral_const_mul, hval_tr]
  have hint_g_comp : Integrable (fun Ω ↦ g (V₁ᴴ * Ω, V₂ᴴ * Ω)) μ :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hmp.measurable.aemeasurable).mp
      (hmp.map_eq.symm ▸ hint_g)
  have hval_g_comp : ∫ Ω, g (V₁ᴴ * Ω, V₂ᴴ * Ω) ∂μ = Matrix.matrixFrobNorm T ^ 2 * c := by
    have hmap := integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable (μ := μ)
    rw [hmp.map_eq] at hmap; exact hmap.symm.trans hval_g
  have hae_det_Ω : ∀ᵐ Ω ∂μ, IsUnit ((V₁ᴴ * Ω) * (V₁ᴴ * Ω)ᴴ).det :=
    ae_of_ae_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ ae_prod_isUnit_det_mul_conjTranspose μ₂ hae_Ω₁)
  have hae_bound : (fun Ω ↦ Matrix.matrixFrobNorm (A - randomizedQB A Ω) ^ 2) ≤ᵐ[μ]
      fun Ω ↦ Matrix.matrixFrobNorm (A - Matrix.bestRankApprox r A) ^ 2 +
        g (V₁ᴴ * Ω, V₂ᴴ * Ω) := by
    filter_upwards [hae_det_Ω] with Ω hΩ
    simpa [g, T, V₁, V₂, Matrix.mul_assoc] using hmt_deterministic_frob_bound A Ω hrN hΩ
  calc ∫ Ω, Matrix.matrixFrobNorm (A - randomizedQB A Ω) ^ 2 ∂μ
      ≤ ∫ Ω, (Matrix.matrixFrobNorm (A - Matrix.bestRankApprox r A) ^ 2 +
          g (V₁ᴴ * Ω, V₂ᴴ * Ω)) ∂μ :=
        integral_mono_ae hint_lhs ((integrable_const _).add hint_g_comp) hae_bound
    _ = Matrix.matrixFrobNorm (A - Matrix.bestRankApprox r A) ^ 2 +
          Matrix.matrixFrobNorm T ^ 2 * c := by
        rw [integral_add (integrable_const _) hint_g_comp, integral_const, probReal_univ,
          one_smul, hval_g_comp]
    _ = (1 + c) * Matrix.matrixFrobNorm (A - Matrix.bestRankApprox r A) ^ 2 := by
        rw [matrixFrobNorm_mul_tailRightSingularVecs_sq A r hrN]; ring

end SharedExpectation

/-! ### 3. Complex Gaussian Theorem 1 (`α = 0`) -/

section ComplexGaussianTheorem1

private lemma map_measurableEquiv_injective {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) : Function.Injective (Measure.map e) := fun μ ν h ↦ by
  rw [← Measure.map_id (μ := μ), ← Measure.map_id (μ := ν),
    show id = e.symm ∘ e from (funext e.left_inv).symm,
    ← Measure.map_map e.symm.measurable e.measurable,
    ← Measure.map_map e.symm.measurable e.measurable, h]

private lemma map_star_properComplexGaussianMeasure_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun z : ι → ℂ ↦ star z) =
      properComplexGaussianMeasure (0 : ι → ℂ) 1 := by
  let d : ι ⊕ ι → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  let D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.diagonal d
  have hDmap (z : ι → ℂ) : complexToRealEuclidean ι (star z) =
      D.toEuclideanLin (complexToRealEuclidean ι z) := by
    ext k; rcases k with i | i <;> simp [D, d, Matrix.mulVec_diagonal]
  have hDcov : D * complexGaussianRealCovariance (1 : Matrix ι ι ℂ) * D.transpose =
      complexGaussianRealCovariance (1 : Matrix ι ι ℂ) := by
    rw [Matrix.diagonal_transpose]; ext a b; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases a with i | i <;> rcases b with j | j <;> by_cases hij : i = j <;>
      simp [d, hij, complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inl_inr,
        complexGaussianRealCovariance_inr_inl, complexGaussianRealCovariance_inr_inr]
  have hmap := map_affine_multivariateGaussian (complexToRealEuclidean ι (0 : ι → ℂ))
    ((posSemidef_complexGaussianRealCovariance_iff (1 : Matrix ι ι ℂ)).2
      Matrix.PosDef.one.posSemidef) D 0
  simp only [map_zero, add_zero, hDcov] at hmap
  let e := (complexToRealEuclidean ι).toHomeomorph.toMeasurableEquiv
  apply map_measurableEquiv_injective e
  have hstar_meas : Measurable (fun z : ι → ℂ ↦ star z) :=
    Measurable.of_eval fun i ↦ continuous_star.measurable.comp (measurable_pi_apply i)
  rw [show (e : (ι → ℂ) → EuclideanSpace ℝ (ι ⊕ ι)) = complexToRealEuclidean ι from rfl,
    Measure.map_map (by fun_prop) hstar_meas,
    show (complexToRealEuclidean ι ∘ fun z : ι → ℂ ↦ star z) =
      D.toEuclideanLin ∘ complexToRealEuclidean ι from funext hDmap,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_complexToRealEuclidean_properComplexGaussianMeasure]
  simpa using hmap

private lemma map_conjTranspose_stdComplexGaussianMatrix (r p : ℕ) :
    (stdComplexGaussianMatrix r p).map Matrix.conjTranspose = stdComplexGaussianMatrix p r := by
  let vecConj : Matrix (Fin p) (Fin r) ℂ ≃ᵐ (Fin p × Fin r → ℂ) :=
    { toFun := fun Z ↦ (Zᴴ).vec
      invFun := fun v ↦ Matrix.of fun i j ↦ star (v (i, j))
      left_inv := fun Z ↦ by ext i j; simp [Matrix.vec]
      right_inv := fun v ↦ by ext ⟨i, j⟩; simp [Matrix.vec]
      measurable_toFun := measurable_matrix_vec.comp measurable_conjTranspose_rclike
      measurable_invFun := Measurable.of_eval_matrix _ fun _ _ ↦
        continuous_star.measurable.comp (measurable_pi_apply _) }
  apply map_measurableEquiv_injective vecConj
  have hsub : (1 : Matrix (Fin r × Fin p) (Fin r × Fin p) ℂ).submatrix
      (Equiv.prodComm (Fin p) (Fin r)) (Equiv.prodComm (Fin p) (Fin r)) = 1 := by
    ext a b; simp [Matrix.one_apply]
  have hreidx := map_comp_properComplexGaussianMeasure (0 : Fin r × Fin p → ℂ)
    Matrix.PosDef.one.posSemidef (Equiv.prodComm (Fin p) (Fin r))
  rw [hsub, show (0 : Fin r × Fin p → ℂ) ∘ Equiv.prodComm (Fin p) (Fin r) = 0 from rfl] at hreidx
  have hm1 : Measurable (fun X : Matrix (Fin r) (Fin p) ℂ ↦ (Xᴴ).vec) :=
    measurable_matrix_vec.comp measurable_conjTranspose_rclike
  have hm2 : Measurable (fun w : Fin r × Fin p → ℂ ↦ w ∘ Equiv.prodComm (Fin p) (Fin r)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hm3 : Measurable (fun z : Fin p × Fin r → ℂ ↦ star z) :=
    Measurable.of_eval fun _ ↦ continuous_star.measurable.comp (measurable_pi_apply _)
  have hcoe : (vecConj : Matrix (Fin p) (Fin r) ℂ → Fin p × Fin r → ℂ) = fun Z ↦ (Zᴴ).vec := rfl
  have hcomp : ((fun Z : Matrix (Fin p) (Fin r) ℂ ↦ (Zᴴ).vec) ∘ Matrix.conjTranspose) =
      (fun z : Fin p × Fin r → ℂ ↦ star z) ∘
        (fun w : Fin r × Fin p → ℂ ↦ w ∘ Equiv.prodComm (Fin p) (Fin r)) ∘
        (fun X : Matrix (Fin r) (Fin p) ℂ ↦ (Xᴴ).vec) := by
    funext X; ext ⟨j, i⟩; simp [Matrix.vec]
  have hm_lhs : Measurable (fun Z : Matrix (Fin p) (Fin r) ℂ ↦ (Zᴴ).vec) :=
    measurable_matrix_vec.comp measurable_conjTranspose_rclike
  rw [hcoe, map_vec_conjTranspose_stdComplexGaussianMatrix,
    Measure.map_map hm_lhs measurable_conjTranspose_rclike, hcomp,
    ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1,
    map_vec_conjTranspose_stdComplexGaussianMatrix, hreidx,
    map_star_properComplexGaussianMeasure_one]

private lemma measurePreserving_splitRows_stdComplexGaussianMatrix {N r : ℕ} (p : ℕ)
    (hr : r ≤ N) :
    MeasurePreserving
      (fun Y : Matrix (Fin N) (Fin p) ℂ ↦
        (Matrix.of fun (i : Fin r) (j : Fin p) ↦ Y (Fin.castLE hr i) j,
         Matrix.of fun (k : Fin (N - r)) (j : Fin p) ↦ Y ⟨r + k.1, by omega⟩ j))
      (stdComplexGaussianMatrix N p)
      ((stdComplexGaussianMatrix r p).prod (stdComplexGaussianMatrix (N - r) p)) := by
  let ν := properComplexGaussianMeasure (0 : Fin p → ℂ) 1
  let Φ (M : ℕ) : (Fin M → Fin p → ℂ) ≃ᵐ Matrix (Fin M) (Fin p) ℂ :=
    { toFun := fun q ↦ Matrix.of fun i j ↦ star (q i j)
      invFun := fun X i j ↦ star (X i j)
      left_inv := fun q ↦ by ext i j; simp
      right_inv := fun X ↦ by ext i j; simp
      measurable_toFun := Measurable.of_eval_matrix _ fun i j ↦
        continuous_star.measurable.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
      measurable_invFun := Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
        continuous_star.measurable.comp Matrix.measurable_apply }
  have hmp_left (M : ℕ) : MeasurePreserving (Φ M) (Measure.pi fun _ : Fin M ↦ ν)
      (stdComplexGaussianMatrix M p) := ⟨(Φ M).measurable, by
    rw [stdComplexGaussianMatrix_def, complexGaussianMatrix_def]; congr 1; funext q; ext i j
    simp [Φ]⟩
  have hcomp := (((hmp_left r).prod (hmp_left (N - r))).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin r ⊕ Fin (N - r) ↦ ν))).comp
    (((measurePreserving_piCongrLeft (fun _ : Fin N ↦ ν) (finSplitEquiv hr)).symm _).comp
      ((hmp_left N).symm (Φ N)))
  convert hcomp using 1
  funext Y; refine Prod.ext ?_ ?_ <;> ext i j <;>
    simp [Φ, MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply, finSplitEquiv_inl,
      finSplitEquiv_inr]

private lemma measurePreserving_split_stdComplexGaussianMatrix {M N p r : ℕ}
    (A : Matrix (Fin M) (Fin N) ℂ) (hr : r ≤ N) :
    MeasurePreserving
      (fun Ω : Matrix (Fin N) (Fin p) ℂ ↦
        ((topRightSingularVecs A r hr)ᴴ * Ω, (tailRightSingularVecs A r hr)ᴴ * Ω))
      (stdComplexGaussianMatrix N p)
      ((stdComplexGaussianMatrix r p).prod (stdComplexGaussianMatrix (N - r) p)) := by
  let V := rightSingularUnitary A
  have hV_unit : Vᴴ * (Vᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact rightSingularUnitary_conjTranspose_mul_self A
  have hcomp := (measurePreserving_splitRows_stdComplexGaussianMatrix p hr).comp
    ⟨(continuous_const.matrix_mul continuous_id).measurable,
      map_mul_left_stdComplexGaussianMatrix N p hV_unit⟩
  convert hcomp using 1
  funext Ω; refine Prod.ext ?_ ?_ <;> ext i j <;> simp [V, Matrix.mul_apply]

private lemma ae_isUnit_det_mul_conjTranspose_stdComplexGaussianMatrix {r p : ℕ} (hrp : r ≤ p) :
    ∀ᵐ Ω₁ ∂stdComplexGaussianMatrix r p, IsUnit (Ω₁ * Ω₁ᴴ).det := by
  have h0 := ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix hrp
  rw [← map_conjTranspose_stdComplexGaussianMatrix r p] at h0
  filter_upwards [ae_of_ae_map measurable_conjTranspose_rclike.aemeasurable h0] with Ω₁ hΩ₁
  simpa using hΩ₁

private lemma integrable_and_integral_norm_sq_sum_mul_star_properComplex
    {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℂ) :
    Integrable (fun z : ι → ℂ ↦ ‖∑ q : ι, c q * star (z q)‖ ^ 2)
        (properComplexGaussianMeasure (0 : ι → ℂ) 1) ∧
      ∫ z : ι → ℂ, ‖∑ q : ι, c q * star (z q)‖ ^ 2
          ∂properComplexGaussianMeasure (0 : ι → ℂ) 1 = ∑ q : ι, ‖c q‖ ^ 2 := by
  let ν := properComplexGaussianMeasure (0 : ι → ℂ) 1
  have hlin : MemLp (fun z : ι → ℂ ↦ ∑ q : ι, c q * star (z q)) 2 ν :=
    memLp_finsetSum Finset.univ fun q _ ↦
      (memLp_apply_properComplexGaussianMeasure (0 : ι → ℂ) 1 q 2 (by simp)).star.const_mul _
  refine ⟨hlin.norm.integrable_sq, ?_⟩
  have hprod_int (q₁ q₂ : ι) :
      Integrable (fun z : ι → ℂ ↦ c q₁ * star (c q₂) * (z q₂ * star (z q₁))) ν :=
    ((memLp_apply_properComplexGaussianMeasure (0 : ι → ℂ) 1 q₂ 2 (by simp)).integrable_mul
      (memLp_apply_properComplexGaussianMeasure (0 : ι → ℂ) 1 q₁ 2 (by simp)).star).const_mul _
  have hsum_int : Integrable (fun z : ι → ℂ ↦
      ∑ q₁ : ι, ∑ q₂ : ι, c q₁ * star (c q₂) * (z q₂ * star (z q₁))) ν :=
    integrable_finsetSum Finset.univ fun q₁ _ ↦
      integrable_finsetSum Finset.univ fun q₂ _ ↦ hprod_int q₁ q₂
  have hexp : (fun z : ι → ℂ ↦ ‖∑ q : ι, c q * star (z q)‖ ^ 2) =
      fun z ↦ Complex.reCLM (∑ q₁ : ι, ∑ q₂ : ι, c q₁ * star (c q₂) * (z q₂ * star (z q₁))) := by
    funext z
    have hmul : ((‖∑ q : ι, c q * star (z q)‖ ^ 2 : ℝ) : ℂ) =
        (∑ q₁ : ι, c q₁ * star (z q₁)) * star (∑ q₂ : ι, c q₂ * star (z q₂)) := by
      rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
    have hre := congrArg Complex.re hmul
    rw [Complex.ofReal_re, star_sum, Finset.sum_mul] at hre
    rw [hre]; simp only [Complex.reCLM_apply, Finset.mul_sum, star_mul', star_star]
    exact congrArg Complex.re (Finset.sum_congr rfl fun q₁ _ ↦
      Finset.sum_congr rfl fun q₂ _ ↦ by ring)
  rw [hexp, Complex.reCLM.integral_comp_comm hsum_int,
    integral_finsetSum Finset.univ fun q₁ _ ↦
      integrable_finsetSum Finset.univ fun q₂ _ ↦ hprod_int q₁ q₂]
  have hcov (q₁ q₂ : ι) : ∫ z : ι → ℂ, z q₂ * star (z q₁) ∂ν = (1 : Matrix ι ι ℂ) q₂ q₁ := by
    simpa [ν, sub_zero] using integral_mul_conj_sub_properComplexGaussianMeasure
      (0 : ι → ℂ) Matrix.PosDef.one.posSemidef q₂ q₁
  have hval : (∑ q₁ : ι, ∫ z : ι → ℂ,
      ∑ q₂ : ι, c q₁ * star (c q₂) * (z q₂ * star (z q₁)) ∂ν) = ∑ q : ι, c q * star (c q) := by
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun q₂ _ ↦ hprod_int q₁ q₂]
    simp_rw [integral_const_mul, hcov, Matrix.one_apply]; simp [Finset.sum_ite_eq']
  rw [hval, Complex.reCLM_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma integrable_and_integral_matrixFrobNorm_mul_mul_sq_complex {M K p r : ℕ}
    (T : Matrix (Fin M) (Fin K) ℂ) (C : Matrix (Fin p) (Fin r) ℂ) :
    Integrable (fun Ω₂ : Matrix (Fin K) (Fin p) ℂ ↦
        Matrix.matrixFrobNorm (T * Ω₂ * C) ^ 2) (stdComplexGaussianMatrix K p) ∧
      ∫ Ω₂ : Matrix (Fin K) (Fin p) ℂ,
          Matrix.matrixFrobNorm (T * Ω₂ * C) ^ 2 ∂stdComplexGaussianMatrix K p =
        Matrix.matrixFrobNorm T ^ 2 * Matrix.matrixFrobNorm C ^ 2 := by
  let ν := properComplexGaussianMeasure (0 : Fin K × Fin p → ℂ) 1
  have hmap := map_vec_conjTranspose_stdComplexGaussianMatrix K p
  have hvec_meas : Measurable (fun Ω₂ : Matrix (Fin K) (Fin p) ℂ ↦ (Ω₂ᴴ).vec) :=
    measurable_matrix_vec.comp measurable_conjTranspose_rclike
  let c : Fin M → Fin r → Fin K × Fin p → ℂ := fun i j q ↦ T i q.1 * C q.2 j
  let F : (Fin K × Fin p → ℂ) → ℝ := fun z ↦
    ∑ i : Fin M, ∑ j : Fin r, ‖∑ q : Fin K × Fin p, c i j q * star (z q)‖ ^ 2
  have hbase (i : Fin M) (j : Fin r) :=
    integrable_and_integral_norm_sq_sum_mul_star_properComplex (c i j)
  have hsum_int : Integrable F ν :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hbase i j).1
  have hsum_meas : Measurable F :=
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      (by fun_prop : Continuous fun z : Fin K × Fin p → ℂ ↦
        ‖∑ q : Fin K × Fin p, c i j q * star (z q)‖ ^ 2).measurable
  have hfun_eq (Ω₂ : Matrix (Fin K) (Fin p) ℂ) :
      Matrix.matrixFrobNorm (T * Ω₂ * C) ^ 2 = F (Ω₂ᴴ).vec := by
    rw [Matrix.matrixFrobNorm_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2) ?_
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, c, Matrix.vec,
      Matrix.conjTranspose_apply, star_star, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hfun_eq]
  refine ⟨(integrable_map_measure hsum_meas.aestronglyMeasurable
    hvec_meas.aemeasurable).mp (hmap.symm ▸ hsum_int), ?_⟩
  have him := integral_map hvec_meas.aemeasurable hsum_meas.aestronglyMeasurable
    (μ := stdComplexGaussianMatrix K p)
  rw [hmap] at him; rw [← him]
  dsimp only [F]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hbase i j).1]
  have hstep : (∑ i : Fin M, ∫ z : Fin K × Fin p → ℂ,
      ∑ j : Fin r, ‖∑ q : Fin K × Fin p, c i j q * star (z q)‖ ^ 2 ∂ν) =
      ∑ i : Fin M, ∑ j : Fin r, ∑ q : Fin K × Fin p, ‖c i j q‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hbase i j).1]
    exact Finset.sum_congr rfl fun j _ ↦ (hbase i j).2
  rw [hstep, Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq]
  simp_rw [c, norm_mul, mul_pow, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum]
  rw [← Finset.sum_mul]; congr 1; exact Finset.sum_comm

/-- **Theorem 1 (`thm:gaussian`), exact recovery (complex Gaussian, `α = 0`)**:
if `A.rank ≤ p`, then `randomizedQB A Ω = A` almost surely under
`ProbabilityTheory.stdComplexGaussianMatrix N p`. -/
theorem gaussianQB_exact_complex {M N p : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (hA : A.rank ≤ p) :
    ∀ᵐ Ω ∂ProbabilityTheory.stdComplexGaussianMatrix N p, randomizedQB A Ω = A := by
  have hrN : A.rank ≤ N := A.rank_le_card_width.trans_eq (Fintype.card_fin N)
  have hmp := measurePreserving_split_stdComplexGaussianMatrix (p := p) A hrN
  have hae_prod := ae_prod_isUnit_det_mul_conjTranspose
    (stdComplexGaussianMatrix (N - A.rank) p)
    (ae_isUnit_det_mul_conjTranspose_stdComplexGaussianMatrix hA)
  rw [← hmp.map_eq] at hae_prod
  filter_upwards [ae_of_ae_map hmp.measurable.aemeasurable hae_prod] with Ω hΩ
  exact randomizedQB_eq_self_of_topRightSingularVecs_gram_isUnit A Ω hΩ

/-- **Theorem 1 (`thm:gaussian`), expected Frobenius error (complex Gaussian, `α = 0`)**:
for any `A : Matrix (Fin M) (Fin N) ℂ` and `r + 1 ≤ p`,
`𝔼[‖A - randomizedQB A Ω‖_F²] ≤ (1 + r / (p - r)) * ‖A - bestRankApprox r A‖_F²`. -/
theorem gaussianQB_expected_error_complex {M N p r : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (hr : r + 1 ≤ p) :
    ∫ Ω, Matrix.matrixFrobNorm (A - randomizedQB A Ω) ^ 2
        ∂ProbabilityTheory.stdComplexGaussianMatrix N p ≤
      (1 + (r : ℝ) / ((p : ℝ) - (r : ℝ))) *
        Matrix.matrixFrobNorm (A - Matrix.bestRankApprox r A) ^ 2 := by
  have hpr_pos : (0 : ℝ) < (p : ℝ) - (r : ℝ) := by
    have : (r : ℝ) + 1 ≤ p := by exact_mod_cast hr
    linarith
  have hrhs_nn : 0 ≤ (1 + (r : ℝ) / ((p : ℝ) - (r : ℝ))) *
      Matrix.matrixFrobNorm (A - Matrix.bestRankApprox r A) ^ 2 := by positivity
  by_cases hAr : A.rank ≤ r
  · have hae : (fun Ω ↦ Matrix.matrixFrobNorm (A - randomizedQB A Ω) ^ 2) =ᵐ[
        stdComplexGaussianMatrix N p] fun _ ↦ 0 := by
      filter_upwards [gaussianQB_exact_complex A (hAr.trans (by omega))] with Ω hΩ; simp [hΩ]
    rw [integral_congr_ae hae, integral_zero]; exact hrhs_nn
  have hrN : r ≤ N := (Nat.lt_of_not_ge hAr).le.trans
    (A.rank_le_card_width.trans_eq (Fintype.card_fin N))
  let μ₁ := stdComplexGaussianMatrix r p
  have htr_law : μ₁.map (fun Ω₁ ↦ Ω₁ * Ω₁ᴴ) = stdComplexWishartMeasure p r := by
    have hmul : Measurable (fun Z : Matrix (Fin p) (Fin r) ℂ ↦ Zᴴ * Z) :=
      measurable_matrix_mul.comp (measurable_conjTranspose_rclike.prodMk measurable_id)
    rw [show (fun Ω₁ : Matrix (Fin r) (Fin p) ℂ ↦ Ω₁ * Ω₁ᴴ) =
        (fun Z : Matrix (Fin p) (Fin r) ℂ ↦ Zᴴ * Z) ∘ Matrix.conjTranspose from by
        funext Ω₁; simp,
      ← Measure.map_map hmul measurable_conjTranspose_rclike,
      map_conjTranspose_stdComplexGaussianMatrix r p]; rfl
  have hgram_meas : Measurable (fun Ω₁ : Matrix (Fin r) (Fin p) ℂ ↦ Ω₁ * Ω₁ᴴ) :=
    measurable_matrix_mul.comp (measurable_id.prodMk measurable_conjTranspose_rclike)
  have hW_entry_int (i : Fin r) : Integrable (fun W : Matrix (Fin r) (Fin r) ℂ ↦ W⁻¹ i i)
      (stdComplexWishartMeasure p r) := by
    open scoped Matrix.Norms.L2Operator in
    refine (integrable_inv_stdComplexWishartMeasure (M := p) (K := r) (by omega)).norm.mono'
      (Matrix.measurable_apply.comp measurable_matrix_inv).aestronglyMeasurable
      (Filter.Eventually.of_forall fun W ↦ ?_)
    open scoped Matrix.Norms.L2Operator in
    calc ‖W⁻¹ i i‖
        = ‖((W⁻¹).toEuclideanLin (EuclideanSpace.single i (1 : ℂ))).ofLp i‖ := by
          simp [Matrix.toLpLin_apply]
      _ ≤ ‖(W⁻¹).toEuclideanLin (EuclideanSpace.single i (1 : ℂ))‖ := PiLp.norm_apply_le _ i
      _ = ‖(W⁻¹).toEuclideanLin.toContinuousLinearMap (EuclideanSpace.single i (1 : ℂ))‖ := rfl
      _ ≤ ‖(W⁻¹).toEuclideanLin.toContinuousLinearMap‖ * ‖EuclideanSpace.single i (1 : ℂ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖W⁻¹‖ := by simp [PiLp.norm_single, Matrix.l2_opNorm_def]
  have hint_W_tr : Integrable (fun W : Matrix (Fin r) (Fin r) ℂ ↦ Complex.re W⁻¹.trace)
      (stdComplexWishartMeasure p r) := by
    simp only [Matrix.trace, Matrix.diag]
    exact Complex.reCLM.integrable_comp (integrable_finsetSum Finset.univ fun i _ ↦ hW_entry_int i)
  have htr_meas : Measurable (fun W : Matrix (Fin r) (Fin r) ℂ ↦ Complex.re W⁻¹.trace) :=
    Complex.continuous_re.measurable.comp (by
      simp only [Matrix.trace, Matrix.diag]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        Matrix.measurable_apply.comp measurable_matrix_inv)
  have hint_tr : Integrable (fun Ω₁ : Matrix (Fin r) (Fin p) ℂ ↦
      RCLike.re ((Ω₁ * Ω₁ᴴ)⁻¹).trace) μ₁ :=
    (integrable_map_measure htr_meas.aestronglyMeasurable hgram_meas.aemeasurable).mp
      (htr_law ▸ hint_W_tr)
  have hval_tr : ∫ Ω₁ : Matrix (Fin r) (Fin p) ℂ,
      RCLike.re ((Ω₁ * Ω₁ᴴ)⁻¹).trace ∂μ₁ = (r : ℝ) / ((p : ℝ) - (r : ℝ)) := by
    have hmap := integral_map hgram_meas.aemeasurable htr_meas.aestronglyMeasurable (μ := μ₁)
    rw [htr_law] at hmap; refine hmap.symm.trans ?_
    simp only [Matrix.trace, Matrix.diag]
    rw [show (fun W : Matrix (Fin r) (Fin r) ℂ ↦ Complex.re (∑ i, W⁻¹ i i)) =
        fun W ↦ Complex.reCLM (∑ i, W⁻¹ i i) from rfl,
      Complex.reCLM.integral_comp_comm (integrable_finsetSum Finset.univ fun i _ ↦ hW_entry_int i),
      integral_finsetSum Finset.univ fun i _ ↦ hW_entry_int i]
    have hent (i : Fin r) : ∫ W : Matrix (Fin r) (Fin r) ℂ, W⁻¹ i i
        ∂stdComplexWishartMeasure p r = ((p : ℂ) - (r : ℂ))⁻¹ := by
      change ∫ W : Matrix (Fin r) (Fin r) ℂ, W⁻¹ i i
        ∂complexCentralWishartMeasure (Fin p) 1 = ((p : ℂ) - (r : ℂ))⁻¹
      simpa using integral_inv_apply_complexCentralWishartMeasure (M := p) (K := r) (by omega)
        Matrix.PosDef.one i i
    simp_rw [hent, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Complex.reCLM_apply]
    rw [show (r : ℂ) * ((p : ℂ) - (r : ℂ))⁻¹ = ((((r : ℝ) / ((p : ℝ) - (r : ℝ))) : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
  exact expected_frob_error_le_of_split A hrN
    (measurePreserving_split_stdComplexGaussianMatrix (p := p) A hrN)
    (ae_isUnit_det_mul_conjTranspose_stdComplexGaussianMatrix (by omega))
    hint_tr hval_tr integrable_and_integral_matrixFrobNorm_mul_mul_sq_complex

end ComplexGaussianTheorem1

/-! ### 4. Real Gaussian Theorem 1 (`α = 1`) -/

section RealGaussianTheorem1

private lemma measurePreserving_split_stdGaussianMatrix {M N p r : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) (hr : r ≤ N) :
    MeasurePreserving
      (fun Ω : Matrix (Fin N) (Fin p) ℝ ↦
        ((topRightSingularVecs A r hr)ᵀ * Ω, (tailRightSingularVecs A r hr)ᵀ * Ω))
      (stdGaussianMatrix N p)
      ((stdGaussianMatrix r p).prod (stdGaussianMatrix (N - r) p)) := by
  let eAdd : Fin (r + (N - r)) ≃ Fin N := finCongr (Nat.add_sub_of_le hr)
  let Vperm : Matrix (Fin N) (Fin (r + (N - r))) ℝ :=
    Matrix.of fun i j ↦ rightSingularUnitary A i (eAdd j)
  have hVperm : Vpermᵀ * Vperm = 1 := by
    ext j₁ j₂
    simpa [Vperm, Matrix.mul_apply, Matrix.one_apply, eAdd.injective.eq_iff] using congrFun
      (congrFun (rightSingularUnitary_conjTranspose_mul_self A) (eAdd j₁)) (eAdd j₂)
  have hcomp := (measurePreserving_splitRows_stdGaussianMatrix r (N - r) p).comp
    (measurePreserving_transpose_mul_stdGaussianMatrix (n := p) hVperm)
  convert hcomp using 1
  funext Ω; refine Prod.ext ?_ ?_ <;> ext i j <;>
    simp only [Vperm, Matrix.mul_apply, Matrix.transpose_apply, topRightSingularVecs_apply,
      tailRightSingularVecs_apply] <;>
    refine Finset.sum_congr rfl fun x _ ↦ congrArg (· * Ω x j)
      (congrArg (rightSingularUnitary A x) (Fin.ext (by simp [eAdd])))

private lemma integrable_and_integral_matrixFrobNorm_mul_mul_sq_real {M K p r : ℕ}
    (T : Matrix (Fin M) (Fin K) ℝ) (C : Matrix (Fin p) (Fin r) ℝ) :
    Integrable (fun Ω₂ : Matrix (Fin K) (Fin p) ℝ ↦
        Matrix.matrixFrobNorm (T * Ω₂ * C) ^ 2) (stdGaussianMatrix K p) ∧
      ∫ Ω₂ : Matrix (Fin K) (Fin p) ℝ,
          Matrix.matrixFrobNorm (T * Ω₂ * C) ^ 2 ∂stdGaussianMatrix K p =
        Matrix.matrixFrobNorm T ^ 2 * Matrix.matrixFrobNorm C ^ 2 := by
  let φ : Matrix (Fin K) (Fin p) ℝ → EuclideanSpace ℝ (Fin p × Fin K) :=
    fun G ↦ WithLp.toLp 2 G.vec
  have hmp : MeasurePreserving φ (stdGaussianMatrix K p)
      (stdGaussian (EuclideanSpace ℝ (Fin p × Fin K))) :=
    ⟨(WithLp.measurable_toLp 2 _).comp measurable_matrix_vec, map_vec_stdGaussianMatrix K p⟩
  let u (i : Fin M) (j : Fin r) : EuclideanSpace ℝ (Fin p × Fin K) :=
    WithLp.toLp 2 fun q ↦ T i q.2 * C q.1 j
  let L (i : Fin M) (j : Fin r) : StrongDual ℝ (EuclideanSpace ℝ (Fin p × Fin K)) :=
    innerSL ℝ (u i j)
  have hentry (i : Fin M) (j : Fin r) (G : Matrix (Fin K) (Fin p) ℝ) :
      (T * G * C) i j = L i j (φ G) := by
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [φ, u, dotProduct, star_trivial, Fintype.sum_prod_type, Matrix.vec,
      Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hij (i : Fin M) (j : Fin r) :
      Integrable (fun Ω₂ : Matrix (Fin K) (Fin p) ℝ ↦ ((T * Ω₂ * C) i j) ^ 2)
        (stdGaussianMatrix K p) ∧
      ∫ Ω₂ : Matrix (Fin K) (Fin p) ℝ, ((T * Ω₂ * C) i j) ^ 2 ∂stdGaussianMatrix K p =
        (∑ a : Fin K, T i a ^ 2) * ∑ b : Fin p, C b j ^ 2 := by
    have hL := IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin p × Fin K))) (L i j) 2
      (by simp)
    simp_rw [hentry i j]; refine ⟨(hL.comp_measurePreserving hmp).integrable_sq, ?_⟩
    have him := integral_map hmp.measurable.aemeasurable
      ((L i j).continuous.pow 2).aestronglyMeasurable (μ := stdGaussianMatrix K p)
    rw [hmp.map_eq] at him
    have hv := variance_eq_sub hL
    simp only [Pi.pow_apply, integral_strongDual_stdGaussian, zero_pow two_ne_zero, sub_zero,
      variance_dual_stdGaussian] at him hv
    rw [← him, ← hv, innerSL_apply_norm, EuclideanSpace.norm_sq_eq]
    simp only [u, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
    rw [Finset.sum_comm]; simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [show (fun Ω₂ : Matrix (Fin K) (Fin p) ℝ ↦ Matrix.matrixFrobNorm (T * Ω₂ * C) ^ 2) =
      fun Ω₂ ↦ ∑ i : Fin M, ∑ j : Fin r, ((T * Ω₂ * C) i j) ^ 2 from by
    funext Ω₂; rw [Matrix.matrixFrobNorm_sq]; simp [Real.norm_eq_abs, sq_abs]]
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hij i j).1, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hij i j).1]
  have hstep : (∑ i : Fin M, ∫ Ω₂ : Matrix (Fin K) (Fin p) ℝ,
      ∑ j : Fin r, ((T * Ω₂ * C) i j) ^ 2 ∂stdGaussianMatrix K p) =
      ∑ i : Fin M, ∑ j : Fin r, (∑ a : Fin K, T i a ^ 2) * ∑ b : Fin p, C b j ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hij i j).1]
    exact Finset.sum_congr rfl fun j _ ↦ (hij i j).2
  rw [hstep, Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq]
  simp only [Real.norm_eq_abs, sq_abs]; simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]; congr 1; exact Finset.sum_comm

private def realGramSym {r p : ℕ} (G : Matrix (Fin r) (Fin p) ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) :=
  ⟨G * Gᵀ, Matrix.isHermitian_iff_isSelfAdjoint.mp (by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose])⟩

@[simp] private lemma coe_realGramSym {r p : ℕ} (G : Matrix (Fin r) (Fin p) ℝ) :
    (realGramSym G : Matrix (Fin r) (Fin r) ℝ) = G * Gᵀ := rfl

private lemma measurable_realGramSym (r p : ℕ) : Measurable (realGramSym (r := r) (p := p)) :=
  (continuous_induced_rng.mpr (continuous_id.matrix_mul continuous_id.matrix_transpose)).measurable

private lemma map_realGramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure {r p : ℕ}
    (hrp : r ≤ p) :
    (stdGaussianMatrix r p).map (realGramSym (r := r) (p := p)) =
      nonsingularWishartMeasure (p : ℝ) (1 : Matrix (Fin r) (Fin r) ℝ) := by
  let cols : Matrix (Fin r) (Fin p) ℝ → Fin p → EuclideanSpace ℝ (Fin r) :=
    fun G c ↦ WithLp.toLp 2 fun i : Fin r ↦ G i c
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin r)) (1 : Matrix (Fin r) (Fin r) ℝ)
  let g (c : Fin p) (v : ∀ _ : {q : Fin r × Fin p // q.2 = c}, ℝ) : EuclideanSpace ℝ (Fin r) :=
    WithLp.toLp 2 fun i : Fin r ↦ v ⟨(i, c), rfl⟩
  have hg (c : Fin p) :
      MeasurePreserving (g c)
        (Measure.pi fun _ : {q : Fin r × Fin p // q.2 = c} ↦ gaussianReal 0 1) ν := by
    let e : {q : Fin r × Fin p // q.2 = c} ≃ Fin r :=
      { toFun := fun q ↦ q.1.1, invFun := fun i ↦ ⟨(i, c), rfl⟩,
        left_inv := by rintro ⟨⟨i, j⟩, rfl⟩; rfl, right_inv := fun _ ↦ rfl }
    have hcomp := (⟨WithLp.measurable_toLp 2 _, by
      rw [map_pi_eq_stdGaussian, ← multivariateGaussian_zero_one]⟩ :
      MeasurePreserving (WithLp.toLp 2 : (Fin r → ℝ) → EuclideanSpace ℝ (Fin r))
        (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ν).comp
      (measurePreserving_piCongrLeft (fun _ : Fin r ↦ gaussianReal 0 1) e)
    convert hcomp using 1
    funext v; ext i; simp [g, e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hcols_mp : MeasurePreserving cols (stdGaussianMatrix r p)
      (Measure.pi fun _ : Fin p ↦ ν) := by
    have hcomp := (TauCeti.measurePreserving_pi_fiberwise Prod.snd
      (fun _ : Fin r × Fin p ↦ gaussianReal 0 1) (fun _ : Fin p ↦ ν) hg).comp
      (measurePreserving_entry_stdGaussianMatrix r p)
    convert hcomp using 1
    funext G; ext c i; rfl
  have hX : ∀ c : Fin p, HasLaw (fun G ↦ cols G c) ν (stdGaussianMatrix r p) := fun c ↦
    have hev := (measurePreserving_eval (fun _ : Fin p ↦ ν) c).comp hcols_mp
    ⟨hev.measurable.aemeasurable, hev.map_eq⟩
  have hindep : iIndepFun (fun c G ↦ cols G c) (stdGaussianMatrix r p) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun c ↦ (hX c).aemeasurable)]
    simp_rw [fun c ↦ (hX c).map_eq]; exact hcols_mp.map_eq
  have hlaw := hasLaw_wishartGram_gaussian_nonsingularWishartMeasure
    (Matrix.PosDef.one : (1 : Matrix (Fin r) (Fin r) ℝ).PosDef) hrp hX hindep
  rw [show (fun G ↦ wishartGram fun c ↦ cols G c) = realGramSym from funext fun G ↦ by
    refine Subtype.ext ?_; rw [coe_realGramSym, coe_wishartGram]; ext i j
    simp [cols, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]] at hlaw
  exact hlaw.map_eq

private lemma ae_posDef_mul_transpose_real {r p : ℕ} (hrp : r ≤ p) :
    ∀ᵐ G ∂stdGaussianMatrix r p, (G * Gᵀ).PosDef := by
  have hms : MeasurableSet {W : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
      (W : Matrix (Fin r) (Fin r) ℝ).PosDef} :=
    (TauCeti.isOpen_posDefMatrix r).measurableSet
  have hae : ∀ᵐ W : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)
      ∂((stdGaussianMatrix r p).map (realGramSym (r := r) (p := p))),
      (W : Matrix (Fin r) (Fin r) ℝ).PosDef := by
    rw [map_realGramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure hrp]
    exact ae_posDef_nonsingularWishartMeasure (p : ℝ) (1 : Matrix (Fin r) (Fin r) ℝ)
  exact (ae_map_iff (measurable_realGramSym r p).aemeasurable hms).mp hae

private lemma integrable_and_integral_trace_inv_nonsingularWishart_one (r : ℕ) {pEx : ℕ}
    (hp : 2 ≤ pEx) :
    Integrable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) ↦
        (W : Matrix (Fin r) (Fin r) ℝ)⁻¹.trace)
        (nonsingularWishartMeasure ((r : ℝ) + pEx) 1) ∧
      ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ),
          (W : Matrix (Fin r) (Fin r) ℝ)⁻¹.trace
          ∂nonsingularWishartMeasure ((r : ℝ) + pEx) 1 = (r : ℝ) / ((pEx : ℝ) - 1) := by
  have hpR : (2 : ℝ) ≤ pEx := by exact_mod_cast hp
  have hn : (r : ℝ) + 1 < (r : ℝ) + pEx := by linarith
  let SymMat := selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)
  let trL : SymMat →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin r) ℝ ℝ ∘ₗ SymMat.subtype).toContinuousLinearMap
  have hid := integrable_id_inverseWishartMeasure (p := r) (n := (r : ℝ) + pEx)
    Matrix.PosDef.one hn
  refine ⟨?_, ?_⟩
  · have hi := trL.integrable_comp hid
    rw [inverseWishartMeasure_def, inv_one,
      integrable_map_measure trL.continuous.aestronglyMeasurable
        TauCeti.measurable_symmetricInv.aemeasurable] at hi
    exact hi.congr (ae_of_all _ fun W ↦ by simp [trL, TauCeti.coe_symmetricInv])
  · have htr_map : ∫ B : SymMat, trL B ∂inverseWishartMeasure ((r : ℝ) + pEx) 1 =
        ∫ W : SymMat, (W : Matrix (Fin r) (Fin r) ℝ)⁻¹.trace
          ∂nonsingularWishartMeasure ((r : ℝ) + pEx) 1 := by
      rw [inverseWishartMeasure_def, inv_one,
        integral_map TauCeti.measurable_symmetricInv.aemeasurable
          trL.continuous.aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall fun W ↦ by
        simp [trL, TauCeti.coe_symmetricInv])
    rw [← htr_map, trL.integral_comp_comm hid,
      integral_id_inverseWishartMeasure Matrix.PosDef.one hn]
    simp only [trL, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      Submodule.subtype_apply, Submodule.coe_smul, Matrix.traceLinearMap_apply,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    rw [show (r : ℝ) + (pEx : ℝ) - (r : ℝ) - 1 = (pEx : ℝ) - 1 by ring, inv_mul_eq_div]

/-- **Theorem 1 (`thm:gaussian`), exact recovery (real Gaussian on real matrix, `α = 1`)**:
if `A.rank ≤ p`, then `randomizedQB A Ω = A` almost surely under
`TauCeti.Probability.stdGaussianMatrix N p`. -/
theorem gaussianQB_exact_real {M N p : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (hA : A.rank ≤ p) :
    ∀ᵐ Ω ∂TauCeti.Probability.stdGaussianMatrix N p, randomizedQB A Ω = A := by
  have hrN : A.rank ≤ N := A.rank_le_card_width.trans_eq (Fintype.card_fin N)
  let V₁ := topRightSingularVecs A A.rank hrN
  have hmp := measurePreserving_transpose_mul_stdGaussianMatrix (n := p) (Q := V₁)
    (by simpa [V₁] using topRightSingularVecs_conjTranspose_mul_self A A.rank hrN)
  have hae := ae_posDef_mul_transpose_real (r := A.rank) (p := p) hA
  rw [← hmp.map_eq] at hae
  filter_upwards [ae_of_ae_map hmp.measurable.aemeasurable hae] with Ω hΩ
  exact randomizedQB_eq_self_of_topRightSingularVecs_gram_isUnit A Ω
    (by simpa using (Matrix.isUnit_iff_isUnit_det _).mp hΩ.isUnit)

private lemma mvPolynomial_real_imag_split {ι : Type*} (P : MvPolynomial ι ℂ) :
    ∃ (Pre Pim : MvPolynomial ι ℝ),
      (∀ x : ι → ℝ, MvPolynomial.eval (fun i ↦ (x i : ℂ)) P =
        (MvPolynomial.eval x Pre : ℂ) + Complex.I * (MvPolynomial.eval x Pim : ℂ)) ∧
      (P ≠ 0 → Pre ≠ 0 ∨ Pim ≠ 0) := by
  let Pre : MvPolynomial ι ℝ := ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).re
  let Pim : MvPolynomial ι ℝ := ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).im
  refine ⟨Pre, Pim, fun x ↦ ?_, fun hP ↦ ?_⟩
  · have hmon (m : ι →₀ ℕ) : (∏ i ∈ m.support, (x i : ℂ) ^ m i) =
        ((∏ i ∈ m.support, x i ^ m i : ℝ) : ℂ) := by push_cast; rfl
    conv_lhs => rw [P.as_sum]
    simp only [Pre, Pim, map_sum, MvPolynomial.eval_monomial, Finsupp.prod, hmon,
      Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsplit : P.coeff m = ((P.coeff m).re : ℂ) + Complex.I * ((P.coeff m).im : ℂ) := by
      have h := (Complex.re_add_im (P.coeff m)).symm; rwa [mul_comm Complex.I]
    conv_lhs => arg 1; rw [hsplit]
    push_cast; ring
  · classical
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP
    have hreim : (P.coeff m).re ≠ 0 ∨ (P.coeff m).im ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact MvPolynomial.mem_support_iff.mp hm (Complex.ext hboth.1 hboth.2)
    have hcoeff_re : Pre.coeff m = (P.coeff m).re := by
      change (∑ c ∈ P.support, MvPolynomial.monomial c (P.coeff c).re).coeff m = _
      rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]; simp [hm]
    have hcoeff_im : Pim.coeff m = (P.coeff m).im := by
      change (∑ c ∈ P.support, MvPolynomial.monomial c (P.coeff c).im).coeff m = _
      rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]; simp [hm]
    rcases hreim with hre | him
    · left; intro h0; rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff_re; exact hre hcoeff_re.symm
    · right; intro h0; rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff_im; exact him hcoeff_im.symm

/-- **Theorem 1 (`thm:gaussian`), exact recovery (real Gaussian on complex matrix, `α = 1`)**:
if `A.rank ≤ p`, then `randomizedQB A Ω = A` almost surely under `realGaussianComplexMatrix N p`. -/
theorem gaussianQB_exact_complex_of_realGaussian {M N p : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (hA : A.rank ≤ p) :
    ∀ᵐ Ω ∂realGaussianComplexMatrix N p, randomizedQB A Ω = A := by
  obtain ⟨ρ, σ, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_refl A.rank)
  let detPoly : MvPolynomial (Fin N × Fin p) ℂ :=
    (Matrix.of fun (k l : Fin A.rank) ↦
      ∑ i : Fin N, MvPolynomial.C (A (ρ k) i) * MvPolynomial.X (i, Fin.castLE hA l)).det
  have heval (G : Matrix (Fin N) (Fin p) ℝ) :
      MvPolynomial.eval (fun q : Fin N × Fin p ↦ (G q.1 q.2 : ℂ)) detPoly =
        ((A * G.map Complex.ofReal).submatrix ρ (Fin.castLE hA)).det := by
    simp only [detPoly, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1; ext k l; simp [Matrix.submatrix_apply, Matrix.mul_apply, map_sum]
  let G₀ : Matrix (Fin N) (Fin p) ℝ := Matrix.of fun i j ↦
    if h : (j : ℕ) < A.rank then (if i = σ ⟨j, h⟩ then 1 else 0) else 0
  have heval0 : MvPolynomial.eval (fun q : Fin N × Fin p ↦ (G₀ q.1 q.2 : ℂ)) detPoly =
      (A.submatrix ρ σ).det := by
    rw [heval]; congr 1; ext k l
    simp [Matrix.submatrix_apply, Matrix.mul_apply, G₀, l.isLt, apply_ite]
  have hPne : detPoly ≠ 0 := fun h0 ↦ hdet (by simpa [h0] using heval0.symm)
  obtain ⟨Pre, Pim, hsplit, hne_ri⟩ := mvPolynomial_real_imag_split detPoly
  let μ : Fin N × Fin p → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have hae_ri (Q : MvPolynomial (Fin N × Fin p) ℝ) (hQ : Q ≠ 0) :
      ∀ᵐ x ∂Measure.pi μ, MvPolynomial.eval x Q ≠ 0 := by
    have h0 := @MvPolynomial.measure_pi_setOfPred_eval_eq_zero ℝ (Fin N × Fin p) _ _ _ _ _ _ _
      μ _ (fun _ ↦ ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero) Q hQ
    exact ae_iff.mpr (by simpa [not_not] using h0)
  have hae_pi : ∀ᵐ x ∂Measure.pi μ, MvPolynomial.eval (fun q ↦ (x q : ℂ)) detPoly ≠ 0 := by
    rcases hne_ri hPne with hre | him
    · filter_upwards [hae_ri Pre hre] with x hx hz
      rw [hsplit] at hz; exact hx (by simpa using congrArg Complex.re hz)
    · filter_upwards [hae_ri Pim him] with x hx hz
      rw [hsplit] at hz; exact hx (by simpa using congrArg Complex.im hz)
  have hmp := measurePreserving_entry_stdGaussianMatrix N p
  have hae_G : ∀ᵐ G ∂stdGaussianMatrix N p,
      ((A * G.map Complex.ofReal).submatrix ρ (Fin.castLE hA)).det ≠ 0 := by
    filter_upwards [ae_of_ae_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hae_pi)] with G hG
    rwa [← heval G]
  have hcont : Continuous (fun G : Matrix (Fin N) (Fin p) ℝ ↦ G.map Complex.ofReal) :=
    continuous_pi fun _ ↦ continuous_pi fun _ ↦
      Complex.continuous_ofReal.comp ((continuous_apply _).comp (continuous_apply _))
  have hset : MeasurableSet {Ω : Matrix (Fin N) (Fin p) ℂ | randomizedQB A Ω = A} :=
    (measurable_randomizedQB A) (measurableSet_singleton A)
  rw [realGaussianComplexMatrix_def, ae_map_iff hcont.measurable.aemeasurable hset]
  filter_upwards [hae_G] with G hG
  rw [randomizedQB_eq_self_iff_rank_eq]
  have hsub_rk : ((A * G.map Complex.ofReal).submatrix ρ (Fin.castLE hA)).rank = A.rank := by
    simpa using ((A * G.map Complex.ofReal).submatrix ρ (Fin.castLE hA)).rank_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr hG.isUnit)
  exact le_antisymm (Matrix.rank_mul_le_left A (G.map Complex.ofReal))
    (hsub_rk ▸ Matrix.rank_submatrix_le (A * G.map Complex.ofReal) ρ (Fin.castLE hA))

/-- **Theorem 1 (`thm:gaussian`), expected Frobenius error (real Gaussian on real matrix,
`α = 1`)**: for any `A : Matrix (Fin M) (Fin N) ℝ` and `r + 2 ≤ p`,
`𝔼[‖A - randomizedQB A Ω‖_F²] ≤ (1 + r / (p - r - 1)) * ‖A - bestRankApprox r A‖_F²`
(matching the cited sources `[HMT11, Thm 10.5]` and `[TYUC17a, Fact A.2]`). -/
theorem gaussianQB_expected_error_real {M N p r : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (hr : r + 2 ≤ p) :
    ∫ Ω, Matrix.matrixFrobNorm (A - randomizedQB A Ω) ^ 2
        ∂TauCeti.Probability.stdGaussianMatrix N p ≤
      (1 + (r : ℝ) / ((p : ℝ) - (r : ℝ) - 1)) *
        Matrix.matrixFrobNorm (A - Matrix.bestRankApprox r A) ^ 2 := by
  have hpr_pos : (0 : ℝ) < (p : ℝ) - (r : ℝ) - 1 := by
    have : (r : ℝ) + 2 ≤ p := by exact_mod_cast hr
    linarith
  have hrhs_nn : 0 ≤ (1 + (r : ℝ) / ((p : ℝ) - (r : ℝ) - 1)) *
      Matrix.matrixFrobNorm (A - Matrix.bestRankApprox r A) ^ 2 := by positivity
  by_cases hAr : A.rank ≤ r
  · have hae : (fun Ω ↦ Matrix.matrixFrobNorm (A - randomizedQB A Ω) ^ 2) =ᵐ[
        stdGaussianMatrix N p] fun _ ↦ 0 := by
      filter_upwards [gaussianQB_exact_real A (hAr.trans (by omega))] with Ω hΩ; simp [hΩ]
    rw [integral_congr_ae hae, integral_zero]; exact hrhs_nn
  have hrN : r ≤ N := (Nat.lt_of_not_ge hAr).le.trans
    (A.rank_le_card_width.trans_eq (Fintype.card_fin N))
  let μ₁ := stdGaussianMatrix r p; let pEx := p - r
  have hpEx : 2 ≤ pEx := by omega
  have hp_eq : (p : ℝ) = (r : ℝ) + (pEx : ℝ) := by exact_mod_cast (show p = r + pEx by omega)
  have hmap_W : μ₁.map (realGramSym (r := r) (p := p)) =
      nonsingularWishartMeasure ((r : ℝ) + pEx) (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [← hp_eq]; exact map_realGramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (by omega)
  let SymMat := selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)
  have htr_meas : Measurable (fun W : SymMat ↦ (W : Matrix (Fin r) (Fin r) ℝ)⁻¹.trace) := by
    have h1 : Measurable (fun B : SymMat ↦ (B : Matrix (Fin r) (Fin r) ℝ).trace) :=
      Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply i i
    simpa [Function.comp_def, TauCeti.coe_symmetricInv] using
      h1.comp TauCeti.measurable_symmetricInv
  obtain ⟨hint_tr_W, hval_tr_W⟩ := integrable_and_integral_trace_inv_nonsingularWishart_one r hpEx
  have hint_tr : Integrable (fun Ω₁ : Matrix (Fin r) (Fin p) ℝ ↦
      RCLike.re ((Ω₁ * Ω₁ᴴ)⁻¹).trace) μ₁ := by
    rw [← hmap_W] at hint_tr_W
    simpa [RCLike.re_to_real, coe_realGramSym, Function.comp_def] using
      (integrable_map_measure htr_meas.aestronglyMeasurable
        (measurable_realGramSym r p).aemeasurable).mp hint_tr_W
  have hval_tr : ∫ Ω₁ : Matrix (Fin r) (Fin p) ℝ, RCLike.re ((Ω₁ * Ω₁ᴴ)⁻¹).trace ∂μ₁ =
      (r : ℝ) / ((p : ℝ) - (r : ℝ) - 1) := by
    have hmap := integral_map (measurable_realGramSym r p).aemeasurable
      htr_meas.aestronglyMeasurable (μ := μ₁)
    rw [hmap_W] at hmap
    simpa [RCLike.re_to_real, coe_realGramSym, hp_eq, add_sub_cancel_left] using
      hmap.symm.trans hval_tr_W
  have hae_Ω₁ : ∀ᵐ Ω₁ ∂μ₁, IsUnit (Ω₁ * Ω₁ᴴ).det := by
    filter_upwards [ae_posDef_mul_transpose_real (r := r) (p := p) (by omega)] with Ω₁ hΩ₁
    simpa using (Matrix.isUnit_iff_isUnit_det _).mp hΩ₁.isUnit
  exact expected_frob_error_le_of_split A hrN
    (by simpa [μ₁] using measurePreserving_split_stdGaussianMatrix (p := p) A hrN)
    hae_Ω₁ hint_tr hval_tr integrable_and_integral_matrixFrobNorm_mul_mul_sq_real

end RealGaussianTheorem1

/-! ### 5. Concrete Non-Vacuity Witness on `Fin 3 × Fin 4` -/

section Witness

/-- Concrete non-vacuity witness on `Fin 3 × Fin 4` (`r = 1, p = 3`): both real and complex
matrices `Aℝ, Aℂ` satisfy `A ≠ 0`, `A - bestRankApprox 1 A ≠ 0`, `A.rank ≤ 3`, and all parts of
Theorem 1 (`gaussianQB_exact_*` and `gaussianQB_expected_error_*`). -/
theorem exists_gaussianQB_witness_fin_three_four :
    ∃ (Aℝ : Matrix (Fin 3) (Fin 4) ℝ) (Aℂ : Matrix (Fin 3) (Fin 4) ℂ),
      Aℝ ≠ 0 ∧ Aℝ - Matrix.bestRankApprox 1 Aℝ ≠ 0 ∧ Aℝ.rank ≤ 3 ∧
      Aℂ ≠ 0 ∧ Aℂ - Matrix.bestRankApprox 1 Aℂ ≠ 0 ∧ Aℂ.rank ≤ 3 ∧
      (∀ᵐ Ω ∂TauCeti.Probability.stdGaussianMatrix 4 3, randomizedQB Aℝ Ω = Aℝ) ∧
      (∫ Ω, Matrix.matrixFrobNorm (Aℝ - randomizedQB Aℝ Ω) ^ 2
          ∂TauCeti.Probability.stdGaussianMatrix 4 3 ≤
        (1 + (1 : ℝ) / ((3 : ℝ) - (1 : ℝ) - 1)) *
          Matrix.matrixFrobNorm (Aℝ - Matrix.bestRankApprox 1 Aℝ) ^ 2) ∧
      (∀ᵐ Ω ∂ProbabilityTheory.stdComplexGaussianMatrix 4 3, randomizedQB Aℂ Ω = Aℂ) ∧
      (∀ᵐ Ω ∂realGaussianComplexMatrix 4 3, randomizedQB Aℂ Ω = Aℂ) ∧
      (∫ Ω, Matrix.matrixFrobNorm (Aℂ - randomizedQB Aℂ Ω) ^ 2
          ∂ProbabilityTheory.stdComplexGaussianMatrix 4 3 ≤
        (1 + (1 : ℝ) / ((3 : ℝ) - (1 : ℝ))) *
          Matrix.matrixFrobNorm (Aℂ - Matrix.bestRankApprox 1 Aℂ) ^ 2) := by
  let Aℝ : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of ![![2, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]
  let Aℂ : Matrix (Fin 3) (Fin 4) ℂ :=
    Matrix.of ![![2, 0, 0, 0], ![0, Complex.I, 0, 0], ![0, 0, 1, 0]]
  have hAℝ0 : Aℝ ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [Aℝ] at h00
  have hAℂ0 : Aℂ ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [Aℂ] at h00
  have hAℝ_rk_ge : 2 ≤ Aℝ.rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    exact ⟨Fin.castLEEmb (by decide : 2 ≤ 3), Fin.castLEEmb (by decide : 2 ≤ 4),
      by rw [Matrix.det_fin_two]; norm_num [Aℝ]⟩
  have hAℂ_rk_ge : 2 ≤ Aℂ.rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    exact ⟨Fin.castLEEmb (by decide : 2 ≤ 3), Fin.castLEEmb (by decide : 2 ≤ 4),
      by rw [Matrix.det_fin_two]; simp [Aℂ]⟩
  have hAℝ_best : Aℝ - Matrix.bestRankApprox 1 Aℝ ≠ 0 := fun h ↦ by
    have hle := Matrix.rank_bestRankApprox_le 1 Aℝ; rw [← sub_eq_zero.mp h] at hle; omega
  have hAℂ_best : Aℂ - Matrix.bestRankApprox 1 Aℂ ≠ 0 := fun h ↦ by
    have hle := Matrix.rank_bestRankApprox_le 1 Aℂ; rw [← sub_eq_zero.mp h] at hle; omega
  have hAℝ_rk_le : Aℝ.rank ≤ 3 := Aℝ.rank_le_card_height.trans_eq (Fintype.card_fin 3)
  have hAℂ_rk_le : Aℂ.rank ≤ 3 := Aℂ.rank_le_card_height.trans_eq (Fintype.card_fin 3)
  refine ⟨Aℝ, Aℂ, hAℝ0, hAℝ_best, hAℝ_rk_le, hAℂ0, hAℂ_best, hAℂ_rk_le,
    gaussianQB_exact_real Aℝ hAℝ_rk_le,
    by simpa using gaussianQB_expected_error_real Aℝ (r := 1) (p := 3) (by decide),
    gaussianQB_exact_complex Aℂ hAℂ_rk_le,
    gaussianQB_exact_complex_of_realGaussian Aℂ hAℂ_rk_le,
    by simpa using gaussianQB_expected_error_complex Aℂ (r := 1) (p := 3) (by decide)⟩

end Witness

end Papers.arxiv_2504_06475

end

end

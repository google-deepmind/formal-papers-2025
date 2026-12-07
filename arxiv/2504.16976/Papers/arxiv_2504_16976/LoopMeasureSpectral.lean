module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Le Jan, "Loop clusters on complete
   graphs", arXiv:2504.16976 (v2), https://arxiv.org/abs/2504.16976. Original copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2504_16976.LoopMeasure

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spectral Determinant-Log-Mass Identities for the Markov Loop Measure

This module derives the spectral-radius `< 1` bound for the symmetrized transition matrix
`diag(λ)^{1/2} P diag(λ)^{-1/2}`, the trace-log-determinant mass identities
`ν(DiscreteLoop G) = -log det(I - P)` and `ν({ξ | ξ.vertices ⊆ D}) = -log det(I - P_D)`,
the partition crossing-mass Green determinant ratio, and the primitive loop fiber mass identity
`ν({ξ | π ξ = η}) = -log(1 - ν({η}))` in Section 1 of Yves Le Jan,
*Loop clusters on complete graphs* (`arXiv:2504.16976v2`).

## Main declarations

* `Papers.«arxiv-2504.16976».symmTransMatrix`: symmetrized transition matrix
  `S = diag(λ^{1/2}) P diag(λ^{-1/2})`, similar to `P` with all eigenvalues strictly in `(-1, 1)`.
* `Papers.«arxiv-2504.16976».loopMeasure_univ_eq_neg_log_det` and
  `Papers.«arxiv-2504.16976».loopMeasure_subset_eq_neg_log_det`: total mass of `ν` and mass
  of loops supported in `D`, expressed both as `-log det(I - P_D)` and via `log(det G^D)`.
* `Papers.«arxiv-2504.16976».loopMeasure_crossing_partition_eq_log_det_ratio`: mass of loops
  not contained in any single part of `π : Finpartition (Finset.univ)`.
* `Papers.«arxiv-2504.16976».loopMeasure_primitiveFiber_eq_neg_log`: total `ν`-mass of the
  fiber `{ξ | ξ.toPrimitive = η}` equals `ENNReal.ofReal (-Real.log (1 - loopWeight C κ η))`.

## Source correspondence

* Section 1 (`completeloops3-1.tex`, lines 73–95): `det(I - P)`, `ν(L)`, `G`, `G^D`, and the
  partition crossing-mass determinant ratio.
-/

public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2504_16976

section SpectralMass

/-- Symmetrized transition matrix `S = diag(√λ) * P * diag(1/√λ)`, whose entries are
`C_{x,y} / √(λ_x λ_y)`. -/
@[expose] noncomputable def symmTransMatrix {X : Type*} [Fintype X]
    (C : X → X → ℝ) (κ : X → ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ C x y / Real.sqrt (vertexWeight C κ x * vertexWeight C κ y)

/-- Unfolding equation for `symmTransMatrix`. -/
theorem symmTransMatrix_def {X : Type*} [Fintype X] (C : X → X → ℝ) (κ : X → ℝ) :
    symmTransMatrix C κ =
      Matrix.of fun x y ↦ C x y / Real.sqrt (vertexWeight C κ x * vertexWeight C κ y) :=
  rfl

/-- Entry formula for `symmTransMatrix`. -/
@[simp, grind =]
theorem symmTransMatrix_apply {X : Type*} [Fintype X] (C : X → X → ℝ) (κ : X → ℝ) (x y : X) :
    symmTransMatrix C κ x y = C x y / Real.sqrt (vertexWeight C κ x * vertexWeight C κ y) :=
  rfl

/-- Similarity identity `S = diag(√λ) * P * diag((√λ)⁻¹)`. -/
theorem symmTransMatrix_eq_conj_transMatrix {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (hweight : ∀ x : X, 0 < vertexWeight C κ x) :
    symmTransMatrix C κ =
      Matrix.diagonal (fun x ↦ Real.sqrt (vertexWeight C κ x)) *
        transMatrix C κ *
        Matrix.diagonal (fun x ↦ (Real.sqrt (vertexWeight C κ x))⁻¹) := by
  ext x y
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, symmTransMatrix_apply,
    transMatrix_apply]
  have hx : 0 < Real.sqrt (vertexWeight C κ x) := Real.sqrt_pos.mpr (hweight x)
  have hy : 0 < Real.sqrt (vertexWeight C κ y) := Real.sqrt_pos.mpr (hweight y)
  have hsqx : Real.sqrt (vertexWeight C κ x) ^ 2 = vertexWeight C κ x :=
    Real.sq_sqrt (hweight x).le
  rw [Real.sqrt_mul (hweight x).le]
  field_simp [hx.ne', hy.ne']
  rw [hsqx, mul_div_cancel_right₀ _ (hweight x).ne']

/-- `I - symmTransMatrix C κ` is congruent to `killedLaplacian C κ`:
`I - S = diag(1/√λ) * L * diag(1/√λ)`. -/
theorem one_sub_symmTransMatrix_eq_conj {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (hweight : ∀ x : X, 0 < vertexWeight C κ x) :
    (1 : Matrix X X ℝ) - symmTransMatrix C κ =
      Matrix.diagonal (fun x ↦ (Real.sqrt (vertexWeight C κ x))⁻¹) *
        killedLaplacian C κ *
        Matrix.diagonal (fun x ↦ (Real.sqrt (vertexWeight C κ x))⁻¹) := by
  ext x y
  simp only [Matrix.sub_apply, Matrix.one_apply, symmTransMatrix_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, killedLaplacian_apply]
  have hx : 0 < Real.sqrt (vertexWeight C κ x) := Real.sqrt_pos.mpr (hweight x)
  have hy : 0 < Real.sqrt (vertexWeight C κ y) := Real.sqrt_pos.mpr (hweight y)
  rw [Real.sqrt_mul (hweight x).le]
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte]
    have hsq : Real.sqrt (vertexWeight C κ x) * Real.sqrt (vertexWeight C κ x) =
        vertexWeight C κ x :=
      Real.mul_self_sqrt (hweight x).le
    field_simp [hx.ne']
    nlinarith [hsq]
  · simp [h]
    ring

/-- `I + symmTransMatrix C κ` is congruent to `diag(λ) + C`:
`I + S = diag(1/√λ) * (diag(λ) + C) * diag(1/√λ)`. -/
theorem one_add_symmTransMatrix_eq_conj {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (hweight : ∀ x : X, 0 < vertexWeight C κ x) :
    (1 : Matrix X X ℝ) + symmTransMatrix C κ =
      Matrix.diagonal (fun x ↦ (Real.sqrt (vertexWeight C κ x))⁻¹) *
        (Matrix.diagonal (vertexWeight C κ) + Matrix.of C) *
        Matrix.diagonal (fun x ↦ (Real.sqrt (vertexWeight C κ x))⁻¹) := by
  ext x y
  simp only [Matrix.add_apply, Matrix.one_apply, symmTransMatrix_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.of_apply]
  have hx : 0 < Real.sqrt (vertexWeight C κ x) := Real.sqrt_pos.mpr (hweight x)
  have hy : 0 < Real.sqrt (vertexWeight C κ y) := Real.sqrt_pos.mpr (hweight y)
  rw [Real.sqrt_mul (hweight x).le]
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte]
    have hsq : Real.sqrt (vertexWeight C κ x) * Real.sqrt (vertexWeight C κ x) =
        vertexWeight C κ x :=
      Real.mul_self_sqrt (hweight x).le
    field_simp [hx.ne']
    nlinarith [hsq]
  · simp [h]
    ring

/-- Symmetry / Hermitian property of `symmTransMatrix C κ`. -/
theorem isHermitian_symmTransMatrix {X : Type*} [Fintype X]
    {C : X → X → ℝ} {κ : X → ℝ} (hC_symm : ∀ x y, C x y = C y x) :
    (symmTransMatrix C κ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext x y
  simp [symmTransMatrix_apply, hC_symm y x, mul_comm]

private theorem posDef_conj_diagonal {X : Type*} [Fintype X] [DecidableEq X]
    {A : Matrix X X ℝ} (hA : A.PosDef) {d : X → ℝ} (hd : ∀ x, d x ≠ 0) :
    (Matrix.diagonal d * A * Matrix.diagonal d).PosDef := by
  have hsymm : (Matrix.diagonal d * A * Matrix.diagonal d).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    have hAt : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    calc
      (Matrix.diagonal d * A * Matrix.diagonal d)ᵀ
        = (Matrix.diagonal d)ᵀ * Aᵀ * (Matrix.diagonal d)ᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal d * A * Matrix.diagonal d := by
          simp [hAt]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hdv_ne : (fun x ↦ d x * v x) ≠ 0 := by
    intro h0
    apply hv
    ext x
    have := congrFun h0 x
    exact (mul_eq_zero.mp this).resolve_left (hd x)
  have hquad : star v ⬝ᵥ ((Matrix.diagonal d * A * Matrix.diagonal d) *ᵥ v) =
      star (fun x ↦ d x * v x) ⬝ᵥ (A *ᵥ (fun x ↦ d x * v x)) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hquad]
  exact hA.dotProduct_mulVec_pos hdv_ne

/-- Positive definiteness of `I - symmTransMatrix C κ`. -/
theorem posDef_one_sub_symmTransMatrix {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) :
    ((1 : Matrix X X ℝ) - symmTransMatrix C κ).PosDef := by
  have hweight := vertexWeight_pos G hconn hC_nonneg hC_adj hκ_nonneg hκ_pos
  rw [one_sub_symmTransMatrix_eq_conj hweight]
  exact posDef_conj_diagonal
    (posDef_killedLaplacian G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos)
    fun x ↦ inv_ne_zero (Real.sqrt_pos.mpr (hweight x)).ne'

/-- Positive definiteness of `I + symmTransMatrix C κ`. -/
theorem posDef_one_add_symmTransMatrix {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) :
    ((1 : Matrix X X ℝ) + symmTransMatrix C κ).PosDef := by
  have hweight := vertexWeight_pos G hconn hC_nonneg hC_adj hκ_nonneg hκ_pos
  rw [one_add_symmTransMatrix_eq_conj hweight]
  exact posDef_conj_diagonal
    (posDef_signlessLaplacian G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos)
    fun x ↦ inv_ne_zero (Real.sqrt_pos.mpr (hweight x)).ne'

private lemma abs_eigenvalues_lt_one_of_posDef {X : Type*} [Fintype X] [DecidableEq X]
    {S : Matrix X X ℝ} (hS : S.IsHermitian)
    (hsub_pd : ((1 : Matrix X X ℝ) - S).PosDef)
    (hadd_pd : ((1 : Matrix X X ℝ) + S).PosDef) (i : X) :
    |hS.eigenvalues i| < 1 := by
  let b := hS.eigenvectorBasis i
  let v : X → ℝ := b
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := hS.eigenvectorBasis.orthonormal.1 i
    have hb0 : b = 0 := by ext x; exact congrFun h0 x
    have hzero : ‖b‖ = 0 := by rw [hb0, norm_zero]
    linarith [h1, hzero]
  have hv_eig : S *ᵥ v = hS.eigenvalues i • v := hS.mulVec_eigenvectorBasis i
  have hv_norm : star v ⬝ᵥ v = 1 := by
    have h1 := hS.eigenvectorBasis.orthonormal.1 i
    have hin : star v ⬝ᵥ v = inner ℝ b b := by
      have hdot : inner ℝ b b = (b : X → ℝ) ⬝ᵥ star (b : X → ℝ) :=
        EuclideanSpace.inner_eq_star_dotProduct b b
      rw [hdot, dotProduct_comm]
    rw [hin, real_inner_self_eq_norm_sq, h1, one_pow]
  have hsub := hsub_pd.dotProduct_mulVec_pos hv_ne
  have hadd := hadd_pd.dotProduct_mulVec_pos hv_ne
  have hsub_val : star v ⬝ᵥ (((1 : Matrix X X ℝ) - S) *ᵥ v) = 1 - hS.eigenvalues i := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_sub, dotProduct_smul,
      hv_norm, smul_eq_mul, mul_one]
  have hadd_val : star v ⬝ᵥ (((1 : Matrix X X ℝ) + S) *ᵥ v) = 1 + hS.eigenvalues i := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_add, dotProduct_smul,
      hv_norm, smul_eq_mul, mul_one]
  rw [hsub_val] at hsub
  rw [hadd_val] at hadd
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Every eigenvalue of `symmTransMatrix C κ` has absolute value strictly less than `1`. -/
theorem abs_eigenvalues_symmTransMatrix_lt_one {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) (i : X) :
    |(isHermitian_symmTransMatrix (κ := κ) hC_symm).eigenvalues i| < 1 :=
  abs_eigenvalues_lt_one_of_posDef (isHermitian_symmTransMatrix (κ := κ) hC_symm)
    (posDef_one_sub_symmTransMatrix G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos)
    (posDef_one_add_symmTransMatrix G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos) i

private lemma diag_sqrt_mul_inv {X : Type*} [Fintype X] [DecidableEq X]
    {w : X → ℝ} (hw : ∀ x, 0 < w x) :
    Matrix.diagonal (fun x ↦ Real.sqrt (w x)) *
      Matrix.diagonal (fun x ↦ (Real.sqrt (w x))⁻¹) = 1 := by
  ext x y
  rw [Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp only [Matrix.diagonal_apply, ↓reduceIte]
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw x)).ne'
  · simp [h]

private lemma diag_inv_mul_sqrt {X : Type*} [Fintype X] [DecidableEq X]
    {w : X → ℝ} (hw : ∀ x, 0 < w x) :
    Matrix.diagonal (fun x ↦ (Real.sqrt (w x))⁻¹) *
      Matrix.diagonal (fun x ↦ Real.sqrt (w x)) = 1 := by
  ext x y
  rw [Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp only [Matrix.diagonal_apply, ↓reduceIte]
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw x)).ne'
  · simp [h]

/-- Similarity preserves traces of powers: `(P ^ k).trace = (S ^ k).trace`. -/
theorem trace_transMatrix_pow_eq_symmTransMatrix_pow {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (hweight : ∀ x : X, 0 < vertexWeight C κ x) (k : ℕ) :
    ((transMatrix C κ) ^ k).trace = ((symmTransMatrix C κ) ^ k).trace := by
  let D := Matrix.diagonal (fun x ↦ Real.sqrt (vertexWeight C κ x))
  let Dinv := Matrix.diagonal (fun x ↦ (Real.sqrt (vertexWeight C κ x))⁻¹)
  have hDDinv : D * Dinv = 1 := diag_sqrt_mul_inv hweight
  have hDinvD : Dinv * D = 1 := diag_inv_mul_sqrt hweight
  have hS : symmTransMatrix C κ = D * transMatrix C κ * Dinv :=
    symmTransMatrix_eq_conj_transMatrix hweight
  have hpow : (symmTransMatrix C κ) ^ k = D * ((transMatrix C κ) ^ k) * Dinv := by
    induction k with
    | zero => simpa using hDDinv.symm
    | succ k ih =>
      rw [pow_succ, ih, hS]
      calc
        (D * transMatrix C κ ^ k * Dinv) * (D * transMatrix C κ * Dinv)
          = D * transMatrix C κ ^ k * (Dinv * D) * transMatrix C κ * Dinv := by
            simp only [Matrix.mul_assoc]
        _ = D * (transMatrix C κ ^ k * transMatrix C κ) * Dinv := by
            rw [hDinvD, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = D * transMatrix C κ ^ (k + 1) * Dinv := by
            rw [← pow_succ]
  rw [hpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hDinvD, Matrix.one_mul]

/-- Eigenvalue trace formula: `(transMatrix C κ ^ k).trace = ∑ i, (S_eigs i) ^ k`. -/
theorem trace_transMatrix_pow_eq_sum_eigenvalues {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (hC_symm : ∀ x y, C x y = C y x)
    (hweight : ∀ x : X, 0 < vertexWeight C κ x) (k : ℕ) :
    ((transMatrix C κ) ^ k).trace =
      ∑ i : X, ((isHermitian_symmTransMatrix (κ := κ) hC_symm).eigenvalues i) ^ k := by
  rw [trace_transMatrix_pow_eq_symmTransMatrix_pow hweight]
  let hS := isHermitian_symmTransMatrix (κ := κ) hC_symm
  let U := (hS.eigenvectorUnitary : Matrix X X ℝ)
  let Ust := (star hS.eigenvectorUnitary : Matrix X X ℝ)
  have hUUst : U * Ust = 1 := by simp [U, Ust]
  have hUstU : Ust * U = 1 := by simp [U, Ust]
  have hspec : symmTransMatrix C κ = U * Matrix.diagonal hS.eigenvalues * Ust := by
    simpa [U, Ust, Unitary.conjStarAlgAut_apply] using hS.spectral_theorem
  have hpow : (symmTransMatrix C κ) ^ k =
      U * Matrix.diagonal (fun i ↦ (hS.eigenvalues i) ^ k) * Ust := by
    induction k with
    | zero =>
      simpa [Matrix.diagonal_one] using hUUst.symm
    | succ k ih =>
      rw [pow_succ, ih]
      conv_lhs => rhs; rw [hspec]
      calc
        (U * Matrix.diagonal (fun i ↦ hS.eigenvalues i ^ k) * Ust) *
            (U * Matrix.diagonal hS.eigenvalues * Ust)
          = U * Matrix.diagonal (fun i ↦ hS.eigenvalues i ^ k) * (Ust * U) *
              Matrix.diagonal hS.eigenvalues * Ust := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i ↦ hS.eigenvalues i ^ k) *
              Matrix.diagonal hS.eigenvalues) * Ust := by
            rw [hUstU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ hS.eigenvalues i ^ (k + 1)) * Ust := by
            rw [Matrix.diagonal_mul_diagonal]
            have hpow_diag : (fun i ↦ hS.eigenvalues i ^ k * hS.eigenvalues i) =
                fun i ↦ hS.eigenvalues i ^ (k + 1) := by
              ext i
              rw [pow_succ]
            rw [hpow_diag]
  rw [hpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUstU, Matrix.one_mul, Matrix.trace_diagonal]

/-- Determinant formula via eigenvalues of `symmTransMatrix C κ`:
`(1 - transMatrix C κ).det = ∏ i, (1 - S_eigs i)`. -/
theorem det_one_sub_transMatrix_eq_prod_eigenvalues {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (hC_symm : ∀ x y, C x y = C y x)
    (hweight : ∀ x : X, 0 < vertexWeight C κ x) :
    (1 - transMatrix C κ).det =
      ∏ i : X, (1 - (isHermitian_symmTransMatrix (κ := κ) hC_symm).eigenvalues i) := by
  let D := Matrix.diagonal (fun x ↦ Real.sqrt (vertexWeight C κ x))
  let Dinv := Matrix.diagonal (fun x ↦ (Real.sqrt (vertexWeight C κ x))⁻¹)
  have hDDinv : D * Dinv = 1 := diag_sqrt_mul_inv hweight
  have hconj : 1 - symmTransMatrix C κ = D * (1 - transMatrix C κ) * Dinv := by
    rw [symmTransMatrix_eq_conj_transMatrix hweight, mul_sub, sub_mul, Matrix.mul_one, hDDinv]
  have hdet_S : (1 - symmTransMatrix C κ).det = (1 - transMatrix C κ).det := by
    rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm (1 - transMatrix C κ).det,
      ← mul_assoc, ← Matrix.det_mul, hDDinv, Matrix.det_one, one_mul]
  rw [← hdet_S]
  let hS := isHermitian_symmTransMatrix (κ := κ) hC_symm
  let U := (hS.eigenvectorUnitary : Matrix X X ℝ)
  let Ust := (star hS.eigenvectorUnitary : Matrix X X ℝ)
  have hUUst : U * Ust = 1 := by simp [U, Ust]
  have hspec : symmTransMatrix C κ = U * Matrix.diagonal hS.eigenvalues * Ust := by
    simpa [U, Ust, Unitary.conjStarAlgAut_apply] using hS.spectral_theorem
  have hconjU : 1 - symmTransMatrix C κ =
      U * Matrix.diagonal (fun i ↦ 1 - hS.eigenvalues i) * Ust := by
    conv_lhs => rhs; rw [hspec]
    calc
      1 - U * Matrix.diagonal hS.eigenvalues * Ust
        = U * 1 * Ust - U * Matrix.diagonal hS.eigenvalues * Ust := by
          rw [Matrix.mul_one, hUUst]
      _ = U * (1 - Matrix.diagonal hS.eigenvalues) * Ust := by
          simp [mul_sub, sub_mul]
      _ = U * Matrix.diagonal (fun i ↦ 1 - hS.eigenvalues i) * Ust := by
          congr 2
          ext x y
          by_cases h : x = y
          · subst h; simp
          · simp [h]
  rw [hconjU, Matrix.det_mul, Matrix.det_mul, mul_assoc,
    mul_comm (Matrix.diagonal (fun i ↦ 1 - hS.eigenvalues i)).det, ← mul_assoc,
    ← Matrix.det_mul, hUUst, Matrix.det_one, one_mul, Matrix.det_diagonal]

private lemma hasSum_trace_pow_div_of_abs_eigs_lt_one {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (hC_symm : ∀ x y, C x y = C y x)
    (hweight : ∀ x : X, 0 < vertexWeight C κ x)
    (heigs : ∀ i : X, |(isHermitian_symmTransMatrix (κ := κ) hC_symm).eigenvalues i| < 1) :
    HasSum (fun m : ℕ ↦ ((transMatrix C κ) ^ (m + 1)).trace / ((m + 1 : ℕ) : ℝ))
      (-Real.log (1 - transMatrix C κ).det) := by
  let hS := isHermitian_symmTransMatrix (κ := κ) hC_symm
  have hlog : -Real.log (1 - transMatrix C κ).det =
      ∑ i : X, -Real.log (1 - hS.eigenvalues i) := by
    rw [det_one_sub_transMatrix_eq_prod_eigenvalues hC_symm hweight, Real.log_prod,
      Finset.sum_neg_distrib]
    intro i _
    linarith [(abs_lt.mp (heigs i)).2]
  rw [hlog]
  have hsum_i : ∀ i : X, HasSum (fun m : ℕ ↦ (hS.eigenvalues i) ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
      (-Real.log (1 - hS.eigenvalues i)) := by
    intro i
    simpa [Nat.cast_add, Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one (heigs i)
  have hfin := hasSum_sum (s := (Finset.univ : Finset X)) fun i _ ↦ hsum_i i
  refine hfin.congr_fun fun m ↦ ?_
  rw [trace_transMatrix_pow_eq_sum_eigenvalues hC_symm hweight, Finset.sum_div]

/-- Trace-log-determinant real series identity:
`HasSum (fun m : ℕ ↦ (transMatrix C κ ^ (m + 1)).trace / (m + 1))
  (-Real.log (1 - transMatrix C κ).det)`. -/
theorem hasSum_trace_transMatrix_pow_div_eq_neg_log_det {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) :
    HasSum (fun m : ℕ ↦ ((transMatrix C κ) ^ (m + 1)).trace / ((m + 1 : ℕ) : ℝ))
      (-Real.log (1 - transMatrix C κ).det) :=
  hasSum_trace_pow_div_of_abs_eigs_lt_one hC_symm
    (vertexWeight_pos G hconn hC_nonneg hC_adj hκ_nonneg hκ_pos)
    (abs_eigenvalues_symmTransMatrix_lt_one G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos)

private theorem finite_discreteLoop_length_eq {X : Type*} (G : SimpleGraph X)
    (k : ℕ) [Finite X] : Finite {ξ : DiscreteLoop G // ξ.length = k} := by
  classical
  let f : (Fin k → X) → Option {ξ : DiscreteLoop G // ξ.length = k} := fun g ↦
    if hg : IsDiscreteLoop G (List.ofFn g : Cycle X) then
      some ⟨DiscreteLoop.mk (List.ofFn g : Cycle X) hg, by simp⟩
    else none
  have hsurj : ∀ ξ : {ξ : DiscreteLoop G // ξ.length = k},
      ∃ g : Fin k → X, f g = some ξ := by
    rintro ⟨ξ, hξ⟩
    rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
    rw [Cycle.mk_eq_coe] at hl
    have hlen : l.length = k := by simpa [DiscreteLoop.length_def, ← hl] using hξ
    let g : Fin k → X := fun i ↦ l[i.1]'(by omega)
    have hofFn : List.ofFn g = l := List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [g]
    have hcy : (List.ofFn g : Cycle X) = ξ.toCycle := by rw [hofFn, hl]
    have hg : IsDiscreteLoop G (List.ofFn g : Cycle X) := hcy ▸ ξ.isDiscreteLoop
    refine ⟨g, ?_⟩
    simp only [f, hg, ↓reduceDIte, Option.some.injEq]
    ext1
    ext1
    exact hcy
  let inv : {ξ : DiscreteLoop G // ξ.length = k} → Fin k → X :=
    fun ξ ↦ (hsurj ξ).choose
  refine Finite.of_injective inv ?_
  intro ξ₁ ξ₂ hinj
  have h1 : f (inv ξ₁) = some ξ₁ := (hsurj ξ₁).choose_spec
  have h2 : f (inv ξ₂) = some ξ₂ := (hsurj ξ₂).choose_spec
  rw [hinj] at h1
  exact Option.some.inj (h1.symm.trans h2)

private lemma hasSum_loopWeight_of_trace_hasSum {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ}
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hweight : ∀ x : X, 0 < vertexWeight C κ x) {L : ℝ}
    (htrace : HasSum (fun m : ℕ ↦ ((transMatrix C κ) ^ (m + 1)).trace / ((m + 1 : ℕ) : ℝ)) L) :
    HasSum (loopWeight (G := G) C κ) L := by
  have hlen : ∀ m : ℕ,
      (∑' ξ : {ξ : DiscreteLoop G // ξ.length = m + 1}, loopWeight C κ ξ.1) =
        ((transMatrix C κ ^ (m + 1)).trace) / ((m + 1 : ℕ) : ℝ) :=
    fun m ↦ sum_loopWeight_of_length_eq G hC_adj hC_nonneg (m + 1) (Nat.succ_pos m)
  have hnonneg : ∀ ξ : DiscreteLoop G, 0 ≤ loopWeight C κ ξ :=
    loopWeight_nonneg hC_nonneg hweight
  let e : DiscreteLoop G ≃ Σ m : ℕ, {ξ : DiscreteLoop G // ξ.length = m + 1} :=
    { toFun := fun ξ ↦ ⟨ξ.length - 1, ⟨ξ, by have := ξ.length_pos; omega⟩⟩
      invFun := fun ⟨_, ξ⟩ ↦ ξ.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨m, ⟨ξ, hξ⟩⟩ ↦ by
        have hlen_sub : ξ.length - 1 = m := by omega
        subst hlen_sub
        rfl }
  have he_nonneg : ∀ p : Σ m : ℕ, {ξ : DiscreteLoop G // ξ.length = m + 1},
      0 ≤ loopWeight C κ p.2.1 := fun p ↦ hnonneg p.2.1
  have hs_nat : HasSum (fun m : ℕ ↦ ∑' ξ : {ξ : DiscreteLoop G // ξ.length = m + 1},
      loopWeight C κ ξ.1) L := by
    have hfun : (fun m : ℕ ↦ ∑' ξ : {ξ : DiscreteLoop G // ξ.length = m + 1},
        loopWeight C κ ξ.1) =
        fun m : ℕ ↦ ((transMatrix C κ) ^ (m + 1)).trace / ((m + 1 : ℕ) : ℝ) := by
      ext m
      exact hlen m
    rw [hfun]
    exact htrace
  have hs_fiber : ∀ m : ℕ,
      Summable (fun ξ : {ξ : DiscreteLoop G // ξ.length = m + 1} ↦ loopWeight C κ ξ.1) := by
    intro m
    have : Finite {ξ : DiscreteLoop G // ξ.length = m + 1} :=
      finite_discreteLoop_length_eq G (m + 1)
    exact Summable.of_finite
  have hs_sigma : Summable (fun p : Σ m : ℕ, {ξ : DiscreteLoop G // ξ.length = m + 1} ↦
      loopWeight C κ p.2.1) :=
    (summable_sigma_of_nonneg he_nonneg).mpr ⟨hs_fiber, hs_nat.summable⟩
  have hs_all : HasSum (fun p : Σ m : ℕ, {ξ : DiscreteLoop G // ξ.length = m + 1} ↦
      loopWeight C κ p.2.1) L := by
    have htsum : (∑' p : Σ m : ℕ, {ξ : DiscreteLoop G // ξ.length = m + 1},
        loopWeight C κ p.2.1) = L := by
      rw [hs_sigma.tsum_sigma' hs_fiber, hs_nat.tsum_eq]
    exact htsum ▸ hs_sigma.hasSum
  exact (Equiv.hasSum_iff e).mpr hs_all

/-- Total real mass of the Markov loop measure over all `DiscreteLoop G`:
`HasSum (fun ξ : DiscreteLoop G ↦ loopWeight C κ ξ) (-Real.log (1 - transMatrix C κ).det)`. -/
theorem hasSum_loopWeight_univ_eq_neg_log_det {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) :
    HasSum (loopWeight (G := G) C κ) (-Real.log (1 - transMatrix C κ).det) :=
  hasSum_loopWeight_of_trace_hasSum G hC_adj hC_nonneg
    (vertexWeight_pos G hconn hC_nonneg hC_adj hκ_nonneg hκ_pos)
    (hasSum_trace_transMatrix_pow_div_eq_neg_log_det G hconn hC_symm hC_nonneg hC_adj
      hκ_nonneg hκ_pos)

/-- Summability of `loopWeight C κ` on all of `DiscreteLoop G`. -/
theorem summable_loopWeight {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) :
    Summable (loopWeight (G := G) C κ) :=
  (hasSum_loopWeight_univ_eq_neg_log_det G hconn hC_symm hC_nonneg hC_adj hκ_nonneg
    hκ_pos).summable

private lemma loopMeasure_univ_eq_of_hasSum {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ}
    (hC_nonneg : ∀ x y, 0 ≤ C x y) (hweight : ∀ x : X, 0 < vertexWeight C κ x)
    {L : ℝ} (hs : HasSum (loopWeight (G := G) C κ) L) :
    loopMeasure G C κ Set.univ = ENNReal.ofReal L := by
  rw [loopMeasure_apply]
  have htsum_coe : (∑' ξ : (Set.univ : Set (DiscreteLoop G)),
      ENNReal.ofReal (loopWeight C κ ξ.1)) =
      ∑' ξ : DiscreteLoop G, ENNReal.ofReal (loopWeight C κ ξ) :=
    (Equiv.Set.univ (DiscreteLoop G)).tsum_eq (fun ξ ↦ ENNReal.ofReal (loopWeight C κ ξ))
  rw [htsum_coe, ← ENNReal.ofReal_tsum_of_nonneg (loopWeight_nonneg hC_nonneg hweight) hs.summable,
    hs.tsum_eq]

/-- Total mass of the Markov loop measure: `ν(Set.univ) = ENNReal.ofReal (-log det(I - P))`. -/
theorem loopMeasure_univ_eq_neg_log_det {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) :
    loopMeasure G C κ Set.univ = ENNReal.ofReal (-Real.log (1 - transMatrix C κ).det) := by
  have hweight := vertexWeight_pos G hconn hC_nonneg hC_adj hκ_nonneg hκ_pos
  have hs := hasSum_loopWeight_univ_eq_neg_log_det G hconn hC_symm hC_nonneg hC_adj hκ_nonneg
    hκ_pos
  exact loopMeasure_univ_eq_of_hasSum G hC_nonneg hweight hs

private lemma loopMeasure_apply_eq_ofReal_tsum_of_summable {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ}
    (hC_nonneg : ∀ x y, 0 ≤ C x y) (hweight : ∀ x : X, 0 < vertexWeight C κ x)
    (hs_all : Summable (loopWeight (G := G) C κ)) (A : Set (DiscreteLoop G)) :
    loopMeasure G C κ A = ENNReal.ofReal (∑' ξ : A, loopWeight C κ ξ.1) := by
  have hs : Summable (fun ξ : A ↦ loopWeight C κ ξ.1) :=
    hs_all.comp_injective Subtype.val_injective
  have hnonneg : ∀ ξ : A, 0 ≤ loopWeight C κ ξ.1 :=
    fun ξ ↦ loopWeight_nonneg hC_nonneg hweight ξ.1
  rw [loopMeasure_apply, ← ENNReal.ofReal_tsum_of_nonneg hnonneg hs]

/-- Total mass of `loopMeasure` on any subset `A : Set (DiscreteLoop G)` equals
`ENNReal.ofReal (∑' ξ : A, loopWeight C κ ξ.1)` and is finite. -/
theorem loopMeasure_apply_eq_ofReal_tsum {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) (A : Set (DiscreteLoop G)) :
    loopMeasure G C κ A = ENNReal.ofReal (∑' ξ : A, loopWeight C κ ξ.1) :=
  loopMeasure_apply_eq_ofReal_tsum_of_summable G hC_nonneg
    (vertexWeight_pos G hconn hC_nonneg hC_adj hκ_nonneg hκ_pos)
    (summable_loopWeight G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos) A

/-- `loopMeasure G C κ` is a finite measure on `DiscreteLoop G`. -/
theorem isFiniteMeasure_loopMeasure {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) :
    MeasureTheory.IsFiniteMeasure (loopMeasure G C κ) :=
  ⟨by rw [loopMeasure_univ_eq_neg_log_det G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos]
      exact ENNReal.ofReal_lt_top⟩

private lemma real_tsum_subset_eq_neg_log_det {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) (D : Finset X) :
    HasSum
      (fun ξ : DiscreteLoop (G.induce (D : Set X)) ↦
        loopWeight (restrictedConductance C D) (restrictedKilling C κ D) ξ)
      (-Real.log
        (1 - (transMatrix C κ).submatrix (Subtype.val : D → X) Subtype.val).det) := by
  have hweight := vertexWeight_pos G hconn hC_nonneg hC_adj hκ_nonneg hκ_pos
  have hweight_D : ∀ x : D,
      0 < vertexWeight (restrictedConductance C D) (restrictedKilling C κ D) x := fun x ↦ by
    rw [vertexWeight_restricted_eq]; exact hweight x.1
  have hL_pos : ((killedLaplacian C κ).submatrix (Subtype.val : D → X) Subtype.val).PosDef :=
    (posDef_killedLaplacian G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos).submatrix
      Subtype.val_injective
  have hQ_pos :
      ((Matrix.diagonal (vertexWeight C κ) + Matrix.of C).submatrix
          (Subtype.val : D → X) Subtype.val).PosDef :=
    (posDef_signlessLaplacian G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos).submatrix
      Subtype.val_injective
  have hL_eq : (killedLaplacian C κ).submatrix (Subtype.val : D → X) Subtype.val =
      killedLaplacian (restrictedConductance C D) (restrictedKilling C κ D) := by
    ext x y
    simp only [Matrix.submatrix_apply, killedLaplacian_apply, restrictedConductance_apply,
      vertexWeight_restricted_eq, Subtype.coe_inj]
  have hQ_eq : (Matrix.diagonal (vertexWeight C κ) + Matrix.of C).submatrix
        (Subtype.val : D → X) Subtype.val =
      Matrix.diagonal (vertexWeight (restrictedConductance C D) (restrictedKilling C κ D)) +
        Matrix.of (restrictedConductance C D) := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply,
      restrictedConductance_apply, vertexWeight_restricted_eq, Subtype.coe_inj]
  rw [hL_eq] at hL_pos
  rw [hQ_eq] at hQ_pos
  have hS_sub_pos :
      ((1 : Matrix D D ℝ) -
        symmTransMatrix (restrictedConductance C D) (restrictedKilling C κ D)).PosDef := by
    rw [one_sub_symmTransMatrix_eq_conj hweight_D]
    exact posDef_conj_diagonal hL_pos fun x ↦ inv_ne_zero (Real.sqrt_pos.mpr (hweight_D x)).ne'
  have hS_add_pos :
      ((1 : Matrix D D ℝ) +
        symmTransMatrix (restrictedConductance C D) (restrictedKilling C κ D)).PosDef := by
    rw [one_add_symmTransMatrix_eq_conj hweight_D]
    exact posDef_conj_diagonal hQ_pos fun x ↦ inv_ne_zero (Real.sqrt_pos.mpr (hweight_D x)).ne'
  let hS := isHermitian_symmTransMatrix (C := restrictedConductance C D)
    (κ := restrictedKilling C κ D) (fun x y ↦ hC_symm x.1 y.1)
  have heigs : ∀ i : D, |hS.eigenvalues i| < 1 :=
    fun i ↦ abs_eigenvalues_lt_one_of_posDef hS hS_sub_pos hS_add_pos i
  have htrace := hasSum_trace_pow_div_of_abs_eigs_lt_one
    (C := restrictedConductance C D) (κ := restrictedKilling C κ D)
    (fun x y ↦ hC_symm x.1 y.1) hweight_D heigs
  rw [← transMatrix_restricted_eq_submatrix]
  exact hasSum_loopWeight_of_trace_hasSum (G.induce (D : Set X))
    (fun x y ↦ hC_adj x.1 y.1) (fun x y ↦ hC_nonneg x.1 y.1) hweight_D htrace

/-- Mass of loops supported inside a subset `D : Finset X`:
`ν({ξ | ξ.vertices ⊆ D}) = ENNReal.ofReal (-Real.log det(I - P_D))`. -/
theorem loopMeasure_subset_eq_neg_log_det {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) (D : Finset X) :
    loopMeasure G C κ {ξ : DiscreteLoop G | ξ.vertices ⊆ D} =
      ENNReal.ofReal (-Real.log
        (1 - (transMatrix C κ).submatrix (Subtype.val : D → X) Subtype.val).det) := by
  have hweight := vertexWeight_pos G hconn hC_nonneg hC_adj hκ_nonneg hκ_pos
  have hweight_D : ∀ x : D,
      0 < vertexWeight (restrictedConductance C D) (restrictedKilling C κ D) x := fun x ↦ by
    rw [vertexWeight_restricted_eq]; exact hweight x.1
  have hmap := congrArg (fun μ ↦ μ Set.univ) (map_ofInduce_loopMeasure G C κ D)
  rw [MeasureTheory.Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
    Set.preimage_univ, MeasureTheory.Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter] at hmap
  rw [← hmap]
  exact loopMeasure_univ_eq_of_hasSum (G.induce (D : Set X))
    (fun x y ↦ hC_nonneg x.1 y.1) hweight_D
    (real_tsum_subset_eq_neg_log_det G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos D)

/-- Green-determinant ratio formula for partition crossing loop mass:
for any `π : Finpartition (Finset.univ : Finset X)`, the `ν`-mass of loops NOT contained in any
single part of `π` equals `-log ((∏ B ∈ π.parts, det G^B) / det G)`, i.e.,
`log (det G / ∏ B ∈ π.parts, det G^B)`. -/
theorem loopMeasure_crossing_partition_eq_log_det_ratio {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) (π : Finpartition (Finset.univ : Finset X)) :
    loopMeasure G C κ {ξ : DiscreteLoop G | ∀ B ∈ π.parts, ¬ ξ.vertices ⊆ B} =
      ENNReal.ofReal (-Real.log
        ((∏ B ∈ π.parts, (restrictedGreenMatrix C κ B).det) / (greenMatrix C κ).det)) := by
  have : MeasureTheory.IsFiniteMeasure (loopMeasure G C κ) :=
    isFiniteMeasure_loopMeasure G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos
  have hweight := vertexWeight_pos G hconn hC_nonneg hC_adj hκ_nonneg hκ_pos
  let S : Finset X → Set (DiscreteLoop G) := fun B ↦ {ξ : DiscreteLoop G | ξ.vertices ⊆ B}
  have hcompl : {ξ : DiscreteLoop G | ∀ B ∈ π.parts, ¬ ξ.vertices ⊆ B} =
      (⋃ B ∈ π.parts, S B)ᶜ := by
    ext ξ
    simp [S]
  have hdisj : (π.parts : Set (Finset X)).PairwiseDisjoint S := by
    intro B hB B' hB' hne
    rw [Function.onFun, Set.disjoint_iff]
    rintro ξ ⟨hξB, hξB'⟩
    obtain ⟨v, hv⟩ := ξ.vertices_nonempty
    exact Finset.disjoint_left.mp (π.disjoint hB hB' hne) (hξB hv) (hξB' hv)
  have hunion : loopMeasure G C κ (⋃ B ∈ π.parts, S B) =
      ∑ B ∈ π.parts, loopMeasure G C κ (S B) :=
    MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦ MeasurableSet.of_discrete
  have hB_nonneg : ∀ B : Finset X, 0 ≤ -Real.log
      (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det := by
    intro B
    have hs := real_tsum_subset_eq_neg_log_det G hconn hC_symm hC_nonneg hC_adj hκ_nonneg
      hκ_pos B
    rw [← hs.tsum_eq]
    refine tsum_nonneg fun ξ ↦ ?_
    exact loopWeight_nonneg (C := restrictedConductance C B) (κ := restrictedKilling C κ B)
      (fun x y ↦ hC_nonneg x.1 y.1)
      (fun x ↦ by rw [vertexWeight_restricted_eq]; exact hweight x.1) ξ
  have hsum_real :
      (∑ B ∈ π.parts,
        -Real.log (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det) =
      -Real.log (∏ B ∈ π.parts,
        (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det) := by
    rw [Real.log_prod, Finset.sum_neg_distrib]
    intro B _
    exact (det_one_sub_transMatrix_submatrix_pos G hconn hC_symm hC_nonneg hC_adj hκ_nonneg
      hκ_pos B).ne'
  have hunion_eq : loopMeasure G C κ (⋃ B ∈ π.parts, S B) =
      ENNReal.ofReal (-Real.log (∏ B ∈ π.parts,
        (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det)) := by
    rw [hunion]
    have hB : ∀ B ∈ π.parts, loopMeasure G C κ (S B) =
        ENNReal.ofReal (-Real.log
          (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det) :=
      fun B _ ↦ loopMeasure_subset_eq_neg_log_det G hconn hC_symm hC_nonneg hC_adj hκ_nonneg
        hκ_pos B
    rw [Finset.sum_congr rfl hB, ← ENNReal.ofReal_sum_of_nonneg (fun B _ ↦ hB_nonneg B),
      hsum_real]
  have hlog_nonneg : 0 ≤ -Real.log (∏ B ∈ π.parts,
      (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det) := by
    rw [← hsum_real]
    exact Finset.sum_nonneg fun B _ ↦ hB_nonneg B
  have hcompl_eq : loopMeasure G C κ (⋃ B ∈ π.parts, S B)ᶜ =
      loopMeasure G C κ Set.univ - loopMeasure G C κ (⋃ B ∈ π.parts, S B) :=
    MeasureTheory.measure_compl (MeasurableSet.of_discrete)
      (MeasureTheory.measure_ne_top _ _)
  rw [hcompl, hcompl_eq,
    loopMeasure_univ_eq_neg_log_det G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos,
    hunion_eq, ← ENNReal.ofReal_sub _ hlog_nonneg]
  rw [prod_det_restrictedGreenMatrix_div_det_greenMatrix G hconn hC_symm hC_nonneg hC_adj
    hκ_nonneg hκ_pos π]
  congr 1
  have hP_pos : 0 < (1 - transMatrix C κ).det :=
    det_one_sub_transMatrix_pos G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos
  have hPB_pos : 0 < ∏ B ∈ π.parts,
      (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det :=
    Finset.prod_pos fun B _ ↦ det_one_sub_transMatrix_submatrix_pos G hconn hC_symm hC_nonneg
      hC_adj hκ_nonneg hκ_pos B
  rw [Real.log_div hP_pos.ne' hPB_pos.ne']
  ring

/-- For any primitive loop `η`, its total `loopWeight C κ η` is strictly less than `1` under the
standard connected network assumptions with positive killing. -/
theorem loopWeight_lt_one_of_isPrimitive {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) {η : DiscreteLoop G} (hη : η.IsPrimitive) :
    loopWeight C κ η < 1 := by
  have hpow_summable :
      Summable (fun m : ℕ ↦ loopWeight C κ (η.loopPow (m + 1) (Nat.succ_pos m))) := by
    let f : ℕ → DiscreteLoop G := fun m ↦ η.loopPow (m + 1) (Nat.succ_pos m)
    have hf_inj : Function.Injective f := by
      intro m₁ m₂ hm
      have hlen := congrArg DiscreteLoop.length hm
      simp only [f, DiscreteLoop.length_loopPow, mul_eq_mul_right_iff] at hlen
      have hsucc := hlen.resolve_right η.length_pos.ne'
      omega
    exact (summable_loopWeight G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos).comp_injective
      hf_inj
  have hcongr : (fun m : ℕ ↦ loopWeight C κ (η.loopPow (m + 1) (Nat.succ_pos m))) =
      fun m : ℕ ↦ (loopWeight C κ η) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
    ext m
    exact loopWeight_loopPow_of_isPrimitive C κ hη (m + 1) (Nat.succ_pos m)
  rw [hcongr] at hpow_summable
  by_contra hge
  push Not at hge
  have hge_term : ∀ m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ≤
      (loopWeight C κ η) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := fun m ↦ by
    gcongr
    exact one_le_pow₀ hge
  have hnot : ¬ Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    rw [show (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) =
        (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) ∘ (· + 1) by rfl]
    exact mt (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp
      Real.not_summable_one_div_natCast
  exact hnot (Summable.of_nonneg_of_le (fun m ↦ by positivity) hge_term hpow_summable)

/-- Fiber mass of a primitive loop `η`:
`ν({ξ | ξ.toPrimitive = η}) = ENNReal.ofReal (-Real.log (1 - loopWeight C κ η))`. -/
theorem loopMeasure_primitiveFiber_eq_neg_log {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) {η : DiscreteLoop G} (hη : η.IsPrimitive) :
    loopMeasure G C κ {ξ : DiscreteLoop G | ξ.toPrimitive = η} =
      ENNReal.ofReal (-Real.log (1 - loopWeight C κ η)) := by
  have hweight := vertexWeight_pos G hconn hC_nonneg hC_adj hκ_nonneg hκ_pos
  have hw_pos : 0 < loopWeight C κ η := loopWeight_pos hC_adj hweight η
  have hw_lt : loopWeight C κ η < 1 :=
    loopWeight_lt_one_of_isPrimitive G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos hη
  have hw_abs : |loopWeight C κ η| < 1 := abs_lt.mpr ⟨by linarith, hw_lt⟩
  have hlog : HasSum (fun m : ℕ ↦ (loopWeight C κ η) ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
      (-Real.log (1 - loopWeight C κ η)) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one hw_abs
  let e : ℕ ≃ {ξ : DiscreteLoop G | ξ.toPrimitive = η} :=
    { toFun := fun m ↦ ⟨η.loopPow (m + 1) (Nat.succ_pos m), by
        simpa using hη.toPrimitive_loopPow (m + 1) (Nat.succ_pos m)⟩
      invFun := fun ⟨ξ, _⟩ ↦ ξ.multiplicity - 1
      left_inv := fun m ↦ by
        simp [hη.multiplicity_loopPow (m + 1) (Nat.succ_pos m)]
      right_inv := fun ⟨ξ, hξ⟩ ↦ by
        ext1
        have hm : 1 ≤ ξ.multiplicity := ξ.multiplicity_pos
        have hdecomp := DiscreteLoop.loopPow_toPrimitive ξ
        have hsub : ξ.multiplicity - 1 + 1 = ξ.multiplicity := Nat.sub_add_cancel hm
        have hprim : ξ.toPrimitive = η := hξ
        have h1 : η.loopPow (ξ.multiplicity - 1 + 1) (Nat.succ_pos _) =
            ξ.toPrimitive.loopPow ξ.multiplicity hm := by
          simp only [hsub, hprim]
        exact h1.trans hdecomp }
  have hreal : HasSum (fun ξ : {ξ : DiscreteLoop G | ξ.toPrimitive = η} ↦ loopWeight C κ ξ.1)
      (-Real.log (1 - loopWeight C κ η)) := by
    refine (Equiv.hasSum_iff e).mp ?_
    exact hlog.congr_fun fun m ↦
      loopWeight_loopPow_of_isPrimitive C κ hη (m + 1) (Nat.succ_pos m)
  rw [loopMeasure_apply_eq_ofReal_tsum G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos,
    hreal.tsum_eq]

end SpectralMass

end Papers.arxiv_2504_16976

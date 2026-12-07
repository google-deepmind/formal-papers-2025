module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_12038.SpectralMatrix

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Eigenvectors and Spectral Integral Decomposition of the Markov-Additive Joint Law

This file constructs the explicit right and left eigenvectors of the `4 × 4` tilted Fourier matrix
`P_k` on the invariant subspaces `A` and `B`, proves the closed-form projector formulas `(A.11)`
and `(A.19)` on the `B`-branch, establishes Lebesgue integrability of the `A`- and `B`-branch
spectral integrands on `(-π, π)` (including the inverse-square-root singularity at
`cos² k cosh² θ = 1` for `θ ≠ 0`), proves the four-term spectral integral formula `(3.10)` for the
Markov-additive joint distribution `p_n(s, t)`, and records the `1`-indexed vs `0`-indexed state
coordinate counterexample for `(3.11)–(3.12)`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.12038».rightEigvecA`, `Papers.«arxiv-2510.12038».leftEigvecA`,
  `Papers.«arxiv-2510.12038».rightEigvecB`, `Papers.«arxiv-2510.12038».leftEigvecB`: explicit right
  and left `4`-component eigenvectors of `tiltedMatrix θ k` with even/odd `ZMod 4` parity.
* `Papers.«arxiv-2510.12038».rightEigvecB_zero_mul_leftEigvecB_zero`,
  `Papers.«arxiv-2510.12038».rightEigvecB_zero_mul_leftEigvecB_one`: closed-form `B`-branch
  spectral weights matching `(A.11)` and `(A.19)`.
* `Papers.«arxiv-2510.12038».spectralIntegralA`, `Papers.«arxiv-2510.12038».spectralIntegralB`,
  `Papers.«arxiv-2510.12038».jointPMF_eq_sum_spectralIntegrals`: spectral Fourier integrals
  `A_{n, j}(s, t)` and `B_{n, j}(s, t)` and the joint PMF decomposition `(3.10)`.
* `Papers.«arxiv-2510.12038».sum_spectralIntegrals_at_one_zero_ne_jointPMF`: counterexample showing
  that replacing initial-state index `0` by `1` in `(3.11)–(3.12)` gives `0 ≠ 1` at `n = 0`.

## Source correspondence

Formalizes `(3.10)–(3.12)` and `(A.11)`/`(A.19)` of `arXiv:2510.12038v2`:
* Section 3.2, equations `(3.10)–(3.12)` (`Section3.tex` lines 173–195) & Appendix A line 17:
  `spectralIntegralA`, `spectralIntegralB`, `jointPMF_eq_sum_spectralIntegrals`.
* Appendix A, equations `(A.11)` and `(A.19)` (`Appendix1.tex` lines 18–56):
  `rightEigvecB_zero_mul_leftEigvecB_zero`, `rightEigvecB_zero_mul_leftEigvecB_one`.

## Formalization notes

In `Section3.tex` lines 177–185 (`(3.11)–(3.12)`), the initial-state factor in `A_{n,j}(s,t)` and
`B_{n,j}(s,t)` is printed as `r_{A,j}(k, 1)` and `r_{B,j}(k, 1)` (1-based first entry, colliding
with state `1 ∈ {0, 1, 2, 3}`), whereas `Appendix1.tex` line 17 writes the `0`-based state index
`r_{B,j}(k, 0)`. Evaluating with `1 : ZMod 4` at `n = 0, s = 0, t = 0` yields `0 ≠ 1 = p_0(0, 0)`
(`sum_spectralIntegrals_at_one_zero_ne_jointPMF`).
-/

public section

open scoped NNReal ENNReal ComplexConjugate Matrix
open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2510_12038

/-! ### Explicit right and left eigenvectors of `tiltedMatrix θ k` -/

private lemma fin2_forall' {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | 0 => h0
  | 1 => h1

private lemma zmod4_ne_table' :
    (0 : ZMod 4) ≠ 1 ∧ (0 : ZMod 4) ≠ 2 ∧ (0 : ZMod 4) ≠ 3 ∧
    (1 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 2 ∧ (1 : ZMod 4) ≠ 3 ∧
    (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 1 ∧ (2 : ZMod 4) ≠ 3 ∧
    (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2 := by decide

private lemma sinh_ne_zero_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) : Real.sinh θ ≠ 0 := by
  have hp : ∀ x : ℝ, 0 < x → 0 < Real.sinh x := fun x hx ↦ by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]
  rcases lt_or_gt_of_ne hθ with h | h
  · have hneg := hp (-θ) (neg_pos.mpr h); rw [Real.sinh_neg] at hneg; exact (neg_pos.mp hneg).ne
  · exact (hp θ h).ne'

/-- Right eigenvector `r_{A, j}(k)` of `tiltedMatrix θ k` in `subspaceA`. -/
noncomputable def rightEigvecA (θ k : ℝ) (j : Fin 2) : ZMod 4 → ℂ :=
  embedMatA *ᵥ fun i ↦ eigBasisA θ k i j

/-- Left eigenvector `l_{A, j}(k)` of `tiltedMatrix θ k` in `subspaceA`. -/
noncomputable def leftEigvecA (θ k : ℝ) (j : Fin 2) : ZMod 4 → ℂ :=
  (((1 : ℂ) / 2) • fun i ↦ eigBasisAInv θ k j i) ᵥ* embedMatAᵀ

/-- Right eigenvector `r_{B, j}(k)` of `tiltedMatrix θ k` in `subspaceB`. -/
noncomputable def rightEigvecB (θ k : ℝ) (j : Fin 2) : ZMod 4 → ℂ :=
  embedMatB *ᵥ fun i ↦ eigBasisB θ k i j

/-- Left eigenvector `l_{B, j}(k)` of `tiltedMatrix θ k` in `subspaceB`. -/
noncomputable def leftEigvecB (θ k : ℝ) (j : Fin 2) : ZMod 4 → ℂ :=
  (((1 : ℂ) / 2) • fun i ↦ eigBasisBInv θ k j i) ᵥ* embedMatBᵀ

theorem rightEigvecA_apply (θ k : ℝ) (j : Fin 2) (s : ZMod 4) :
    rightEigvecA θ k j s = ∑ i : Fin 2, embedMatA s i * eigBasisA θ k i j := by
  simp [rightEigvecA, Matrix.mulVec, dotProduct]

theorem leftEigvecA_apply (θ k : ℝ) (j : Fin 2) (s : ZMod 4) :
    leftEigvecA θ k j s = ((1 : ℂ) / 2) * ∑ i : Fin 2, eigBasisAInv θ k j i * embedMatA s i := by
  dsimp only [leftEigvecA, Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul,
    Matrix.transpose_apply]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

theorem rightEigvecB_apply (θ k : ℝ) (j : Fin 2) (s : ZMod 4) :
    rightEigvecB θ k j s = ∑ i : Fin 2, embedMatB s i * eigBasisB θ k i j := by
  simp [rightEigvecB, Matrix.mulVec, dotProduct]

theorem leftEigvecB_apply (θ k : ℝ) (j : Fin 2) (s : ZMod 4) :
    leftEigvecB θ k j s = ((1 : ℂ) / 2) * ∑ i : Fin 2, eigBasisBInv θ k j i * embedMatB s i := by
  dsimp only [leftEigvecB, Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul,
    Matrix.transpose_apply]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- `rightEigvecB θ k j` is a right eigenvector of `tiltedMatrix θ k` with eigenvalue
`eigenvalB θ k j` for all `θ, k : ℝ`. -/
theorem tiltedMatrix_mulVec_rightEigvecB (θ k : ℝ) (j : Fin 2) :
    tiltedMatrix θ k *ᵥ rightEigvecB θ k j = eigenvalB θ k j • rightEigvecB θ k j := by
  dsimp only [rightEigvecB]
  rw [Matrix.mulVec_mulVec, tiltedMatrix_mul_embedMatB, ← Matrix.mulVec_mulVec]
  have hcol : matrixB θ k *ᵥ (fun i ↦ eigBasisB θ k i j) =
      eigenvalB θ k j • (fun i ↦ eigBasisB θ k i j) := by
    ext i
    have h := congr_arg (fun M ↦ M i j) (matrixB_mul_eigBasisB θ k)
    revert j; refine fin2_forall' ?_ ?_ <;>
      (intro h; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
        using h)
  rw [hcol, Matrix.mulVec_smul]

/-- `leftEigvecB θ k j` is a left eigenvector of `tiltedMatrix θ k` with eigenvalue
`eigenvalB θ k j` for all `θ, k : ℝ`. -/
theorem leftEigvecB_vecMul_tiltedMatrix (θ k : ℝ) (j : Fin 2) :
    leftEigvecB θ k j ᵥ* tiltedMatrix θ k = eigenvalB θ k j • leftEigvecB θ k j := by
  dsimp only [leftEigvecB]
  rw [Matrix.smul_vecMul, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
    embedMatB_transpose_mul_tiltedMatrix, ← Matrix.vecMul_vecMul]
  ext s
  have h := congr_arg (fun M ↦ (M * embedMatBᵀ) j s) (eigBasisBInv_mul_matrixB θ k)
  revert j; refine fin2_forall' ?_ ?_ <;>
    (intro h; simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply]
     simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.transpose_apply,
       ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
       zero_mul, add_zero, zero_add] at h
     linear_combination ((1 : ℂ) / 2) * h)

/-- `rightEigvecA θ k j` is a right eigenvector of `tiltedMatrix θ k` with eigenvalue
`eigenvalA θ k j` for all `θ, k : ℝ`. -/
theorem tiltedMatrix_mulVec_rightEigvecA (θ k : ℝ) (j : Fin 2) :
    tiltedMatrix θ k *ᵥ rightEigvecA θ k j = eigenvalA θ k j • rightEigvecA θ k j := by
  dsimp only [rightEigvecA]
  rw [Matrix.mulVec_mulVec, tiltedMatrix_mul_embedMatA, ← Matrix.mulVec_mulVec]
  have hcol : matrixA θ k *ᵥ (fun i ↦ eigBasisA θ k i j) =
      eigenvalA θ k j • (fun i ↦ eigBasisA θ k i j) := by
    ext i
    have h := congr_arg (fun M ↦ M i j) (matrixA_mul_eigBasisA θ k)
    revert j; refine fin2_forall' ?_ ?_ <;>
      (intro h; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
        using h)
  rw [hcol, Matrix.mulVec_smul]

/-- `leftEigvecA θ k j` is a left eigenvector of `tiltedMatrix θ k` with eigenvalue
`eigenvalA θ k j` whenever `θ = 0` or `cos² k cosh² θ ≠ 1`. -/
theorem leftEigvecA_vecMul_tiltedMatrix {θ k : ℝ}
    (h : θ = 0 ∨ Real.cos k ^ 2 * Real.cosh θ ^ 2 ≠ 1) (j : Fin 2) :
    leftEigvecA θ k j ᵥ* tiltedMatrix θ k = eigenvalA θ k j • leftEigvecA θ k j := by
  dsimp only [leftEigvecA]
  rw [Matrix.smul_vecMul, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
    embedMatA_transpose_mul_tiltedMatrix, ← Matrix.vecMul_vecMul]
  ext s
  have hm := congr_arg (fun M ↦ (M * embedMatAᵀ) j s) (eigBasisAInv_mul_matrixA h)
  revert j; refine fin2_forall' ?_ ?_ <;>
    (intro hm; simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply]
     simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.transpose_apply,
       ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
       zero_mul, add_zero, zero_add] at hm
     linear_combination ((1 : ℂ) / 2) * hm)

/-- Even parity `l_{A, j}(2) = l_{A, j}(0)` on `subspaceA`. -/
@[simp] theorem leftEigvecA_two (θ k : ℝ) (j : Fin 2) :
    leftEigvecA θ k j 2 = leftEigvecA θ k j 0 := by
  simp [leftEigvecA_apply, Fin.sum_univ_two, zmod4_ne_table']

/-- Even parity `l_{A, j}(3) = l_{A, j}(1)` on `subspaceA`. -/
@[simp] theorem leftEigvecA_three (θ k : ℝ) (j : Fin 2) :
    leftEigvecA θ k j 3 = leftEigvecA θ k j 1 := by
  simp [leftEigvecA_apply, Fin.sum_univ_two, zmod4_ne_table']

/-- Odd parity `l_{B, j}(2) = -l_{B, j}(0)` on `subspaceB`. -/
@[simp] theorem leftEigvecB_two (θ k : ℝ) (j : Fin 2) :
    leftEigvecB θ k j 2 = -leftEigvecB θ k j 0 := by
  simp [leftEigvecB_apply, Fin.sum_univ_two, zmod4_ne_table']

/-- Odd parity `l_{B, j}(3) = -l_{B, j}(1)` on `subspaceB`. -/
@[simp] theorem leftEigvecB_three (θ k : ℝ) (j : Fin 2) :
    leftEigvecB θ k j 3 = -leftEigvecB θ k j 1 := by
  simp [leftEigvecB_apply, Fin.sum_univ_two, zmod4_ne_table']

private lemma sum_eigvec_mul_pow_aux (E : Matrix (ZMod 4) (Fin 2) ℂ)
    (P Q : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ) (n : ℕ) (s' s : ZMod 4) :
    ∑ j : Fin 2, (∑ i : Fin 2, E s' i * P i j) *
      (((1 : ℂ) / 2) * ∑ m : Fin 2, Q j m * E s m) * d j ^ n =
      ((1 : ℂ) / 2) * (E * (P * Matrix.diagonal (fun j ↦ d j ^ n) * Q) * Eᵀ) s' s := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
  ring

/-- Spectral sum identity for the `B`-block power on all `s', s : ZMod 4` and all `θ, k : ℝ`. -/
theorem sum_eigvecB_mul_eigenvalB_pow (θ k : ℝ) (n : ℕ) (s' s : ZMod 4) :
    ∑ j : Fin 2, rightEigvecB θ k j s' * leftEigvecB θ k j s * eigenvalB θ k j ^ n =
      ((1 : ℂ) / 2) * (embedMatB * (matrixB θ k) ^ n * embedMatBᵀ) s' s := by
  simp only [rightEigvecB_apply, leftEigvecB_apply]
  rw [sum_eigvec_mul_pow_aux, ← matrixB_pow_eq_eigBasisB_conj]

/-- Spectral sum identity for the `A`-block power whenever `θ = 0` or `cos² k cosh² θ ≠ 1`. -/
theorem sum_eigvecA_mul_eigenvalA_pow {θ k : ℝ}
    (h : θ = 0 ∨ Real.cos k ^ 2 * Real.cosh θ ^ 2 ≠ 1) (n : ℕ) (s' s : ZMod 4) :
    ∑ j : Fin 2, rightEigvecA θ k j s' * leftEigvecA θ k j s * eigenvalA θ k j ^ n =
      ((1 : ℂ) / 2) * (embedMatA * (matrixA θ k) ^ n * embedMatAᵀ) s' s := by
  simp only [rightEigvecA_apply, leftEigvecA_apply]
  rw [sum_eigvec_mul_pow_aux, ← matrixA_pow_eq_eigBasisA_conj h]

private lemma det_eigBasisB_of_sin_ne_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) (k : ℝ) :
    Matrix.det (eigBasisB θ k) =
      -2 * Complex.I * matrixB θ k 0 1 * (Real.exp (-θ) : ℂ) *
        (Real.sqrt (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) : ℂ) := by
  have hlt : Real.cos k ^ 2 * Real.cos θ ^ 2 - 1 < 0 := by
    nlinarith [Real.cos_sq_le_one k, Real.cos_sq' θ, sq_pos_of_ne_zero hsin]
  have hup : upperSqrt (Real.cos k ^ 2 * Real.cos θ ^ 2 - 1) =
      Complex.I * (Real.sqrt (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) : ℂ) := by
    rw [upperSqrt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]
    congr 2; ring
  rw [eigBasisB_of_sin_ne_zero hsin k, Matrix.det_fin_two]
  simp only [Matrix.of_apply, eigenvalB_def, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, hup]
  ring

/-- Closed-form `B`-branch weight `r_{B, j}(k, 0) l_{B, j}(k, 0)` for `sin θ ≠ 0` (`(A.11)`). -/
theorem rightEigvecB_zero_mul_leftEigvecB_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) (k : ℝ)
    (j : Fin 2) :
    rightEigvecB θ k j 0 * leftEigvecB θ k j 0 =
      ((1 : ℂ) / 4) * (1 + (if j = 0 then 1 else -1) *
        ((Real.sin k * Real.cos θ : ℂ) /
          (Real.sqrt (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) : ℂ))) := by
  have hlt : Real.cos k ^ 2 * Real.cos θ ^ 2 - 1 < 0 := by
    nlinarith [Real.cos_sq_le_one k, Real.cos_sq' θ, sq_pos_of_ne_zero hsin]
  have hS_ne : (Real.sqrt (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  have hup : upperSqrt (Real.cos k ^ 2 * Real.cos θ ^ 2 - 1) =
      Complex.I * (Real.sqrt (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) : ℂ) := by
    rw [upperSqrt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]
    congr 2; ring
  have hb01_ne : matrixB θ k 0 1 ≠ 0 := by
    rw [matrixB_zero_one]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
      (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hsin))
  have hexp_ne : (Real.exp (-θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have heik : Complex.exp (Complex.I * (k : ℂ)) =
      (Real.cos k : ℂ) + (Real.sin k : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hden_ne : -2 * Complex.I * matrixB θ k 0 1 * (Real.exp (-θ) : ℂ) *
      (Real.sqrt (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [Complex.I_ne_zero]) hb01_ne) hexp_ne) hS_ne
  have hsin_c : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hexp_k : Complex.exp (Complex.I * (k : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [rightEigvecB_apply, leftEigvecB_apply, eigBasisBInv_def, det_eigBasisB_of_sin_ne_zero hsin k,
    eigBasisB_of_sin_ne_zero hsin k, Matrix.adjugate_fin_two, inv_eq_one_div]
  revert j; refine fin2_forall' ?_ ?_ <;>
    (simp only [Fin.sum_univ_two, embedMatB_apply, vecB_zero_apply, vecB_one_apply, ↓reduceIte,
      zmod4_ne_table', mul_zero, add_zero, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, eigenvalB_def,
      show (1 : Fin 2) ≠ 0 by decide, hup]
     rw [matrixB_zero_one] at hden_ne
     rw [matrixB_zero_zero, matrixB_zero_one]
     field_simp [hden_ne, hS_ne, hexp_k, hexp_ne, hsin_c]
     rw [heik]; ring_nf)

/-- Closed-form `B`-branch weight `r_{B, j}(k, 0) l_{B, j}(k, 1)` for `sin θ ≠ 0` (`(A.19)`). -/
theorem rightEigvecB_zero_mul_leftEigvecB_one {θ : ℝ} (hsin : Real.sin θ ≠ 0) (k : ℝ)
    (j : Fin 2) :
    rightEigvecB θ k j 0 * leftEigvecB θ k j 1 =
      (if j = 0 then -Complex.I else Complex.I) *
        (Complex.exp (Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)) /
          (4 * (Real.sqrt (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) : ℂ)) := by
  have hlt : Real.cos k ^ 2 * Real.cos θ ^ 2 - 1 < 0 := by
    nlinarith [Real.cos_sq_le_one k, Real.cos_sq' θ, sq_pos_of_ne_zero hsin]
  have hS_ne : (Real.sqrt (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  have hb01_ne : matrixB θ k 0 1 ≠ 0 := by
    rw [matrixB_zero_one]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
      (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hsin))
  have hexp_ne : (Real.exp (-θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hden_ne : -2 * Complex.I * matrixB θ k 0 1 * (Real.exp (-θ) : ℂ) *
      (Real.sqrt (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [Complex.I_ne_zero]) hb01_ne) hexp_ne) hS_ne
  have hsin_c : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [rightEigvecB_apply, leftEigvecB_apply, eigBasisBInv_def, det_eigBasisB_of_sin_ne_zero hsin k,
    eigBasisB_of_sin_ne_zero hsin k, Matrix.adjugate_fin_two, inv_eq_one_div]
  revert j; refine fin2_forall' ?_ ?_ <;>
    (simp only [Fin.sum_univ_two, embedMatB_apply, vecB_zero_apply, vecB_one_apply, ↓reduceIte,
      zmod4_ne_table', mul_zero, zero_add, one_mul, mul_one, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      show (1 : Fin 2) ≠ 0 by decide]
     rw [matrixB_zero_one] at hden_ne ⊢
     field_simp [hden_ne, hS_ne, hexp_ne, hsin_c]; ring_nf; simp [Complex.I_sq])

/-! ### Spectral integrals `(3.10)–(3.12)` and genuine integrability on `(-π, π)` -/

/-- `A`-branch spectral Fourier integral `A_{n, j}(s, t)` (`(3.11)` / `Appendix1.tex` line 17). -/
noncomputable def spectralIntegralA (θ : ℝ) (n : ℕ) (s : ZMod 4) (t : ℤ) (j : Fin 2) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ k in (-Real.pi)..Real.pi,
      rightEigvecA θ k j 0 * leftEigvecA θ k j s * eigenvalA θ k j ^ n *
        Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))

/-- `B`-branch spectral Fourier integral `B_{n, j}(s, t)` (`(3.12)` / `Appendix1.tex` line 17). -/
noncomputable def spectralIntegralB (θ : ℝ) (n : ℕ) (s : ZMod 4) (t : ℤ) (j : Fin 2) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ k in (-Real.pi)..Real.pi,
      rightEigvecB θ k j 0 * leftEigvecB θ k j s * eigenvalB θ k j ^ n *
        Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))

theorem spectralIntegralA_def (θ : ℝ) (n : ℕ) (s : ZMod 4) (t : ℤ) (j : Fin 2) :
    spectralIntegralA θ n s t j =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ k in (-Real.pi)..Real.pi,
          rightEigvecA θ k j 0 * leftEigvecA θ k j s * eigenvalA θ k j ^ n *
            Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by rfl

theorem spectralIntegralB_def (θ : ℝ) (n : ℕ) (s : ZMod 4) (t : ℤ) (j : Fin 2) :
    spectralIntegralB θ n s t j =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ k in (-Real.pi)..Real.pi,
          rightEigvecB θ k j 0 * leftEigvecB θ k j s * eigenvalB θ k j ^ n *
            Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by rfl

/-- Even parity `A_{n, j}(2, t) = A_{n, j}(0, t)` and `A_{n, j}(3, t) = A_{n, j}(1, t)`. -/
theorem spectralIntegralA_two (θ : ℝ) (n : ℕ) (t : ℤ) (j : Fin 2) :
    spectralIntegralA θ n 2 t j = spectralIntegralA θ n 0 t j := by
  simp [spectralIntegralA_def]

theorem spectralIntegralA_three (θ : ℝ) (n : ℕ) (t : ℤ) (j : Fin 2) :
    spectralIntegralA θ n 3 t j = spectralIntegralA θ n 1 t j := by
  simp [spectralIntegralA_def]

/-- Odd parity `B_{n, j}(2, t) = -B_{n, j}(0, t)` and `B_{n, j}(3, t) = -B_{n, j}(1, t)`. -/
theorem spectralIntegralB_two (θ : ℝ) (n : ℕ) (t : ℤ) (j : Fin 2) :
    spectralIntegralB θ n 2 t j = -spectralIntegralB θ n 0 t j := by
  rw [spectralIntegralB_def, spectralIntegralB_def]
  simp only [leftEigvecB_two, mul_neg, neg_mul, intervalIntegral.integral_neg]

theorem spectralIntegralB_three (θ : ℝ) (n : ℕ) (t : ℤ) (j : Fin 2) :
    spectralIntegralB θ n 3 t j = -spectralIntegralB θ n 1 t j := by
  rw [spectralIntegralB_def, spectralIntegralB_def]
  simp only [leftEigvecB_three, mul_neg, neg_mul, intervalIntegral.integral_neg]

private lemma intervalIntegrable_diag_branch (E : Matrix (ZMod 4) (Fin 2) ℂ)
    (d₀ : ℝ → ℂ) (d : ℝ → Fin 2 → ℂ) (hd₀ : Continuous d₀) (hd : ∀ j, Continuous (d · j))
    (n : ℕ) (s' s : ZMod 4) (t : ℤ) (j : Fin 2) (a b : ℝ) :
    IntervalIntegrable
      (fun k : ℝ ↦
        (let P : Matrix (Fin 2) (Fin 2) ℂ :=
           if d₀ k = d k 0 then 1 else Matrix.of fun u v : Fin 2 ↦ if u = v then 0 else 1
         let Q : Matrix (Fin 2) (Fin 2) ℂ := (Matrix.det P)⁻¹ • Matrix.adjugate P
         (∑ i : Fin 2, E s' i * P i j) *
           (((1 : ℂ) / 2) * ∑ m : Fin 2, Q j m * E s m) *
           d k j ^ n * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))))
      volume a b := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun u v : Fin 2 ↦ if u = v then 0 else 1
  let Q₁ : Matrix (Fin 2) (Fin 2) ℂ := (Matrix.det (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ •
    Matrix.adjugate (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let Q₂ : Matrix (Fin 2) (Fin 2) ℂ := (Matrix.det S)⁻¹ • Matrix.adjugate S
  let g₁ : ℝ → ℂ := fun k ↦
    (∑ i : Fin 2, E s' i * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) *
      (((1 : ℂ) / 2) * ∑ m : Fin 2, Q₁ j m * E s m) *
      d k j ^ n * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))
  let g₂ : ℝ → ℂ := fun k ↦
    (∑ i : Fin 2, E s' i * S i j) *
      (((1 : ℂ) / 2) * ∑ m : Fin 2, Q₂ j m * E s m) *
      d k j ^ n * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))
  have hg₁ : Continuous g₁ := by have := hd j; fun_prop
  have hg₂ : Continuous g₂ := by have := hd j; fun_prop
  let M : Set ℝ := {k : ℝ | d₀ k = d k 0}
  have hmeas : MeasurableSet M := (isClosed_eq hd₀ (hd 0)).measurableSet
  have hi₁ : Integrable (M.indicator g₁) (volume.restrict (Set.uIoc a b)) :=
    (hg₁.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hmeas
  have hi₂ : Integrable (Mᶜ.indicator g₂) (volume.restrict (Set.uIoc a b)) :=
    (hg₂.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hmeas.compl
  rw [intervalIntegrable_iff]
  refine (hi₁.add hi₂).congr (ae_restrict_of_forall_mem measurableSet_uIoc fun k _ ↦ ?_)
  dsimp only [Pi.add_apply, Set.indicator, M, g₁, g₂, Q₁, Q₂, S]
  by_cases hk : d₀ k = d k 0 <;> simp [hk]

private lemma continuous_eigenvalB (θ : ℝ) (j : Fin 2) : Continuous (fun k ↦ eigenvalB θ k j) := by
  have hup : Continuous (fun k : ℝ ↦ upperSqrt (Real.cos k ^ 2 * Real.cos θ ^ 2 - 1)) :=
    continuous_upperSqrt.comp (by fun_prop)
  simp only [eigenvalB_def]; fun_prop

private lemma continuous_eigenvalA (θ : ℝ) (j : Fin 2) : Continuous (fun k ↦ eigenvalA θ k j) := by
  have hup : Continuous (fun k : ℝ ↦ upperSqrt (Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1)) :=
    continuous_upperSqrt.comp (by fun_prop)
  simp only [eigenvalA_def]; fun_prop

/-- The `B`-branch spectral integrand is interval-integrable on `(-π)..π` for all `θ : ℝ`. -/
theorem intervalIntegrable_spectralIntegrandB (θ : ℝ) (n : ℕ) (s' s : ZMod 4) (t : ℤ)
    (j : Fin 2) :
    IntervalIntegrable
      (fun k : ℝ ↦ rightEigvecB θ k j s' * leftEigvecB θ k j s * eigenvalB θ k j ^ n *
        Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)))
      volume (-Real.pi) Real.pi := by
  by_cases hsin : Real.sin θ = 0
  · have h0 := intervalIntegrable_diag_branch embedMatB (fun k ↦ matrixB θ k 0 0) (eigenvalB θ ·)
      (by simp only [matrixB_zero_zero]; fun_prop) (continuous_eigenvalB θ) n s' s t j
      (-Real.pi) Real.pi
    refine h0.congr fun k _ ↦ ?_
    simp [rightEigvecB_apply, leftEigvecB_apply, eigBasisBInv_def, eigBasisB_of_sin_eq_zero hsin]
  · refine Continuous.intervalIntegrable ?_ (-Real.pi) Real.pi
    have hlt : ∀ k : ℝ, Real.cos k ^ 2 * Real.cos θ ^ 2 - 1 < 0 := fun k ↦ by
      nlinarith [Real.cos_sq_le_one k, Real.cos_sq' θ, sq_pos_of_ne_zero hsin]
    have hP : ∀ i m : Fin 2, Continuous (fun k ↦ eigBasisB θ k i m) := by
      refine fin2_forall' (fin2_forall' ?_ ?_) (fin2_forall' ?_ ?_) <;>
        (simp only [eigBasisB_of_sin_ne_zero hsin, Matrix.of_apply, matrixB_zero_one,
          matrixB_zero_zero]
         have := continuous_eigenvalB θ 0; have := continuous_eigenvalB θ 1; fun_prop)
    have hdet_cont : Continuous (fun k ↦ Matrix.det (eigBasisB θ k)) := by
      simp only [Matrix.det_fin_two]
      have := hP 0 0; have := hP 0 1; have := hP 1 0; have := hP 1 1; fun_prop
    have hdet_ne : ∀ k : ℝ, Matrix.det (eigBasisB θ k) ≠ 0 := fun k ↦ by
      rw [det_eigBasisB_of_sin_ne_zero hsin k, matrixB_zero_one]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [Complex.I_ne_zero]) ?_) ?_) ?_
      · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
          (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hsin))
      · exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
      · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith [hlt k])).ne'
    have hdet_inv : Continuous (fun k ↦ (Matrix.det (eigBasisB θ k))⁻¹) := hdet_cont.inv₀ hdet_ne
    have hQ : ∀ m : Fin 2, Continuous (fun k ↦ eigBasisBInv θ k j m) := fun m ↦ by
      have hadj : Continuous (fun k ↦ Matrix.adjugate (eigBasisB θ k) j m) := by
        revert j m; refine fin2_forall' (fin2_forall' ?_ ?_) (fin2_forall' ?_ ?_) <;>
          (simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
           have := hP 0 0; have := hP 0 1; have := hP 1 0; have := hP 1 1; fun_prop)
      simp only [eigBasisBInv_def, Matrix.smul_apply, smul_eq_mul]; fun_prop
    have hR : Continuous (fun k ↦ rightEigvecB θ k j s') := by
      simp only [rightEigvecB_apply, Fin.sum_univ_two]
      have := hP 0 j; have := hP 1 j; fun_prop
    have hL : Continuous (fun k ↦ leftEigvecB θ k j s) := by
      simp only [leftEigvecB_apply, Fin.sum_univ_two]
      have := hQ 0; have := hQ 1; fun_prop
    have heig := continuous_eigenvalB θ j
    fun_prop

private lemma intervalIntegrable_inv_sqrt_abs_cosh {c : ℝ} (hc : 1 < c) :
    IntervalIntegrable (fun k : ℝ ↦ (Real.sqrt |Real.cos k ^ 2 * c ^ 2 - 1|)⁻¹)
      volume (-Real.pi) Real.pi := by
  let f : ℝ → ℝ := fun k ↦ (Real.sqrt |Real.cos k ^ 2 * c ^ 2 - 1|)⁻¹
  have hc_pos : 0 < c := by linarith
  have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  have hcinv_lt : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  let k₀ : ℝ := Real.arccos c⁻¹
  have hk₀_pos : 0 < k₀ := Real.arccos_pos.mpr hcinv_lt
  have hk₀_lt_pi2 : k₀ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hcinv_pos
  let δ : ℝ := k₀ / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt_k₀ : δ < k₀ := by dsimp [δ]; linarith
  have hδ_lt_pi2 : δ < Real.pi / 2 := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcos_k₀ : Real.cos k₀ = c⁻¹ := Real.cos_arccos (by linarith) hcinv_lt.le
  have h0_δ : IntervalIntegrable f volume 0 δ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hδ_pos.le]
    intro k hk
    have hcos_gt : c⁻¹ < Real.cos k := by
      rw [← hcos_k₀]
      exact Real.strictAntiOn_cos ⟨hk.1, by linarith [hk.2]⟩ ⟨hk₀_pos.le, by linarith⟩
        (lt_of_le_of_lt hk.2 hδ_lt_k₀)
    have hkc_gt : 1 < Real.cos k * c := (inv_lt_iff_one_lt_mul₀ hc_pos).mp hcos_gt
    have hpos : 0 < |Real.cos k ^ 2 * c ^ 2 - 1| := abs_pos.mpr (by nlinarith)
    have hcont : Continuous fun x : ℝ ↦ Real.sqrt |Real.cos x ^ 2 * c ^ 2 - 1| := by fun_prop
    exact (hcont.continuousAt.inv₀ (Real.sqrt_pos.mpr hpos).ne').continuousWithinAt
  have hδ_pi2 : IntervalIntegrable f volume δ (Real.pi / 2) := by
    let g : ℝ → ℝ := fun u ↦ |u - 1| ^ (-(1 / 2 : ℝ))
    have h_abs_nonneg : ∀ a : ℝ, 0 ≤ a →
        IntervalIntegrable (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) volume 0 a := fun a ha ↦ by
      have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 a :=
        intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
      refine hr.congr fun u hu ↦ ?_
      rw [Set.uIoc_of_le ha] at hu; rw [abs_of_pos hu.1]
    have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ by
      let M : ℝ := max (|a - 1|) (|b - 1|)
      have hM_nn : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
      have h0M : IntervalIntegrable (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) volume 0 M :=
        h_abs_nonneg M hM_nn
      have hM0 : IntervalIntegrable (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) volume (-M) 0 := by
        have h1 := (h0M.comp_sub_left 0).symm
        rw [sub_zero, zero_sub] at h1
        exact h1.congr fun u _ ↦ by rw [zero_sub, abs_neg]
      have ha1 : a - 1 ∈ Set.Icc (-M) M :=
        ⟨by linarith [neg_le_abs (a - 1), le_max_left (|a - 1|) (|b - 1|)],
         (le_abs_self _).trans (le_max_left _ _)⟩
      have hb1 : b - 1 ∈ Set.Icc (-M) M :=
        ⟨by linarith [neg_le_abs (b - 1), le_max_right (|a - 1|) (|b - 1|)],
         (le_abs_self _).trans (le_max_right _ _)⟩
      have hMM : IntervalIntegrable (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) volume (a - 1) (b - 1) := by
        have hsub : Set.uIcc (a - 1) (b - 1) ⊆ Set.uIcc (-M) M := by
          rw [Set.uIcc_of_le (by linarith : -M ≤ M)]
          exact Set.uIcc_subset_Icc ha1 hb1
        exact (hM0.trans h0M).mono_set hsub
      have hcomp := hMM.comp_sub_right 1
      rw [sub_add_cancel, sub_add_cancel] at hcomp
      exact hcomp
    let psi : ℝ → ℝ := fun k ↦ Real.cos k * c
    let dpsi : ℝ → ℝ := fun k ↦ -Real.sin k * c
    have hderiv : ∀ x ∈ Set.Ioo (min δ (Real.pi / 2)) (max δ (Real.pi / 2)),
        HasDerivAt psi (dpsi x) x := fun x _ ↦ by
      simpa [psi, dpsi, neg_mul] using (Real.hasDerivAt_cos x).mul_const c
    have hnonpos : ∀ x ∈ Set.Ioo (min δ (Real.pi / 2)) (max δ (Real.pi / 2)), dpsi x ≤ 0 := by
      rw [min_eq_left hδ_lt_pi2.le, max_eq_right hδ_lt_pi2.le]; intro x hx
      have hsin : 0 ≤ Real.sin x :=
        Real.sin_nonneg_of_nonneg_of_le_pi (x := x) (by linarith [hx.1]) (by linarith [hx.2])
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsin) hc_pos.le
    have hcomp : IntervalIntegrable (fun x ↦ g (psi x) * dpsi x) volume δ (Real.pi / 2) :=
      (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
        (by fun_prop) hderiv hnonpos).mpr (hg_int (psi δ) (psi (Real.pi / 2)))
    have hcomp_pos : IntervalIntegrable (fun x ↦ g (psi x) * (Real.sin x * c)) volume
        δ (Real.pi / 2) := (hcomp.neg).congr fun x _ ↦ by dsimp [dpsi]; ring
    have hsin_δ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith)
    let m : ℝ := Real.sin δ * c
    have hm_pos : 0 < m := mul_pos hsin_δ hc_pos
    have hdom : IntervalIntegrable (fun x ↦ m⁻¹ * (g (psi x) * (Real.sin x * c))) volume
        δ (Real.pi / 2) := hcomp_pos.const_mul m⁻¹
    have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.uIoc δ (Real.pi / 2))) := by
      have hm : Measurable f := by dsimp [f]; measurability
      exact hm.aestronglyMeasurable
    refine hdom.mono_fun' hf_meas ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun k hk ↦ ?_
    rw [Set.uIoc_of_le hδ_lt_pi2.le] at hk
    have hsin_ge : Real.sin δ ≤ Real.sin k :=
      Real.monotoneOn_sin ⟨by linarith, hδ_lt_pi2.le⟩ ⟨by linarith [hk.1], hk.2⟩ hk.1.le
    have hm_le : m ≤ Real.sin k * c := mul_le_mul_of_nonneg_right hsin_ge hc_pos.le
    have hcos_nn : 0 ≤ Real.cos k := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hk.1], hk.2⟩
    have h1_le_add : 1 ≤ Real.cos k * c + 1 := by nlinarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hfk_le_g : f k ≤ g (psi k) := by
      dsimp only [f, g, psi]
      by_cases hz : Real.cos k * c - 1 = 0
      · have hsqz : Real.cos k ^ 2 * c ^ 2 - 1 = 0 := by
          have : Real.cos k ^ 2 * c ^ 2 - 1 = (Real.cos k * c - 1) * (Real.cos k * c + 1) := by ring
          rw [this, hz, zero_mul]
        rw [hsqz, hz, abs_zero, Real.sqrt_zero, inv_zero]
        exact Real.rpow_nonneg le_rfl _
      · have hfac : |Real.cos k ^ 2 * c ^ 2 - 1| =
            |Real.cos k * c - 1| * (Real.cos k * c + 1) := by
          have : Real.cos k ^ 2 * c ^ 2 - 1 = (Real.cos k * c - 1) * (Real.cos k * c + 1) := by ring
          rw [this, abs_mul, abs_of_nonneg (add_nonneg (mul_nonneg hcos_nn hc_pos.le) zero_le_one)]
        have habs_pos : 0 < |Real.cos k * c - 1| := abs_pos.mpr hz
        have hle_abs : |Real.cos k * c - 1| ≤ |Real.cos k ^ 2 * c ^ 2 - 1| := by
          rw [hfac]; exact le_mul_of_one_le_right habs_pos.le h1_le_add
        have hrpow : |Real.cos k * c - 1| ^ (-(1 / 2 : ℝ)) =
            (Real.sqrt |Real.cos k * c - 1|)⁻¹ := by
          rw [Real.rpow_neg habs_pos.le, ← Real.sqrt_eq_rpow]
        rw [hrpow]
        exact inv_anti₀ (Real.sqrt_pos.mpr habs_pos) (Real.sqrt_le_sqrt hle_abs)
    calc
      f k ≤ g (psi k) * (m⁻¹ * m) := by rw [inv_mul_cancel₀ hm_pos.ne', mul_one]; exact hfk_le_g
      _ ≤ g (psi k) * (m⁻¹ * (Real.sin k * c)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_le (inv_nonneg.mpr hm_pos.le))
          (Real.rpow_nonneg (abs_nonneg _) _)
      _ = m⁻¹ * (g (psi k) * (Real.sin k * c)) := by ring
  have h0_pi2 : IntervalIntegrable f volume 0 (Real.pi / 2) := h0_δ.trans hδ_pi2
  have hpi2_pi : IntervalIntegrable f volume (Real.pi / 2) Real.pi := by
    have h1 := (h0_pi2.comp_sub_left Real.pi).symm
    have heq1 : Real.pi - 0 = Real.pi := sub_zero _
    have heq2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [heq1, heq2] at h1
    exact h1.congr fun k _ ↦ by dsimp [f]; rw [Real.cos_pi_sub, neg_sq]
  have h0_pi : IntervalIntegrable f volume 0 Real.pi := h0_pi2.trans hpi2_pi
  have hneg_pi_0 : IntervalIntegrable f volume (-Real.pi) 0 := by
    have h1 := (h0_pi.comp_sub_left 0).symm
    rw [sub_zero, zero_sub] at h1
    exact h1.congr fun k _ ↦ by dsimp [f]; rw [zero_sub, Real.cos_neg]
  exact hneg_pi_0.trans h0_pi

/-- The `A`-branch spectral integrand is interval-integrable on `(-π)..π` for all `θ : ℝ`. -/
theorem intervalIntegrable_spectralIntegrandA (θ : ℝ) (n : ℕ) (s' s : ZMod 4) (t : ℤ)
    (j : Fin 2) :
    IntervalIntegrable
      (fun k : ℝ ↦ rightEigvecA θ k j s' * leftEigvecA θ k j s * eigenvalA θ k j ^ n *
        Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)))
      volume (-Real.pi) Real.pi := by
  by_cases hθ : θ = 0
  · subst hθ
    have h0 := intervalIntegrable_diag_branch embedMatA (fun k ↦ matrixA 0 k 0 0) (eigenvalA 0 ·)
      (by simp only [matrixA_zero_zero]; fun_prop) (continuous_eigenvalA 0) n s' s t j
      (-Real.pi) Real.pi
    refine h0.congr fun k _ ↦ ?_
    simp [rightEigvecA_apply, leftEigvecA_apply, eigBasisAInv_def, eigBasisA_zero]
  · have hsinh : Real.sinh θ ≠ 0 := sinh_ne_zero_of_ne_zero hθ
    have hcosh_gt : 1 < Real.cosh θ := by
      nlinarith [Real.cosh_sq_sub_sinh_sq θ, sq_pos_of_ne_zero hsinh, Real.cosh_pos θ]
    let num : ℝ → ℂ := fun k ↦
      (∑ i : Fin 2, embedMatA s' i * eigBasisA θ k i j) *
        (((1 : ℂ) / 2) * ∑ m : Fin 2, Matrix.adjugate (eigBasisA θ k) j m * embedMatA s m) *
        eigenvalA θ k j ^ n * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))
    have hP : ∀ i m : Fin 2, Continuous (fun k ↦ eigBasisA θ k i m) := by
      refine fin2_forall' (fin2_forall' ?_ ?_) (fin2_forall' ?_ ?_) <;>
        (simp only [eigBasisA_of_ne_zero hθ, Matrix.of_apply, matrixA_zero_one, matrixA_zero_zero]
         have := continuous_eigenvalA θ 0; have := continuous_eigenvalA θ 1; fun_prop)
    have hnum_cont : Continuous num := by
      have hadj : ∀ m : Fin 2, Continuous (fun k ↦ Matrix.adjugate (eigBasisA θ k) j m) := by
        intro m; revert j m; refine fin2_forall' (fin2_forall' ?_ ?_) (fin2_forall' ?_ ?_) <;>
          (simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
           have := hP 0 0; have := hP 0 1; have := hP 1 0; have := hP 1 1; fun_prop)
      dsimp only [num]; simp only [Fin.sum_univ_two]
      have := hP 0 j; have := hP 1 j; have := hadj 0; have := hadj 1
      have := continuous_eigenvalA θ j; fun_prop
    have hdet_cont : Continuous (fun k ↦ Matrix.det (eigBasisA θ k)) := by
      simp only [Matrix.det_fin_two]
      have := hP 0 0; have := hP 0 1; have := hP 1 0; have := hP 1 1; fun_prop
    obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (-Real.pi) Real.pi))
      |>.exists_bound_of_continuousOn hnum_cont.continuousOn
    let d₀ : ℝ := 2 * Real.exp (-2 * θ) * |Real.sinh θ|
    have hd₀_pos : 0 < d₀ := mul_pos (mul_pos two_pos (Real.exp_pos _)) (abs_pos.mpr hsinh)
    have hdet_norm : ∀ k : ℝ,
        ‖Matrix.det (eigBasisA θ k)‖ =
          d₀ * Real.sqrt |Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1| := fun k ↦ by
      rw [eigBasisA_of_ne_zero hθ, Matrix.det_fin_two]
      simp only [Matrix.of_apply, eigenvalA_def, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      have hsub : matrixA θ k 0 1 *
            ((Real.exp (-θ) : ℂ) * ((Real.cos k * Real.cosh θ : ℂ) +
              -1 * upperSqrt (Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1)) - matrixA θ k 0 0) -
          matrixA θ k 0 1 *
            ((Real.exp (-θ) : ℂ) * ((Real.cos k * Real.cosh θ : ℂ) +
              1 * upperSqrt (Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1)) - matrixA θ k 0 0) =
          -2 * matrixA θ k 0 1 * (Real.exp (-θ) : ℂ) *
            upperSqrt (Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1) := by ring
      rw [hsub, matrixA_zero_one, norm_mul, norm_mul, norm_mul, norm_upperSqrt, norm_mul, norm_mul]
      have hne1 : ‖(-2 : ℂ)‖ = 2 := by norm_num
      have hne2 : ‖Complex.exp (Complex.I * (k : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I k
      have hne3 : ‖(Real.exp (-θ) : ℂ)‖ = Real.exp (-θ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hne4 : ‖(Real.sinh θ : ℂ)‖ = |Real.sinh θ| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hexp2 : Real.exp (-θ) * Real.exp (-θ) = Real.exp (-2 * θ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hne1, hne2, hne3, hne4]; dsimp [d₀]
      calc
        2 * (Real.exp (-θ) * (1 * |Real.sinh θ|)) * Real.exp (-θ) *
            Real.sqrt |Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1|
          = 2 * (Real.exp (-θ) * Real.exp (-θ)) * |Real.sinh θ| *
              Real.sqrt |Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1| := by ring
        _ = 2 * Real.exp (-2 * θ) * |Real.sinh θ| *
              Real.sqrt |Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1| := by rw [hexp2]
    let C : ℝ := max M 0 * d₀⁻¹
    have hdom : IntervalIntegrable
        (fun k : ℝ ↦ C * (Real.sqrt |Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1|)⁻¹)
        volume (-Real.pi) Real.pi :=
      (intervalIntegrable_inv_sqrt_abs_cosh hcosh_gt).const_mul C
    have hf_eq : ∀ k : ℝ,
        rightEigvecA θ k j s' * leftEigvecA θ k j s * eigenvalA θ k j ^ n *
          Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) =
          (Matrix.det (eigBasisA θ k))⁻¹ * num k := fun k ↦ by
      simp only [rightEigvecA_apply, leftEigvecA_apply, eigBasisAInv_def, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_two, num]; ring
    have hf_meas : AEStronglyMeasurable
        (fun k : ℝ ↦ rightEigvecA θ k j s' * leftEigvecA θ k j s * eigenvalA θ k j ^ n *
          Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)))
        (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
      have hm : Measurable fun k : ℝ ↦ (Matrix.det (eigBasisA θ k))⁻¹ * num k :=
        (hdet_cont.measurable.inv).mul hnum_cont.measurable
      exact hm.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun k ↦ (hf_eq k).symm)
    refine hdom.mono_fun' hf_meas ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun k hk ↦ ?_
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hk
    rw [hf_eq k, norm_mul, norm_inv, hdet_norm k, mul_inv]
    calc
      d₀⁻¹ * (Real.sqrt |Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1|)⁻¹ * ‖num k‖
        ≤ d₀⁻¹ * (Real.sqrt |Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1|)⁻¹ * max M 0 :=
          mul_le_mul_of_nonneg_left ((hM k ⟨hk.1.le, hk.2⟩).trans (le_max_left M 0))
            (mul_nonneg (inv_nonneg.mpr hd₀_pos.le) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      _ = C * (Real.sqrt |Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1|)⁻¹ := by dsimp [C]; ring

private lemma ae_cos_sq_mul_cosh_sq_ne_one {θ : ℝ} (hθ : θ ≠ 0) :
    ∀ᵐ k ∂volume.restrict (Set.uIoc (-Real.pi) Real.pi),
      Real.cos k ^ 2 * Real.cosh θ ^ 2 ≠ 1 := by
  have hsinh : Real.sinh θ ≠ 0 := sinh_ne_zero_of_ne_zero hθ
  let c : ℝ := Real.cosh θ
  have hc_gt : 1 < c := by
    dsimp [c]; nlinarith [Real.cosh_sq_sub_sinh_sq θ, sq_pos_of_ne_zero hsinh, Real.cosh_pos θ]
  have hc_pos : 0 < c := by linarith
  let k₀ : ℝ := Real.arccos c⁻¹
  let S : Set ℝ := {k₀, -k₀, Real.pi - k₀, k₀ - Real.pi}
  have hfin : S.Finite := by simp [S]
  have hsub : {k : ℝ | k ∈ Set.uIoc (-Real.pi) Real.pi ∧ Real.cos k ^ 2 * c ^ 2 = 1} ⊆ S := by
    rintro k ⟨hk_u, heq⟩
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hk_u
    have hk1 : -Real.pi < k := hk_u.1
    have hk2 : k ≤ Real.pi := hk_u.2
    have hprod : (Real.cos k - c⁻¹) * (Real.cos k + c⁻¹) = 0 := by
      have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_pos.ne'
      apply mul_right_cancel₀ hc2
      calc
        (Real.cos k - c⁻¹) * (Real.cos k + c⁻¹) * c ^ 2
          = Real.cos k ^ 2 * c ^ 2 - (c⁻¹ * c) ^ 2 := by ring
        _ = 0 * c ^ 2 := by rw [heq, inv_mul_cancel₀ hc_pos.ne']; ring
    rcases mul_eq_zero.mp hprod with h1 | h2
    · have hck : Real.cos k = c⁻¹ := sub_eq_zero.mp h1
      by_cases hk0 : 0 ≤ k
      · have hk_eq : k = k₀ := by
          have := (Real.arccos_cos (x := k) hk0 hk2).symm; rwa [hck] at this
        simp [S, hk_eq]
      · have hmk : -k = k₀ := by
          have := (Real.arccos_cos (x := -k) (by linarith) (by linarith)).symm
          rwa [Real.cos_neg, hck] at this
        have hk_eq : k = -k₀ := by linarith
        simp [S, hk_eq]
    · have hck : Real.cos k = -c⁻¹ := eq_neg_of_add_eq_zero_left h2
      by_cases hk0 : 0 ≤ k
      · have hpk : Real.pi - k = k₀ := by
          have := (Real.arccos_cos (x := Real.pi - k) (by linarith) (by linarith)).symm
          rwa [Real.cos_pi_sub, hck, neg_neg] at this
        have hk_eq : k = Real.pi - k₀ := by linarith
        simp [S, hk_eq]
      · have hpk : k + Real.pi = k₀ := by
          have := (Real.arccos_cos (x := k + Real.pi) (by linarith) (by linarith)).symm
          rwa [Real.cos_add_pi, hck, neg_neg] at this
        have hk_eq : k = k₀ - Real.pi := by linarith
        simp [S, hk_eq]
  rw [eventually_iff, MeasureTheory.mem_ae_iff, Measure.restrict_apply' measurableSet_uIoc]
  exact measure_mono_null (fun k hk ↦ hsub ⟨hk.2, not_not.mp hk.1⟩) (hfin.measure_zero volume)

/-- Fourier integral of the sum of `A`- and `B`-branch eigenvector products equals the Fourier
integral of `((tiltedMatrix θ k) ^ n) s' s` for all `θ : ℝ` and `s', s : ZMod 4`. -/
theorem spectral_sum_fourier_eq_tiltedMatrix_pow (θ : ℝ) (n : ℕ) (s' s : ZMod 4) (t : ℤ) :
    ∑ j : Fin 2,
        (1 / (2 * (Real.pi : ℂ))) *
          (∫ k in (-Real.pi)..Real.pi,
            rightEigvecA θ k j s' * leftEigvecA θ k j s * eigenvalA θ k j ^ n *
              Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) +
      ∑ j : Fin 2,
        (1 / (2 * (Real.pi : ℂ))) *
          (∫ k in (-Real.pi)..Real.pi,
            rightEigvecB θ k j s' * leftEigvecB θ k j s * eigenvalB θ k j ^ n *
              Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ k in (-Real.pi)..Real.pi,
          ((tiltedMatrix θ k) ^ n) s' s * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  congr 1
  simp only [Fin.sum_univ_two]
  have hA0 := intervalIntegrable_spectralIntegrandA θ n s' s t 0
  have hA1 := intervalIntegrable_spectralIntegrandA θ n s' s t 1
  have hB0 := intervalIntegrable_spectralIntegrandB θ n s' s t 0
  have hB1 := intervalIntegrable_spectralIntegrandB θ n s' s t 1
  rw [← intervalIntegral.integral_add hA0 hA1, ← intervalIntegral.integral_add hB0 hB1,
    ← intervalIntegral.integral_add (hA0.add hA1) (hB0.add hB1)]
  refine intervalIntegral.integral_congr_ae ?_
  by_cases hθ : θ = 0
  · refine Filter.Eventually.of_forall fun k _ ↦ ?_
    have hA := sum_eigvecA_mul_eigenvalA_pow (θ := θ) (k := k) (Or.inl hθ) n s' s
    have hB := sum_eigvecB_mul_eigenvalB_pow θ k n s' s
    simp only [Fin.sum_univ_two] at hA hB
    rw [tiltedMatrix_pow_eq_block_sum, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    linear_combination Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * (hA + hB)
  · have hae := ae_cos_sq_mul_cosh_sq_ne_one hθ
    rw [ae_restrict_iff' measurableSet_uIoc] at hae
    refine hae.mono fun k hk hmem ↦ ?_
    have hkne : Real.cos k ^ 2 * Real.cosh θ ^ 2 ≠ 1 := hk hmem
    have hA := sum_eigvecA_mul_eigenvalA_pow (θ := θ) (k := k) (Or.inr hkne) n s' s
    have hB := sum_eigvecB_mul_eigenvalB_pow θ k n s' s
    simp only [Fin.sum_univ_two] at hA hB
    rw [tiltedMatrix_pow_eq_block_sum, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    linear_combination Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * (hA + hB)

/-- Spectral integral decomposition `(3.10)` expressing `jointPMF P N n s t` as the sum of the four
spectral Fourier integrals `A_{n, j}(s, t)` and `B_{n, j}(s, t)` for all `θ : ℝ≥0`. -/
theorem jointPMF_eq_sum_spectralIntegrals {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ m, HasLaw (N m) (poissonMeasure θ) P)
    (n : ℕ) (s : ZMod 4) (t : ℤ) :
    (jointPMF P N n s t : ℂ) =
      ∑ j : Fin 2, spectralIntegralA (θ : ℝ) n s t j +
        ∑ j : Fin 2, spectralIntegralB (θ : ℝ) n s t j := by
  rw [jointPMF_eq_fourier_inversion_complex θ N hInd hLaw n s t]
  simpa only [spectralIntegralA_def, spectralIntegralB_def] using
    (spectral_sum_fourier_eq_tiltedMatrix_pow (θ : ℝ) n 0 s t).symm

/-- Counterexample for the `1`-indexed vs `0`-indexed right-eigenvector state coordinate in
`(3.11)–(3.12)`: replacing `rightEigvec{A,B} θ k j 0` by `rightEigvec{A,B} θ k j 1` at
`n = 0, s = 0, t = 0` yields `0 ≠ 1 = jointPMF P N 0 0 0`. -/
theorem sum_spectralIntegrals_at_one_zero_ne_jointPMF {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → Ω → ℕ) (θ : ℝ) :
    ∑ j : Fin 2,
        (1 / (2 * (Real.pi : ℂ))) *
          (∫ k in (-Real.pi)..Real.pi, rightEigvecA θ k j 1 * leftEigvecA θ k j 0) +
      ∑ j : Fin 2,
        (1 / (2 * (Real.pi : ℂ))) *
          (∫ k in (-Real.pi)..Real.pi, rightEigvecB θ k j 1 * leftEigvecB θ k j 0) ≠
      (jointPMF P N 0 0 0 : ℂ) := by
  have hsum := spectral_sum_fourier_eq_tiltedMatrix_pow θ 0 1 0 0
  simp only [pow_zero, mul_one, Int.cast_zero, mul_zero, Complex.exp_zero,
    Matrix.one_apply, show (1 : ZMod 4) ≠ 0 by decide, ↓reduceIte,
    intervalIntegral.integral_zero] at hsum
  rw [hsum, jointPMF_zero]
  norm_num

end Papers.arxiv_2510_12038

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Heikkilä, "MultiResolution Low-Rank
   Regularization of Dynamic Imaging Problems", arXiv:2502.20977 (v1),
   https://arxiv.org/abs/2502.20977, DOI: https://doi.org/10.1007/978-3-031-92366-1_6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20977.MultiresolutionLowRank

/-!
# Comparison Regularization Functionals: Low-Rank + Sparse (`L+S`) and FTVNNR

This module formalizes the two comparison variational models from Section 4 (`Numerical examples`)
of Tommi Heikkilä, *MultiResolution Low-Rank Regularization of Dynamic Imaging Problems*
(`arXiv:2502.20977v1`): Low-rank + Sparse (`LplusS`) and Fast Total Variation
and Nuclear Norm Regularization (`FTVNNR`).

## Main declarations

* `Papers.arxiv_2502_20977.waveletL1Norm`: `\ell^1`-norm `\|\mathcal{W} S\|_1` of the 2D
  wavelet transform of a dynamic image sequence `S`.
* `Papers.arxiv_2502_20977.lPlusSFunctional`,
  `Papers.arxiv_2502_20977.lPlusSFunctional_nonneg`,
  `Papers.arxiv_2502_20977.lPlusSFunctional_zero_sparse_eq_glr`: Low-rank + Sparse objective
  `\mathrm{LplusS}(L, S) = \|\bm{\mathcal{A}}(L + S) - \bm{m}\|_2^2 + \lambda_L \|\mathcal{M} L\|_*
  + \lambda_S \|\mathcal{W} S\|_1` and reduction to `glrFunctional` at `S = 0`.
* `Papers.arxiv_2502_20977.anisotropicTV`, `Papers.arxiv_2502_20977.ftvnnrFunctional`,
  `Papers.arxiv_2502_20977.ftvnnrFunctional_nonneg`,
  `Papers.arxiv_2502_20977.ftvnnrFunctional_zero_tv_eq_glr`: discrete spatial anisotropic total
  variation `\mathrm{TV}(f_t)`, the `FTVNNR` objective `\mathrm{FTVNNR}(\bm{f}) =
  \|\bm{\mathcal{A}}\bm{f} - \bm{m}\|_2^2 + \lambda_1 \sum_{t=1}^T \mathrm{TV}(f_t) +
  \lambda_2 \|\mathcal{M}\bm{f}\|_*`, and reduction to `glrFunctional` at
  `\lambda_1 = 0`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (`L+S` and `FTVNNR` objectives, lines 406–415).
-/

public section

namespace Papers.arxiv_2502_20977

/-! ### 1. Low-Rank + Sparse (`LplusS`) Functional (`main.tex:407–409`) -/

section LPlusS

/-- Wavelet-domain `\ell^1` sparsity penalty `\|\mathcal{W} S\|_1` summed across all scales
`j = 0, \dots, J`, directional subbands `d`, time frames `t = 1, \dots, T`, and subband
coordinates. -/
def waveletL1Norm {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J) (S : ImageSeq T Nr Nc) : ℝ :=
  ∑ j : Fin (J + 1), ∑ d : SubbandDir (j : ℕ), ∑ t : Fin T,
    ∑ r : Fin (W.subbandRows j), ∑ c : Fin (W.subbandCols j),
      |seqEntry (waveletSeqOp W S j d) t r c|

/-- Definitional expansion of `waveletL1Norm`. -/
theorem waveletL1Norm_def {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J) (S : ImageSeq T Nr Nc) :
    waveletL1Norm W S =
      ∑ j : Fin (J + 1), ∑ d : SubbandDir (j : ℕ), ∑ t : Fin T,
        ∑ r : Fin (W.subbandRows j), ∑ c : Fin (W.subbandCols j),
          |seqEntry (waveletSeqOp W S j d) t r c| :=
  by rfl

/-- Non-negativity of `waveletL1Norm`. -/
theorem waveletL1Norm_nonneg {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J) (S : ImageSeq T Nr Nc) :
    0 ≤ waveletL1Norm W S := by
  rw [waveletL1Norm_def W S]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `waveletL1Norm` vanishes on the zero image sequence. -/
@[simp, grind =]
theorem waveletL1Norm_zero {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J) :
    waveletL1Norm W (0 : ImageSeq T Nr Nc) = 0 := by
  simp [waveletL1Norm_def W 0, seqEntry_def]

/-- Low-Rank + Sparse (`LplusS`) objective functional (`main.tex:407–409`):
`\mathrm{LplusS}(L, S) = \|\bm{\mathcal{A}}(L + S) - \bm{m}\|_2^2 +
\lambda_L \|\mathcal{M} L\|_* + \lambda_S \|\mathcal{W} S\|_1`. -/
noncomputable def lPlusSFunctional {T Nr Nc J : ℕ} {M : Fin T → ℕ}
    (W : Orthogonal2DDWT Nr Nc J)
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lamL lamS : ℝ) (L S : ImageSeq T Nr Nc) : ℝ :=
  ‖blockDiagForward A (L + S) - m‖ ^ 2 +
    lamL * Matrix.nuclearNorm (casoratiOp T Nr Nc L) +
    lamS * waveletL1Norm W S

/-- Definitional expansion of `lPlusSFunctional`. -/
theorem lPlusSFunctional_def {T Nr Nc J : ℕ} {M : Fin T → ℕ}
    (W : Orthogonal2DDWT Nr Nc J)
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lamL lamS : ℝ) (L S : ImageSeq T Nr Nc) :
    lPlusSFunctional W A m lamL lamS L S =
      ‖blockDiagForward A (L + S) - m‖ ^ 2 +
        lamL * Matrix.nuclearNorm (casoratiOp T Nr Nc L) +
        lamS * waveletL1Norm W S :=
  by rfl

/-- Non-negativity of `lPlusSFunctional` when `0 ≤ lamL` and `0 ≤ lamS`. -/
theorem lPlusSFunctional_nonneg {T Nr Nc J : ℕ} {M : Fin T → ℕ}
    (W : Orthogonal2DDWT Nr Nc J)
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) {lamL lamS : ℝ} (hL : 0 ≤ lamL) (hS : 0 ≤ lamS)
    (L S : ImageSeq T Nr Nc) :
    0 ≤ lPlusSFunctional W A m lamL lamS L S := by
  rw [lPlusSFunctional_def W A m lamL lamS L S]
  exact add_nonneg
    (add_nonneg (sq_nonneg _) (mul_nonneg hL (Matrix.nuclearNorm_nonneg _)))
    (mul_nonneg hS (waveletL1Norm_nonneg W S))

/-- When the sparse component `S = 0`, `lPlusSFunctional` reduces to `glrFunctional`. -/
theorem lPlusSFunctional_zero_sparse_eq_glr {T Nr Nc J : ℕ} {M : Fin T → ℕ}
    (W : Orthogonal2DDWT Nr Nc J)
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lamL lamS : ℝ) (L : ImageSeq T Nr Nc) :
    lPlusSFunctional W A m lamL lamS L 0 = glrFunctional A m lamL L := by
  simp [lPlusSFunctional_def W A m lamL lamS L 0, glrFunctional_def]

end LPlusS

/-! ### 2. Spatial Anisotropic Total Variation and `FTVNNR` Functional (`main.tex:412–414`) -/

section FTVNNR

/-- Discrete spatial anisotropic total variation `\mathrm{TV}(f)` of an `Nr × Nc` image frame `f`,
summing vertical and horizontal finite-difference magnitudes. -/
def anisotropicTV {Nr Nc : ℕ} (f : ImageFrame Nr Nc) : ℝ :=
  (∑ i : Fin (Nr - 1), ∑ j : Fin Nc,
      |WithLp.ofLp f (⟨(i : ℕ) + 1, by omega⟩, j) - WithLp.ofLp f (⟨(i : ℕ), by omega⟩, j)|) +
    (∑ i : Fin Nr, ∑ j : Fin (Nc - 1),
      |WithLp.ofLp f (i, ⟨(j : ℕ) + 1, by omega⟩) - WithLp.ofLp f (i, ⟨(j : ℕ), by omega⟩)|)

/-- Definitional expansion of `anisotropicTV`. -/
theorem anisotropicTV_def {Nr Nc : ℕ} (f : ImageFrame Nr Nc) :
    anisotropicTV f =
      (∑ i : Fin (Nr - 1), ∑ j : Fin Nc,
          |WithLp.ofLp f (⟨(i : ℕ) + 1, by omega⟩, j) - WithLp.ofLp f (⟨(i : ℕ), by omega⟩, j)|) +
        (∑ i : Fin Nr, ∑ j : Fin (Nc - 1),
          |WithLp.ofLp f (i, ⟨(j : ℕ) + 1, by omega⟩) - WithLp.ofLp f (i, ⟨(j : ℕ), by omega⟩)|) :=
  by rfl

/-- Non-negativity of `anisotropicTV`. -/
theorem anisotropicTV_nonneg {Nr Nc : ℕ} (f : ImageFrame Nr Nc) :
    0 ≤ anisotropicTV f := by
  rw [anisotropicTV_def]
  exact add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `anisotropicTV` vanishes on the zero image frame. -/
@[simp, grind =]
theorem anisotropicTV_zero (Nr Nc : ℕ) :
    anisotropicTV (0 : ImageFrame Nr Nc) = 0 := by
  simp [anisotropicTV_def]

/-- Fast Total Variation and Nuclear Norm Regularization (`FTVNNR`) objective functional
(`main.tex:412–414`):
`\mathrm{FTVNNR}(\bm{f}) = \|\bm{\mathcal{A}}\bm{f} - \bm{m}\|_2^2 +
\lambda_1 \sum_{t=1}^T \mathrm{TV}(f_t) + \lambda_2 \|\mathcal{M}\bm{f}\|_*`. -/
noncomputable def ftvnnrFunctional {T Nr Nc : ℕ} {M : Fin T → ℕ}
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lam1 lam2 : ℝ) (f : ImageSeq T Nr Nc) : ℝ :=
  ‖blockDiagForward A f - m‖ ^ 2 +
    lam1 * ∑ t : Fin T, anisotropicTV (seqFrame f t) +
    lam2 * Matrix.nuclearNorm (casoratiOp T Nr Nc f)

/-- Definitional expansion of `ftvnnrFunctional`. -/
theorem ftvnnrFunctional_def {T Nr Nc : ℕ} {M : Fin T → ℕ}
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lam1 lam2 : ℝ) (f : ImageSeq T Nr Nc) :
    ftvnnrFunctional A m lam1 lam2 f =
      ‖blockDiagForward A f - m‖ ^ 2 +
        lam1 * ∑ t : Fin T, anisotropicTV (seqFrame f t) +
        lam2 * Matrix.nuclearNorm (casoratiOp T Nr Nc f) := by
  rfl

/-- Non-negativity of `ftvnnrFunctional` when `0 ≤ lam1` and `0 ≤ lam2`. -/
theorem ftvnnrFunctional_nonneg {T Nr Nc : ℕ} {M : Fin T → ℕ}
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) {lam1 lam2 : ℝ} (h1 : 0 ≤ lam1) (h2 : 0 ≤ lam2)
    (f : ImageSeq T Nr Nc) :
    0 ≤ ftvnnrFunctional A m lam1 lam2 f := by
  rw [ftvnnrFunctional_def]
  exact add_nonneg
    (add_nonneg (sq_nonneg _)
      (mul_nonneg h1 (Finset.sum_nonneg fun t _ ↦ anisotropicTV_nonneg (seqFrame f t))))
    (mul_nonneg h2 (Matrix.nuclearNorm_nonneg _))

/-- When `lam1 = 0`, `ftvnnrFunctional` reduces to `glrFunctional`. -/
theorem ftvnnrFunctional_zero_tv_eq_glr {T Nr Nc : ℕ} {M : Fin T → ℕ}
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lam2 : ℝ) (f : ImageSeq T Nr Nc) :
    ftvnnrFunctional A m 0 lam2 f = glrFunctional A m lam2 f := by
  simp [ftvnnrFunctional_def, glrFunctional_def]

end FTVNNR

end Papers.arxiv_2502_20977

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou Faycal, Ibrahim
   Issa, "The Generalized Chernoff-Stein Lemma, Applications and Examples", arXiv:2501.12066
   (v2), https://arxiv.org/abs/2501.12066. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12066.ChernoffStein
public import Papers.arxiv_2501_12066.ToeplitzSpectrum
public import Papers.arxiv_2501_12066.TriangularCLT
public import Papers.arxiv_2501_12066.TypicalSet

import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Correlated Gaussian Hypothesis Testing

Formalizes Section V (`sec:GG`, `sec:PS`, `note:Eig`, and `Theorem Gaussian-Gaussian`) of Fahs,
Abou Faycal, and Issa (`arXiv:2501.12066v2`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations
- `charpoly_whitenedCov_family`, `whiteningMatrix`, `map_diagonalize_gaussianHyp`, and
  `measureReal_klTypicalSet_multivariateGaussian`.
- `gaussianHypP`, `gaussianHypQ`, `gaussianChernoffSteinRate`, `gaussianHypBn`,
  `toeplitzCov_eq_of_spectralDensity_eq`, and `optTypeTwoError_self_multivariateGaussian`.
- `tendsto_measureReal_klTypicalSet_gaussianHyp_of_tendsto_div_Bn`,
  `tendsto_measureReal_klTypicalSet_gaussianHyp_clt`,
  `tendsto_measureReal_klTypicalSet_gaussianHyp_Bn`, `isKLGood_gaussianHyp_sqrt_of_lt`,
  `not_isKLGood_gaussianHyp_sqrt_of_lt`, `isKLGood_gaussianHyp_Bn_of_lt`,
  `isKLGood_gaussianHyp_Bn_of_gaussianQInv_lt`, `not_isKLGood_gaussianHyp_Bn_of_lt`,
  `isKLGood_gaussianHyp_of_tendsto_div_sqrt`, and `not_kl_gaussianHyp_clt_iff_unrestricted`.
- `theorem_gaussian_gaussian`, `theorem_gaussian_gaussian_logb`,
  `theorem_gaussian_gaussian_of_pos_spectralDensity`, and `theorem_gaussian_gaussian_stationary`.

## Source correspondence
- `sec:GG`, `sec:PS` (`eq:GGsetup`, `eq:matrixK`, `eq:GGsetuequiv`), `note:Eig`,
  `Theorem Gaussian-Gaussian`, `eq:nonidsum`, and `eq:thkolmo` in Section V
  (`ISIT_arxiv.tex` L803–1177).

## Formalization notes
- Section V-B correlated Gaussian CLT `iff` claim (`ISIT_arxiv.tex` L1172–1175): the
  unrestricted varying-`ε` equivalence fails for `S_p ≡ 2`, `S_q ≡ 1`, `δ_n = 2 n`,
  `ε_n = 2 Q(√(8 n))` (`not_kl_gaussianHyp_clt_iff_unrestricted`); repaired asymptotically for
  constant `ε₀ ∈ (0, 1)` and `δ_n = c B_n / √2` (or `c √n`) via strict threshold inequalities
  (`isKLGood_gaussianHyp_Bn_of_lt`, `isKLGood_gaussianHyp_Bn_of_gaussianQInv_lt`,
  `not_isKLGood_gaussianHyp_Bn_of_lt`).
-/

public section

noncomputable section

open MeasureTheory InformationTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2501_12066

/-! ### 1. Simultaneous Diagonalization, `note:Eig`, and Typical Set Reduction (`sec:PS`) -/
section SimultaneousDiagonalization

/-- Note `note:Eig`: for positive-definite `Λp, Λq : Matrix (Fin n) (Fin n) ℝ`, the matrices
`Λq⁻¹ * Λp`, `whitenedCov Λp Λq`, `Λp * Λq⁻¹`, and `CFC.sqrt Λp * Λq⁻¹ * CFC.sqrt Λp` all share
the same characteristic polynomial. -/
theorem charpoly_whitenedCov_family {n : ℕ} {Λp Λq : Matrix (Fin n) (Fin n) ℝ}
    (hΛp : Λp.PosDef) (hΛq : Λq.PosDef) :
    (Λq⁻¹ * Λp).charpoly = (whitenedCov Λp Λq).charpoly ∧
      (whitenedCov Λp Λq).charpoly = (Λp * Λq⁻¹).charpoly ∧
      (Λp * Λq⁻¹).charpoly = (CFC.sqrt Λp * Λq⁻¹ * CFC.sqrt Λp).charpoly := by
  have h1 := charpoly_inv_mul_eq_charpoly_conjSqrt Λp Λq hΛq
  have h2 := charpoly_inv_mul_eq_charpoly_conjSqrt_left Λp Λq hΛp
  exact ⟨h1.1, h1.1.symm.trans h1.2, h1.2.symm.trans h2⟩

/-- All four matrices in `note:Eig` share identical eigenvalue multisets (`charpoly.roots`). -/
theorem charpoly_roots_whitenedCov_family {n : ℕ} {Λp Λq : Matrix (Fin n) (Fin n) ℝ}
    (hΛp : Λp.PosDef) (hΛq : Λq.PosDef) :
    (Λq⁻¹ * Λp).charpoly.roots = (whitenedCov Λp Λq).charpoly.roots ∧
      (whitenedCov Λp Λq).charpoly.roots = (Λp * Λq⁻¹).charpoly.roots ∧
      (Λp * Λq⁻¹).charpoly.roots = (CFC.sqrt Λp * Λq⁻¹ * CFC.sqrt Λp).charpoly.roots := by
  rcases charpoly_whitenedCov_family hΛp hΛq with ⟨h1, h2, h3⟩
  exact ⟨congrArg Polynomial.roots h1, congrArg Polynomial.roots h2, congrArg Polynomial.roots h3⟩

private lemma cfcSqrt_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq]

/-- Whitening matrix `L = Λ_q^{1/2} U diag(√κ)` mapping `N(0, I_n)` to `N(0, Λ_p)` while
diagonalizing `Λ_q⁻¹` to `diag(κ)` (`sec:PS`). Here `U` and `κ` come from the spectral
decomposition of `whitenedCov Λp Λq`. -/
@[expose] def whiteningMatrix {n : ℕ} {Λp Λq : Matrix (Fin n) (Fin n) ℝ}
    (hΛp : Λp.PosDef) (_hΛq : Λq.PosDef) : Matrix (Fin n) (Fin n) ℝ :=
  let hW := Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_whitenedCov hΛp.isHermitian.isSymm (Λq := Λq))
  CFC.sqrt Λq * (hW.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
    Matrix.diagonal (fun k ↦ Real.sqrt (hW.eigenvalues k))

/-- Defining formula for `whiteningMatrix`. -/
theorem whiteningMatrix_def {n : ℕ} {Λp Λq : Matrix (Fin n) (Fin n) ℝ}
    (hΛp : Λp.PosDef) (hΛq : Λq.PosDef) :
    whiteningMatrix hΛp hΛq =
      let hW := Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_whitenedCov hΛp.isHermitian.isSymm (Λq := Λq))
      CFC.sqrt Λq * (hW.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun k ↦ Real.sqrt (hW.eigenvalues k)) := rfl

private lemma spectral_whitenedCov {n : ℕ} {Λp Λq : Matrix (Fin n) (Fin n) ℝ}
    (hΛp : Λp.PosDef) :
    let hW := Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_whitenedCov hΛp.isHermitian.isSymm (Λq := Λq))
    (hW.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal hW.eigenvalues *
        (hW.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ =
      whitenedCov Λp Λq := by
  intro hW
  have hspec := hW.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hspec
  simpa [Function.comp_def, RCLike.ofReal_real_eq_id] using hspec.symm

/-- `L * Lᵀ = Λ_p` for `L = whiteningMatrix hΛp hΛq`. -/
theorem whiteningMatrix_mul_transpose {n : ℕ} {Λp Λq : Matrix (Fin n) (Fin n) ℝ}
    (hΛp : Λp.PosDef) (hΛq : Λq.PosDef) :
    whiteningMatrix hΛp hΛq * (whiteningMatrix hΛp hΛq)ᵀ = Λp := by
  let hW := Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_whitenedCov hΛp.isHermitian.isSymm (Λq := Λq))
  have hW_pd : (whitenedCov Λp Λq).PosDef := posDef_whitenedCov hΛp hΛq
  let S := CFC.sqrt Λq
  let U : Matrix (Fin n) (Fin n) ℝ := hW.eigenvectorUnitary
  let D := Matrix.diagonal (fun k ↦ Real.sqrt (hW.eigenvalues k))
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hΛq.isStrictlyPositive.isUnit_cfcSqrt Λq)
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hDD : D * D = Matrix.diagonal hW.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext k
    exact Real.mul_self_sqrt (hW_pd.eigenvalues_pos k).le
  have hL_tr : (whiteningMatrix hΛp hΛq)ᵀ = D * Uᵀ * S := by
    rw [whiteningMatrix_def]
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, cfcSqrt_transpose,
      Matrix.mul_assoc]
    rfl
  calc whiteningMatrix hΛp hΛq * (whiteningMatrix hΛp hΛq)ᵀ
      = (S * U * D) * (D * Uᵀ * S) := by rw [hL_tr, whiteningMatrix_def]
    _ = S * (U * (D * D) * Uᵀ) * S := by simp only [Matrix.mul_assoc]
    _ = S * whitenedCov Λp Λq * S := by rw [hDD, spectral_whitenedCov hΛp]
    _ = (S * S⁻¹) * Λp * (S⁻¹ * S) := by
      dsimp only [S]; simp only [whitenedCov_def, Matrix.mul_assoc]
    _ = Λp := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]

/-- `whiteningMatrix hΛp hΛq` has unit determinant. -/
theorem isUnit_det_whiteningMatrix {n : ℕ} {Λp Λq : Matrix (Fin n) (Fin n) ℝ}
    (hΛp : Λp.PosDef) (hΛq : Λq.PosDef) :
    IsUnit (whiteningMatrix hΛp hΛq).det := by
  have hdet : (whiteningMatrix hΛp hΛq).det * (whiteningMatrix hΛp hΛq).det = Λp.det := by
    conv_lhs => rhs; rw [← Matrix.det_transpose]
    rw [← Matrix.det_mul, whiteningMatrix_mul_transpose hΛp hΛq]
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ hΛp.det_pos.ne' (by rw [← hdet, h0, mul_zero])

/-- `Lᵀ * Λ_p⁻¹ * L = 1` for `L = whiteningMatrix hΛp hΛq`. -/
theorem transpose_whiteningMatrix_mul_inv_left_mul {n : ℕ} {Λp Λq : Matrix (Fin n) (Fin n) ℝ}
    (hΛp : Λp.PosDef) (hΛq : Λq.PosDef) :
    (whiteningMatrix hΛp hΛq)ᵀ * Λp⁻¹ * whiteningMatrix hΛp hΛq = 1 := by
  let L := whiteningMatrix hΛp hΛq
  have hL_det : IsUnit L.det := isUnit_det_whiteningMatrix hΛp hΛq
  have hLt_det : IsUnit Lᵀ.det := by simpa [Matrix.det_transpose] using hL_det
  have hinv : Λp⁻¹ = (Lᵀ)⁻¹ * L⁻¹ := by
    conv_lhs => rw [← whiteningMatrix_mul_transpose hΛp hΛq, Matrix.mul_inv_rev]
  calc Lᵀ * Λp⁻¹ * L
      = (Lᵀ * (Lᵀ)⁻¹) * (L⁻¹ * L) := by rw [hinv]; simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.mul_nonsing_inv Lᵀ hLt_det, Matrix.nonsing_inv_mul L hL_det, Matrix.one_mul]

/-- `Lᵀ * Λ_q⁻¹ * L = diag(κ)` for `L = whiteningMatrix hΛp hΛq`. -/
theorem transpose_whiteningMatrix_mul_inv_right_mul {n : ℕ} {Λp Λq : Matrix (Fin n) (Fin n) ℝ}
    (hΛp : Λp.PosDef) (hΛq : Λq.PosDef) :
    (whiteningMatrix hΛp hΛq)ᵀ * Λq⁻¹ * whiteningMatrix hΛp hΛq =
      Matrix.diagonal (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_whitenedCov hΛp.isHermitian.isSymm (Λq := Λq))).eigenvalues := by
  let hW := Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_whitenedCov hΛp.isHermitian.isSymm (Λq := Λq))
  have hW_pd : (whitenedCov Λp Λq).PosDef := posDef_whitenedCov hΛp hΛq
  let S := CFC.sqrt Λq
  let U : Matrix (Fin n) (Fin n) ℝ := hW.eigenvectorUnitary
  let D := Matrix.diagonal (fun k ↦ Real.sqrt (hW.eigenvalues k))
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hΛq.isStrictlyPositive.isUnit_cfcSqrt Λq)
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hS_sand : S * Λq⁻¹ * S = 1 := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self Λq hΛq.posSemidef.nonneg, Matrix.mul_inv_rev]
    change S * (S⁻¹ * S⁻¹) * S = 1
    calc S * (S⁻¹ * S⁻¹) * S = (S * S⁻¹) * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSSinv, hSinvS, Matrix.one_mul]
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hW.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hDD : D * D = Matrix.diagonal hW.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext k
    exact Real.mul_self_sqrt (hW_pd.eigenvalues_pos k).le
  have hL_tr : (whiteningMatrix hΛp hΛq)ᵀ = D * Uᵀ * S := by
    rw [whiteningMatrix_def]
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, cfcSqrt_transpose,
      Matrix.mul_assoc]
    rfl
  calc (whiteningMatrix hΛp hΛq)ᵀ * Λq⁻¹ * whiteningMatrix hΛp hΛq
      = (D * Uᵀ * S) * Λq⁻¹ * (S * U * D) := by rw [hL_tr, whiteningMatrix_def]
    _ = D * (Uᵀ * (S * Λq⁻¹ * S) * U) * D := by simp only [Matrix.mul_assoc]
    _ = D * D := by rw [hS_sand, Matrix.mul_one, hUtU, Matrix.mul_one]
    _ = Matrix.diagonal hW.eigenvalues := hDD

/-- Trace identity `(Λq⁻¹ * Λp).trace = ∑ k, κ k` where `κ` are the eigenvalues of
`whitenedCov Λp Λq`. -/
theorem trace_inv_mul_eq_sum_eigenvalues_whitenedCov {n : ℕ} {Λp Λq : Matrix (Fin n) (Fin n) ℝ}
    (hΛp : Λp.PosDef) (hΛq : Λq.PosDef) :
    (Λq⁻¹ * Λp).trace = ∑ k : Fin n, (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_whitenedCov hΛp.isHermitian.isSymm (Λq := Λq))).eigenvalues k := by
  let hW := Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_whitenedCov hΛp.isHermitian.isSymm (Λq := Λq))
  have htr := hW.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [← htr, whitenedCov_def, Matrix.trace_mul_comm ((CFC.sqrt Λq)⁻¹ * Λp), ← Matrix.mul_assoc]
  congr 2
  conv_lhs => rw [← CFC.sqrt_mul_sqrt_self Λq hΛq.posSemidef.nonneg, Matrix.mul_inv_rev]

/-- Pushing `N(0, I_n)` (represented as a product of standard scalar Gaussians) forward along
`whiteningMatrix hΛp hΛq` yields `multivariateGaussian 0 Λp`. -/
theorem map_whiteningMatrix_pi_gaussianReal {n : ℕ} {Λp Λq : Matrix (Fin n) (Fin n) ℝ}
    (hΛp : Λp.PosDef) (hΛq : Λq.PosDef) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun y ↦ (whiteningMatrix hΛp hΛq).toEuclideanLin (WithLp.toLp 2 y)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Λp := by
  let L := whiteningMatrix hΛp hΛq
  have hL : Measurable (L.toEuclideanLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) L).continuous.measurable
  have hmap := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    Matrix.PosSemidef.one L 0
  simp only [map_zero, add_zero, Matrix.mul_one] at hmap
  rw [show L * Lᵀ = Λp from whiteningMatrix_mul_transpose hΛp hΛq] at hmap
  rw [← hmap, multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map hL (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable]
  rfl

/-- Exact simultaneous-diagonalization reduction (`sec:PS`, `eq:nonidsum`): the probability of
`klTypicalSet (exp 1) N(0, Λp) N(0, Λq) δ` under `N(0, Λp)` equals the probability under
`∏_{k=1}^n N(0, 1)` that `|2⁻¹ * ∑ k, (κ k - 1) * (y k ^ 2 - 1)| ≤ δ`. -/
theorem measureReal_klTypicalSet_multivariateGaussian {n : ℕ} {Λp Λq : Matrix (Fin n) (Fin n) ℝ}
    (hΛp : Λp.PosDef) (hΛq : Λq.PosDef) (δ : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Λp).real
        (klTypicalSet (Real.exp 1)
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Λp)
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Λq) δ) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
        {y : Fin n → ℝ | |2⁻¹ * ∑ k : Fin n,
          ((Matrix.isHermitian_iff_isSymm.mpr
            (isSymm_whitenedCov hΛp.isHermitian.isSymm (Λq := Λq))).eigenvalues k - 1) *
            (y k ^ 2 - 1)| ≤ δ} := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Λp
  let Q := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Λq
  let hW := Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_whitenedCov hΛp.isHermitian.isSymm (Λq := Λq))
  let L := whiteningMatrix hΛp hΛq
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    2⁻¹ * (Real.log (Λq.det / Λp.det) - ⟪x, Λp⁻¹.toEuclideanLin x⟫ +
      ⟪x, Λq⁻¹.toEuclideanLin x⟫) - (klDiv P Q).toReal
  have hac : P ≪ Q :=
    multivariateGaussian_absolutelyContinuous_multivariateGaussian 0 0 hΛp hΛq
  have : P.HaveLebesgueDecomposition Q :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite P Q
  have hpos_ae : ∀ᵐ x ∂P, 0 < P.rnDeriv Q x := Measure.rnDeriv_pos hac
  have hlt_top : ∀ᵐ x ∂P, P.rnDeriv Q x < ∞ :=
    hac.ae_le (Measure.rnDeriv_lt_top (multivariateGaussian 0 Λp) (multivariateGaussian 0 Λq))
  have hae : ∀ᵐ x ∂P,
      x ∈ klTypicalSet (Real.exp 1) P Q δ ↔ x ∈ {y : EuclideanSpace ℝ (Fin n) | |F y| ≤ δ} := by
    filter_upwards [llr_multivariateGaussian_ae (0 : EuclideanSpace ℝ (Fin n)) 0 hΛp hΛq,
      hpos_ae, hlt_top] with x hllr hpos hlt
    simp only [sub_zero] at hllr
    rw [mem_klTypicalSet_iff, klDivBase_exp_one, Real.logb, Real.log_exp, div_one]
    have hlog : Real.log (P.rnDeriv Q x).toReal = llr P Q x := rfl
    rw [hlog, hllr, abs_sub_le_iff]
    exact ⟨fun ⟨_, _, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hpos.ne', hlt.ne, by linarith, by linarith⟩⟩
  have hF_meas : Measurable F := by
    have h1 : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, Λp⁻¹.toEuclideanLin x⟫ :=
      (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) Λp⁻¹).continuous).measurable
    have h2 : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, Λq⁻¹.toEuclideanLin x⟫ :=
      (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) Λq⁻¹).continuous).measurable
    exact ((measurable_const.sub h1).add h2).const_mul _ |>.sub measurable_const
  have hset_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | |F x| ≤ δ} :=
    measurableSet_le (continuous_abs.measurable.comp hF_meas) measurable_const
  have hT_meas : Measurable fun y : Fin n → ℝ ↦ L.toEuclideanLin (WithLp.toLp 2 y) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) L).continuous.measurable.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable
  rw [measureReal_congr hae]
  change P.real {x | |F x| ≤ δ} = _
  dsimp only [P]
  rw [← map_whiteningMatrix_pi_gaussianReal hΛp hΛq, map_measureReal_apply hT_meas hset_meas]
  congr 1
  ext y
  change |F (L.toEuclideanLin (WithLp.toLp 2 y))| ≤ δ ↔ _
  have hqp : ⟪L.toEuclideanLin (WithLp.toLp 2 y),
      Λp⁻¹.toEuclideanLin (L.toEuclideanLin (WithLp.toLp 2 y))⟫ = ∑ k : Fin n, y k ^ 2 := by
    rw [Matrix.inner_toEuclideanLin_toEuclideanLin L Λp⁻¹ (WithLp.toLp 2 y),
      Matrix.conjTranspose_eq_transpose_of_trivial, transpose_whiteningMatrix_mul_inv_left_mul,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      EuclideanSpace.real_norm_sq_eq]
  have hqq : ⟪L.toEuclideanLin (WithLp.toLp 2 y),
      Λq⁻¹.toEuclideanLin (L.toEuclideanLin (WithLp.toLp 2 y))⟫ =
      ∑ k : Fin n, hW.eigenvalues k * y k ^ 2 := by
    rw [Matrix.inner_toEuclideanLin_toEuclideanLin L Λq⁻¹ (WithLp.toLp 2 y),
      Matrix.conjTranspose_eq_transpose_of_trivial, transpose_whiteningMatrix_mul_inv_right_mul]
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hkl : (klDiv P Q).toReal =
      2⁻¹ * (Real.log (Λq.det / Λp.det) - (n : ℝ) + ∑ k : Fin n, hW.eigenvalues k) := by
    rw [toReal_klDiv_multivariateGaussian_same_mean 0 hΛp hΛq, Fintype.card_fin,
      trace_inv_mul_eq_sum_eigenvalues_whitenedCov hΛp hΛq]
  have hF_eq : F (L.toEuclideanLin (WithLp.toLp 2 y)) =
      2⁻¹ * ∑ k : Fin n, (hW.eigenvalues k - 1) * (y k ^ 2 - 1) := by
    dsimp only [F]
    rw [hqp, hqq, hkl]
    have hsum : ∑ k : Fin n, (hW.eigenvalues k - 1) * (y k ^ 2 - 1) =
        ∑ k : Fin n, hW.eigenvalues k * y k ^ 2 - ∑ k : Fin n, y k ^ 2 -
          ∑ k : Fin n, hW.eigenvalues k + (n : ℝ) := by
      simp_rw [sub_mul, mul_sub, mul_one, one_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one]
      ring
    rw [hsum]; ring
  rw [hF_eq]; rfl

/-- Simultaneous diagonalization (`sec:PS`, `eq:matrixK`, `eq:GGsetuequiv`): with
`M := V * (CFC.sqrt Λq)⁻¹` where `V := Uᵀ` diagonalizes `whitenedCov Λp Λq`, pushing
`N(0, Λp)` forward along `M` yields `N(0, diag(κ))`, pushing `N(0, Λq)` forward along `M`
yields `N(0, I_n)`, and `klDiv (N(0, Λp)) (N(0, Λq)) = klDiv (N(0, diag(κ))) (N(0, I_n))`. -/
theorem map_diagonalize_gaussianHyp {n : ℕ} {Λp Λq : Matrix (Fin n) (Fin n) ℝ}
    (hΛp : Λp.PosDef) (hΛq : Λq.PosDef) :
    let hW := Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_whitenedCov hΛp.isHermitian.isSymm (Λq := Λq))
    let M : Matrix (Fin n) (Fin n) ℝ :=
      (hW.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ * (CFC.sqrt Λq)⁻¹
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Λp).map M.toEuclideanLin =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (Matrix.diagonal hW.eigenvalues) ∧
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Λq).map M.toEuclideanLin =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Λp)
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Λq) =
        klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (Matrix.diagonal hW.eigenvalues))
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  intro hW M
  let U : Matrix (Fin n) (Fin n) ℝ := hW.eigenvectorUnitary
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Λq
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hΛq.isStrictlyPositive.isUnit_cfcSqrt Λq)
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hW.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hM_def : M = Uᵀ * S⁻¹ := rfl
  have hS_symm : S⁻¹ᵀ = S⁻¹ := (Matrix.IsSymm.inv (cfcSqrt_transpose Λq)).eq
  have hM_tr : Mᵀ = S⁻¹ * U := by
    rw [hM_def, Matrix.transpose_mul, Matrix.transpose_transpose, hS_symm]
  have hS_sand : S⁻¹ * Λq * S⁻¹ = 1 := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self Λq hΛq.posSemidef.nonneg]
    change S⁻¹ * (S * S) * S⁻¹ = 1
    calc S⁻¹ * (S * S) * S⁻¹ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSinvS, hSSinv, Matrix.mul_one]
  have hcov_q : M * Λq * Mᵀ = 1 := by
    calc M * Λq * Mᵀ = Uᵀ * (S⁻¹ * Λq * S⁻¹) * U := by
          rw [hM_def, hM_tr]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hS_sand, Matrix.mul_one]
      _ = 1 := hUtU
  have hcov_p : M * Λp * Mᵀ = Matrix.diagonal hW.eigenvalues := by
    calc M * Λp * Mᵀ = Uᵀ * (S⁻¹ * Λp * S⁻¹) * U := by
          rw [hM_def, hM_tr]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * whitenedCov Λp Λq * U := rfl
      _ = Uᵀ * (U * Matrix.diagonal hW.eigenvalues * Uᵀ) * U := by
          rw [spectral_whitenedCov hΛp]
      _ = (Uᵀ * U) * Matrix.diagonal hW.eigenvalues * (Uᵀ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hW.eigenvalues := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hmap_p := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    hΛp.posSemidef M 0
  have hmap_q := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    hΛq.posSemidef M 0
  simp only [map_zero, add_zero] at hmap_p hmap_q
  rw [hcov_p] at hmap_p; rw [hcov_q] at hmap_q
  refine ⟨hmap_p, hmap_q, ?_⟩
  have hW_pd : (whitenedCov Λp Λq).PosDef := posDef_whitenedCov hΛp hΛq
  have hK_pd : (Matrix.diagonal hW.eigenvalues).PosDef :=
    Matrix.posDef_diagonal_iff.mpr hW_pd.eigenvalues_pos
  have hM_det : IsUnit M.det := by
    have hdet : M.det * Λq.det * M.det = 1 := by
      have := congrArg Matrix.det hcov_q
      simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using this
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ one_ne_zero (by rw [← hdet, h0, zero_mul, zero_mul])
  have hdet_ratio : (1 : Matrix (Fin n) (Fin n) ℝ).det / (Matrix.diagonal hW.eigenvalues).det =
      Λq.det / Λp.det := by
    have hp_det := congrArg Matrix.det hcov_p
    have hq_det := congrArg Matrix.det hcov_q
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hp_det hq_det
    rw [Matrix.det_one, ← hq_det, ← hp_det]
    have hM_sq : M.det * M.det ≠ 0 := mul_ne_zero hM_det.ne_zero hM_det.ne_zero
    calc (M.det * Λq.det * M.det) / (M.det * Λp.det * M.det)
        = (Λq.det * (M.det * M.det)) / (Λp.det * (M.det * M.det)) := by ring
      _ = Λq.det / Λp.det := mul_div_mul_right _ _ hM_sq
  have htoReal :
      (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Λp)
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Λq)).toReal =
        (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (Matrix.diagonal hW.eigenvalues))
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
    rw [toReal_klDiv_multivariateGaussian_same_mean 0 hΛp hΛq,
      toReal_klDiv_multivariateGaussian_same_mean 0 hK_pd Matrix.PosDef.one,
      hdet_ratio, trace_inv_mul_eq_sum_eigenvalues_whitenedCov hΛp hΛq, inv_one, Matrix.one_mul]
    simp [Matrix.trace_diagonal]
  have h1 := klDiv_multivariateGaussian_ne_top (m₁ := (0 : EuclideanSpace ℝ (Fin n))) (m₂ := 0)
    hΛp hΛq
  have h2 := klDiv_multivariateGaussian_ne_top (m₁ := (0 : EuclideanSpace ℝ (Fin n))) (m₂ := 0)
    hK_pd Matrix.PosDef.one
  rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h2, htoReal]

end SimultaneousDiagonalization

/-! ### 2. Hypothesis-Test Setup, Equal-Spectra Case, and Distinct-Spectra Positivity -/
section HypothesisSetupAndDichotomy

/-- Null hypothesis multivariate Gaussian law `N(0, toeplitzCov K_p n)` on `ℝ^n`. -/
@[expose] def gaussianHypP (K_p : ℤ → ℝ) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (toeplitzCov K_p n)

/-- Defining formula for `gaussianHypP`. -/
theorem gaussianHypP_def (K_p : ℤ → ℝ) (n : ℕ) :
    gaussianHypP K_p n = multivariateGaussian 0 (toeplitzCov K_p n) := rfl

/-- Alternative hypothesis multivariate Gaussian law `N(0, toeplitzCov K_q n)` on `ℝ^n`. -/
@[expose] def gaussianHypQ (K_q : ℤ → ℝ) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (toeplitzCov K_q n)

/-- Defining formula for `gaussianHypQ`. -/
theorem gaussianHypQ_def (K_q : ℤ → ℝ) (n : ℕ) :
    gaussianHypQ K_q n = multivariateGaussian 0 (toeplitzCov K_q n) := rfl

/-- Asymptotic Chernoff–Stein exponent `C_s` in nats (`Theorem Gaussian-Gaussian`):
`2⁻¹ * ∫₀¹ (S_p(f) / S_q(f) - log(S_p(f) / S_q(f)) - 1) df`. -/
@[expose] def gaussianChernoffSteinRate (K_p K_q : ℤ → ℝ) : ℝ :=
  2⁻¹ * ∫ f in (0 : ℝ)..1,
    (spectralDensity K_p f / spectralDensity K_q f -
      Real.log (spectralDensity K_p f / spectralDensity K_q f) - 1)

/-- Defining formula for `gaussianChernoffSteinRate`. -/
theorem gaussianChernoffSteinRate_def (K_p K_q : ℤ → ℝ) :
    gaussianChernoffSteinRate K_p K_q =
      2⁻¹ * ∫ f in (0 : ℝ)..1,
        (spectralDensity K_p f / spectralDensity K_q f -
          Real.log (spectralDensity K_p f / spectralDensity K_q f) - 1) := rfl

/-- `gaussianHypP K_p n` is a probability measure for every `n`. -/
lemma isProbabilityMeasure_gaussianHypP (K_p : ℤ → ℝ) (n : ℕ) :
    IsProbabilityMeasure (gaussianHypP K_p n) := by
  rw [gaussianHypP_def]; infer_instance

/-- `gaussianHypQ K_q n` is a probability measure for every `n`. -/
lemma isProbabilityMeasure_gaussianHypQ (K_q : ℤ → ℝ) (n : ℕ) :
    IsProbabilityMeasure (gaussianHypQ K_q n) := by
  rw [gaussianHypQ_def]; infer_instance

/-- When `∀ f, spectralDensity K_p f = spectralDensity K_q f`, all finite-dimensional Toeplitz
covariance matrices coincide: `toeplitzCov K_p n = toeplitzCov K_q n`. -/
theorem toeplitzCov_eq_of_spectralDensity_eq {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    (hEq : ∀ f : ℝ, spectralDensity K_p f = spectralDensity K_q f) (n : ℕ) :
    toeplitzCov K_p n = toeplitzCov K_q n := by
  have hquad (x : Fin n → ℝ) : x ⬝ᵥ toeplitzCov K_p n *ᵥ x = x ⬝ᵥ toeplitzCov K_q n *ᵥ x := by
    rw [dotProduct_toeplitzCov_eq_integral_spectralDensity hKp_sum hKp_even,
      dotProduct_toeplitzCov_eq_integral_spectralDensity hKq_sum hKq_even]
    exact intervalIntegral.integral_congr fun f _ ↦ by rw [hEq f]
  have hpol {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (x y : Fin n → ℝ) :
      4 * (x ⬝ᵥ A *ᵥ y) = (x + y) ⬝ᵥ A *ᵥ (x + y) - (x - y) ⬝ᵥ A *ᵥ (x - y) := by
    have hxy : y ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ y := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct, hxy]
    ring
  ext i j
  have hp := hpol (isSymm_toeplitzCov hKp_even n) (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  have hq := hpol (isSymm_toeplitzCov hKq_even n) (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  have hid : (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ toeplitzCov K_p n *ᵥ Pi.single j (1 : ℝ) =
      (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ toeplitzCov K_q n *ᵥ Pi.single j (1 : ℝ) := by
    linarith [hquad (Pi.single i 1 + Pi.single j 1), hquad (Pi.single i 1 - Pi.single j 1)]
  simpa [Matrix.mulVec_single_one] using hid

/-- When `S_p = S_q`, the Chernoff–Stein rate vanishes:
`gaussianChernoffSteinRate K_p K_q = 0`. -/
theorem gaussianChernoffSteinRate_eq_zero_of_spectralDensity_eq {K_p K_q : ℤ → ℝ}
    (hmq : ∃ m_q : ℝ, 0 < m_q ∧ ∀ f : ℝ, m_q ≤ spectralDensity K_q f)
    (hEq : ∀ f : ℝ, spectralDensity K_p f = spectralDensity K_q f) :
    gaussianChernoffSteinRate K_p K_q = 0 := by
  obtain ⟨m_q, hm_q, hSq⟩ := hmq
  rw [gaussianChernoffSteinRate_def]
  have hzero : ∫ f in (0 : ℝ)..1, (spectralDensity K_p f / spectralDensity K_q f -
      Real.log (spectralDensity K_p f / spectralDensity K_q f) - 1) =
      ∫ _f in (0 : ℝ)..1, (0 : ℝ) := intervalIntegral.integral_congr fun f _ ↦ by
    have hpos : spectralDensity K_q f ≠ 0 := (hm_q.trans_le (hSq f)).ne'
    rw [hEq f, div_self hpos, Real.log_one, sub_zero, sub_self]
  rw [hzero, intervalIntegral.integral_zero, mul_zero]

/-- For equal nondegenerate Gaussian laws `P = N(0, Λ)` in dimension `n ≥ 1`, the optimal
Type-II error satisfies `optTypeTwoError P P τ = 1 - τ` for every `0 < τ < 1`. -/
theorem optTypeTwoError_self_multivariateGaussian {n : ℕ} (hn : 1 ≤ n)
    {Λ : Matrix (Fin n) (Fin n) ℝ} (hΛ : Λ.PosDef) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    optTypeTwoError (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Λ)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Λ) τ = 1 - τ := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Λ
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    (le_optTypeTwoError_of_forall hτ0 fun B hB hBp ↦ by
      have hsum := measureReal_add_measureReal_compl (μ := P) hB
      rw [probReal_univ] at hsum; linarith)
  let δ' : ℝ := min δ (τ / 2)
  have hδ' : 0 < δ' := lt_min hδ (half_pos hτ0)
  have hu : τ - δ' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [min_le_right δ (τ / 2)], by linarith [hδ', hτ1]⟩
  let q : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ))
  have hq_var : 0 < ⟪q, Λ.toEuclideanLin q⟫ := by
    have heq : ⟪q, Λ.toEuclideanLin q⟫ = Λ ⟨0, hn⟩ ⟨0, hn⟩ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp [q, Matrix.ofLp_toLpLin]
    rw [heq]; exact hΛ.diag_pos
  let v : ℝ≥0 := ⟪q, Λ.toEuclideanLin q⟫.toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr hq_var).ne'
  let c : ℝ := √(2 * (v : ℝ)) * Real.erfInv (2 * (τ - δ') - 1)
  let B : Set (EuclideanSpace ℝ (Fin n)) := {x | c < ⟪q, x⟫}
  have hq_meas : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪q, x⟫ :=
    (continuous_const.inner continuous_id).measurable
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const hq_meas
  have hmap : P.map (fun x ↦ ⟪q, x⟫) = gaussianReal 0 v := by
    simpa [P, v] using
      map_inner_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) q hΛ.posSemidef
  have hcdf : cdf (gaussianReal 0 v) c = τ - δ' := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq 0 hv c, sub_zero,
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (by positivity : 0 < 2 * (v : ℝ))).ne',
      Real.erf_erfInv ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    ring
  have hBc_prob : P.real Bᶜ = τ - δ' := by
    have hpre : Bᶜ = (fun x ↦ ⟪q, x⟫) ⁻¹' Set.Iic c := by
      ext x; simp [B, Set.mem_compl_iff, not_lt]
    rw [hpre, ← map_measureReal_apply hq_meas measurableSet_Iic, hmap, ← cdf_eq_real, hcdf]
  have hsum := measureReal_add_measureReal_compl (μ := P) hB_meas
  rw [probReal_univ, hBc_prob] at hsum
  have hopt := optTypeTwoError_le_of_lt (q := P) hB_meas (by linarith : P.real Bᶜ < τ)
  linarith [min_le_left δ (τ / 2)]

/-- `Theorem Gaussian-Gaussian` in the equal-spectra case `S_p = S_q`: both the normalized KL
divergence and the normalized error exponent converge to `0 = C_s`. -/
theorem gaussian_gaussian_exponent_limit_of_eq {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p : ℝ} (hmp : 0 < m_p)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hEq : ∀ f : ℝ, spectralDensity K_p f = spectralDensity K_q f)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (-Real.log (optTypeTwoError (gaussianHypP K_p n) (gaussianHypQ K_q n) τ)))
      atTop (𝓝 (gaussianChernoffSteinRate K_p K_q)) := by
  have hCs : gaussianChernoffSteinRate K_p K_q = 0 :=
    gaussianChernoffSteinRate_eq_zero_of_spectralDensity_eq
      ⟨m_p, hmp, fun f ↦ hEq f ▸ (hSp f).1⟩ hEq
  rw [hCs]
  have hconst : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (-Real.log (1 - τ))) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (-Real.log (1 - τ))
  refine hconst.congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ ?_
  have hcov : toeplitzCov K_q n = toeplitzCov K_p n :=
    (toeplitzCov_eq_of_spectralDensity_eq hKp_sum hKp_even hKq_sum hKq_even hEq n).symm
  dsimp only
  rw [gaussianHypP_def, gaussianHypQ_def, hcov,
    optTypeTwoError_self_multivariateGaussian hn (posDef_toeplitzCov hKp_sum hKp_even hmp hSp n)
      hτ0 hτ1]

/-- Integer-translation periodicity of `spectralDensity`: `S(f + k) = S(f)` for `k : ℤ`. -/
theorem spectralDensity_add_intCast (K : ℤ → ℝ) (f : ℝ) (k : ℤ) :
    spectralDensity K (f + (k : ℝ)) = spectralDensity K f := by
  refine tsum_congr fun j ↦ ?_
  rw [show 2 * Real.pi * (f + (k : ℝ)) * (j : ℝ) =
    2 * Real.pi * f * (j : ℝ) + ((k * j : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi]

/-- When `S_p ≠ S_q`, the spectral L² contrast `∫₀¹ (S_p(f) / S_q(f) - 1)² df` is strictly
positive. -/
theorem integral_sq_sub_one_spectralDensity_pos_of_ne {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_q : ℝ} (hmq : 0 < m_q) (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f)
    (hNe : ∃ f₀ : ℝ, spectralDensity K_p f₀ ≠ spectralDensity K_q f₀) :
    0 < ∫ f in (0 : ℝ)..1, (spectralDensity K_p f / spectralDensity K_q f - 1) ^ 2 := by
  obtain ⟨f₀, hf₀⟩ := hNe
  let f₁ : ℝ := Int.fract f₀
  have hf₁_mem : f₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg f₀, (Int.fract_lt_one f₀).le⟩
  have hS_shift (K : ℤ → ℝ) : spectralDensity K f₁ = spectralDensity K f₀ := by
    have := spectralDensity_add_intCast K f₁ ⌊f₀⌋
    rw [Int.fract_add_floor] at this
    exact this.symm
  have hq0 (f : ℝ) : spectralDensity K_q f ≠ 0 := (hmq.trans_le (hSq f)).ne'
  have hcont : Continuous fun f : ℝ ↦ (spectralDensity K_p f / spectralDensity K_q f - 1) ^ 2 :=
    (((continuous_spectralDensity hKp_sum hKp_even).div
      (continuous_spectralDensity hKq_sum hKq_even) hq0).sub continuous_const).pow 2
  refine intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    (fun _ _ ↦ sq_nonneg _) ⟨f₁, hf₁_mem, sq_pos_of_ne_zero (sub_ne_zero.mpr fun h1 ↦ ?_)⟩
  exact hf₀ ((hS_shift K_p).symm.trans
    ((div_eq_one_iff_eq (hq0 f₁)).mp h1 |>.trans (hS_shift K_q)))

/-- When `S_p ≠ S_q` and `S_p, S_q > 0`, the Chernoff–Stein rate
`gaussianChernoffSteinRate K_p K_q` is strictly positive. -/
theorem gaussianChernoffSteinRate_pos_of_ne {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p m_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f) (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f)
    (hNe : ∃ f₀ : ℝ, spectralDensity K_p f₀ ≠ spectralDensity K_q f₀) :
    0 < gaussianChernoffSteinRate K_p K_q := by
  obtain ⟨f₀, hf₀⟩ := hNe
  let f₁ : ℝ := Int.fract f₀
  have hf₁_mem : f₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg f₀, (Int.fract_lt_one f₀).le⟩
  have hS_shift (K : ℤ → ℝ) : spectralDensity K f₁ = spectralDensity K f₀ := by
    have := spectralDensity_add_intCast K f₁ ⌊f₀⌋
    rw [Int.fract_add_floor] at this
    exact this.symm
  have hp_pos (f : ℝ) : 0 < spectralDensity K_p f := hmp.trans_le (hSp f)
  have hq_pos (f : ℝ) : 0 < spectralDensity K_q f := hmq.trans_le (hSq f)
  have hr_pos (f : ℝ) : 0 < spectralDensity K_p f / spectralDensity K_q f :=
    div_pos (hp_pos f) (hq_pos f)
  have hcont : Continuous fun f : ℝ ↦
      spectralDensity K_p f / spectralDensity K_q f -
        Real.log (spectralDensity K_p f / spectralDensity K_q f) - 1 := by
    have hdiv : Continuous fun f : ℝ ↦ spectralDensity K_p f / spectralDensity K_q f :=
      (continuous_spectralDensity hKp_sum hKp_even).div
        (continuous_spectralDensity hKq_sum hKq_even) fun f ↦ (hq_pos f).ne'
    exact (hdiv.sub (Real.continuousOn_log.comp_continuous hdiv fun f ↦ (hr_pos f).ne')).sub
      continuous_const
  rw [gaussianChernoffSteinRate_def]
  refine mul_pos (by norm_num) (intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    (fun f _ ↦ by linarith [Real.log_le_sub_one_of_pos (hr_pos f)]) ⟨f₁, hf₁_mem, ?_⟩)
  have hr1 : spectralDensity K_p f₁ / spectralDensity K_q f₁ ≠ 1 := fun h1 ↦
    hf₀ ((hS_shift K_p).symm.trans ((div_eq_one_iff_eq (hq_pos f₁).ne').mp h1 |>.trans
      (hS_shift K_q)))
  linarith [Real.log_lt_sub_one_of_pos (hr_pos f₁) hr1]

end HypothesisSetupAndDichotomy

/-! ### 3. Triangular CLT Limit and Goodness (`S_p ≠ S_q`, `L1057–1177`) -/
section DistinctSpectraCLT

private lemma shift_eigenvalue_array_set_eq {n : ℕ} (B : Fin n → ℝ) (hB : 0 < √(∑ k, B k ^ 2))
    (δ : ℝ) :
    {y : Fin n → ℝ | |2⁻¹ * ∑ k : Fin n, B k * (y k ^ 2 - 1)| ≤ δ} =
      {y : Fin n → ℝ | |∑ k : Fin n, (B k / (√2 * √(∑ j, B j ^ 2))) * (y k ^ 2 - 1)| ≤
        √2 * δ / √(∑ k, B k ^ 2)} := by
  let Bn := √(∑ k, B k ^ 2)
  have hden : 0 < √2 * Bn := mul_pos (Real.sqrt_pos.mpr two_pos) hB
  ext y
  simp only [Set.mem_ofPred_eq]
  have hsum : ∑ k : Fin n, (B k / (√2 * Bn)) * (y k ^ 2 - 1) =
      (√2 * Bn)⁻¹ * ∑ k : Fin n, B k * (y k ^ 2 - 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hprod : √2 * Bn * (√2 * δ / Bn) = 2 * δ := by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    calc √2 * Bn * (√2 * δ / Bn) = (√2 * √2) * δ * (Bn / Bn) := by ring
      _ = 2 * δ * 1 := by rw [h2, div_self hB.ne']
      _ = 2 * δ := mul_one _
  conv_lhs => rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
  conv_rhs =>
    rw [hsum, abs_mul, abs_of_pos (inv_pos.mpr hden), inv_mul_le_iff₀ hden]
    change |∑ k, B k * (y k ^ 2 - 1)| ≤ √2 * Bn * (√2 * δ / Bn)
    rw [hprod]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Spectral deviation `B_n = √(∑ k, (κ_{n,k} - 1)²)` of the whitened Toeplitz covariance
`whitenedCov (toeplitzCov K_p n) (toeplitzCov K_q n)` (`eq:bnsim`, `eq:thkolmo`). -/
@[expose] def gaussianHypBn {K_p : ℤ → ℝ} (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (K_q : ℤ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (∑ k : Fin n, ((Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_whitenedCov (isSymm_toeplitzCov hKp_even n)
      (Λq := toeplitzCov K_q n))).eigenvalues k - 1) ^ 2)

/-- Defining formula for `gaussianHypBn`. -/
theorem gaussianHypBn_def {K_p : ℤ → ℝ} (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (K_q : ℤ → ℝ) (n : ℕ) :
    gaussianHypBn hKp_even K_q n =
      Real.sqrt (∑ k : Fin n, ((Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_whitenedCov (isSymm_toeplitzCov hKp_even n)
          (Λq := toeplitzCov K_q n))).eigenvalues k - 1) ^ 2) := rfl

/-- Asymptotic limit `B_n / √n → σ_s = √(∫₀¹ (S_p(f) / S_q(f) - 1)² df)` (`eq:bnsim`). -/
theorem tendsto_gaussianHypBn_div_sqrt {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q) :
    Tendsto (fun n : ℕ ↦ gaussianHypBn hKp_even K_q n / √(n : ℝ)) atTop
      (𝓝 (Real.sqrt (∫ f in (0 : ℝ)..1,
        (spectralDensity K_p f / spectralDensity K_q f - 1) ^ 2))) := by
  refine (tendsto_sqrt_inv_mul_sum_sq_sub_one_whitened hKp_sum hKp_even hKq_sum hKq_even
    hmp hmq hSp hSq).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hnp : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [gaussianHypBn_def, Real.sqrt_mul (inv_nonneg.mpr hnp), Real.sqrt_inv, inv_mul_eq_div]

private lemma spectralContrast_pos {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_q : ℝ} (hmq : 0 < m_q) (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f)
    (hNe : ∃ f₀ : ℝ, spectralDensity K_p f₀ ≠ spectralDensity K_q f₀) :
    0 < Real.sqrt (∫ f in (0 : ℝ)..1,
      (spectralDensity K_p f / spectralDensity K_q f - 1) ^ 2) :=
  Real.sqrt_pos.mpr (integral_sq_sub_one_spectralDensity_pos_of_ne hKp_sum hKp_even
    hKq_sum hKq_even hmq hSq hNe)

private lemma eventually_gaussianHypBn_pos {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    (hNe : ∃ f₀ : ℝ, spectralDensity K_p f₀ ≠ spectralDensity K_q f₀) :
    ∀ᶠ n : ℕ in atTop, 0 < gaussianHypBn hKp_even K_q n := by
  let σ : ℝ := Real.sqrt (∫ f in (0 : ℝ)..1,
    (spectralDensity K_p f / spectralDensity K_q f - 1) ^ 2)
  have hσ_pos := spectralContrast_pos hKp_sum hKp_even hKq_sum hKq_even
    hmq (fun f ↦ (hSq f).1) hNe
  filter_upwards [(tendsto_order.mp (tendsto_gaussianHypBn_div_sqrt hKp_sum hKp_even hKq_sum
    hKq_even hmp hmq hSp hSq)).1 (σ / 2) (half_lt_self hσ_pos), eventually_ge_atTop 1]
    with n hlt hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  exact (mul_pos (half_pos hσ_pos) hsq).trans ((lt_div_iff₀ hsq).mp hlt)

/-- **Correlated Gaussian CLT probability convergence (`eq:thkolmo`):** when `S_p ≠ S_q` and
`√2 * δ n / B_n → y ≥ 0`, `p_n(A^[n](p_n, q_n, δ n)) → 1 - 2 Q(y)`. -/
theorem tendsto_measureReal_klTypicalSet_gaussianHyp_of_tendsto_div_Bn {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    (hNe : ∃ f₀ : ℝ, spectralDensity K_p f₀ ≠ spectralDensity K_q f₀)
    {δ : ℕ → ℝ} {y : ℝ} (hy : 0 ≤ y)
    (hδ : Tendsto (fun n : ℕ ↦ √2 * δ n / gaussianHypBn hKp_even K_q n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ ↦ (gaussianHypP K_p n).real
        (klTypicalSet (Real.exp 1) (gaussianHypP K_p n) (gaussianHypQ K_q n) (δ n)))
      atTop (𝓝 (1 - 2 * gaussianQ y)) := by
  let κ : ∀ n, Fin n → ℝ := fun n ↦
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_whitenedCov (isSymm_toeplitzCov hKp_even n) (Λq := toeplitzCov K_q n))).eigenvalues
  let B : ∀ n, Fin n → ℝ := fun n k ↦ κ n k - 1
  let σ : ℝ := Real.sqrt (∫ f in (0 : ℝ)..1,
    (spectralDensity K_p f / spectralDensity K_q f - 1) ^ 2)
  have hσ_pos := spectralContrast_pos hKp_sum hKp_even hKq_sum hKq_even
    hmq (fun f ↦ (hSq f).1) hNe
  have hBnorm_div := tendsto_gaussianHypBn_div_sqrt hKp_sum hKp_even hKq_sum hKq_even
    hmp hmq hSp hSq
  have hB_bound : ∀ n (k : Fin n), |B n k| ≤ M_p / m_q + 1 := fun n k ↦ by
    have hk := eigenvalues_whitenedCov_mem_Icc hKp_sum hKp_even hKq_sum hKq_even
      hmp hmq hSp hSq n k
    have hMq_pos : 0 < M_q := hmq.trans_le ((hSq 0).1.trans (hSq 0).2)
    have hk0 : 0 ≤ κ n k := (div_nonneg hmp.le hMq_pos.le).trans hk.1
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hk0, abs_one]; linarith [hk.2])
  have hB_lower : ∀ᶠ (n : ℕ) in atTop, (σ / 2) * √(n : ℝ) ≤ √(∑ k : Fin n, B n k ^ 2) := by
    filter_upwards [(tendsto_order.mp hBnorm_div).1 (σ / 2) (half_lt_self hσ_pos),
      eventually_ge_atTop 1] with n hlt hn
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    exact ((lt_div_iff₀ hsq).mp hlt).le
  have hclt := tendsto_measureReal_abs_le_shiftedChiSqArray_tendsto (half_pos hσ_pos) hB_bound
    hB_lower hy hδ
  rw [← gaussianQ_eq_measureReal_Ioi] at hclt
  refine hclt.congr' ?_
  filter_upwards [hB_lower, eventually_ge_atTop 1] with n hBn hn
  have hBn_pos : 0 < √(∑ k : Fin n, B n k ^ 2) :=
    lt_of_lt_of_le (mul_pos (half_pos hσ_pos) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) hBn
  rw [gaussianHypP_def, gaussianHypQ_def,
    measureReal_klTypicalSet_multivariateGaussian
      (posDef_toeplitzCov hKp_sum hKp_even hmp hSp n)
      (posDef_toeplitzCov hKq_sum hKq_even hmq hSq n),
    shift_eigenvalue_array_set_eq (B n) hBn_pos (δ n), gaussianHypBn_def]

/-- **Correlated Gaussian CLT threshold limit (`eq:thkolmo`, `L1169`):** when `S_p ≠ S_q` and
`c ≥ 0`, `p_n(A^[n](p_n, q_n, c √n)) → 1 - 2 Q(√2 c / σ_s)` where
`σ_s = √(∫₀¹ (S_p(f)/S_q(f) - 1)² df)`. -/
theorem tendsto_measureReal_klTypicalSet_gaussianHyp_clt {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    (hNe : ∃ f₀ : ℝ, spectralDensity K_p f₀ ≠ spectralDensity K_q f₀)
    {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (gaussianHypP K_p n).real
        (klTypicalSet (Real.exp 1) (gaussianHypP K_p n) (gaussianHypQ K_q n) (c * √(n : ℝ))))
      atTop (𝓝 (1 - 2 * gaussianQ (√2 * c / Real.sqrt (∫ f in (0 : ℝ)..1,
        (spectralDensity K_p f / spectralDensity K_q f - 1) ^ 2)))) := by
  have hσ_pos := spectralContrast_pos hKp_sum hKp_even hKq_sum hKq_even
    hmq (fun f ↦ (hSq f).1) hNe
  refine tendsto_measureReal_klTypicalSet_gaussianHyp_of_tendsto_div_Bn hKp_sum hKp_even
    hKq_sum hKq_even hmp hmq hSp hSq hNe
    (div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hc) hσ_pos.le) ?_
  refine ((tendsto_const_nhds (x := √2 * c)).div
    (tendsto_gaussianHypBn_div_sqrt hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq)
    hσ_pos.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsq : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  dsimp only [Pi.div_apply]; field_simp [hsq]

/-- **Correlated Gaussian CLT limit in `B_n` scaling (`eq:thkolmo`, `L1169`):** when `S_p ≠ S_q`
and `c ≥ 0`, `p_n(A^[n](p_n, q_n, c * (B_n / √2))) → 1 - 2 Q(c)`. -/
theorem tendsto_measureReal_klTypicalSet_gaussianHyp_Bn {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    (hNe : ∃ f₀ : ℝ, spectralDensity K_p f₀ ≠ spectralDensity K_q f₀)
    {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (gaussianHypP K_p n).real
        (klTypicalSet (Real.exp 1) (gaussianHypP K_p n) (gaussianHypQ K_q n)
          (c * (gaussianHypBn hKp_even K_q n / √2))))
      atTop (𝓝 (1 - 2 * gaussianQ c)) := by
  refine tendsto_measureReal_klTypicalSet_gaussianHyp_of_tendsto_div_Bn hKp_sum hKp_even
    hKq_sum hKq_even hmp hmq hSp hSq hNe hc (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gaussianHypBn_pos hKp_sum hKp_even hKq_sum hKq_even
    hmp hmq hSp hSq hNe] with n hBn
  have h2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hBn.ne', h2]

/-- Sharp CLT `ε`-goodness criterion (`L1172–1175`): when `S_p ≠ S_q`, `0 ≤ c`, and
`2 Q(√2 c / σ_s) < ε₀`, then `δ n = c √n` is `(fun _ ↦ ε₀)`-good. -/
theorem isKLGood_gaussianHyp_sqrt_of_lt {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    (hNe : ∃ f₀ : ℝ, spectralDensity K_p f₀ ≠ spectralDensity K_q f₀)
    {c ε₀ : ℝ} (hc : 0 ≤ c) (hstrict : 2 * gaussianQ (√2 * c /
      Real.sqrt (∫ f in (0 : ℝ)..1, (spectralDensity K_p f / spectralDensity K_q f - 1) ^ 2)) <
      ε₀) :
    isKLGood (Real.exp 1) (gaussianHypP K_p) (gaussianHypQ K_q)
      (fun n ↦ c * √(n : ℝ)) (fun _ ↦ ε₀) := by
  rw [isKLGood_iff]
  exact ((tendsto_order.mp (tendsto_measureReal_klTypicalSet_gaussianHyp_clt
    hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq hNe hc)).1 (1 - ε₀)
    (by linarith)).mono fun _ h ↦ h.le

/-- Converse CLT criterion (`L1172–1175`): when `S_p ≠ S_q`, `0 ≤ c`, `ε₀ < 1`, and
`ε₀ < 2 Q(√2 c / σ_s)`, `δ n = c √n` fails `(fun _ ↦ ε₀)`-goodness. -/
theorem not_isKLGood_gaussianHyp_sqrt_of_lt {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    (hNe : ∃ f₀ : ℝ, spectralDensity K_p f₀ ≠ spectralDensity K_q f₀)
    {c ε₀ : ℝ} (hc : 0 ≤ c) (hε₀ : ε₀ < 1) (hstrict : ε₀ < 2 * gaussianQ (√2 * c /
      Real.sqrt (∫ f in (0 : ℝ)..1, (spectralDensity K_p f / spectralDensity K_q f - 1) ^ 2))) :
    ¬ isKLGood (Real.exp 1) (gaussianHypP K_p) (gaussianHypQ K_q)
      (fun n ↦ c * √(n : ℝ)) (fun _ ↦ ε₀) := by
  intro hg
  have := hε₀
  obtain ⟨_, hlt, hge⟩ := (((tendsto_order.mp (tendsto_measureReal_klTypicalSet_gaussianHyp_clt
    hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq hNe hc)).2 (1 - ε₀)
    (by linarith)).and hg).exists
  linarith

/-- Sharp `B_n`-scaled CLT goodness criterion (`L1172–1175`): when `S_p ≠ S_q`, `0 ≤ c`, and
`2 Q(c) < ε₀`, `δ n = c * (B_n / √2)` is `(fun _ ↦ ε₀)`-good. -/
theorem isKLGood_gaussianHyp_Bn_of_lt {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    (hNe : ∃ f₀ : ℝ, spectralDensity K_p f₀ ≠ spectralDensity K_q f₀)
    {c ε₀ : ℝ} (hc : 0 ≤ c) (hstrict : 2 * gaussianQ c < ε₀) :
    isKLGood (Real.exp 1) (gaussianHypP K_p) (gaussianHypQ K_q)
      (fun n ↦ c * (gaussianHypBn hKp_even K_q n / √2)) (fun _ ↦ ε₀) := by
  rw [isKLGood_iff]
  exact ((tendsto_order.mp (tendsto_measureReal_klTypicalSet_gaussianHyp_Bn
    hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq hNe hc)).1 (1 - ε₀)
    (by linarith)).mono fun _ h ↦ h.le

/-- `Q⁻¹` form of the `B_n`-scaled CLT goodness criterion (`L1172–1175`): when `S_p ≠ S_q`,
`ε₀ ∈ (0, 1)`, and `Q⁻¹(ε₀ / 2) < c`, `δ n = c * (B_n / √2)` is `(fun _ ↦ ε₀)`-good. -/
theorem isKLGood_gaussianHyp_Bn_of_gaussianQInv_lt {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    (hNe : ∃ f₀ : ℝ, spectralDensity K_p f₀ ≠ spectralDensity K_q f₀)
    {c ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1) (hstrict : gaussianQInv (ε₀ / 2) < c) :
    isKLGood (Real.exp 1) (gaussianHypP K_p) (gaussianHypQ K_q)
      (fun n ↦ c * (gaussianHypBn hKp_even K_q n / √2)) (fun _ ↦ ε₀) := by
  have hq0 : 0 < gaussianQInv (ε₀ / 2) := by
    rw [← gaussianQInv_gaussianQ 0, gaussianQ_zero]
    exact strictAntiOn_gaussianQInv ⟨half_pos hε₀.1, by linarith [hε₀.2]⟩ (by norm_num)
      (by linarith [hε₀.2])
  have hq := (gaussianQInv_lt_iff ⟨half_pos hε₀.1, by linarith [hε₀.2]⟩).mp hstrict
  exact isKLGood_gaussianHyp_Bn_of_lt hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq hNe
    (hq0.le.trans hstrict.le) (by linarith)

/-- Converse `B_n`-scaled CLT criterion (`L1172–1175`): when `S_p ≠ S_q`, `ε₀ < 1`, and
`ε₀ < 2 Q(c)`, `δ n = c * (B_n / √2)` fails `(fun _ ↦ ε₀)`-goodness. -/
theorem not_isKLGood_gaussianHyp_Bn_of_lt {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    (hNe : ∃ f₀ : ℝ, spectralDensity K_p f₀ ≠ spectralDensity K_q f₀)
    {c ε₀ : ℝ} (hε₀ : ε₀ < 1) (hstrict : ε₀ < 2 * gaussianQ c) :
    ¬ isKLGood (Real.exp 1) (gaussianHypP K_p) (gaussianHypQ K_q)
      (fun n ↦ c * (gaussianHypBn hKp_even K_q n / √2)) (fun _ ↦ ε₀) := by
  intro hg
  rcases lt_or_ge c 0 with hc | hc
  · obtain ⟨n, hBn, hle⟩ := ((eventually_gaussianHypBn_pos hKp_sum hKp_even hKq_sum hKq_even
      hmp hmq hSp hSq hNe).and hg).exists
    have hneg : c * (gaussianHypBn hKp_even K_q n / √2) < 0 :=
      mul_neg_of_neg_of_pos hc (div_pos hBn (Real.sqrt_pos.mpr two_pos))
    have hemp : klTypicalSet (Real.exp 1) (gaussianHypP K_p n) (gaussianHypQ K_q n)
        (c * (gaussianHypBn hKp_even K_q n / √2)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hx ↦ by
        rw [mem_klTypicalSet_iff] at hx; linarith
    rw [hemp, measureReal_empty] at hle; linarith
  · obtain ⟨_, hlt, hge⟩ := (((tendsto_order.mp (tendsto_measureReal_klTypicalSet_gaussianHyp_Bn
      hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq hNe hc)).2 (1 - ε₀)
      (by linarith)).and hg).exists
    linarith

/-- Counterexample to the unrestricted Section V-B correlated Gaussian CLT `iff` claim
(`ISIT_arxiv.tex` L1172–1175): taking white Gaussian covariances `K_p(d) = 2 · 1_{d=0}`,
`K_q(d) = 1_{d=0}` (`S_p ≡ 2`, `S_q ≡ 1`, `B_n = √n`), with `δ_n = 2 n` and `ε_n = 2 Q(√(8 n))`,
satisfies both CLT threshold inequalities for all `n ≥ 1`, yet fails `ε`-goodness. -/
theorem not_kl_gaussianHyp_clt_iff_unrestricted :
    ∃ (K_p K_q : ℤ → ℝ) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
      (m_p M_p m_q M_q : ℝ) (δ ε : ℕ → ℝ),
      Summable (fun j : ℕ ↦ |K_p j|) ∧
      Summable (fun j : ℕ ↦ |K_q j|) ∧ (∀ d : ℤ, K_q (-d) = K_q d) ∧
      0 < m_p ∧ 0 < m_q ∧
      (∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p) ∧
      (∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q) ∧
      (∃ f₀ : ℝ, spectralDensity K_p f₀ ≠ spectralDensity K_q f₀) ∧
      (∀ᶠ n in atTop, 0 < δ n ∧ 0 < ε n ∧ ε n < 1) ∧
      (∀ᶠ n in atTop, ε n ≥ 2 * gaussianQ (√2 * δ n / gaussianHypBn hKp_even K_q n)) ∧
      (∀ᶠ n in atTop, δ n ≥ (gaussianHypBn hKp_even K_q n / √2) * gaussianQInv (ε n / 2)) ∧
      ¬ isKLGood (Real.exp 1) (gaussianHypP K_p) (gaussianHypQ K_q) δ ε := by
  let K_p : ℤ → ℝ := fun d ↦ if d = 0 then 2 else 0
  let K_q : ℤ → ℝ := fun d ↦ if d = 0 then 1 else 0
  let δ : ℕ → ℝ := fun n ↦ 2 * (n : ℝ)
  let ε : ℕ → ℝ := fun n ↦ 2 * gaussianQ (√(8 * (n : ℝ)))
  have hKp_even : ∀ d : ℤ, K_p (-d) = K_p d := fun d ↦ by simp [K_p, neg_eq_zero]
  have hKq_even : ∀ d : ℤ, K_q (-d) = K_q d := fun d ↦ by simp [K_q, neg_eq_zero]
  have hKp_sum : Summable fun j : ℕ ↦ |K_p j| :=
    summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun j hj ↦ by
      simp [K_p, Finset.mem_singleton.not.mp hj]
  have hKq_sum : Summable fun j : ℕ ↦ |K_q j| :=
    summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun j hj ↦ by
      simp [K_q, Finset.mem_singleton.not.mp hj]
  have hSp_eq (f : ℝ) : spectralDensity K_p f = 2 := by
    rw [spectralDensity_def, tsum_eq_single (0 : ℤ) (fun j hj ↦ by simp [K_p, hj])]
    simp [K_p]
  have hSq_eq (f : ℝ) : spectralDensity K_q f = 1 := by
    rw [spectralDensity_def, tsum_eq_single (0 : ℤ) (fun j hj ↦ by simp [K_q, hj])]
    simp [K_q]
  have hSp : ∀ f : ℝ, (2 : ℝ) ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ 2 :=
    fun f ↦ ⟨(hSp_eq f).ge, (hSp_eq f).le⟩
  have hSq : ∀ f : ℝ, (1 : ℝ) ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ 1 :=
    fun f ↦ ⟨(hSq_eq f).ge, (hSq_eq f).le⟩
  have hκ_eq (n : ℕ) (k : Fin n) :
      (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_whitenedCov (isSymm_toeplitzCov hKp_even n) (Λq := toeplitzCov K_q n))).eigenvalues
        k = 2 := by
    have hk := eigenvalues_whitenedCov_mem_Icc hKp_sum hKp_even hKq_sum hKq_even
      two_pos one_pos hSp hSq n k
    norm_num at hk; exact hk
  have hBn_eq (n : ℕ) : gaussianHypBn hKp_even K_q n = √(n : ℝ) := by
    rw [gaussianHypBn_def]
    simp [hκ_eq]
    norm_num
  refine ⟨K_p, K_q, hKp_even, 2, 2, 1, 1, δ, ε, hKp_sum, hKq_sum, hKq_even, two_pos, one_pos,
    hSp, hSq, ⟨0, by rw [hSp_eq, hSq_eq]; norm_num⟩, ?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hq := strictAnti_gaussianQ (by positivity : 0 < √(8 * (n : ℝ)))
    exact ⟨by positivity, mul_pos two_pos (gaussianQ_pos _), by linarith [gaussianQ_zero]⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [hBn_eq n, ← Real.sqrt_sq (by positivity : 0 ≤ √2 * δ n / √(n : ℝ)),
      show (√2 * δ n / √(n : ℝ)) ^ 2 = 8 * (n : ℝ) by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hp.le]
        field_simp; ring]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [hBn_eq n, show ε n / 2 = gaussianQ (√(8 * (n : ℝ))) by dsimp only [ε]; ring,
      gaussianQInv_gaussianQ, div_mul_eq_mul_div, ← Real.sqrt_mul hp.le,
      ← Real.sqrt_div (by positivity), show (n : ℝ) * (8 * (n : ℝ)) / 2 = (2 * (n : ℝ)) ^ 2 by
        ring,
      Real.sqrt_sq (by positivity)]
  · intro hgood
    refine not_eventually_gaussianQ_eight_mul_le_chiSquared (hgood.eventually.mono fun n hn ↦ ?_)
    have hΛp := posDef_toeplitzCov hKp_sum hKp_even two_pos hSp n
    have hΛq := posDef_toeplitzCov hKq_sum hKq_even one_pos hSq n
    rw [gaussianHypP_def, gaussianHypQ_def,
      measureReal_klTypicalSet_multivariateGaussian hΛp hΛq] at hn
    have hset : {y : Fin n → ℝ | |2⁻¹ * ∑ k : Fin n, ((Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_whitenedCov hΛp.isHermitian.isSymm (Λq := toeplitzCov K_q n))).eigenvalues k -
          1) * (y k ^ 2 - 1)| ≤ δ n} =
        (fun y : Fin n → ℝ ↦ ∑ k : Fin n, y k ^ 2) ⁻¹'
          Set.Icc ((n : ℝ) - 2 * (2 * (n : ℝ))) ((n : ℝ) + 2 * (2 * (n : ℝ))) := by
      ext y
      simp only [Set.mem_ofPred_eq, hκ_eq]
      have hsum : ∑ k : Fin n, (2 - 1 : ℝ) * (y k ^ 2 - 1) =
          (∑ k : Fin n, y k ^ 2) - (n : ℝ) := by
        rw [show (2 - 1 : ℝ) = 1 by norm_num]
        simp [Finset.sum_sub_distrib, Finset.sum_const]
      have h2inv : (0 : ℝ) < 2⁻¹ := by positivity
      rw [hsum, Set.mem_preimage, Set.mem_Icc, abs_mul, abs_of_pos h2inv,
        ← le_div_iff₀' h2inv, div_inv_eq_mul, abs_sub_le_iff]
      dsimp only [δ]
      constructor <;> rintro ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Icc,
      show (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (fun y : Fin n → ℝ ↦ ∑ k, y k ^ 2) =
        chiSquaredMeasure (n : ℝ) by
        simpa [Fintype.card_fin] using map_sum_sq_pi_gaussianReal (ι := Fin n) 1] at hn
    exact hn

private lemma exists_clt_sqrt_good {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    (hNe : ∃ f₀ : ℝ, spectralDensity K_p f₀ ≠ spectralDensity K_q f₀)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c : ℝ, 0 ≤ c ∧
      isKLGood (Real.exp 1) (gaussianHypP K_p) (gaussianHypQ K_q)
        (fun n ↦ c * √(n : ℝ)) (fun _ ↦ ε₀) := by
  let σ : ℝ := Real.sqrt (∫ f in (0 : ℝ)..1,
    (spectralDensity K_p f / spectralDensity K_q f - 1) ^ 2)
  have hσ_pos := spectralContrast_pos hKp_sum hKp_even hKq_sum hKq_even
    hmq (fun f ↦ (hSq f).1) hNe
  obtain ⟨y, hyq, hy0⟩ := (((tendsto_order.mp tendsto_gaussianQ_atTop).2 (ε₀ / 2)
    (half_pos hε₀)).and (eventually_ge_atTop (0 : ℝ))).exists
  let c : ℝ := y * σ / √2
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg hy0 hσ_pos.le) (Real.sqrt_nonneg 2)
  refine ⟨c, hc0, isKLGood_gaussianHyp_sqrt_of_lt hKp_sum hKp_even hKq_sum hKq_even
    hmp hmq hSp hSq hNe hc0 (by
      have harg : √2 * c / σ = y := by
        have hσ_ne : σ ≠ 0 := hσ_pos.ne'
        dsimp only [c]; field_simp [hσ_ne, (Real.sqrt_pos.mpr two_pos).ne']
      change 2 * gaussianQ (√2 * c / σ) < ε₀
      rw [harg]; linarith)⟩

/-- Any tolerance `δ n` with `δ n / √n → ∞` is `(fun _ ↦ ε₀)`-good for every `ε₀ > 0`
whenever `S_p ≠ S_q`. -/
theorem isKLGood_gaussianHyp_of_tendsto_div_sqrt {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    (hNe : ∃ f₀ : ℝ, spectralDensity K_p f₀ ≠ spectralDensity K_q f₀)
    {δ : ℕ → ℝ} (hδ : Tendsto (fun n : ℕ ↦ δ n / √(n : ℝ)) atTop atTop)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    isKLGood (Real.exp 1) (gaussianHypP K_p) (gaussianHypQ K_q) δ (fun _ ↦ ε₀) := by
  obtain ⟨c, _, hgood_c⟩ := exists_clt_sqrt_good hKp_sum hKp_even hKq_sum hKq_even
    hmp hmq hSp hSq hNe hε₀
  have (n : ℕ) : IsProbabilityMeasure (gaussianHypP K_p n) :=
    isProbabilityMeasure_gaussianHypP K_p n
  refine hgood_c.mono_eventually ?_ (.of_forall fun _ ↦ le_rfl)
  filter_upwards [(tendsto_atTop.mp hδ) c, eventually_ge_atTop 1] with n hn_div hn
  exact (le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mp hn_div

/-- `Theorem Gaussian-Gaussian` in the distinct-spectra case `S_p ≠ S_q` (`L1172–1177`), for all
`τ ∈ (0, 1)`. -/
theorem gaussian_gaussian_exponent_limit_of_ne {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    (hNe : ∃ f₀ : ℝ, spectralDensity K_p f₀ ≠ spectralDensity K_q f₀)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (-Real.log (optTypeTwoError (gaussianHypP K_p n) (gaussianHypQ K_q n) τ)))
      atTop (𝓝 (gaussianChernoffSteinRate K_p K_q)) := by
  let p := gaussianHypP K_p
  let q := gaussianHypQ K_q
  have (n : ℕ) : IsProbabilityMeasure (p n) := isProbabilityMeasure_gaussianHypP K_p n
  have (n : ℕ) : IsProbabilityMeasure (q n) := isProbabilityMeasure_gaussianHypQ K_q n
  let C_s : ℝ := gaussianChernoffSteinRate K_p K_q
  have hCs_pos : 0 < C_s := gaussianChernoffSteinRate_pos_of_ne hKp_sum hKp_even hKq_sum hKq_even
    hmp hmq (fun f ↦ (hSp f).1) (fun f ↦ (hSq f).1) hNe
  have hkl_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * klDivBase (Real.exp 1) (p n) (q n))
      atTop (𝓝 C_s) := by
    simp only [p, q, C_s, gaussianHypP_def, gaussianHypQ_def, gaussianChernoffSteinRate_def,
      klDivBase_exp_one]
    exact tendsto_inv_mul_klDiv_toeplitz_toeplitz
      hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq
  have hkl_ne_top : ∀ᶠ n in atTop, klDiv (p n) (q n) ≠ ∞ :=
    Eventually.of_forall fun n ↦ klDiv_multivariateGaussian_ne_top
      (posDef_toeplitzCov hKp_sum hKp_even hmp hSp n)
      (posDef_toeplitzCov hKq_sum hKq_even hmq hSq n)
  have hD_top : Tendsto (fun n : ℕ ↦ klDivBase (Real.exp 1) (p n) (q n)) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M
    filter_upwards [(tendsto_order.mp hkl_lim).1 (C_s / 2) (half_lt_self hCs_pos),
      (tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ))) (max (M / (C_s / 2)) 1)]
      with n hkl_gt hn_ge
    have hnp : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hn_ge)
    have hM_le : M ≤ (n : ℝ) * (C_s / 2) :=
      (div_le_iff₀ (half_pos hCs_pos)).mp (le_trans (le_max_left _ _) hn_ge)
    have hD_eq : klDivBase (Real.exp 1) (p n) (q n) =
        (n : ℝ) * ((n : ℝ)⁻¹ * klDivBase (Real.exp 1) (p n) (q n)) := by
      field_simp [hnp.ne']
    rw [hD_eq]
    exact hM_le.trans (mul_le_mul_of_nonneg_left hkl_gt.le hnp.le)
  have hgood_any : ∀ ξ > 0, ∀ ε₀ > 0, ∃ δ : ℕ → ℝ,
      isKLGood (Real.exp 1) p q δ (fun _ ↦ ε₀) ∧
        ∀ᶠ n in atTop, δ n < ξ * klDivBase (Real.exp 1) (p n) (q n) := by
    intro ξ hξ ε₀ hε₀
    obtain ⟨c, _, hgood_c⟩ := exists_clt_sqrt_good hKp_sum hKp_even hKq_sum hKq_even
      hmp hmq hSp hSq hNe hε₀
    refine ⟨fun n ↦ c * √(n : ℝ), hgood_c, ?_⟩
    · have hratio : Tendsto (fun n : ℕ ↦ c * √(n : ℝ) / klDivBase (Real.exp 1) (p n) (q n))
          atTop (𝓝 0) := by
        have hsqrt_inv : Tendsto (fun n : ℕ ↦ c / √(n : ℝ)) atTop (𝓝 0) := by
          simp_rw [div_eq_mul_inv]
          simpa using (tendsto_inv_atTop_zero.comp
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul c
        have hdiv := hsqrt_inv.div hkl_lim hCs_pos.ne'
        rw [zero_div] at hdiv
        refine hdiv.congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ ?_
        have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnp.le
        dsimp only [Pi.div_apply]
        calc (c / √(n : ℝ)) / ((n : ℝ)⁻¹ * klDivBase (Real.exp 1) (p n) (q n))
            = c * (n : ℝ) / (√(n : ℝ) * klDivBase (Real.exp 1) (p n) (q n)) := by
              field_simp [hnp.ne', (Real.sqrt_pos.mpr hnp).ne']
          _ = c * (√(n : ℝ) * √(n : ℝ)) / (√(n : ℝ) * klDivBase (Real.exp 1) (p n) (q n)) := by
              rw [hsq]
          _ = c * √(n : ℝ) / klDivBase (Real.exp 1) (p n) (q n) := by
              field_simp [(Real.sqrt_pos.mpr hnp).ne']
      filter_upwards [(tendsto_order.mp hratio).2 ξ hξ,
        (tendsto_atTop.mp hD_top) 1] with n hlt hD1
      exact (div_lt_iff₀ (lt_of_lt_of_le zero_lt_one hD1)).mp hlt
  have hgcsl := generalized_chernoff_stein_of_Ioo (Real.one_lt_exp_iff.mpr zero_lt_one)
    hτ0 hτ1 hkl_ne_top hD_top hgood_any
  have hratio : Tendsto (fun n : ℕ ↦
      -Real.log (optTypeTwoError (p n) (q n) τ) / klDivBase (Real.exp 1) (p n) (q n))
      atTop (𝓝 1) := by
    have hadd := hgcsl.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at hadd
    refine hadd.congr' <| (tendsto_atTop.mp hD_top) 1 |>.mono fun n hn ↦ ?_
    have hD_ne : klDivBase (Real.exp 1) (p n) (q n) ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one hn).ne'
    simp only [Real.logb, Real.log_exp, div_one]
    field_simp [hD_ne]; ring
  have hprod := hratio.mul hkl_lim
  rw [one_mul] at hprod
  refine hprod.congr' <| (tendsto_atTop.mp hD_top) 1 |>.mono fun n hn ↦ ?_
  have hD_ne : klDivBase (Real.exp 1) (p n) (q n) ≠ 0 := (lt_of_lt_of_le zero_lt_one hn).ne'
  dsimp only
  field_simp [hD_ne]; rfl

end DistinctSpectraCLT

/-! ### 4. Main Theorems (`Theorem Gaussian-Gaussian`) and Corollaries -/
section MainTheorem

/-- **Theorem (`Gaussian-Gaussian`, Part 1):** normalized KL divergence convergence
`n⁻¹ * D(p_n ‖ q_n) → C_s`. -/
theorem gaussian_gaussian_kl_limit {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (klDiv (gaussianHypP K_p n) (gaussianHypQ K_q n)).toReal)
      atTop (𝓝 (gaussianChernoffSteinRate K_p K_q)) :=
  tendsto_inv_mul_klDiv_toeplitz_toeplitz hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq

/-- **Theorem (`Gaussian-Gaussian`, Part 2, limit form):** unconditionally across `S_p = S_q` and
`S_p ≠ S_q`, `n⁻¹ * (-log β_τ^[n]) → C_s` for `τ ∈ (0, 1)`. -/
theorem gaussian_gaussian_exponent_limit {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (-Real.log (optTypeTwoError (gaussianHypP K_p n) (gaussianHypQ K_q n) τ)))
      atTop (𝓝 (gaussianChernoffSteinRate K_p K_q)) := by
  by_cases hEq : ∀ f : ℝ, spectralDensity K_p f = spectralDensity K_q f
  · exact gaussian_gaussian_exponent_limit_of_eq hKp_sum hKp_even hKq_sum hKq_even hmp hSp hEq
      hτ0 hτ1
  · exact gaussian_gaussian_exponent_limit_of_ne hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq
      (not_forall.mp hEq) hτ0 hτ1

/-- **Theorem (`Gaussian-Gaussian`, Part 2, little-o form):** `-log β_τ^[n] - C_s * n = o(n)`. -/
theorem gaussian_gaussian_isLittleO {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (fun n : ℕ ↦ -Real.log (optTypeTwoError (gaussianHypP K_p n) (gaussianHypQ K_q n) τ) -
        gaussianChernoffSteinRate K_p K_q * (n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
  have hlim := (gaussian_gaussian_exponent_limit hKp_sum hKp_even hKq_sum hKq_even
    hmp hmq hSp hSq hτ0 hτ1).sub (tendsto_const_nhds (x := gaussianChernoffSteinRate K_p K_q))
  rw [sub_self] at hlim
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim c hc),
    eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [Real.dist_eq, sub_zero, show (n : ℝ)⁻¹ *
      (-Real.log (optTypeTwoError (gaussianHypP K_p n) (gaussianHypQ K_q n) τ)) -
      gaussianChernoffSteinRate K_p K_q =
      (-Real.log (optTypeTwoError (gaussianHypP K_p n) (gaussianHypQ K_q n) τ) -
        gaussianChernoffSteinRate K_p K_q * (n : ℝ)) / (n : ℝ) by field_simp [hnpos.ne'],
    abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos] at hn
  simpa [Real.norm_eq_abs, abs_of_pos hnpos] using hn.le

/-- **Theorem (`Gaussian-Gaussian`, `L1029–1055`):** for two zero-mean stationary Gaussian
processes with even, absolutely summable autocovariances `K_p, K_q` and spectra bounded between
positive constants, and `0 < τ < 1 / 2`:
1. `n⁻¹ D(p_n ‖ q_n) → C_s`, and
2. `-log β_τ^[n] = C_s n + o(n)` (and `n⁻¹ (-log β_τ^[n]) → C_s`). -/
theorem theorem_gaussian_gaussian {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (klDiv (gaussianHypP K_p n) (gaussianHypQ K_q n)).toReal)
      atTop (𝓝 (gaussianChernoffSteinRate K_p K_q)) ∧
    ((fun n : ℕ ↦ -Real.log (optTypeTwoError (gaussianHypP K_p n) (gaussianHypQ K_q n) τ) -
        gaussianChernoffSteinRate K_p K_q * (n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (-Real.log (optTypeTwoError (gaussianHypP K_p n) (gaussianHypQ K_q n) τ)))
      atTop (𝓝 (gaussianChernoffSteinRate K_p K_q)) :=
  have hτ_lt1 : τ < 1 := by linarith
  ⟨gaussian_gaussian_kl_limit hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq,
    gaussian_gaussian_isLittleO hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq hτ0 hτ_lt1,
    gaussian_gaussian_exponent_limit hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq hτ0 hτ_lt1⟩

/-- For any logarithm base `b > 1`, base-`b` corollary of `Theorem Gaussian-Gaussian` scaling
both limits by `(Real.log b)⁻¹` with nonnegative asymptotic rate. -/
theorem theorem_gaussian_gaussian_logb {b : ℝ} (hb : 1 < b) {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        klDivBase b (gaussianHypP K_p n) (gaussianHypQ K_q n))
      atTop (𝓝 (gaussianChernoffSteinRate K_p K_q / Real.log b)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (-Real.logb b (optTypeTwoError (gaussianHypP K_p n) (gaussianHypQ K_q n) τ)))
      atTop (𝓝 (gaussianChernoffSteinRate K_p K_q / Real.log b)) ∧
    0 ≤ gaussianChernoffSteinRate K_p K_q / Real.log b := by
  have h := theorem_gaussian_gaussian hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq hτ0 hτ1
  have hCs_nonneg : 0 ≤ gaussianChernoffSteinRate K_p K_q :=
    ge_of_tendsto h.1 (Eventually.of_forall fun n ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ENNReal.toReal_nonneg)
  refine ⟨?_, ?_, div_nonneg hCs_nonneg (Real.log_pos hb).le⟩
  · simpa only [klDivBase_def, ← mul_div_assoc] using h.1.div_const (Real.log b)
  · exact (h.2.2.div_const (Real.log b)).congr fun n ↦ by rw [Real.logb]; ring

/-- Positive-spectrum corollary (`L810–812`): if `K_p, K_q` are even and absolutely summable and
their spectra are everywhere strictly positive (equivalently positive on `[0, 1]`), then
compactness supplies positive uniform lower and upper bounds, so `Theorem Gaussian-Gaussian`
applies directly. -/
theorem theorem_gaussian_gaussian_of_pos_spectralDensity {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    (hSp_pos : ∀ f : ℝ, 0 < spectralDensity K_p f)
    (hSq_pos : ∀ f : ℝ, 0 < spectralDensity K_q f)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (klDiv (gaussianHypP K_p n) (gaussianHypQ K_q n)).toReal)
      atTop (𝓝 (gaussianChernoffSteinRate K_p K_q)) ∧
    ((fun n : ℕ ↦ -Real.log (optTypeTwoError (gaussianHypP K_p n) (gaussianHypQ K_q n) τ) -
        gaussianChernoffSteinRate K_p K_q * (n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (-Real.log (optTypeTwoError (gaussianHypP K_p n) (gaussianHypQ K_q n) τ)))
      atTop (𝓝 (gaussianChernoffSteinRate K_p K_q)) := by
  obtain ⟨m_p, M_p, hmp, hSp⟩ := spectralDensity_bounds_of_pos hKp_sum hKp_even hSp_pos
  obtain ⟨m_q, M_q, hmq, hSq⟩ := spectralDensity_bounds_of_pos hKq_sum hKq_even hSq_pos
  exact theorem_gaussian_gaussian hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq hτ0 hτ1

/-- Stationary-process bridge (`L806–822`): `Theorem Gaussian-Gaussian` expressed directly for
two weakly stationary processes `X_p, X_q : ℤ → Ω → ℝ` via their autocovariance functions. -/
theorem theorem_gaussian_gaussian_stationary
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X_p X_q : ℤ → Ω → ℝ}
    (hXp : IsWeaklyStationary X_p μ) (hXq : IsWeaklyStationary X_q μ)
    (hsum_p : Summable fun j : ℕ ↦ |autocovariance X_p μ j|)
    (hsum_q : Summable fun j : ℕ ↦ |autocovariance X_q μ j|)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity (autocovariance X_p μ) f ∧
      spectralDensity (autocovariance X_p μ) f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity (autocovariance X_q μ) f ∧
      spectralDensity (autocovariance X_q μ) f ≤ M_q)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (klDiv (gaussianHypP (autocovariance X_p μ) n)
          (gaussianHypQ (autocovariance X_q μ) n)).toReal)
      atTop (𝓝 (gaussianChernoffSteinRate (autocovariance X_p μ) (autocovariance X_q μ))) ∧
    ((fun n : ℕ ↦ -Real.log (optTypeTwoError (gaussianHypP (autocovariance X_p μ) n)
        (gaussianHypQ (autocovariance X_q μ) n) τ) -
        gaussianChernoffSteinRate (autocovariance X_p μ) (autocovariance X_q μ) * (n : ℝ))
      =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (-Real.log (optTypeTwoError (gaussianHypP (autocovariance X_p μ) n)
          (gaussianHypQ (autocovariance X_q μ) n) τ)))
      atTop (𝓝 (gaussianChernoffSteinRate (autocovariance X_p μ) (autocovariance X_q μ))) :=
  theorem_gaussian_gaussian hsum_p hXp.autocovariance_neg hsum_q hXq.autocovariance_neg
    hmp hmq hSp hSq hτ0 hτ1

end MainTheorem

end Papers.arxiv_2501_12066
end

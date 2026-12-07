module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhao Zhang, Zhihan Zhu, Yong Xia,
   "SPP-SBL: Space-Power Prior Sparse Bayesian Learning for Block Sparse Recovery",
   arXiv:2505.08518 (v2), https://arxiv.org/abs/2505.08518, DOI:
   https://doi.org/10.1109/TSP.2026.3671631. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2505_08518.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance Transformation Framework and Space-Power Prior (Sections II and III.A)

Formalization of the diagonal multivariate Gaussian density factorization, the four classical
pattern-coupled sparse Bayesian learning priors (PC-SBL, A-EBSBL, Non-Uniform Burst-Sparsity,
and RCS-SBL) within the unified variance transformation framework, symmetry/asymmetry and
positive-definiteness/invertibility analysis of tridiagonal coupling matrices (Remark 1), and
the Space-Power Prior (SPP) factorization, special cases (Remark 2), and `\eqref{spp3}`
proportionality and normalization-constant analysis.

## Main declarations
* `Papers.arxiv_2505_08518.multivariateGaussianPDFReal_diagonal`: factorization of a diagonal
  multivariate Gaussian density into univariate Gaussian densities.
* `Papers.arxiv_2505_08518.couplingMatrixPC_mulVec`, `pcSbl_pdf_eq_prod`,
  `pcSbl_precisionTransformedPrior_eq_withDensity`: PC-SBL (Example 1).
* `Papers.arxiv_2505_08518.aebsbl_var_eq`, `aebsbl_pdf_eq_prod`,
  `aebsbl_varianceTransformedPrior_eq_withDensity`: A-EBSBL (Example 2).
* `Papers.arxiv_2505_08518.nubs_factor_eq_gaussianPDFReal`, `couplingMatrixNUBS_mulVec`,
  `nubs_pdf_eq_prod`, `nubs_precisionTransformedPrior_eq_withDensity`:
  Non-Uniform Burst-Sparsity (Example 3).
* `Papers.arxiv_2505_08518.rcs_factor_eq_gaussianPDFReal`, `couplingMatrixRCS_mulVec`,
  `rcs_pdf_eq_prod`, `rcs_precisionTransformedPrior_eq_withDensity`: RCS-SBL (Example 4).
* `Papers.arxiv_2505_08518.exists_couplingMatrixNUBS_not_isSymm`,
  `exists_couplingMatrixRCS_not_isSymm`, `couplingMatrixPC_eq_tridiagonalMatrix`,
  `couplingMatrixSPP_eq_tridiagonalMatrix`,
  `couplingMatrixSPP_isStrictlyRowDiagDominant_of_diagDom`, `couplingMatrixSPP_posDef_of_diagDom`,
  `couplingMatrixSPP_posDef_of_abs_lt_half`, `exists_couplingMatrixSPP_singular`:
  graph asymmetry, tridiagonal presentation, and diagonal-dominance positive definiteness
  (Section II.C, Remark 1).
* `Papers.arxiv_2505_08518.sppPriorPDFReal_eq_prod`, `sppPriorMeasure_eq_withDensity`,
  `sppPriorMeasure_zero_eq_standardSBL`, `sppPriorPDFReal_zero_eq_prod`,
  `sppPriorMeasure_const_eq_pcSBL`, `spp_power_product_proportional`,
  `erratum_spp3_not_eq`: Space-Power Prior (Section III.A, Remark 2, `\eqref{spp3}`).

## Source correspondence
* `SPP_SBL.tex` (`arXiv:2505.08518v2`):
  Section II.A–II.B (L156–347, Examples 1–4), Section II.C (L351–389, Remark 1, Fig. 2),
  Section III.A (L396–419, `\eqref{spp1}`–`\eqref{prior_x}`, Remark 2).

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_08518

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability Real
open scoped RealInnerProductSpace

/-! ### Diagonal Multivariate Gaussian PDF Factorization -/

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- The Lebesgue density of a multivariate Gaussian with positive diagonal covariance
factorizes as the product of coordinatewise univariate Gaussian densities. -/
theorem multivariateGaussianPDFReal_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m (Matrix.diagonal d) x =
      ∏ i : ι, gaussianPDFReal (m i) ⟨d i, (hd i).le⟩ (x i) := by
  rw [multivariateGaussianPDFReal_def]
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (vecInv d) :=
    inv_diagonal_eq_diagonal_vecInv (fun i ↦ (hd i).ne')
  have hinner :
      ⟪x - m, (Matrix.diagonal d)⁻¹.toEuclideanLin (x - m)⟫ =
        ∑ i : ι, (x i - m i) ^ 2 / d i := by
    rw [hinv, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heval :
        ((Matrix.diagonal (vecInv d)).toEuclideanLin (x - m)).ofLp i =
          (d i)⁻¹ * (x.ofLp i - m.ofLp i) := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      simp [Matrix.toLin_apply, Matrix.mulVec_diagonal, vecInv_apply, Pi.single_apply]
    rw [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, heval]
    ring
  have hexp :
      Real.exp (-⟪x - m, (Matrix.diagonal d)⁻¹.toEuclideanLin (x - m)⟫ / 2) =
        ∏ i : ι, Real.exp (-(x i - m i) ^ 2 / (2 * d i)) := by
    rw [hinner, ← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have htwo_pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hpref_each : ∀ i : ι,
      (√(2 * π * d i))⁻¹ = (2 * π) ^ (-(1 : ℝ) / 2) * (d i) ^ (-(1 : ℝ) / 2) := by
    intro i
    have hdi : 0 < d i := hd i
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
      Real.mul_rpow htwo_pi_pos.le hdi.le]
    have hneg : -(1 / 2 : ℝ) = -(1 : ℝ) / 2 := by ring
    rw [hneg]
  have hpref :
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (Matrix.diagonal d).det ^ (-(1 : ℝ) / 2) =
        ∏ i : ι, (√(2 * π * d i))⁻¹ := by
    simp_rw [hpref_each]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← Real.rpow_natCast, ← Real.rpow_mul htwo_pi_pos.le,
      Matrix.det_diagonal,
      finset_prod_rpow_of_nonneg Finset.univ d (fun i _ ↦ (hd i).le)]
    congr 2
    ring
  have hrhs :
      ∏ i : ι, gaussianPDFReal (m i) ⟨d i, (hd i).le⟩ (x i) =
        (∏ i : ι, (√(2 * π * d i))⁻¹) *
          ∏ i : ι, Real.exp (-(x i - m i) ^ 2 / (2 * d i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact congr_fun (gaussianPDFReal_def (m i) (⟨d i, (hd i).le⟩ : NNReal)) (x i)
  rw [hrhs, ← hpref, ← hexp]

/-! ### Section II.A–II.B: Classical Pattern-Coupled Priors (Examples 1–4) -/

/-- Row action of the PC-SBL / A-EBSBL uniform tridiagonal coupling matrix `T₁`. -/
theorem couplingMatrixPC_mulVec (n : ℕ) (β : ℝ) (α : Fin n → ℝ) (i : Fin n) :
    (couplingMatrixPC n β *ᵥ α) i =
      α i + β * leftNeighbor α i + β * rightNeighbor α i := by
  rw [← couplingMatrixSPP_const n β, couplingMatrixSPP_mulVec, sppPrecision_def]
  have hL : leftCoupling (fun _ : Fin (n - 1) ↦ β) i * leftNeighbor α i =
      β * leftNeighbor α i := by
    rw [leftCoupling_def, leftNeighbor_def]
    split_ifs <;> simp
  have hR : rightCoupling (fun _ : Fin (n - 1) ↦ β) i * rightNeighbor α i =
      β * rightNeighbor α i := by
    rw [rightCoupling_def, rightNeighbor_def]
    split_ifs <;> simp
  rw [hL, hR]

/-- Example 1 (PC-SBL, `\eqref{PC-SBL}`): density factorization of
`N(0, diag(inv(T₁ α)))`. -/
theorem pcSbl_pdf_eq_prod {n : ℕ} (β : ℝ) (α : Fin n → ℝ)
    (hpos : ∀ i, 0 < (couplingMatrixPC n β *ᵥ α) i) (x : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussianPDFReal 0 (Matrix.diagonal (vecInv (couplingMatrixPC n β *ᵥ α))) x =
      ∏ i : Fin n, gaussianPDFReal 0
        ⟨(α i + β * leftNeighbor α i + β * rightNeighbor α i)⁻¹,
          (inv_pos.mpr (by rw [← couplingMatrixPC_mulVec]; exact hpos i)).le⟩ (x i) := by
  rw [multivariateGaussianPDFReal_diagonal 0 _ (vecInv_pos hpos)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hv :
      (⟨vecInv (couplingMatrixPC n β *ᵥ α) i, (vecInv_pos hpos i).le⟩ : NNReal) =
        ⟨(α i + β * leftNeighbor α i + β * rightNeighbor α i)⁻¹,
          (inv_pos.mpr (by rw [← couplingMatrixPC_mulVec]; exact hpos i)).le⟩ := by
    ext
    simp [vecInv_apply, couplingMatrixPC_mulVec]
  rw [hv]
  rfl

/-- Example 1 (PC-SBL, `\eqref{PC-SBL}`): the precision-transformed prior measure
`precisionTransformedPrior (couplingMatrixPC n β) α` has Lebesgue density equal to the product
of univariate PC-SBL Gaussian densities. -/
theorem pcSbl_precisionTransformedPrior_eq_withDensity {n : ℕ} (β : ℝ) (α : Fin n → ℝ)
    (hpos : ∀ i, 0 < (couplingMatrixPC n β *ᵥ α) i) :
    precisionTransformedPrior (couplingMatrixPC n β) α =
      volume.withDensity fun x ↦ ENNReal.ofReal
        (∏ i : Fin n, gaussianPDFReal 0
          ⟨(α i + β * leftNeighbor α i + β * rightNeighbor α i)⁻¹,
            (inv_pos.mpr (by rw [← couplingMatrixPC_mulVec]; exact hpos i)).le⟩ (x i)) := by
  rw [precisionTransformedPrior_def,
    multivariateGaussian_eq_withDensity (Matrix.PosDef.diagonal (vecInv_pos hpos)) 0]
  congr 1
  ext x
  rw [multivariateGaussianPDF_def]
  dsimp only
  rw [pcSbl_pdf_eq_prod β α hpos x]

/-- Coordinatewise variance formula `(T₁ inv(α))_i` for A-EBSBL (`\eqref{AEBSBL}`). -/
theorem aebsbl_var_eq (n : ℕ) (β : ℝ) (α : Fin n → ℝ) (i : Fin n) :
    (couplingMatrixPC n β *ᵥ vecInv α) i =
      (α i)⁻¹ + β * leftNeighbor (vecInv α) i + β * rightNeighbor (vecInv α) i := by
  rw [couplingMatrixPC_mulVec, vecInv_apply]

/-- Example 2 (A-EBSBL, `\eqref{AEBSBL}`): density factorization of
`N(0, diag(T₁ inv(α)))`. -/
theorem aebsbl_pdf_eq_prod {n : ℕ} (β : ℝ) (α : Fin n → ℝ)
    (hpos : ∀ i, 0 < (couplingMatrixPC n β *ᵥ vecInv α) i)
    (x : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussianPDFReal 0 (Matrix.diagonal (couplingMatrixPC n β *ᵥ vecInv α)) x =
      ∏ i : Fin n, gaussianPDFReal 0
        ⟨(α i)⁻¹ + β * leftNeighbor (vecInv α) i + β * rightNeighbor (vecInv α) i,
          by rw [← aebsbl_var_eq]; exact (hpos i).le⟩ (x i) := by
  rw [multivariateGaussianPDFReal_diagonal 0 _ hpos]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hv :
      (⟨(couplingMatrixPC n β *ᵥ vecInv α) i, (hpos i).le⟩ : NNReal) =
        ⟨(α i)⁻¹ + β * leftNeighbor (vecInv α) i + β * rightNeighbor (vecInv α) i,
          by rw [← aebsbl_var_eq]; exact (hpos i).le⟩ := by
    ext
    exact aebsbl_var_eq n β α i
  rw [hv]
  rfl

/-- Example 2 (A-EBSBL, `\eqref{AEBSBL}`): the variance-transformed prior measure
`varianceTransformedPrior (couplingMatrixPC n β) α` has Lebesgue density equal to the product
of univariate A-EBSBL Gaussian densities. -/
theorem aebsbl_varianceTransformedPrior_eq_withDensity {n : ℕ} (β : ℝ) (α : Fin n → ℝ)
    (hpos : ∀ i, 0 < (couplingMatrixPC n β *ᵥ vecInv α) i) :
    varianceTransformedPrior (couplingMatrixPC n β) α =
      volume.withDensity fun x ↦ ENNReal.ofReal
        (∏ i : Fin n, gaussianPDFReal 0
          ⟨(α i)⁻¹ + β * leftNeighbor (vecInv α) i + β * rightNeighbor (vecInv α) i,
            by rw [← aebsbl_var_eq]; exact (hpos i).le⟩ (x i)) := by
  rw [varianceTransformedPrior_def,
    multivariateGaussian_eq_withDensity (Matrix.PosDef.diagonal hpos) 0]
  congr 1
  ext x
  rw [multivariateGaussianPDF_def]
  dsimp only
  rw [aebsbl_pdf_eq_prod β α hpos x]

/-- Exact identity for the Non-Uniform Burst-Sparsity factor (`\eqref{non-uniform}` to
`\eqref{Non-uniform}`): when `z ∈ {0, 1}³` sums to `1`, the product of powered Gaussian
densities equals the Gaussian density with linearly combined precision. -/
theorem nubs_factor_eq_gaussianPDFReal {z₁ z₂ z₃ αL αC αR : ℝ} (xi : ℝ)
    (hz : (z₁ = 0 ∨ z₁ = 1) ∧ (z₂ = 0 ∨ z₂ = 1) ∧ (z₃ = 0 ∨ z₃ = 1))
    (hsum : z₁ + z₂ + z₃ = 1) (hαL : 0 < αL) (hαC : 0 < αC) (hαR : 0 < αR) :
    (gaussianPDFReal 0 ⟨αL⁻¹, (inv_pos.mpr hαL).le⟩ xi) ^ z₁ *
      (gaussianPDFReal 0 ⟨αC⁻¹, (inv_pos.mpr hαC).le⟩ xi) ^ z₂ *
      (gaussianPDFReal 0 ⟨αR⁻¹, (inv_pos.mpr hαR).le⟩ xi) ^ z₃ =
      gaussianPDFReal 0
        ⟨(z₁ * αL + z₂ * αC + z₃ * αR)⁻¹,
          (inv_pos.mpr (by
            rcases hz with ⟨hz1 | hz1, hz2 | hz2, hz3 | hz3⟩ <;> subst hz1 hz2 hz3 <;>
              linarith)).le⟩ xi := by
  rcases hz with ⟨hz1 | hz1, hz2 | hz2, hz3 | hz3⟩ <;> subst hz1 hz2 hz3
  · linarith
  · simp
  · simp
  · linarith
  · simp
  · linarith
  · linarith
  · linarith

/-- Row action of the Non-Uniform Burst-Sparsity directed coupling matrix `T₂`. -/
theorem couplingMatrixNUBS_mulVec (n : ℕ) (z : Fin n → Fin 3 → ℝ) (α : Fin n → ℝ)
    (i : Fin n) :
    (couplingMatrixNUBS n z *ᵥ α) i =
      z i 0 * leftNeighbor α i + z i 1 * α i + z i 2 * rightNeighbor α i := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin n, couplingMatrixNUBS n z i j * α j =
      (if h : 0 < i.val then
        if j = ⟨i.val - 1, by omega⟩ then z i 0 * α ⟨i.val - 1, by omega⟩ else 0 else 0) +
      (if j = i then z i 1 * α i else 0) +
      (if h : i.val + 1 < n then
        if j = ⟨i.val + 1, h⟩ then z i 2 * α ⟨i.val + 1, h⟩ else 0 else 0) := by
    intro j
    rw [couplingMatrixNUBS_apply]
    have hdiag : (if j = i then z i 1 * α i else 0) = if i = j then z i 1 * α j else 0 := by
      by_cases h : i = j <;> simp [h, eq_comm]
    have hleft_eq :
        (if h : 0 < i.val then
          if j = ⟨i.val - 1, by omega⟩ then z i 0 * α ⟨i.val - 1, by omega⟩ else 0 else 0) =
          if j.val + 1 = i.val then z i 0 * α j else 0 := by
      split_ifs with h1 h2 h3 h3
      · subst h2; rfl
      · subst h2; dsimp at h3; omega
      · exact absurd (Fin.ext (show j.val = i.val - 1 by omega)) h2
      · rfl
      · omega
      · rfl
    have hright_eq :
        (if h : i.val + 1 < n then
          if j = ⟨i.val + 1, h⟩ then z i 2 * α ⟨i.val + 1, h⟩ else 0 else 0) =
          if i.val + 1 = j.val then z i 2 * α j else 0 := by
      split_ifs with h1 h2 h3 h3
      · subst h2; rfl
      · subst h2; dsimp at h3; omega
      · exact absurd (Fin.ext (show j.val = i.val + 1 by omega)) h2
      · rfl
      · omega
      · rfl
    rw [hdiag, hleft_eq, hright_eq]
    by_cases h1 : i = j
    · subst h1; simp
    · by_cases h2 : j.val + 1 = i.val
      · have h3 : ¬ (i.val + 1 = j.val) := by omega
        simp [h1, h2, h3]
      · by_cases h3 : i.val + 1 = j.val
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  simp_rw [hterm, Finset.sum_add_distrib]
  have s1 :
      ∑ j : Fin n, (if h : 0 < i.val then
        if j = ⟨i.val - 1, by omega⟩ then z i 0 * α ⟨i.val - 1, by omega⟩ else 0 else 0) =
        z i 0 * leftNeighbor α i := by
    by_cases h : 0 < i.val <;> simp [h, leftNeighbor_def]
  have s2 : ∑ j : Fin n, (if j = i then z i 1 * α i else 0) = z i 1 * α i := by simp
  have s3 :
      ∑ j : Fin n, (if h : i.val + 1 < n then
        if j = ⟨i.val + 1, h⟩ then z i 2 * α ⟨i.val + 1, h⟩ else 0 else 0) =
        z i 2 * rightNeighbor α i := by
    by_cases h : i.val + 1 < n <;> simp [h, rightNeighbor_def]
  rw [s1, s2, s3]

/-- Example 3 (Non-Uniform Burst-Sparsity, `\eqref{Non-uniform}`): density factorization of
`N(0, diag(inv(T₂ α)))`. -/
theorem nubs_pdf_eq_prod {n : ℕ} (z : Fin n → Fin 3 → ℝ) (α : Fin n → ℝ)
    (hpos : ∀ i, 0 < (couplingMatrixNUBS n z *ᵥ α) i) (x : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussianPDFReal 0 (Matrix.diagonal (vecInv (couplingMatrixNUBS n z *ᵥ α))) x =
      ∏ i : Fin n, gaussianPDFReal 0
        ⟨(z i 0 * leftNeighbor α i + z i 1 * α i + z i 2 * rightNeighbor α i)⁻¹,
          (inv_pos.mpr (by rw [← couplingMatrixNUBS_mulVec]; exact hpos i)).le⟩ (x i) := by
  rw [multivariateGaussianPDFReal_diagonal 0 _ (vecInv_pos hpos)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hv :
      (⟨vecInv (couplingMatrixNUBS n z *ᵥ α) i, (vecInv_pos hpos i).le⟩ : NNReal) =
        ⟨(z i 0 * leftNeighbor α i + z i 1 * α i + z i 2 * rightNeighbor α i)⁻¹,
          (inv_pos.mpr (by rw [← couplingMatrixNUBS_mulVec]; exact hpos i)).le⟩ := by
    ext
    simp [vecInv_apply, couplingMatrixNUBS_mulVec]
  rw [hv]
  rfl

/-- Example 3 (Non-Uniform Burst-Sparsity, `\eqref{Non-uniform}`): the precision-transformed
prior measure `precisionTransformedPrior (couplingMatrixNUBS n z) α` has Lebesgue density equal
to the product of univariate NUBS Gaussian densities. -/
theorem nubs_precisionTransformedPrior_eq_withDensity {n : ℕ} (z : Fin n → Fin 3 → ℝ)
    (α : Fin n → ℝ) (hpos : ∀ i, 0 < (couplingMatrixNUBS n z *ᵥ α) i) :
    precisionTransformedPrior (couplingMatrixNUBS n z) α =
      volume.withDensity fun x ↦ ENNReal.ofReal
        (∏ i : Fin n, gaussianPDFReal 0
          ⟨(z i 0 * leftNeighbor α i + z i 1 * α i + z i 2 * rightNeighbor α i)⁻¹,
            (inv_pos.mpr (by rw [← couplingMatrixNUBS_mulVec]; exact hpos i)).le⟩ (x i)) := by
  rw [precisionTransformedPrior_def,
    multivariateGaussian_eq_withDensity (Matrix.PosDef.diagonal (vecInv_pos hpos)) 0]
  congr 1
  ext x
  rw [multivariateGaussianPDF_def]
  dsimp only
  rw [nubs_pdf_eq_prod z α hpos x]

/-- Exact identity for the RCS-SBL indicator factor (`\eqref{RCS-SBL}` to `\eqref{RCS-SBL2}`). -/
theorem rcs_factor_eq_gaussianPDFReal (I : Bool) {αL αC αR : ℝ} (xi : ℝ)
    (hαL : 0 ≤ αL) (hαC : 0 < αC) (hαR : 0 ≤ αR) :
    (gaussianPDFReal 0 ⟨(αL + αC + αR)⁻¹, by positivity⟩ xi) ^ (if I then (1 : ℝ) else 0) *
      (gaussianPDFReal 0 ⟨αC⁻¹, by positivity⟩ xi) ^ (if !I then (1 : ℝ) else 0) =
      gaussianPDFReal 0
        ⟨(αC + (if I then (1 : ℝ) else 0) * (αL + αR))⁻¹, by cases I <;> positivity⟩ xi := by
  cases I
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Real.rpow_one, Real.rpow_zero,
      mul_one, one_mul]
    have hv :
        (⟨(αL + αC + αR)⁻¹, by positivity⟩ : NNReal) =
          ⟨(αC + (αL + αR))⁻¹, by positivity⟩ := by
      ext
      change (αL + αC + αR)⁻¹ = (αC + (αL + αR))⁻¹
      congr 1
      ring
    rw [hv]

/-- Row action of the RCS-SBL indicator coupling matrix `T₃`. -/
theorem couplingMatrixRCS_mulVec (n : ℕ) (I : Fin n → Bool) (α : Fin n → ℝ) (i : Fin n) :
    (couplingMatrixRCS n I *ᵥ α) i =
      α i + (if I i then (1 : ℝ) else 0) * (leftNeighbor α i + rightNeighbor α i) := by
  rw [Matrix.mulVec, dotProduct]
  set w : ℝ := if I i then (1 : ℝ) else 0
  have hterm : ∀ j : Fin n, couplingMatrixRCS n I i j * α j =
      (if j = i then α i else 0) +
      (if h : 0 < i.val then
        if j = ⟨i.val - 1, by omega⟩ then w * α ⟨i.val - 1, by omega⟩ else 0 else 0) +
      (if h : i.val + 1 < n then
        if j = ⟨i.val + 1, h⟩ then w * α ⟨i.val + 1, h⟩ else 0 else 0) := by
    intro j
    rw [couplingMatrixRCS_apply]
    have hdiag : (if j = i then α i else 0) = if i = j then 1 * α j else 0 := by
      by_cases h : i = j <;> simp [h, eq_comm]
    have hleft_eq :
        (if h : 0 < i.val then
          if j = ⟨i.val - 1, by omega⟩ then w * α ⟨i.val - 1, by omega⟩ else 0 else 0) =
          if j.val + 1 = i.val then w * α j else 0 := by
      split_ifs with h1 h2 h3 h3
      · subst h2; rfl
      · subst h2; dsimp at h3; omega
      · exact absurd (Fin.ext (show j.val = i.val - 1 by omega)) h2
      · rfl
      · omega
      · rfl
    have hright_eq :
        (if h : i.val + 1 < n then
          if j = ⟨i.val + 1, h⟩ then w * α ⟨i.val + 1, h⟩ else 0 else 0) =
          if i.val + 1 = j.val then w * α j else 0 := by
      split_ifs with h1 h2 h3 h3
      · subst h2; rfl
      · subst h2; dsimp at h3; omega
      · exact absurd (Fin.ext (show j.val = i.val + 1 by omega)) h2
      · rfl
      · omega
      · rfl
    rw [hdiag, hleft_eq, hright_eq]
    by_cases h1 : i = j
    · subst h1; simp
    · by_cases h2 : i.val + 1 = j.val
      · have h3 : ¬ (j.val + 1 = i.val) := by omega
        simp [h1, h2, h3, w]
      · by_cases h3 : j.val + 1 = i.val
        · simp [h1, h2, h3, w]
        · simp [h1, h2, h3]
  simp_rw [hterm, Finset.sum_add_distrib]
  have s1 : ∑ j : Fin n, (if j = i then α i else 0) = α i := by simp
  have s2 :
      ∑ j : Fin n, (if h : 0 < i.val then
        if j = ⟨i.val - 1, by omega⟩ then w * α ⟨i.val - 1, by omega⟩ else 0 else 0) =
        w * leftNeighbor α i := by
    by_cases h : 0 < i.val <;> simp [h, leftNeighbor_def]
  have s3 :
      ∑ j : Fin n, (if h : i.val + 1 < n then
        if j = ⟨i.val + 1, h⟩ then w * α ⟨i.val + 1, h⟩ else 0 else 0) =
        w * rightNeighbor α i := by
    by_cases h : i.val + 1 < n <;> simp [h, rightNeighbor_def]
  rw [s1, s2, s3]
  ring

/-- Example 4 (RCS-SBL, `\eqref{RCS-SBL2}`): density factorization of
`N(0, diag(inv(T₃ α)))`. -/
theorem rcs_pdf_eq_prod {n : ℕ} (I : Fin n → Bool) (α : Fin n → ℝ)
    (hpos : ∀ i, 0 < (couplingMatrixRCS n I *ᵥ α) i) (x : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussianPDFReal 0 (Matrix.diagonal (vecInv (couplingMatrixRCS n I *ᵥ α))) x =
      ∏ i : Fin n, gaussianPDFReal 0
        ⟨(α i + (if I i then (1 : ℝ) else 0) * (leftNeighbor α i + rightNeighbor α i))⁻¹,
          (inv_pos.mpr (by rw [← couplingMatrixRCS_mulVec]; exact hpos i)).le⟩ (x i) := by
  rw [multivariateGaussianPDFReal_diagonal 0 _ (vecInv_pos hpos)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hv :
      (⟨vecInv (couplingMatrixRCS n I *ᵥ α) i, (vecInv_pos hpos i).le⟩ : NNReal) =
        ⟨(α i + (if I i then (1 : ℝ) else 0) * (leftNeighbor α i + rightNeighbor α i))⁻¹,
          (inv_pos.mpr (by rw [← couplingMatrixRCS_mulVec]; exact hpos i)).le⟩ := by
    ext
    simp [vecInv_apply, couplingMatrixRCS_mulVec]
  rw [hv]
  rfl

/-- Example 4 (RCS-SBL, `\eqref{RCS-SBL2}`): the precision-transformed prior measure
`precisionTransformedPrior (couplingMatrixRCS n I) α` has Lebesgue density equal to the product
of univariate RCS-SBL Gaussian densities. -/
theorem rcs_precisionTransformedPrior_eq_withDensity {n : ℕ} (I : Fin n → Bool) (α : Fin n → ℝ)
    (hpos : ∀ i, 0 < (couplingMatrixRCS n I *ᵥ α) i) :
    precisionTransformedPrior (couplingMatrixRCS n I) α =
      volume.withDensity fun x ↦ ENNReal.ofReal
        (∏ i : Fin n, gaussianPDFReal 0
          ⟨(α i + (if I i then (1 : ℝ) else 0) * (leftNeighbor α i + rightNeighbor α i))⁻¹,
            (inv_pos.mpr (by rw [← couplingMatrixRCS_mulVec]; exact hpos i)).le⟩ (x i)) := by
  rw [precisionTransformedPrior_def,
    multivariateGaussian_eq_withDensity (Matrix.PosDef.diagonal (vecInv_pos hpos)) 0]
  congr 1
  ext x
  rw [multivariateGaussianPDF_def]
  dsimp only
  rw [rcs_pdf_eq_prod I α hpos x]

/-! ### Section II.C: Graph Symmetry/Asymmetry & Remark 1 -/

/-- The Non-Uniform Burst-Sparsity coupling matrix `T₂` is generally asymmetric even when all
rows are valid binary indicators summing to `1` (Fig. 2, A2). -/
theorem exists_couplingMatrixNUBS_not_isSymm :
    ∃ z : Fin 2 → Fin 3 → ℝ,
      (∀ i j, z i j = 0 ∨ z i j = 1) ∧
      (∀ i, ∑ j : Fin 3, z i j = 1) ∧
      ¬ (couplingMatrixNUBS 2 z).IsSymm := by
  refine ⟨![![0, 0, 1], ![0, 1, 0]], ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_three]
  · intro hsym
    have h01 := congr_fun (congr_fun hsym 1) 0
    simp only [Matrix.transpose_apply, couplingMatrixNUBS_apply] at h01
    norm_num at h01

/-- The RCS-SBL indicator coupling matrix `T₃` is generally asymmetric (Fig. 2, A3). -/
theorem exists_couplingMatrixRCS_not_isSymm :
    ∃ I : Fin 2 → Bool, ¬ (couplingMatrixRCS 2 I).IsSymm := by
  refine ⟨![true, false], ?_⟩
  intro hsym
  have h01 := congr_fun (congr_fun hsym 1) 0
  simp only [Matrix.transpose_apply, couplingMatrixRCS_apply] at h01
  norm_num at h01

/-- Bridge identifying the uniform PC-SBL / A-EBSBL coupling matrix `T₁` with
`Matrix.tridiagonalMatrix`. -/
theorem couplingMatrixPC_eq_tridiagonalMatrix (n : ℕ) (β : ℝ) :
    couplingMatrixPC n β =
      Matrix.tridiagonalMatrix (fun _ ↦ β) (fun _ ↦ 1) (fun _ ↦ β) n := by
  ext i j
  rw [couplingMatrixPC_apply, Matrix.tridiagonalMatrix_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- Bridge identifying the diversified Space-Power Prior coupling matrix `T_SPP(β)` with
`Matrix.tridiagonalMatrix`. -/
theorem couplingMatrixSPP_eq_tridiagonalMatrix {n : ℕ} (β : Fin (n - 1) → ℝ) :
    couplingMatrixSPP β =
      Matrix.tridiagonalMatrix
        (fun j ↦ if h : j < n - 1 then β ⟨j, h⟩ else 0)
        (fun _ ↦ 1)
        (fun i ↦ if h : i < n - 1 then β ⟨i, h⟩ else 0) n := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [couplingMatrixSPP_apply, Matrix.tridiagonalMatrix_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> first | rfl | omega

private lemma couplingMatrixSPP_offDiagRowSum {n : ℕ} (β : Fin (n - 1) → ℝ) (i : Fin n) :
    (couplingMatrixSPP β).offDiagRowSum i = |leftCoupling β i| + |rightCoupling β i| := by
  rw [Matrix.offDiagRowSum_def]
  let L : Fin n → ℝ := fun j ↦
    if h : 0 < i.val then
      if j = ⟨i.val - 1, by omega⟩ then |β ⟨i.val - 1, by omega⟩| else 0
    else 0
  let R : Fin n → ℝ := fun j ↦
    if h : i.val + 1 < n then
      if j = ⟨i.val + 1, h⟩ then |β ⟨i.val, by omega⟩| else 0
    else 0
  have hterm : ∀ j : Fin n,
      ‖couplingMatrixSPP β i j‖ = (if j = i then 1 else 0) + (L j + R j) := by
    intro j
    have hi := i.isLt
    have hj := j.isLt
    rw [couplingMatrixSPP_apply]
    simp only [L, R, Real.norm_eq_abs, Fin.ext_iff]
    split_ifs <;>
      first
      | (simp; done)
      | omega
      | (simp only [zero_add, add_zero]; congr 2; exact Fin.ext (by omega))
  have hsum_all :
      ∑ j : Fin n, ‖couplingMatrixSPP β i j‖ =
        1 + (|leftCoupling β i| + |rightCoupling β i|) := by
    simp_rw [hterm, Finset.sum_add_distrib]
    have s0 : (∑ j : Fin n, if j = i then (1 : ℝ) else 0) = 1 := by simp
    have s1 : ∑ j : Fin n, L j = |leftCoupling β i| := by
      by_cases h : 0 < i.val <;> simp [L, h, leftCoupling_def]
    have s2 : ∑ j : Fin n, R j = |rightCoupling β i| := by
      by_cases h : i.val + 1 < n <;> simp [R, h, rightCoupling_def]
    rw [s0, s1, s2]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j ↦ ‖couplingMatrixSPP β i j‖) (Finset.mem_univ i)
  have hii : ‖couplingMatrixSPP β i i‖ = 1 := by simp [couplingMatrixSPP_apply]
  linarith

/-- Under strict diagonal dominance, `T_SPP(β)` is strictly row diagonally dominant. -/
theorem couplingMatrixSPP_isStrictlyRowDiagDominant_of_diagDom {n : ℕ} {β : Fin (n - 1) → ℝ}
    (hβ : ∀ i : Fin n, |leftCoupling β i| + |rightCoupling β i| < 1) :
    (couplingMatrixSPP β).IsStrictlyRowDiagDominant := by
  intro i
  rw [couplingMatrixSPP_offDiagRowSum]
  simpa [couplingMatrixSPP_apply] using hβ i

/-- Strict diagonal dominance guarantees that `T_SPP(β)` is symmetric positive definite
(and hence invertible, addressing Remark 1). -/
theorem couplingMatrixSPP_posDef_of_diagDom {n : ℕ} {β : Fin (n - 1) → ℝ}
    (hβ : ∀ i : Fin n, |leftCoupling β i| + |rightCoupling β i| < 1) :
    (couplingMatrixSPP β).PosDef :=
  Matrix.IsHermitian.posDef_of_isStrictlyRowDiagDominant
    (couplingMatrixSPP_isSymm β)
    (fun i ↦ by simp [couplingMatrixSPP_apply])
    (couplingMatrixSPP_isStrictlyRowDiagDominant_of_diagDom hβ)

/-- Under strict diagonal dominance, `T_SPP(β)` has strictly positive determinant and is
therefore invertible (Remark 1). -/
theorem couplingMatrixSPP_isUnit_det_of_diagDom {n : ℕ} {β : Fin (n - 1) → ℝ}
    (hβ : ∀ i : Fin n, |leftCoupling β i| + |rightCoupling β i| < 1) :
    IsUnit (couplingMatrixSPP β).det :=
  (couplingMatrixSPP_posDef_of_diagDom hβ).det_pos.ne'.isUnit

/-- Corollary: `T_SPP(β)` is positive definite whenever every coupling weight satisfies
`|β_j| < 1 / 2`. -/
theorem couplingMatrixSPP_posDef_of_abs_lt_half {n : ℕ} {β : Fin (n - 1) → ℝ}
    (hβ : ∀ j, |β j| < 1 / 2) : (couplingMatrixSPP β).PosDef := by
  apply couplingMatrixSPP_posDef_of_diagDom
  intro i
  have hL : |leftCoupling β i| < 1 / 2 := by
    rw [leftCoupling_def]
    split_ifs with h
    · exact hβ _
    · norm_num
  have hR : |rightCoupling β i| < 1 / 2 := by
    rw [rightCoupling_def]
    split_ifs with h
    · exact hβ _
    · norm_num
  linarith

/-- Invertibility of `T_SPP(β)` is not automatic for arbitrary positive coupling weights:
for `n = 2` and `β = ![1]`, `det(T_SPP(β)) = 0`. -/
theorem exists_couplingMatrixSPP_singular :
    ∃ β : Fin (2 - 1) → ℝ, (∀ j, 0 < β j) ∧ (couplingMatrixSPP β).det = 0 := by
  refine ⟨![1], ?_, ?_⟩
  · intro j
    fin_cases j
    norm_num
  · rw [Matrix.det_fin_two]
    simp [couplingMatrixSPP_apply]

/-! ### Section III.A: Space-Power Prior, Remark 2, and Normalization Analysis -/

/-- Space-Power Prior density factorization (`\eqref{spp1}`–`\eqref{spp2}`, `\eqref{prior_x}`):
for positive `α` and nonnegative `β`, `sppPriorPDFReal α β x` factorizes as the product of
univariate Gaussian densities with effective precisions `sppPrecision α β i`. -/
theorem sppPriorPDFReal_eq_prod {n : ℕ} {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (x : EuclideanSpace ℝ (Fin n)) :
    sppPriorPDFReal α β x =
      ∏ i : Fin n, gaussianPDFReal 0
        ⟨(sppPrecision α β i)⁻¹, (inv_pos.mpr (sppPrecision_pos hα hβ i)).le⟩ (x i) := by
  rw [sppPriorPDFReal_def]
  have hpos : ∀ i : Fin n, 0 < (couplingMatrixSPP β *ᵥ α) i := by
    intro i
    rw [couplingMatrixSPP_mulVec]
    exact sppPrecision_pos hα hβ i
  rw [multivariateGaussianPDFReal_diagonal 0 _ (vecInv_pos hpos)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hv :
      (⟨vecInv (couplingMatrixSPP β *ᵥ α) i, (vecInv_pos hpos i).le⟩ : NNReal) =
        ⟨(sppPrecision α β i)⁻¹, (inv_pos.mpr (sppPrecision_pos hα hβ i)).le⟩ := by
    ext
    simp [vecInv_apply, couplingMatrixSPP_mulVec]
  rw [hv]
  rfl

/-- Space-Power Prior measure factorization (`\eqref{spp1}`–`\eqref{spp2}`, `\eqref{prior_x}`):
for positive `α` and nonnegative `β`, `sppPriorMeasure α β` has Lebesgue density equal to
the product of univariate Gaussian densities with effective precisions `sppPrecision α β i`. -/
theorem sppPriorMeasure_eq_withDensity {n : ℕ} {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) :
    sppPriorMeasure α β =
      volume.withDensity fun x ↦ ENNReal.ofReal
        (∏ i : Fin n, gaussianPDFReal 0
          ⟨(sppPrecision α β i)⁻¹, (inv_pos.mpr (sppPrecision_pos hα hβ i)).le⟩ (x i)) := by
  have hpos : ∀ i : Fin n, 0 < (couplingMatrixSPP β *ᵥ α) i := by
    intro i
    rw [couplingMatrixSPP_mulVec]
    exact sppPrecision_pos hα hβ i
  rw [sppPriorMeasure_def,
    multivariateGaussian_eq_withDensity (Matrix.PosDef.diagonal (vecInv_pos hpos)) 0]
  congr 1
  ext x
  rw [multivariateGaussianPDF_def]
  dsimp only
  rw [← sppPriorPDFReal_def, sppPriorPDFReal_eq_prod hα hβ x]

/-- Remark 2 (part 1): setting `β = 0` reduces the Space-Power Prior measure to standard SBL
with identity coupling matrix. -/
theorem sppPriorMeasure_zero_eq_standardSBL {n : ℕ} (α : Fin n → ℝ) :
    sppPriorMeasure α 0 = precisionTransformedPrior 1 α := by
  rw [sppPriorMeasure_def, precisionTransformedPrior_def, couplingMatrixSPP_zero]

/-- Remark 2 (part 1, density form): when `β = 0` and `α > 0`, `sppPriorPDFReal α 0 x`
simplifies to the standard SBL product of univariate `N(0, α_i⁻¹)` densities. -/
theorem sppPriorPDFReal_zero_eq_prod {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 < α i)
    (x : EuclideanSpace ℝ (Fin n)) :
    sppPriorPDFReal α 0 x =
      ∏ i : Fin n, gaussianPDFReal 0 ⟨(α i)⁻¹, (inv_pos.mpr (hα i)).le⟩ (x i) := by
  have h0 : ∀ j : Fin (n - 1), (0 : ℝ) ≤ (0 : Fin (n - 1) → ℝ) j := fun _ ↦ le_rfl
  rw [sppPriorPDFReal_eq_prod hα h0 x]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hprec : sppPrecision α 0 i = α i := by
    rw [← couplingMatrixSPP_mulVec, couplingMatrixSPP_zero, Matrix.one_mulVec]
  have hv :
      (⟨(sppPrecision α 0 i)⁻¹, (inv_pos.mpr (sppPrecision_pos hα h0 i)).le⟩ : NNReal) =
        ⟨(α i)⁻¹, (inv_pos.mpr (hα i)).le⟩ := by
    ext
    simp [hprec]
  rw [hv]

/-- Remark 2 (part 2): setting all entries of `β` to a constant `β₀` reduces the Space-Power
Prior measure to PC-SBL with uniform coupling matrix `T₁(β₀)`. -/
theorem sppPriorMeasure_const_eq_pcSBL {n : ℕ} (α : Fin n → ℝ) (β₀ : ℝ) :
    sppPriorMeasure α (fun _ ↦ β₀) = precisionTransformedPrior (couplingMatrixPC n β₀) α := by
  rw [sppPriorMeasure_def, precisionTransformedPrior_def, couplingMatrixSPP_const]

private lemma gaussianPDFReal_zero_mk (v : ℝ) (hv : 0 ≤ v) (x : ℝ) :
    gaussianPDFReal 0 ⟨v, hv⟩ x = (√(2 * π * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v)) := by
  have h := congr_fun (gaussianPDFReal_def 0 (⟨v, hv⟩ : NNReal)) x
  rw [h, sub_zero]
  rfl

/-- Proportionality form of eq. `\eqref{spp3}`: the powered product of univariate Gaussian
densities is proportional (as a function of `xi`, up to a positive constant independent of `xi`)
to the effective Gaussian density `N(0, (αC + βL αL + βR αR)⁻¹)`. -/
theorem spp_power_product_proportional {αL αC αR βL βR : ℝ}
    (hαL : 0 < αL) (hαC : 0 < αC) (hαR : 0 < αR) (hβL : 0 ≤ βL) (hβR : 0 ≤ βR) :
    ∃ C : ℝ, 0 < C ∧ ∀ xi : ℝ,
      gaussianPDFReal 0 ⟨αC⁻¹, (inv_pos.mpr hαC).le⟩ xi *
        (gaussianPDFReal 0 ⟨αL⁻¹, (inv_pos.mpr hαL).le⟩ xi) ^ βL *
        (gaussianPDFReal 0 ⟨αR⁻¹, (inv_pos.mpr hαR).le⟩ xi) ^ βR =
      C * gaussianPDFReal 0
        ⟨(αC + βL * αL + βR * αR)⁻¹, by positivity⟩ xi := by
  have hp : 0 < αC + βL * αL + βR * αR := by positivity
  let cC : ℝ := (√(2 * π * αC⁻¹))⁻¹
  let cL : ℝ := (√(2 * π * αL⁻¹))⁻¹
  let cR : ℝ := (√(2 * π * αR⁻¹))⁻¹
  let cP : ℝ := (√(2 * π * (αC + βL * αL + βR * αR)⁻¹))⁻¹
  have hcC : 0 < cC := by positivity
  have hcL : 0 < cL := by positivity
  have hcR : 0 < cR := by positivity
  have hcP : 0 < cP := by positivity
  refine ⟨cC * cL ^ βL * cR ^ βR / cP, by positivity, fun xi ↦ ?_⟩
  rw [gaussianPDFReal_zero_mk, gaussianPDFReal_zero_mk, gaussianPDFReal_zero_mk,
    gaussianPDFReal_zero_mk]
  have hexp_simp : ∀ a : ℝ, a ≠ 0 → -(xi ^ 2) / (2 * a⁻¹) = -(a * xi ^ 2 / 2) := by
    intro a ha
    field_simp
  have h1 : (cL * Real.exp (-(xi ^ 2) / (2 * αL⁻¹))) ^ βL =
      cL ^ βL * Real.exp (-(βL * αL * xi ^ 2 / 2)) := by
    rw [Real.mul_rpow hcL.le (Real.exp_pos _).le, ← Real.exp_mul,
      hexp_simp αL hαL.ne']
    congr 2
    ring
  have h2 : (cR * Real.exp (-(xi ^ 2) / (2 * αR⁻¹))) ^ βR =
      cR ^ βR * Real.exp (-(βR * αR * xi ^ 2 / 2)) := by
    rw [Real.mul_rpow hcR.le (Real.exp_pos _).le, ← Real.exp_mul,
      hexp_simp αR hαR.ne']
    congr 2
    ring
  change cC * Real.exp (-(xi ^ 2) / (2 * αC⁻¹)) *
      (cL * Real.exp (-(xi ^ 2) / (2 * αL⁻¹))) ^ βL *
      (cR * Real.exp (-(xi ^ 2) / (2 * αR⁻¹))) ^ βR =
    cC * cL ^ βL * cR ^ βR / cP *
      (cP * Real.exp (-(xi ^ 2) / (2 * (αC + βL * αL + βR * αR)⁻¹)))
  rw [h1, h2, hexp_simp αC hαC.ne', hexp_simp (αC + βL * αL + βR * αR) hp.ne']
  have hexp_prod :
      Real.exp (-(αC * xi ^ 2 / 2)) * Real.exp (-(βL * αL * xi ^ 2 / 2)) *
        Real.exp (-(βR * αR * xi ^ 2 / 2)) =
      Real.exp (-((αC + βL * αL + βR * αR) * xi ^ 2 / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    cC * Real.exp (-(αC * xi ^ 2 / 2)) *
        (cL ^ βL * Real.exp (-(βL * αL * xi ^ 2 / 2))) *
        (cR ^ βR * Real.exp (-(βR * αR * xi ^ 2 / 2)))
      = (cC * cL ^ βL * cR ^ βR) *
        (Real.exp (-(αC * xi ^ 2 / 2)) * Real.exp (-(βL * αL * xi ^ 2 / 2)) *
          Real.exp (-(βR * αR * xi ^ 2 / 2))) := by ring
    _ = (cC * cL ^ βL * cR ^ βR) *
        Real.exp (-((αC + βL * αL + βR * αR) * xi ^ 2 / 2)) := by rw [hexp_prod]
    _ = cC * cL ^ βL * cR ^ βR / cP *
        (cP * Real.exp (-((αC + βL * αL + βR * αR) * xi ^ 2 / 2))) := by
        field_simp [hcP.ne']

/-- Formalization note (`SPP_SBL.tex`, eq. `\eqref{spp3}`): the literal equality between
`\eqref{spp2}` and `\eqref{spp3}` fails because of the mismatched Gaussian normalization
constants; witnessed at `αL = αC = αR = 1`, `βL = βR = 1`, `xi = 0`. -/
theorem erratum_spp3_not_eq :
    gaussianPDFReal 0 ⟨((1 : ℝ) + 1 * 1 + 1 * 1)⁻¹, by norm_num⟩ 0 ≠
      gaussianPDFReal 0 ⟨(1 : ℝ)⁻¹, by norm_num⟩ 0 *
        (gaussianPDFReal 0 ⟨(1 : ℝ)⁻¹, by norm_num⟩ 0) ^ (1 : ℝ) *
        (gaussianPDFReal 0 ⟨(1 : ℝ)⁻¹, by norm_num⟩ 0) ^ (1 : ℝ) := by
  intro heq
  rw [gaussianPDFReal_zero_mk, gaussianPDFReal_zero_mk] at heq
  simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
    Real.rpow_one, inv_one] at heq
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have h2pi_pos : (0 : ℝ) < 2 * π := by linarith
  have hsqrt2pi_pos : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.mpr h2pi_pos
  have hsq : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt h2pi_pos.le
  have hlhs : (√(2 * π * ((1 : ℝ) + 1 + 1)⁻¹))⁻¹ = √3 / √(2 * π) := by
    have h3 : (1 : ℝ) + 1 + 1 = 3 := by norm_num
    rw [h3, Real.sqrt_mul h2pi_pos.le, Real.sqrt_inv, mul_inv, inv_inv]
    ring
  have hrhs : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ / √(2 * π) := by
    have hmul : √(2 * π) * √(2 * π) * √(2 * π) = (2 * π) * √(2 * π) := by
      rw [hsq]
    calc
      (√(2 * π))⁻¹ * (√(2 * π))⁻¹ * (√(2 * π))⁻¹
        = (√(2 * π) * √(2 * π) * √(2 * π))⁻¹ := by simp [mul_assoc]
      _ = ((2 * π) * √(2 * π))⁻¹ := by rw [hmul]
      _ = (2 * π)⁻¹ / √(2 * π) := by rw [mul_inv, div_eq_mul_inv]
  rw [hlhs, hrhs] at heq
  have hsqrt3_eq : √(3 : ℝ) = (2 * π)⁻¹ := by
    exact (div_left_inj₀ hsqrt2pi_pos.ne').mp heq
  have hsqrt3_gt : (1 : ℝ) < √(3 : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv_lt : (2 * π)⁻¹ < (1 : ℝ) := by
    rw [inv_lt_one_iff₀]
    right
    linarith
  linarith

end Papers.arxiv_2505_08518

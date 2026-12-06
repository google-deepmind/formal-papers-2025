module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Bamberger, Iolo Jones, Dennis Duncan,
   Michael M. Bronstein, Pierre Vandergheynst, Adam Gosztolai, "Carré du champ flow matching:
   better quality-generalisation tradeoff in generative models", arXiv:2510.05930 (v1),
   https://arxiv.org/abs/2510.05930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05930.FlowMatching
public import Papers.arxiv_2510_05930.FokkerPlanckDirichlet

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Marginal Fokker–Planck Kernel, Fields, and Uniform Spectral Bounds

This module defines the conditional Gaussian kernel, covariance time derivative, marginal density,
Bayes-weighted marginal drift, and marginal diffusion tensor appearing in `\ref{eq:diffusion}`
(Section 3.1, L266; Appendix D, L809–811, L875–884) of `arXiv:2510.05930v1`, and establishes
their measurability, symmetry, uniform spectral coercivity bounds, kernel domination bounds,
derivative entry bounds, and positive-semidefinite Frobenius bounds under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2510_05930.cdcCondKernel`, `cdcCondCovDeriv`, `isSymm_cdcCondCovDeriv`:
  conditional CDC-FM Gaussian kernel `p_t(x \mid x_1)` and covariance derivative
  `\dot{\Sigma}_t^\Gamma`.
- `Papers.arxiv_2510_05930.marginalDensity`, `marginalDrift`, `marginalDiffusion`,
  `isSymm_marginalDiffusion`: marginal density `p_t(x)`, drift `u_t(x)`, and symmetric diffusion
  tensor `A_t(x)`.
- `Papers.arxiv_2510_05930.cdcSqrtFactor_lower_of_nonneg`, `cdcSqrtFactor_lower_of_norm_le`,
  `cdcCondCov_uniform_bounds`, `cdcCondKernel_le_of_lower`, `norm_cdcCondCovDeriv_le`,
  `norm_cfc_sqrt_sq_le_of_posSemidef`: uniform coercivity, determinant, inverse-matrix, kernel,
  and Frobenius domination bounds.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2510_05930

/-! ### 1. Marginal Kernel, Density, Drift, Diffusion, and Symmetry -/

section MarginalDefinitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- CDC-FM conditional Gaussian density `p_t(x \mid x_1) = \mathcal{N}(x; t x_1, \Sigma_t^\Gamma)`
at time `s` and target `x₁`. -/
def cdcCondKernel (Γ : (ι → ℝ) → Matrix ι ι ℝ) (s : ℝ) (x₁ x : ι → ℝ) : ℝ :=
  gaussDensityCoord (fun i ↦ s * x₁ i) (cdcCondCov (Γ x₁) s) x

theorem cdcCondKernel_def (Γ : (ι → ℝ) → Matrix ι ι ℝ) (s : ℝ) :
    cdcCondKernel Γ s =
      fun x₁ x ↦ gaussDensityCoord (fun i ↦ s * x₁ i) (cdcCondCov (Γ x₁) s) x := by
  funext x₁ x; rw [cdcCondKernel]

@[simp]
theorem cdcCondKernel_apply (Γ : (ι → ℝ) → Matrix ι ι ℝ) (s : ℝ) (x₁ x : ι → ℝ) :
    cdcCondKernel Γ s x₁ x = gaussDensityCoord (fun i ↦ s * x₁ i) (cdcCondCov (Γ x₁) s) x := by
  rw [cdcCondKernel]

/-- Exact time derivative
`\dot{\Sigma}_t^\Gamma = 2[(1-t)\mathbf{I} + t\Gamma^{1/2}](\Gamma^{1/2} - \mathbf{I})`
of the CDC-FM conditional covariance matrix. -/
def cdcCondCovDeriv (Γ : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ) • (cdcSqrtFactor Γ t * (CFC.sqrt Γ - 1))

theorem cdcCondCovDeriv_def (Γ : Matrix ι ι ℝ) (t : ℝ) :
    cdcCondCovDeriv Γ t = (2 : ℝ) • (cdcSqrtFactor Γ t * (CFC.sqrt Γ - 1)) := by
  rw [cdcCondCovDeriv]

@[simp]
theorem cdcCondCovDeriv_apply (Γ : Matrix ι ι ℝ) (t : ℝ) (q r : ι) :
    cdcCondCovDeriv Γ t q r =
      ((2 : ℝ) • (cdcSqrtFactor Γ t * (CFC.sqrt Γ - 1))) q r := by
  rw [cdcCondCovDeriv]

/-- Symmetry of `cdcCondCovDeriv Γ t` for every `Γ : Matrix ι ι ℝ` and `t : ℝ`. -/
theorem isSymm_cdcCondCovDeriv (Γ : Matrix ι ι ℝ) (t : ℝ) :
    (cdcCondCovDeriv Γ t).IsSymm := by
  have hsqrt_herm : (CFC.sqrt Γ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Γ)).isHermitian
  have hsqrt_symm : (CFC.sqrt Γ)ᵀ = CFC.sqrt Γ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsqrt_herm.eq
  have hfac_symm : (cdcSqrtFactor Γ t)ᵀ = cdcSqrtFactor Γ t := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_cdcSqrtFactor Γ t).eq
  change (cdcCondCovDeriv Γ t)ᵀ = cdcCondCovDeriv Γ t
  rw [cdcCondCovDeriv_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_sub, Matrix.transpose_one, hsqrt_symm, hfac_symm, cdcSqrtFactor_def]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]

/-- Marginal CDC-FM probability density `p_t(x) = \int p_t(x \mid x_1)\,\nu(\mathrm{d}x_1)`. -/
def marginalDensity (ν : Measure (ι → ℝ)) (Γ : (ι → ℝ) → Matrix ι ι ℝ) (t : ℝ)
    (x : ι → ℝ) : ℝ :=
  ∫ x₁, cdcCondKernel Γ t x₁ x ∂ν

theorem marginalDensity_def (ν : Measure (ι → ℝ)) (Γ : (ι → ℝ) → Matrix ι ι ℝ) (t : ℝ) :
    marginalDensity ν Γ t = fun x ↦ ∫ x₁, cdcCondKernel Γ t x₁ x ∂ν := by
  funext x; rw [marginalDensity]

@[simp]
theorem marginalDensity_apply (ν : Measure (ι → ℝ)) (Γ : (ι → ℝ) → Matrix ι ι ℝ) (t : ℝ)
    (x : ι → ℝ) :
    marginalDensity ν Γ t x = ∫ x₁, cdcCondKernel Γ t x₁ x ∂ν := by
  rw [marginalDensity]

/-- Bayes-weighted marginal drift
`u_t(x) = p_t(x)^{-1} \int x_1 p_t(x \mid x_1)\,\nu(\mathrm{d}x_1)`
corresponding to `\mathbb{E}_\nu[X_1 \mid X_t = x]`. -/
def marginalDrift (ν : Measure (ι → ℝ)) (Γ : (ι → ℝ) → Matrix ι ι ℝ) (t : ℝ)
    (x : ι → ℝ) : ι → ℝ :=
  (marginalDensity ν Γ t x)⁻¹ • ∫ x₁, cdcCondKernel Γ t x₁ x • x₁ ∂ν

theorem marginalDrift_def (ν : Measure (ι → ℝ)) (Γ : (ι → ℝ) → Matrix ι ι ℝ) (t : ℝ) :
    marginalDrift ν Γ t =
      fun x ↦ (marginalDensity ν Γ t x)⁻¹ • ∫ x₁, cdcCondKernel Γ t x₁ x • x₁ ∂ν := by
  funext x; rw [marginalDrift]

@[simp]
theorem marginalDrift_apply (ν : Measure (ι → ℝ)) (Γ : (ι → ℝ) → Matrix ι ι ℝ) (t : ℝ)
    (x : ι → ℝ) :
    marginalDrift ν Γ t x =
      (marginalDensity ν Γ t x)⁻¹ • ∫ x₁, cdcCondKernel Γ t x₁ x • x₁ ∂ν := by
  rw [marginalDrift]

/-- Bayes-weighted marginal diffusion tensor
`A_t(x)_{qr} = p_t(x)^{-1} \int (\dot{\Sigma}_t^\Gamma(x_1))_{qr}
p_t(x \mid x_1)\,\nu(\mathrm{d}x_1)`
corresponding to `\mathbb{E}_\nu[\dot{\Sigma}_t(X_1) \mid X_t = x]`. -/
def marginalDiffusion (ν : Measure (ι → ℝ)) (Γ : (ι → ℝ) → Matrix ι ι ℝ) (t : ℝ)
    (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun q r ↦
    (marginalDensity ν Γ t x)⁻¹ *
      ∫ x₁, cdcCondKernel Γ t x₁ x * cdcCondCovDeriv (Γ x₁) t q r ∂ν

theorem marginalDiffusion_def (ν : Measure (ι → ℝ)) (Γ : (ι → ℝ) → Matrix ι ι ℝ) (t : ℝ) :
    marginalDiffusion ν Γ t = fun x ↦ Matrix.of fun q r ↦
      (marginalDensity ν Γ t x)⁻¹ *
        ∫ x₁, cdcCondKernel Γ t x₁ x * cdcCondCovDeriv (Γ x₁) t q r ∂ν := by
  funext x; rw [marginalDiffusion]

@[simp]
theorem marginalDiffusion_apply (ν : Measure (ι → ℝ)) (Γ : (ι → ℝ) → Matrix ι ι ℝ) (t : ℝ)
    (x : ι → ℝ) (q r : ι) :
    marginalDiffusion ν Γ t x q r =
      (marginalDensity ν Γ t x)⁻¹ *
        ∫ x₁, cdcCondKernel Γ t x₁ x * cdcCondCovDeriv (Γ x₁) t q r ∂ν := by
  rw [marginalDiffusion]; rfl

/-- Symmetry of `marginalDiffusion ν Γ t x` for every `ν`, `Γ`, `t`, `x`. -/
theorem isSymm_marginalDiffusion (ν : Measure (ι → ℝ)) (Γ : (ι → ℝ) → Matrix ι ι ℝ) (t : ℝ)
    (x : ι → ℝ) :
    (marginalDiffusion ν Γ t x).IsSymm := by
  ext q r
  simp only [Matrix.transpose_apply, marginalDiffusion_apply]
  have hsym : ∀ x₁, cdcCondCovDeriv (Γ x₁) t r q = cdcCondCovDeriv (Γ x₁) t q r := fun x₁ ↦
    (isSymm_cdcCondCovDeriv (Γ x₁) t).apply q r
  simp_rw [hsym]

end MarginalDefinitions

/-! ### 2. Measurability of Conditional Kernels and Covariance Fields -/

section MeasurabilityBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem measurable_cdcSqrtFactor {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (s : ℝ) :
    Measurable (fun x₁ ↦ cdcSqrtFactor (Γ x₁) s) := by
  have hsqrtm : Measurable (fun x₁ ↦ CFC.sqrt (Γ x₁)) := Matrix.measurable_cfc_sqrt.comp hΓm
  have heq : (fun x₁ ↦ cdcSqrtFactor (Γ x₁) s) =
      fun x₁ ↦ (1 - s) • (1 : Matrix ι ι ℝ) + s • CFC.sqrt (Γ x₁) := by
    funext x₁; exact cdcSqrtFactor_def (Γ x₁) s
  rw [heq]
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  exact measurable_const.add (((Matrix.measurable_apply (i := i) (j := j)).comp hsqrtm).const_mul s)

theorem measurable_cdcCondCov {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (s : ℝ) :
    Measurable (fun x₁ ↦ cdcCondCov (Γ x₁) s) := by
  have hfacm := measurable_cdcSqrtFactor hΓm s
  have heq : (fun x₁ ↦ cdcCondCov (Γ x₁) s) =
      fun x₁ ↦ cdcSqrtFactor (Γ x₁) s * cdcSqrtFactor (Γ x₁) s := by
    funext x₁; exact cdcCondCov_def (Γ x₁) s
  rw [heq]
  refine Measurable.of_eval_matrix _ fun i j ↦ Finset.measurable_sum Finset.univ fun l _ ↦ ?_
  exact ((Matrix.measurable_apply (i := i) (j := l)).comp hfacm).mul
    ((Matrix.measurable_apply (i := l) (j := j)).comp hfacm)

theorem measurable_cdcCondCov_inv {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (s : ℝ) :
    Measurable (fun x₁ ↦ (cdcCondCov (Γ x₁) s)⁻¹) := by
  have hcovm := measurable_cdcCondCov hΓm s
  have hdetm : Measurable (fun x₁ ↦ (cdcCondCov (Γ x₁) s).det) :=
    continuous_id.matrix_det.measurable.comp hcovm
  have hadjm : Measurable (fun x₁ ↦ (cdcCondCov (Γ x₁) s).adjugate) :=
    (Continuous.matrix_adjugate continuous_id).measurable.comp hcovm
  have heq : (fun x₁ ↦ (cdcCondCov (Γ x₁) s)⁻¹) =
      fun x₁ ↦ ((cdcCondCov (Γ x₁) s).det)⁻¹ • (cdcCondCov (Γ x₁) s).adjugate := by
    funext x₁; rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  exact hdetm.inv.mul ((Matrix.measurable_apply (i := i) (j := j)).comp hadjm)

theorem measurable_cdcCondCovDeriv {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (s : ℝ) :
    Measurable (fun x₁ ↦ cdcCondCovDeriv (Γ x₁) s) := by
  have hsqrtm : Measurable (fun x₁ ↦ CFC.sqrt (Γ x₁)) := Matrix.measurable_cfc_sqrt.comp hΓm
  have hfacm := measurable_cdcSqrtFactor hΓm s
  have heq : (fun x₁ ↦ cdcCondCovDeriv (Γ x₁) s) =
      fun x₁ ↦ (2 : ℝ) • (cdcSqrtFactor (Γ x₁) s * (CFC.sqrt (Γ x₁) - 1)) := by
    funext x₁; exact cdcCondCovDeriv_def (Γ x₁) s
  rw [heq]
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  refine Measurable.const_mul ?_ 2
  refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
  exact ((Matrix.measurable_apply (i := i) (j := l)).comp hfacm).mul
    (((Matrix.measurable_apply (i := l) (j := j)).comp hsqrtm).sub measurable_const)

theorem measurable_uncurry_cdcCondKernel {Γ : (ι → ℝ) → Matrix ι ι ℝ}
    (hΓm : Measurable Γ) (s : ℝ) :
    Measurable (Function.uncurry (cdcCondKernel Γ s)) := by
  have hcovm := measurable_cdcCondCov hΓm s
  have hinvm := measurable_cdcCondCov_inv hΓm s
  have hdetm : Measurable (fun x₁ ↦ (cdcCondCov (Γ x₁) s).det) :=
    continuous_id.matrix_det.measurable.comp hcovm
  have heq : Function.uncurry (cdcCondKernel Γ s) = fun q : (ι → ℝ) × (ι → ℝ) ↦
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (cdcCondCov (Γ q.1) s).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          (q.2 i - s * q.1 i) * (cdcCondCov (Γ q.1) s)⁻¹ i j * (q.2 j - s * q.1 j)) := by
    funext q
    rw [Function.uncurry_apply_pair, cdcCondKernel_apply, gaussDensityCoord_eq_formula]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  refine (measurable_const.mul ((hdetm.comp measurable_fst).pow_const _)).mul
    (Real.measurable_exp.comp (measurable_const.mul ?_))
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hdi : Measurable (fun q : (ι → ℝ) × (ι → ℝ) ↦ q.2 i - s * q.1 i) :=
    ((measurable_pi_apply i).comp measurable_snd).sub
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))
  have hdj : Measurable (fun q : (ι → ℝ) × (ι → ℝ) ↦ q.2 j - s * q.1 j) :=
    ((measurable_pi_apply j).comp measurable_snd).sub
      (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst))
  exact (hdi.mul ((Matrix.measurable_apply (i := i) (j := j)).comp
    (hinvm.comp measurable_fst))).mul hdj

theorem measurable_cdcCondKernel_left {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (s : ℝ) (y : ι → ℝ) :
    Measurable (fun x₁ ↦ cdcCondKernel Γ s x₁ y) :=
  (measurable_uncurry_cdcCondKernel hΓm s).comp (measurable_id.prodMk measurable_const)

end MeasurabilityBounds

/-! ### 3. Uniform Spectral Lower Bounds and Frobenius Domination Estimates -/

section SpectralAndDominationBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma basis_dotProduct_self {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (i : ι) :
    (hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis i).ofLp = 1 := by
  have hi : ⟪hM.eigenvectorBasis i, hM.eigenvectorBasis i⟫ = (1 : ℝ) := by
    have ho := (orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal) i i
    simpa only [ite_true] using ho
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hi

private lemma posDef_mul_self_of_lower {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {r : ℝ}
    (hr : 0 < r) (hlow : ∀ v : ι → ℝ, r * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) :
    M.PosDef ∧ (M * M).PosDef ∧
      (∀ v : ι → ℝ, r ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((M * M) *ᵥ v)) ∧
      r ^ (2 * Fintype.card ι) ≤ (M * M).det ∧
      (∀ w : ι → ℝ, 0 ≤ w ⬝ᵥ ((M * M)⁻¹ *ᵥ w) ∧
        w ⬝ᵥ ((M * M)⁻¹ *ᵥ w) ≤ r⁻¹ ^ 2 * (w ⬝ᵥ w)) ∧
      (∀ i j : ι, |(M * M)⁻¹ i j| ≤ r⁻¹ ^ 2) := by
  have hM_symm : Mᵀ = M := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  have hM_pd : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM fun v hv ↦ ?_
    have hvv : 0 < v ⬝ᵥ v := by
      rw [dotProduct]
      refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i)) ?_
      have hne : ∃ i, v i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv (funext hall)
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    simpa [star_trivial] using lt_of_lt_of_le (mul_pos hr hvv) (hlow v)
  have hMM_herm : (M * M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hM.eq]
  have hMM_low : ∀ v : ι → ℝ, r ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((M * M) *ᵥ v) := fun v ↦ by
    have hquad_eq : v ⬝ᵥ ((M * M) *ᵥ v) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
      calc v ⬝ᵥ ((M * M) *ᵥ v)
          = v ⬝ᵥ (M *ᵥ (M *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
        _ = (v ᵥ* M) ⬝ᵥ (M *ᵥ v) := Matrix.dotProduct_mulVec v M (M *ᵥ v)
        _ = (Mᵀ *ᵥ v) ⬝ᵥ (M *ᵥ v) := by rw [← Matrix.mulVec_transpose]
        _ = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by rw [hM_symm]
    have hcs : (v ⬝ᵥ (M *ᵥ v)) ^ 2 ≤ (v ⬝ᵥ v) * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) := by
      simpa only [dotProduct, pow_two] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (M *ᵥ v)
    by_cases hv : v = 0
    · subst hv; simp
    · have hvv : 0 < v ⬝ᵥ v := by
        rw [dotProduct]
        refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i)) ?_
        have hne : ∃ i, v i ≠ 0 := by
          by_contra hall; push Not at hall; exact hv (funext hall)
        obtain ⟨i, hi⟩ := hne
        exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
      have hr_nn : 0 ≤ r * (v ⬝ᵥ v) :=
        mul_nonneg hr.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
      have hsq : (r * (v ⬝ᵥ v)) ^ 2 ≤ (v ⬝ᵥ (M *ᵥ v)) ^ 2 :=
        pow_le_pow_left₀ hr_nn (hlow v) 2
      have hmul : r ^ 2 * (v ⬝ᵥ v) ^ 2 ≤ (v ⬝ᵥ v) * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) := by
        calc r ^ 2 * (v ⬝ᵥ v) ^ 2 = (r * (v ⬝ᵥ v)) ^ 2 := by ring
          _ ≤ (v ⬝ᵥ (M *ᵥ v)) ^ 2 := hsq
          _ ≤ (v ⬝ᵥ v) * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) := hcs
      have hmul' : (v ⬝ᵥ v) * (r ^ 2 * (v ⬝ᵥ v)) ≤ (v ⬝ᵥ v) * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) := by
        linarith
      rw [hquad_eq]
      exact le_of_mul_le_mul_left hmul' hvv
  have hMM_pd : (M * M).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hMM_herm fun v hv ↦ ?_
    have hvv : 0 < v ⬝ᵥ v := by
      rw [dotProduct]
      refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i)) ?_
      have hne : ∃ i, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    simpa [star_trivial] using lt_of_lt_of_le (mul_pos (sq_pos_of_pos hr) hvv) (hMM_low v)
  have hM_eig : ∀ i : ι, r ≤ hM.eigenvalues i := fun i ↦ by
    have heig := hM.eigenvalues_eq i
    have hnorm1 := basis_dotProduct_self hM i
    have hle := hlow (hM.eigenvectorBasis i).ofLp
    rw [hnorm1, mul_one] at hle
    simpa [heig, star_trivial, RCLike.re_to_real] using hle
  have hM_det : r ^ Fintype.card ι ≤ M.det := by
    rw [hM.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    calc r ^ Fintype.card ι = ∏ _i : ι, r := by simp [Finset.prod_const]
      _ ≤ ∏ i : ι, hM.eigenvalues i :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hr.le) fun i _ ↦ hM_eig i
  have hMM_det : r ^ (2 * Fintype.card ι) ≤ (M * M).det := by
    rw [Matrix.det_mul, pow_mul', ← sq]
    exact pow_le_pow_left₀ (pow_nonneg hr.le _) hM_det 2
  let U : Matrix ι ι ℝ := (hMM_herm.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU_mul : U * Uᵀ = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff.mp hMM_herm.eigenvectorUnitary.prop
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hu
    exact hu
  have hU_mul' : Uᵀ * U = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp hMM_herm.eigenvectorUnitary.prop
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hu
    exact hu
  have hMM_eig : ∀ i : ι, r ^ 2 ≤ hMM_herm.eigenvalues i := fun i ↦ by
    have heig := hMM_herm.eigenvalues_eq i
    have hnorm1 := basis_dotProduct_self hMM_herm i
    have hle := hMM_low (hMM_herm.eigenvectorBasis i).ofLp
    rw [hnorm1, mul_one] at hle
    simpa [heig, star_trivial, RCLike.re_to_real] using hle
  have hspec : M * M = U * Matrix.diagonal hMM_herm.eigenvalues * Uᵀ := by
    have hs := hMM_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hs
    simpa only [U, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using hs
  have hinv_eq : (M * M)⁻¹ = U * Matrix.diagonal (fun i ↦ (hMM_herm.eigenvalues i)⁻¹) * Uᵀ := by
    have hleft : (U * Matrix.diagonal (fun i ↦ (hMM_herm.eigenvalues i)⁻¹) * Uᵀ) * (M * M) = 1 := by
      calc (U * Matrix.diagonal (fun i ↦ (hMM_herm.eigenvalues i)⁻¹) * Uᵀ) * (M * M)
          = U * Matrix.diagonal (fun i ↦ (hMM_herm.eigenvalues i)⁻¹) * (Uᵀ * U) *
              Matrix.diagonal hMM_herm.eigenvalues * Uᵀ := by
            nth_rw 2 [hspec]; simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i ↦ (hMM_herm.eigenvalues i)⁻¹) *
              Matrix.diagonal hMM_herm.eigenvalues) * Uᵀ := by
            rw [hU_mul', Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by
            have hdiag : Matrix.diagonal (fun i ↦ (hMM_herm.eigenvalues i)⁻¹) *
                Matrix.diagonal hMM_herm.eigenvalues = (1 : Matrix ι ι ℝ) := by
              rw [Matrix.diagonal_mul_diagonal]
              ext i j
              by_cases hij : i = j
              · subst hij
                have hne : hMM_herm.eigenvalues i ≠ 0 :=
                  (lt_of_lt_of_le (sq_pos_of_pos hr) (hMM_eig i)).ne'
                simp [inv_mul_cancel₀ hne]
              · simp [hij]
            rw [hdiag]
        _ = 1 := by rw [Matrix.mul_one, hU_mul]
    exact Matrix.inv_eq_left_inv hleft
  have hinv_quad : ∀ w : ι → ℝ,
      0 ≤ w ⬝ᵥ ((M * M)⁻¹ *ᵥ w) ∧ w ⬝ᵥ ((M * M)⁻¹ *ᵥ w) ≤ r⁻¹ ^ 2 * (w ⬝ᵥ w) := fun w ↦ by
    let z : ι → ℝ := Uᵀ *ᵥ w
    have hnorm_z : z ⬝ᵥ z = w ⬝ᵥ w := by
      calc z ⬝ᵥ z = (Uᵀ *ᵥ w) ⬝ᵥ (Uᵀ *ᵥ w) := rfl
        _ = (w ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ w) := by rw [Matrix.mulVec_transpose]
        _ = w ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ w)) := (Matrix.dotProduct_mulVec w U (Uᵀ *ᵥ w)).symm
        _ = w ⬝ᵥ ((U * Uᵀ) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
        _ = w ⬝ᵥ w := by rw [hU_mul, Matrix.one_mulVec]
    have hquad_z : w ⬝ᵥ ((M * M)⁻¹ *ᵥ w) = ∑ i : ι, (hMM_herm.eigenvalues i)⁻¹ * (z i) ^ 2 := by
      have hmul : w ⬝ᵥ ((M * M)⁻¹ *ᵥ w) =
          z ⬝ᵥ (Matrix.diagonal (fun i ↦ (hMM_herm.eigenvalues i)⁻¹) *ᵥ z) := by
        rw [hinv_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [Matrix.dotProduct_mulVec]
        congr 1
        exact (Matrix.mulVec_transpose U w).symm
      rw [hmul, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_diagonal]
      ring
    rw [hquad_z, ← hnorm_z]
    refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr
        ((sq_nonneg r).trans (hMM_eig i))) (sq_nonneg _), ?_⟩
    calc ∑ i : ι, (hMM_herm.eigenvalues i)⁻¹ * (z i) ^ 2
        ≤ ∑ i : ι, r⁻¹ ^ 2 * (z i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hinv_le : (hMM_herm.eigenvalues i)⁻¹ ≤ r⁻¹ ^ 2 := by
            rw [inv_pow]
            exact inv_anti₀ (sq_pos_of_pos hr) (hMM_eig i)
          exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg (z i))
      _ = r⁻¹ ^ 2 * (z ⬝ᵥ z) := by
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hinv_entry : ∀ i j : ι, |(M * M)⁻¹ i j| ≤ r⁻¹ ^ 2 := fun i j ↦ by
    have hinv_symm : ((M * M)⁻¹).IsSymm := by
      change (M * M)⁻¹ᵀ = (M * M)⁻¹
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hMM_pd.isHermitian.inv.eq
    have hdot_single : ∀ a b : ι, Pi.single a (1 : ℝ) ⬝ᵥ ((M * M)⁻¹ *ᵥ Pi.single b (1 : ℝ)) =
        (M * M)⁻¹ a b := fun a b ↦ by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hii : 0 ≤ (M * M)⁻¹ i i ∧ (M * M)⁻¹ i i ≤ r⁻¹ ^ 2 := by
      have h := hinv_quad (Pi.single i (1 : ℝ))
      rwa [hdot_single i i, show Pi.single i (1 : ℝ) ⬝ᵥ Pi.single i (1 : ℝ) = 1 by
        simp [dotProduct, Pi.single_apply], mul_one] at h
    have hjj : 0 ≤ (M * M)⁻¹ j j ∧ (M * M)⁻¹ j j ≤ r⁻¹ ^ 2 := by
      have h := hinv_quad (Pi.single j (1 : ℝ))
      rwa [hdot_single j j, show Pi.single j (1 : ℝ) ⬝ᵥ Pi.single j (1 : ℝ) = 1 by
        simp [dotProduct, Pi.single_apply], mul_one] at h
    have hplus : 0 ≤ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ⬝ᵥ
        ((M * M)⁻¹ *ᵥ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))) :=
      (hinv_quad _).1
    have hminus : 0 ≤ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) ⬝ᵥ
        ((M * M)⁻¹ *ᵥ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) :=
      (hinv_quad _).1
    have hsym_ij : (M * M)⁻¹ j i = (M * M)⁻¹ i j :=
      (congrFun (congrFun hinv_symm.eq j) i).symm
    have hexp_plus : (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ⬝ᵥ
        ((M * M)⁻¹ *ᵥ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))) =
        (M * M)⁻¹ i i + (M * M)⁻¹ j j + 2 * (M * M)⁻¹ i j := by
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        hdot_single i i, hdot_single j i, hdot_single i j, hdot_single j j, hsym_ij]
      ring
    have hexp_minus : (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) ⬝ᵥ
        ((M * M)⁻¹ *ᵥ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) =
        (M * M)⁻¹ i i + (M * M)⁻¹ j j - 2 * (M * M)⁻¹ i j := by
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        hdot_single i i, hdot_single j i, hdot_single i j, hdot_single j j, hsym_ij]
      ring
    rw [hexp_plus] at hplus
    rw [hexp_minus] at hminus
    rw [abs_le]
    constructor <;> linarith [hii.2, hjj.2]
  exact ⟨hM_pd, hMM_pd, hMM_low, hMM_det, hinv_quad, hinv_entry⟩

theorem cdcSqrtFactor_lower_of_nonneg {Γ : Matrix ι ι ℝ} {s : ℝ}
    (hs0 : 0 ≤ s) (v : ι → ℝ) :
    (1 - s) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (cdcSqrtFactor Γ s *ᵥ v) := by
  have hsqrt_psd : (CFC.sqrt Γ).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Γ)
  have hsqrt_nn : 0 ≤ v ⬝ᵥ (CFC.sqrt Γ *ᵥ v) := by
    simpa [star_trivial] using hsqrt_psd.dotProduct_mulVec_nonneg v
  rw [cdcSqrtFactor_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linarith [mul_nonneg hs0 hsqrt_nn]

theorem cdcSqrtFactor_lower_of_norm_le {Γ : Matrix ι ι ℝ} {B s : ℝ}
    (hB : ‖fun i j ↦ CFC.sqrt Γ i j‖ ≤ B)
    (hs : |s| ≤ 1 / (2 * (1 + max B 0 * (Fintype.card ι : ℝ)))) (v : ι → ℝ) :
    (1 / 2 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (cdcSqrtFactor Γ s *ᵥ v) := by
  let B₀ := max B 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right B 0
  have hden : 0 < 2 * (1 + B₀ * (Fintype.card ι : ℝ)) := by positivity
  have hs_abs_le : |s| * (1 + B₀ * (Fintype.card ι : ℝ)) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1 + B₀ * (Fintype.card ι : ℝ))
    have hsimp : 1 / (2 * (1 + B₀ * (Fintype.card ι : ℝ))) *
        (1 + B₀ * (Fintype.card ι : ℝ)) = 1 / 2 := by
      have hne : (1 + B₀ * (Fintype.card ι : ℝ)) ≠ 0 := by positivity
      field_simp [hne]
    linarith
  have hquad_sqrt : |v ⬝ᵥ (CFC.sqrt Γ *ᵥ v)| ≤ B₀ * (Fintype.card ι : ℝ) * (v ⬝ᵥ v) := by
    have hentry : ∀ i j : ι, |CFC.sqrt Γ i j| ≤ B₀ := fun i j ↦
      ((norm_le_pi_norm (CFC.sqrt Γ i) j).trans
        (norm_le_pi_norm (fun a b ↦ CFC.sqrt Γ a b) i)).trans (hB.trans (le_max_left B 0))
    have hcs : (∑ i : ι, |v i|) ^ 2 ≤ (Fintype.card ι : ℝ) * (v ⬝ᵥ v) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ |v i|)
      simpa [dotProduct, ← sq] using h
    calc |v ⬝ᵥ (CFC.sqrt Γ *ᵥ v)|
        = |∑ i : ι, v i * ∑ j : ι, CFC.sqrt Γ i j * v j| := rfl
      _ ≤ ∑ i : ι, |v i * ∑ j : ι, CFC.sqrt Γ i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, |v i| * ∑ j : ι, B₀ * |v j| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |∑ j : ι, CFC.sqrt Γ i j * v j|
              ≤ ∑ j : ι, |CFC.sqrt Γ i j * v j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : ι, B₀ * |v j| := Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hentry i j) (abs_nonneg _)
      _ = B₀ * (∑ i : ι, |v i|) ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, pow_two]; ring
      _ ≤ B₀ * ((Fintype.card ι : ℝ) * (v ⬝ᵥ v)) :=
          mul_le_mul_of_nonneg_left hcs hB₀_nn
      _ = B₀ * (Fintype.card ι : ℝ) * (v ⬝ᵥ v) := by ring
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have h1 : -(|s| * (v ⬝ᵥ v)) ≤ -(s * (v ⬝ᵥ v)) := by
    have : s * (v ⬝ᵥ v) ≤ |s| * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right (le_abs_self s) hvv
    linarith
  have h2 : -(|s| * (B₀ * (Fintype.card ι : ℝ) * (v ⬝ᵥ v))) ≤ s * (v ⬝ᵥ (CFC.sqrt Γ *ᵥ v)) := by
    have : -(s * (v ⬝ᵥ (CFC.sqrt Γ *ᵥ v))) ≤ |s| * (B₀ * (Fintype.card ι : ℝ) * (v ⬝ᵥ v)) := by
      calc -(s * (v ⬝ᵥ (CFC.sqrt Γ *ᵥ v))) ≤ |s * (v ⬝ᵥ (CFC.sqrt Γ *ᵥ v))| := neg_le_abs _
        _ = |s| * |v ⬝ᵥ (CFC.sqrt Γ *ᵥ v)| := abs_mul _ _
        _ ≤ |s| * (B₀ * (Fintype.card ι : ℝ) * (v ⬝ᵥ v)) :=
            mul_le_mul_of_nonneg_left hquad_sqrt (abs_nonneg s)
    linarith
  have hmul_abs : |s| * (1 + B₀ * (Fintype.card ι : ℝ)) * (v ⬝ᵥ v) ≤ (1 / 2 : ℝ) * (v ⬝ᵥ v) :=
    mul_le_mul_of_nonneg_right hs_abs_le hvv
  rw [cdcSqrtFactor_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linarith [show (1 - s) * (v ⬝ᵥ v) = (v ⬝ᵥ v) - s * (v ⬝ᵥ v) by ring,
    show |s| * (1 + B₀ * (Fintype.card ι : ℝ)) * (v ⬝ᵥ v) =
      |s| * (v ⬝ᵥ v) + |s| * (B₀ * (Fintype.card ι : ℝ) * (v ⬝ᵥ v)) by ring]

theorem cdcCondCov_uniform_bounds {Γ : Matrix ι ι ℝ} {s r : ℝ} (hr : 0 < r)
    (hlow : ∀ v : ι → ℝ, r * (v ⬝ᵥ v) ≤ v ⬝ᵥ (cdcSqrtFactor Γ s *ᵥ v)) :
    (cdcCondCov Γ s).PosDef ∧
      r ^ (2 * Fintype.card ι) ≤ (cdcCondCov Γ s).det ∧
      (∀ w : ι → ℝ, 0 ≤ w ⬝ᵥ ((cdcCondCov Γ s)⁻¹ *ᵥ w)) ∧
      (∀ i j : ι, |(cdcCondCov Γ s)⁻¹ i j| ≤ r⁻¹ ^ 2) := by
  have h := posDef_mul_self_of_lower (isHermitian_cdcSqrtFactor Γ s) hr hlow
  rw [← cdcCondCov_def] at h
  exact ⟨h.2.1, h.2.2.2.1, fun w ↦ (h.2.2.2.2.1 w).1, h.2.2.2.2.2⟩

theorem cdcCondKernel_le_of_lower (Γ : (ι → ℝ) → Matrix ι ι ℝ) {s r : ℝ} (hr : 0 < r)
    (x₁ y : ι → ℝ)
    (hlow : ∀ v : ι → ℝ, r * (v ⬝ᵥ v) ≤ v ⬝ᵥ (cdcSqrtFactor (Γ x₁) s *ᵥ v)) :
    0 < cdcCondKernel Γ s x₁ y ∧
      cdcCondKernel Γ s x₁ y ≤
        (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * r ^ (-(Fintype.card ι : ℝ)) := by
  obtain ⟨hpd, hdet, hquad, _⟩ := cdcCondCov_uniform_bounds hr hlow
  refine ⟨gaussDensityCoord_pos hpd.det_pos _ _, ?_⟩
  rw [cdcCondKernel_apply, gaussDensityCoord_eq_formula]
  have hexp_le : Real.exp (-(1 / 2 : ℝ) *
      ((y - fun i ↦ s * x₁ i) ⬝ᵥ ((cdcCondCov (Γ x₁) s)⁻¹ *ᵥ (y - fun i ↦ s * x₁ i)))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hquad (y - fun i ↦ s * x₁ i)]
  have hdet_rpow : (cdcCondCov (Γ x₁) s).det ^ (-(1 : ℝ) / 2) ≤ r ^ (-(Fintype.card ι : ℝ)) := by
    have h1 : (cdcCondCov (Γ x₁) s).det ^ (-(1 : ℝ) / 2) ≤
        (r ^ (2 * Fintype.card ι)) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (pow_pos hr _) hdet (by norm_num)
    have h2 : (r ^ (2 * Fintype.card ι)) ^ (-(1 : ℝ) / 2) = r ^ (-(Fintype.card ι : ℝ)) := by
      rw [← Real.rpow_natCast r (2 * Fintype.card ι), ← Real.rpow_mul hr.le]
      congr 1
      push_cast
      ring
    exact h1.trans_eq h2
  have hpi_nn : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := by positivity
  calc (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (cdcCondCov (Γ x₁) s).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) *
          ((y - fun i ↦ s * x₁ i) ⬝ᵥ ((cdcCondCov (Γ x₁) s)⁻¹ *ᵥ (y - fun i ↦ s * x₁ i))))
      ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (cdcCondCov (Γ x₁) s).det ^ (-(1 : ℝ) / 2) *
          1 :=
        mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hpi_nn (Real.rpow_nonneg hpd.det_pos.le _))
    _ = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (cdcCondCov (Γ x₁) s).det ^ (-(1 : ℝ) / 2) :=
        mul_one _
    _ ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * r ^ (-(Fintype.card ι : ℝ)) :=
        mul_le_mul_of_nonneg_left hdet_rpow hpi_nn

theorem norm_cdcCondCovDeriv_le {Γ : Matrix ι ι ℝ} {s : ℝ} (hs : |s| ≤ 2) :
    ∀ i j : ι, |cdcCondCovDeriv Γ s i j| ≤
      12 * (Fintype.card ι : ℝ) * (1 + ‖fun a b ↦ CFC.sqrt Γ a b‖ ^ 2) := fun i j ↦ by
  let mF : ℝ := ‖fun a b ↦ CFC.sqrt Γ a b‖
  have hmF_nn : 0 ≤ mF := norm_nonneg _
  have hsqrt_entry : ∀ a b : ι, |CFC.sqrt Γ a b| ≤ mF := fun a b ↦
    (norm_le_pi_norm (CFC.sqrt Γ a) b).trans (norm_le_pi_norm (fun u v ↦ CFC.sqrt Γ u v) a)
  have h1s : |1 - s| ≤ 3 := by
    rw [abs_le]
    have hs' := abs_le.mp hs
    constructor <;> linarith
  have hfac_entry : ∀ a b : ι, |cdcSqrtFactor Γ s a b| ≤ 3 * (1 + mF) := fun a b ↦ by
    rw [cdcSqrtFactor_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul]
    have h1ab : |(1 : Matrix ι ι ℝ) a b| ≤ 1 := by
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    have ht1 : |1 - s| * |(1 : Matrix ι ι ℝ) a b| ≤ 3 * 1 :=
      mul_le_mul h1s h1ab (abs_nonneg _) (by norm_num)
    have ht2 : |s| * |CFC.sqrt Γ a b| ≤ 2 * mF :=
      mul_le_mul hs (hsqrt_entry a b) (abs_nonneg _) (by norm_num)
    calc |(1 - s) * (1 : Matrix ι ι ℝ) a b + s * CFC.sqrt Γ a b|
        ≤ |(1 - s) * (1 : Matrix ι ι ℝ) a b| + |s * CFC.sqrt Γ a b| := abs_add_le _ _
      _ = |1 - s| * |(1 : Matrix ι ι ℝ) a b| + |s| * |CFC.sqrt Γ a b| := by
          rw [abs_mul, abs_mul]
      _ ≤ 3 * 1 + 2 * mF := add_le_add ht1 ht2
      _ ≤ 3 * (1 + mF) := by linarith
  have hdiff_entry : ∀ a b : ι, |(CFC.sqrt Γ - 1) a b| ≤ 1 + mF := fun a b ↦ by
    rw [Matrix.sub_apply]
    have h1ab : |(1 : Matrix ι ι ℝ) a b| ≤ 1 := by
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    calc |CFC.sqrt Γ a b - (1 : Matrix ι ι ℝ) a b|
        ≤ |CFC.sqrt Γ a b| + |(1 : Matrix ι ι ℝ) a b| := abs_sub _ _
      _ ≤ mF + 1 := add_le_add (hsqrt_entry a b) h1ab
      _ = 1 + mF := add_comm _ _
  have hsq_le : (1 + mF) ^ 2 ≤ 2 * (1 + mF ^ 2) := by nlinarith [sq_nonneg (mF - 1)]
  rw [cdcCondCovDeriv_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, abs_mul]
  norm_num only
  calc 2 * |∑ l : ι, cdcSqrtFactor Γ s i l * (CFC.sqrt Γ - 1) l j|
      ≤ 2 * ∑ l : ι, |cdcSqrtFactor Γ s i l * (CFC.sqrt Γ - 1) l j| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2 * ∑ _l : ι, (3 * (1 + mF)) * (1 + mF) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by norm_num)
        rw [abs_mul]
        exact mul_le_mul (hfac_entry i l) (hdiff_entry l j) (abs_nonneg _) (by positivity)
    _ = 6 * (Fintype.card ι : ℝ) * (1 + mF) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 6 * (Fintype.card ι : ℝ) * (2 * (1 + mF ^ 2)) := by
        gcongr
    _ = 12 * (Fintype.card ι : ℝ) * (1 + mF ^ 2) := by ring

/-- When `Γ` is positive semidefinite, every entry of `CFC.sqrt Γ` squared is bounded by
`Γ.trace`, hence by `Fintype.card ι * ‖fun i j ↦ Γ i j‖`. -/
theorem norm_cfc_sqrt_sq_le_of_posSemidef {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) :
    ‖fun i j ↦ cdcSqrtFactor Γ 1 i j‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖fun i j ↦ Γ i j‖ := by
  have hsqrt_herm : (CFC.sqrt Γ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Γ)).isHermitian
  have hsqrt_symm : (CFC.sqrt Γ)ᵀ = CFC.sqrt Γ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsqrt_herm.eq
  have hsq : CFC.sqrt Γ * CFC.sqrt Γ = Γ := CFC.sqrt_mul_sqrt_self Γ hΓ.nonneg
  have hfrob : ∑ i : ι, ∑ j : ι, (CFC.sqrt Γ i j) ^ 2 = Γ.trace := by
    have hmul : ∑ i : ι, ∑ j : ι, (CFC.sqrt Γ i j) ^ 2 = (CFC.sqrt Γ * CFC.sqrt Γ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : CFC.sqrt Γ j i = CFC.sqrt Γ i j := (congrFun (congrFun hsqrt_symm j) i).symm
      rw [hij, sq]
    rwa [hsq] at hmul
  have htr_le : Γ.trace ≤ (Fintype.card ι : ℝ) * ‖fun i j ↦ Γ i j‖ := by
    rw [Matrix.trace]
    calc ∑ i : ι, Matrix.diag Γ i
        ≤ ∑ _i : ι, ‖fun a b ↦ Γ a b‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [Matrix.diag_apply]
          exact (le_abs_self _).trans ((norm_le_pi_norm (Γ i) i).trans
            (norm_le_pi_norm (fun a b ↦ Γ a b) i))
      _ = (Fintype.card ι : ℝ) * ‖fun a b ↦ Γ a b‖ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hentry : ∀ i j : ι, |CFC.sqrt Γ i j| ^ 2 ≤ (Fintype.card ι : ℝ) * ‖fun a b ↦ Γ a b‖ :=
    fun i j ↦ by
      rw [sq_abs]
      have h1 : (CFC.sqrt Γ i j) ^ 2 ≤ ∑ b : ι, (CFC.sqrt Γ i b) ^ 2 :=
        Finset.single_le_sum (fun b _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have h2 : (∑ b : ι, (CFC.sqrt Γ i b) ^ 2) ≤ ∑ a : ι, ∑ b : ι, (CFC.sqrt Γ a b) ^ 2 :=
        Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact (h1.trans h2).trans (hfrob ▸ htr_le)
  have hpi_le : ‖fun i j ↦ CFC.sqrt Γ i j‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖fun i j ↦ Γ i j‖ := by
    rw [← sq_abs ‖fun i j ↦ CFC.sqrt Γ i j‖, abs_of_nonneg (norm_nonneg _)]
    have hnorm_le : ‖fun i j ↦ CFC.sqrt Γ i j‖ ≤
        Real.sqrt ((Fintype.card ι : ℝ) * ‖fun i j ↦ Γ i j‖) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro j
      rw [Real.norm_eq_abs, ← Real.sqrt_sq (abs_nonneg _)]
      exact Real.sqrt_le_sqrt (hentry i j)
    calc ‖fun i j ↦ CFC.sqrt Γ i j‖ ^ 2
        ≤ (Real.sqrt ((Fintype.card ι : ℝ) * ‖fun i j ↦ Γ i j‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = (Fintype.card ι : ℝ) * ‖fun i j ↦ Γ i j‖ :=
          Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  simpa only [cdcSqrtFactor_one] using hpi_le

end SpectralAndDominationBounds

end Papers.arxiv_2510_05930

end

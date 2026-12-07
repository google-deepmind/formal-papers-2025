module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Ledger, W. R. B. Lionheart, J. Elgy,
   "How far are two symmetric matrices from commuting? With an application to object
   characterisation and identification in metal detection", arXiv:2502.13038,
   https://arxiv.org/abs/2502.13038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.BoundaryTraces
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Magnetic Polarizability Tensor and Commutator Growth Bounds

This module formalizes the three-dimensional magnetic polarizability tensor (MPT) variational
framework and parameter-dependent commutator growth bounds under standard Lean axioms on genuine
three-dimensional Sobolev spaces $\mathbf{H}_0(\mathrm{curl}, \Omega)$.

## Main declarations

* `Papers.arxiv_2502_13038.piecewisePermeability`, `Papers.arxiv_2502_13038.mptNu`,
  `Papers.arxiv_2502_13038.skinDepth`, `Papers.arxiv_2502_13038.nonDimSkinDepth`,
  `Papers.arxiv_2502_13038.nonDimSkinDepth_mptNu`,
  `Papers.arxiv_2502_13038.coordCrossField`, `Papers.arxiv_2502_13038.theta0Total`:
  piecewise relative permeability contrast, non-dimensional frequency parameter $\nu$, physical and
  non-dimensional skin depths $\delta$ and $\tau = \delta / \alpha$, and coordinate background
  excitation fields $\mathbf{e}_i \times \boldsymbol{\xi}$ and $\boldsymbol{\theta}_i^{(0)}$.
* `Papers.arxiv_2502_13038.mptN0Matrix`, `Papers.arxiv_2502_13038.mptRMatrix`,
  `Papers.arxiv_2502_13038.mptRtildeMatrix`, `Papers.arxiv_2502_13038.mptIMatrix`,
  `Papers.arxiv_2502_13038.mptIMatrixCurlCurl`, `Papers.arxiv_2502_13038.mptCommZ`,
  `Papers.arxiv_2502_13038.mptCommZ0`, `Papers.arxiv_2502_13038.mptCommZtilde`:
  real symmetric $3 \times 3$ MPT component matrices $\mathcal{N}^0$, $\mathcal{R}$,
  $\tilde{\mathcal{R}}$, $\mathcal{I}$, their symmetry, negative/positive semidefiniteness,
  equivalence with the curl-curl representation, and skew-symmetric commutators
  $\mathcal{Z}$, $\mathcal{Z}^{(0)}$, $\tilde{\mathcal{Z}}$.
* `Papers.arxiv_2502_13038.l2NormOn`, `Papers.arxiv_2502_13038.hcurlNormOn`:
  restricted $L^2$ and $\mathbf{H}(\mathrm{curl}, \Omega)$ graph norms and Cauchy–Schwarz bounds.
* `Papers.arxiv_2502_13038.IsMPTEddyWeakSol`, `Papers.arxiv_2502_13038.IsMPTRegEddyWeakSol`,
  `Papers.arxiv_2502_13038.mptCommutatorGrowthBounds`,
  `Papers.arxiv_2502_13038.mptExtendedCommutatorGrowthBounds`,
  `Papers.arxiv_2502_13038.exists_nonzero_isMPTEddyWeakSol_concentric_balls`,
  `Papers.arxiv_2502_13038.mptCommutatorGrowthBounds_nonvacuous`:
  weak $\mathbf{H}_0(\mathrm{curl}, \Omega)$ formulations of the unregularized and $\varepsilon$-
  regularized eddy-current transmission problems, uniform-in-$\nu$ $L^2$ energy and curl estimates,
  unconditional proofs of all five commutator growth bounds, and explicit non-vanishing weak-
  solution witnesses on concentric balls.

## Source correspondence

Corresponds to `arXiv:2502.13038v1` (`mptnumanalpaperv8.tex`):
* Section 5 (lines 709–809): `piecewisePermeability`, `mptNu`, `skinDepth`,
  `nonDimSkinDepth`, `nonDimSkinDepth_mptNu`, `coordCrossField`, `theta0Total`, `mptN0Matrix`,
  `mptRMatrix`, `mptRtildeMatrix`, `mptIMatrix`, `mptCommZ`, `mptCommZ0`, `mptCommZtilde`,
  `mptCommutatorGrowthBounds`,
  `mptExtendedCommutatorGrowthBounds`.
* Section 5.1 (lines 811–839): `IsMPTEddyWeakSol`,
  `IsMPTRegEddyWeakSol`.
* Section 5.2 (lines 851–926): `mptIMatrixCurlCurl`,
  `mptIMatrix_eq_mptIMatrixCurlCurl`, `l2NormOn`, `hcurlNormOn` (continuous regularization bounds
  and Appendix B residual indicators continue in `MPTRegularizationErrors`).

## Formalization Notes

None in Sections 5.0–5.1.
-/

public section

namespace Papers.arxiv_2502_13038

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### Physical Parameters, Skin Depth, and Piecewise Permeability -/

/-- Piecewise relative magnetic permeability $\tilde{\mu}_r(\boldsymbol{\xi})$, equal to $\mu_r$
inside the conducting object $B \subseteq \mathbb{R}^3$ and $1$ outside $B$. -/
noncomputable def piecewisePermeability (B : Set Euclid3) (μr : ℝ) (ξ : Euclid3) : ℝ := by
  classical exact if ξ ∈ B then μr else 1

/-- Explicit `ite` characterization of `piecewisePermeability`. -/
lemma piecewisePermeability_def (B : Set Euclid3) (μr : ℝ) (ξ : Euclid3) [Decidable (ξ ∈ B)] :
    piecewisePermeability B μr ξ = if ξ ∈ B then μr else 1 := by
  by_cases hξ : ξ ∈ B <;> simp [piecewisePermeability, hξ]

/-- Inside $B$, `piecewisePermeability` evaluates to $\mu_r$. -/
@[simp, grind =]
lemma piecewisePermeability_of_mem {B : Set Euclid3} {μr : ℝ} {ξ : Euclid3} (hξ : ξ ∈ B) :
    piecewisePermeability B μr ξ = μr := by classical simp [piecewisePermeability, hξ]

/-- Outside $B$, `piecewisePermeability` evaluates to $1$. -/
@[simp, grind =]
lemma piecewisePermeability_of_notMem {B : Set Euclid3} {μr : ℝ} {ξ : Euclid3} (hξ : ξ ∉ B) :
    piecewisePermeability B μr ξ = 1 := by classical simp [piecewisePermeability, hξ]

/-- Strict positivity of `piecewisePermeability` whenever $0 < \mu_r$. -/
lemma piecewisePermeability_pos (B : Set Euclid3) {μr : ℝ} (hμr : 0 < μr) (ξ : Euclid3) :
    0 < piecewisePermeability B μr ξ := by
  by_cases hξ : ξ ∈ B <;> simp [hξ, hμr]

/-- Strict positivity of `(piecewisePermeability B μr ξ)⁻¹` whenever $0 < \mu_r$. -/
lemma inv_piecewisePermeability_pos (B : Set Euclid3) {μr : ℝ} (hμr : 0 < μr) (ξ : Euclid3) :
    0 < (piecewisePermeability B μr ξ)⁻¹ :=
  inv_pos.mpr (piecewisePermeability_pos B hμr ξ)

/-- Lower bound $\min(1, \mu_r^{-1}) \le \tilde{\mu}_r(\boldsymbol{\xi})^{-1}$. -/
lemma min_le_inv_piecewisePermeability (B : Set Euclid3) (μr : ℝ) (ξ : Euclid3) :
    min 1 μr⁻¹ ≤ (piecewisePermeability B μr ξ)⁻¹ := by
  by_cases hξ : ξ ∈ B <;> simp [hξ]

/-- Upper bound $\tilde{\mu}_r(\boldsymbol{\xi})^{-1} \le \max(1, \mu_r^{-1})$. -/
lemma inv_piecewisePermeability_le_max (B : Set Euclid3) (μr : ℝ) (ξ : Euclid3) :
    (piecewisePermeability B μr ξ)⁻¹ ≤ max 1 μr⁻¹ := by
  by_cases hξ : ξ ∈ B <;> simp [hξ]

/-- Combined uniform coercivity and boundedness bounds on $\tilde{\mu}_r(\boldsymbol{\xi})^{-1}$
for $0 < \mu_r$. -/
theorem inv_piecewisePermeability_bounds (B : Set Euclid3) {μr : ℝ} (hμr : 0 < μr) (ξ : Euclid3) :
    0 < min 1 μr⁻¹ ∧ min 1 μr⁻¹ ≤ (piecewisePermeability B μr ξ)⁻¹ ∧
      (piecewisePermeability B μr ξ)⁻¹ ≤ max 1 μr⁻¹ :=
  ⟨lt_min zero_lt_one (inv_pos.mpr hμr), min_le_inv_piecewisePermeability B μr ξ,
    inv_piecewisePermeability_le_max B μr ξ⟩

/-- Measurability of `piecewisePermeability` on any measurable set $B \subseteq \mathbb{R}^3$. -/
lemma measurable_piecewisePermeability {B : Set Euclid3} (hB : MeasurableSet B) (μr : ℝ) :
    Measurable (piecewisePermeability B μr) := by
  have heq : piecewisePermeability B μr = B.indicator (fun _ ↦ μr - 1) + fun _ ↦ 1 :=
    funext fun ξ ↦ by by_cases hξ : ξ ∈ B <;> simp [hξ]
  rw [heq]
  exact (measurable_const.indicator hB).add measurable_const

/-- Non-dimensional eddy-current frequency scaling parameter
$\nu := \alpha^2 \sigma_* \mu_0 \omega$. -/
def mptNu (α σStar μ0 ω : ℝ) : ℝ := α ^ 2 * σStar * μ0 * ω

/-- Definitional unfolding of `mptNu`. -/
@[grind =]
lemma mptNu_def (α σStar μ0 ω : ℝ) : mptNu α σStar μ0 ω = α ^ 2 * σStar * μ0 * ω := by rw [mptNu]

/-- Physical electromagnetic skin depth $\delta := \sqrt{2 / (\omega \sigma_* \mu_0 \mu_r)}$. -/
noncomputable def skinDepth (ω σStar μ0 μr : ℝ) : ℝ :=
  Real.sqrt (2 / (ω * σStar * μ0 * μr))

/-- Definitional unfolding of `skinDepth`. -/
@[grind =]
lemma skinDepth_def (ω σStar μ0 μr : ℝ) :
    skinDepth ω σStar μ0 μr = Real.sqrt (2 / (ω * σStar * μ0 * μr)) := by rw [skinDepth]

/-- Non-dimensional skin depth $\tau := \sqrt{2 / (\mu_r \nu)}$ on the unit-scaled object $B$. -/
noncomputable def nonDimSkinDepth (μr ν : ℝ) : ℝ := Real.sqrt (2 / (μr * ν))

/-- Definitional unfolding of `nonDimSkinDepth`. -/
@[grind =]
lemma nonDimSkinDepth_def (μr ν : ℝ) :
    nonDimSkinDepth μr ν = Real.sqrt (2 / (μr * ν)) := by rw [nonDimSkinDepth]

/-- Exact scaling relation $\tau = \delta / \alpha$ between the non-dimensional and physical skin
depths for positive physical parameters $\alpha, \omega, \sigma_*, \mu_0, \mu_r > 0$. -/
theorem nonDimSkinDepth_mptNu {α σStar μ0 ω μr : ℝ}
    (hα : 0 < α) (hω : 0 < ω) (hσ : 0 < σStar) (hμ0 : 0 < μ0) (hμr : 0 < μr) :
    nonDimSkinDepth μr (mptNu α σStar μ0 ω) = skinDepth ω σStar μ0 μr / α := by
  rw [nonDimSkinDepth_def, mptNu_def, skinDepth_def]
  have hden : 2 / (μr * (α ^ 2 * σStar * μ0 * ω)) = (2 / (ω * σStar * μ0 * μr)) / (α ^ 2) := by
    field_simp
  rw [hden, Real.sqrt_div (by positivity), Real.sqrt_sq hα.le]

/-- Coordinate background cross-product field
$\mathbf{e}_i \times \boldsymbol{\xi} \in \mathbb{C}^3$. -/
noncomputable def coordCrossField (i : Fin 3) (ξ : Euclid3) : Vec3C :=
  crossVec3C (realToVec3C (EuclideanSpace.single i 1)) (realToVec3C ξ)

/-- Definitional unfolding of `coordCrossField`. -/
lemma coordCrossField_def (i : Fin 3) (ξ : Euclid3) :
    coordCrossField i ξ =
      crossVec3C (realToVec3C (EuclideanSpace.single i 1)) (realToVec3C ξ) := by
  rw [coordCrossField]

/-- Pointwise norm bound $\|\mathbf{e}_i \times \boldsymbol{\xi}\| \le \|\boldsymbol{\xi}\|$. -/
lemma norm_coordCrossField_le (i : Fin 3) (ξ : Euclid3) : ‖coordCrossField i ξ‖ ≤ ‖ξ‖ := by
  calc ‖coordCrossField i ξ‖
      ≤ ‖realToVec3C (EuclideanSpace.single i 1)‖ * ‖realToVec3C ξ‖ := norm_crossVec3C_le _ _
    _ = ‖(EuclideanSpace.single i (1 : ℝ) : Euclid3)‖ * ‖ξ‖ := by
        rw [norm_realToVec3C, norm_realToVec3C]
    _ = ‖ξ‖ := by rw [PiLp.norm_single 2 (fun _ : Fin 3 ↦ ℝ), norm_one, one_mul]

/-- Smoothness $C^\infty(\mathbb{R}^3; \mathbb{C}^3)$ of `coordCrossField i`. -/
lemma contDiff_coordCrossField (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (coordCrossField i) := by
  have hξ : ContDiff ℝ (⊤ : ℕ∞) realToVec3C := contDiff_piLp' 2 fun j ↦
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).contDiff
  have hproj (v : Euclid3 → Vec3C) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (k : Fin 3) :
      ContDiff ℝ (⊤ : ℕ∞) (fun ξ ↦ v ξ k) :=
    (((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp hv
  refine contDiff_piLp' 2 fun j ↦ ?_
  fin_cases j
  · exact (contDiff_const.mul (hproj _ hξ 2)).sub (contDiff_const.mul (hproj _ hξ 1))
  · exact (contDiff_const.mul (hproj _ hξ 0)).sub (contDiff_const.mul (hproj _ hξ 2))
  · exact (contDiff_const.mul (hproj _ hξ 1)).sub (contDiff_const.mul (hproj _ hξ 0))

/-- Total magnetostatic field $\boldsymbol{\theta}_i^{(0)}(\boldsymbol{\xi}) =
\tilde{\boldsymbol{\theta}}_i^{(0)}(\boldsymbol{\xi}) + \mathbf{e}_i \times \boldsymbol{\xi}$. -/
noncomputable def theta0Total (θ0Tilde : Fin 3 → Euclid3 → Vec3C) (i : Fin 3) (ξ : Euclid3) :
    Vec3C :=
  θ0Tilde i ξ + coordCrossField i ξ

/-- Pointwise evaluation of `theta0Total`. -/
@[simp, grind =]
lemma theta0Total_apply (θ0Tilde : Fin 3 → Euclid3 → Vec3C) (i : Fin 3) (ξ : Euclid3) :
    theta0Total θ0Tilde i ξ = θ0Tilde i ξ + coordCrossField i ξ := by rw [theta0Total]

/-! ### MPT Real Symmetric $3 \times 3$ Tensor Matrices and Parameter-Dependent Commutators -/

private lemma re_inner_Vec3C_comm (u v : Vec3C) :
    RCLike.re ⟪u, v⟫_ℂ = RCLike.re ⟪v, u⟫_ℂ := by
  rw [← inner_conj_symm v u, RCLike.conj_re]

private lemma re_inner_sum_Vec3C_nonneg (x : Fin 3 → ℝ) (f : Fin 3 → Vec3C) :
    0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, x i * RCLike.re ⟪f i, f j⟫_ℂ * x j := by
  have heq : (∑ i : Fin 3, ∑ j : Fin 3, x i * RCLike.re ⟪f i, f j⟫_ℂ * x j) =
      ‖∑ i : Fin 3, (x i : ℂ) • f i‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner, map_sum (RCLike.re (K := ℂ))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, map_sum (RCLike.re (K := ℂ))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change x i * RCLike.re ⟪f i, f j⟫_ℂ * x j = RCLike.re ⟪(x i : ℂ) • f i, (x j : ℂ) • f j⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  rw [heq]; exact sq_nonneg _

private lemma integrable_weighted_re_inner {S : Set Euclid3} {w : Euclid3 → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict S)) {M : ℝ} (hw_bdd : ∀ ξ, |w ξ| ≤ M)
    {u v : Euclid3 → Vec3C} (hu : MemLp u 2 (volume.restrict S))
    (hv : MemLp v 2 (volume.restrict S)) :
    Integrable (fun ξ ↦ w ξ * RCLike.re ⟪u ξ, v ξ⟫_ℂ) (volume.restrict S) := by
  refine ((RCLike.reCLM (K := ℂ)).integrable_comp (hu.integrable_inner hv)).bdd_mul
    (c := M) hw_meas (.of_forall fun ξ ↦ ?_)
  simpa [Real.norm_eq_abs] using hw_bdd ξ

/-- Magnetostatic $3 \times 3$ tensor matrix $\mathcal{N}^0(\alpha B, \mu_r)$ on a measurable
computational domain $\Omega \subseteq \mathbb{R}^3$. -/
noncomputable def mptN0Matrix (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ0Tilde : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    α ^ 3 * (if i = j then ∫ _ in B, (1 - μr⁻¹) else 0) +
      (α ^ 3 / 4) * ∫ ξ in Ω,
        (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ0Tilde i ξ, curlθ0Tilde j ξ⟫_ℂ

/-- Explicit matrix representation of `mptN0Matrix`. -/
lemma mptN0Matrix_def (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ0Tilde : Fin 3 → Euclid3 → Vec3C) :
    mptN0Matrix B Ω α μr curlθ0Tilde = Matrix.of fun i j ↦
      α ^ 3 * (if i = j then ∫ _ in B, (1 - μr⁻¹) else 0) +
        (α ^ 3 / 4) * ∫ ξ in Ω,
          (piecewisePermeability B μr ξ)⁻¹ *
            RCLike.re ⟪curlθ0Tilde i ξ, curlθ0Tilde j ξ⟫_ℂ := by rw [mptN0Matrix]

/-- Entrywise evaluation of `mptN0Matrix`. -/
@[simp, grind =]
lemma mptN0Matrix_apply (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ0Tilde : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    mptN0Matrix B Ω α μr curlθ0Tilde i j =
      α ^ 3 * (if i = j then ∫ _ in B, (1 - μr⁻¹) else 0) +
        (α ^ 3 / 4) * ∫ ξ in Ω,
          (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ0Tilde i ξ, curlθ0Tilde j ξ⟫_ℂ := by
  rw [mptN0Matrix_def, Matrix.of_apply]

/-- Real-part eddy-current $3 \times 3$ tensor matrix $\mathcal{R}(\alpha B, \omega, \sigma_*,
\mu_r)$ on $\Omega \subseteq \mathbb{R}^3$. -/
noncomputable def mptRMatrix (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ1 : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    -(α ^ 3 / 4) * ∫ ξ in Ω,
      (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ1 i ξ, curlθ1 j ξ⟫_ℂ

/-- Explicit matrix representation of `mptRMatrix`. -/
lemma mptRMatrix_def (B Ω : Set Euclid3) (α μr : ℝ) (curlθ1 : Fin 3 → Euclid3 → Vec3C) :
    mptRMatrix B Ω α μr curlθ1 = Matrix.of fun i j ↦
      -(α ^ 3 / 4) * ∫ ξ in Ω,
        (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ1 i ξ, curlθ1 j ξ⟫_ℂ := by
  rw [mptRMatrix]

/-- Entrywise evaluation of `mptRMatrix`. -/
@[simp, grind =]
lemma mptRMatrix_apply (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ1 : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    mptRMatrix B Ω α μr curlθ1 i j =
      -(α ^ 3 / 4) * ∫ ξ in Ω,
        (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ1 i ξ, curlθ1 j ξ⟫_ℂ := by
  rw [mptRMatrix_def, Matrix.of_apply]

/-- Combined real-part MPT tensor matrix $\tilde{\mathcal{R}} = \mathcal{N}^0 + \mathcal{R}$. -/
noncomputable def mptRtildeMatrix (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ0Tilde curlθ1 : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℝ :=
  mptN0Matrix B Ω α μr curlθ0Tilde + mptRMatrix B Ω α μr curlθ1

/-- Definitional additive splitting of `mptRtildeMatrix`. -/
lemma mptRtildeMatrix_def (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ0Tilde curlθ1 : Fin 3 → Euclid3 → Vec3C) :
    mptRtildeMatrix B Ω α μr curlθ0Tilde curlθ1 =
      mptN0Matrix B Ω α μr curlθ0Tilde + mptRMatrix B Ω α μr curlθ1 := by
  rw [mptRtildeMatrix]

/-- Entrywise evaluation of `mptRtildeMatrix`. -/
@[simp, grind =]
lemma mptRtildeMatrix_apply (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ0Tilde curlθ1 : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    mptRtildeMatrix B Ω α μr curlθ0Tilde curlθ1 i j =
      mptN0Matrix B Ω α μr curlθ0Tilde i j + mptRMatrix B Ω α μr curlθ1 i j := by
  rw [mptRtildeMatrix_def, Matrix.add_apply]

/-- Imaginary-part MPT $3 \times 3$ tensor matrix $\mathcal{I}(\alpha B, \omega, \sigma_*, \mu_r)$
integrated over the conducting inclusion $B$. -/
noncomputable def mptIMatrix (B : Set Euclid3) (α ν : ℝ)
    (θ0Tilde θ1 : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (α ^ 3 / 4) * ∫ ξ in B,
      ν * RCLike.re ⟪θ1 i ξ + theta0Total θ0Tilde i ξ, θ1 j ξ + theta0Total θ0Tilde j ξ⟫_ℂ

/-- Explicit matrix representation of `mptIMatrix`. -/
lemma mptIMatrix_def (B : Set Euclid3) (α ν : ℝ) (θ0Tilde θ1 : Fin 3 → Euclid3 → Vec3C) :
    mptIMatrix B α ν θ0Tilde θ1 = Matrix.of fun i j ↦
      (α ^ 3 / 4) * ∫ ξ in B,
        ν * RCLike.re ⟪θ1 i ξ + theta0Total θ0Tilde i ξ, θ1 j ξ + theta0Total θ0Tilde j ξ⟫_ℂ := by
  rw [mptIMatrix]

/-- Entrywise evaluation of `mptIMatrix`. -/
@[simp, grind =]
lemma mptIMatrix_apply (B : Set Euclid3) (α ν : ℝ)
    (θ0Tilde θ1 : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    mptIMatrix B α ν θ0Tilde θ1 i j =
      (α ^ 3 / 4) * ∫ ξ in B,
        ν * RCLike.re ⟪θ1 i ξ + theta0Total θ0Tilde i ξ, θ1 j ξ + theta0Total θ0Tilde j ξ⟫_ℂ := by
  rw [mptIMatrix_def, Matrix.of_apply]

/-- Alternative curl-curl representation of the imaginary-part MPT matrix
$(\mathcal{I})_{ij} = \frac{\alpha^3}{4} \int_B \frac{1}{\nu}
(\nabla \times \mu_r^{-1} \nabla \times \boldsymbol{\theta}_i^{(1)}) \cdot
(\nabla \times \mu_r^{-1} \nabla \times \overline{\boldsymbol{\theta}_j^{(1)}})$. -/
noncomputable def mptIMatrixCurlCurl (B : Set Euclid3) (α ν : ℝ)
    (curlInvMuCurlθ1 : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (α ^ 3 / 4) * ∫ ξ in B, (1 / ν) * RCLike.re ⟪curlInvMuCurlθ1 i ξ, curlInvMuCurlθ1 j ξ⟫_ℂ

/-- Explicit matrix representation of `mptIMatrixCurlCurl`. -/
lemma mptIMatrixCurlCurl_def (B : Set Euclid3) (α ν : ℝ)
    (curlInvMuCurlθ1 : Fin 3 → Euclid3 → Vec3C) :
    mptIMatrixCurlCurl B α ν curlInvMuCurlθ1 = Matrix.of fun i j ↦
      (α ^ 3 / 4) * ∫ ξ in B,
        (1 / ν) * RCLike.re ⟪curlInvMuCurlθ1 i ξ, curlInvMuCurlθ1 j ξ⟫_ℂ := by
  rw [mptIMatrixCurlCurl]

/-- Entrywise evaluation of `mptIMatrixCurlCurl`. -/
@[simp, grind =]
lemma mptIMatrixCurlCurl_apply (B : Set Euclid3) (α ν : ℝ)
    (curlInvMuCurlθ1 : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    mptIMatrixCurlCurl B α ν curlInvMuCurlθ1 i j =
      (α ^ 3 / 4) * ∫ ξ in B,
        (1 / ν) * RCLike.re ⟪curlInvMuCurlθ1 i ξ, curlInvMuCurlθ1 j ξ⟫_ℂ := by
  rw [mptIMatrixCurlCurl_def, Matrix.of_apply]

/-- Exact equivalence between `mptIMatrix` and the curl-curl integral `mptIMatrixCurlCurl` whenever
$\nabla \times \mu_r^{-1} \nabla \times \boldsymbol{\theta}_i^{(1)} =
\mathrm{i} \nu (\boldsymbol{\theta}_i^{(1)} + \boldsymbol{\theta}_i^{(0)})$ holds on $B$
and $0 < \nu$. -/
theorem mptIMatrix_eq_mptIMatrixCurlCurl {B : Set Euclid3} (hB : MeasurableSet B)
    (α : ℝ) {ν : ℝ} (hν : 0 < ν) (θ0Tilde θ1 curlInvMuCurlθ1 : Fin 3 → Euclid3 → Vec3C)
    (hpde : ∀ (i : Fin 3), ∀ ξ ∈ B,
      curlInvMuCurlθ1 i ξ = (Complex.I * (ν : ℂ)) • (θ1 i ξ + theta0Total θ0Tilde i ξ)) :
    mptIMatrix B α ν θ0Tilde θ1 = mptIMatrixCurlCurl B α ν curlInvMuCurlθ1 := by
  ext i j
  simp only [mptIMatrix_apply, mptIMatrixCurlCurl_apply]
  congr 1
  refine setIntegral_congr_fun hB fun ξ hξ ↦ ?_
  rw [hpde i ξ hξ, hpde j ξ hξ, inner_smul_left, inner_smul_right]
  have hunit : starRingEnd ℂ (Complex.I * (ν : ℂ)) *
      ((Complex.I * (ν : ℂ)) * ⟪θ1 i ξ + theta0Total θ0Tilde i ξ,
        θ1 j ξ + theta0Total θ0Tilde j ξ⟫_ℂ) =
      ((ν ^ 2 : ℝ) : ℂ) * ⟪θ1 i ξ + theta0Total θ0Tilde i ξ,
        θ1 j ξ + theta0Total θ0Tilde j ξ⟫_ℂ := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  change ν * RCLike.re ⟪θ1 i ξ + theta0Total θ0Tilde i ξ, θ1 j ξ + theta0Total θ0Tilde j ξ⟫_ℂ =
    1 / ν * RCLike.re (starRingEnd ℂ (Complex.I * (ν : ℂ)) *
      ((Complex.I * (ν : ℂ)) * ⟪θ1 i ξ + theta0Total θ0Tilde i ξ,
        θ1 j ξ + theta0Total θ0Tilde j ξ⟫_ℂ))
  rw [hunit]
  simp only [RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
  have hν_ne : ν ≠ 0 := hν.ne'
  field_simp

/-- Symmetry of `mptN0Matrix`. -/
theorem isSymm_mptN0Matrix (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ0Tilde : Fin 3 → Euclid3 → Vec3C) :
    (mptN0Matrix B Ω α μr curlθ0Tilde).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, mptN0Matrix_apply, eq_comm (a := j) (b := i)]
  congr 2
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [re_inner_Vec3C_comm]

/-- Hermitian property of `mptN0Matrix` over $\mathbb{R}$. -/
theorem isHermitian_mptN0Matrix (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ0Tilde : Fin 3 → Euclid3 → Vec3C) :
    (mptN0Matrix B Ω α μr curlθ0Tilde).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_mptN0Matrix B Ω α μr curlθ0Tilde

/-- Symmetry of `mptRMatrix`. -/
theorem isSymm_mptRMatrix (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ1 : Fin 3 → Euclid3 → Vec3C) :
    (mptRMatrix B Ω α μr curlθ1).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, mptRMatrix_apply]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [re_inner_Vec3C_comm]

/-- Hermitian property of `mptRMatrix` over $\mathbb{R}$. -/
theorem isHermitian_mptRMatrix (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ1 : Fin 3 → Euclid3 → Vec3C) :
    (mptRMatrix B Ω α μr curlθ1).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_mptRMatrix B Ω α μr curlθ1

/-- Symmetry of `mptRtildeMatrix`. -/
theorem isSymm_mptRtildeMatrix (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ0Tilde curlθ1 : Fin 3 → Euclid3 → Vec3C) :
    (mptRtildeMatrix B Ω α μr curlθ0Tilde curlθ1).IsSymm :=
  (isSymm_mptN0Matrix B Ω α μr curlθ0Tilde).add (isSymm_mptRMatrix B Ω α μr curlθ1)

/-- Hermitian property of `mptRtildeMatrix` over $\mathbb{R}$. -/
theorem isHermitian_mptRtildeMatrix (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ0Tilde curlθ1 : Fin 3 → Euclid3 → Vec3C) :
    (mptRtildeMatrix B Ω α μr curlθ0Tilde curlθ1).IsHermitian :=
  (isHermitian_mptN0Matrix B Ω α μr curlθ0Tilde).add (isHermitian_mptRMatrix B Ω α μr curlθ1)

/-- Symmetry of `mptIMatrix`. -/
theorem isSymm_mptIMatrix (B : Set Euclid3) (α ν : ℝ)
    (θ0Tilde θ1 : Fin 3 → Euclid3 → Vec3C) :
    (mptIMatrix B α ν θ0Tilde θ1).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, mptIMatrix_apply]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [re_inner_Vec3C_comm]

/-- Hermitian property of `mptIMatrix` over $\mathbb{R}$. -/
theorem isHermitian_mptIMatrix (B : Set Euclid3) (α ν : ℝ)
    (θ0Tilde θ1 : Fin 3 → Euclid3 → Vec3C) :
    (mptIMatrix B α ν θ0Tilde θ1).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_mptIMatrix B α ν θ0Tilde θ1

/-- Negative semidefiniteness of `mptRMatrix` (equivalently `(-mptRMatrix ...).PosSemidef`) for
$0 < \alpha$, $0 < \mu_r$, measurable $B$, and $L^2(\Omega)$-integrable curl fields. -/
theorem posSemidef_neg_mptRMatrix {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr : ℝ} (hα : 0 < α) (hμr : 0 < μr) {curlθ1 : Fin 3 → Euclid3 → Vec3C}
    (hcurl_lp : ∀ i, MemLp (curlθ1 i) 2 (volume.restrict Ω)) :
    (-mptRMatrix B Ω α μr curlθ1).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_mptRMatrix B Ω α μr curlθ1).neg, fun x ↦ ?_⟩
  have hmeas_inv : AEStronglyMeasurable (fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹)
      (volume.restrict Ω) :=
    ((measurable_piecewisePermeability hB μr).inv).aestronglyMeasurable
  have hbdd_inv : ∀ ξ, |(piecewisePermeability B μr ξ)⁻¹| ≤ max 1 μr⁻¹ := fun ξ ↦ by
    rw [abs_of_pos (inv_piecewisePermeability_pos B hμr ξ)]
    exact inv_piecewisePermeability_le_max B μr ξ
  let g : Fin 3 → Fin 3 → Euclid3 → ℝ := fun i j ξ ↦
    (α ^ 3 / 4) * (x i * x j) *
      ((piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ1 i ξ, curlθ1 j ξ⟫_ℂ)
  have hint (i j : Fin 3) : Integrable (g i j) (volume.restrict Ω) :=
    (integrable_weighted_re_inner hmeas_inv hbdd_inv (hcurl_lp i) (hcurl_lp j)).const_mul
      ((α ^ 3 / 4) * (x i * x j))
  have hquad : star x ⬝ᵥ ((-mptRMatrix B Ω α μr curlθ1) *ᵥ x) =
      ∫ ξ in Ω, ∑ i : Fin 3, ∑ j : Fin 3, g i j ξ := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, mptRMatrix_apply, Pi.star_apply,
      star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g]; rw [integral_const_mul]; ring
  rw [hquad]
  refine integral_nonneg fun ξ ↦ ?_
  have hpt : (∑ i : Fin 3, ∑ j : Fin 3, g i j ξ) =
      (α ^ 3 / 4) * (piecewisePermeability B μr ξ)⁻¹ *
        (∑ i : Fin 3, ∑ j : Fin 3, x i * RCLike.re ⟪curlθ1 i ξ, curlθ1 j ξ⟫_ℂ * x j) := by
    simp only [g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  exact mul_nonneg (mul_nonneg (by positivity) (inv_piecewisePermeability_pos B hμr ξ).le)
    (re_inner_sum_Vec3C_nonneg x _)

/-- Positive semidefiniteness of `mptIMatrix` for $0 < \alpha$, $0 \le \nu$, and $L^2(B)$-integrable
total fields. -/
theorem posSemidef_mptIMatrix {B : Set Euclid3} {α ν : ℝ} (hα : 0 < α) (hν : 0 ≤ ν)
    {θ0Tilde θ1 : Fin 3 → Euclid3 → Vec3C}
    (htot_lp : ∀ i, MemLp (fun ξ ↦ θ1 i ξ + theta0Total θ0Tilde i ξ) 2 (volume.restrict B)) :
    (mptIMatrix B α ν θ0Tilde θ1).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_mptIMatrix B α ν θ0Tilde θ1, fun x ↦ ?_⟩
  let u : Fin 3 → Euclid3 → Vec3C := fun i ξ ↦ θ1 i ξ + theta0Total θ0Tilde i ξ
  let g : Fin 3 → Fin 3 → Euclid3 → ℝ := fun i j ξ ↦
    ((α ^ 3 / 4) * (x i * x j) * ν) * RCLike.re ⟪u i ξ, u j ξ⟫_ℂ
  have hint (i j : Fin 3) : Integrable (g i j) (volume.restrict B) :=
    ((RCLike.reCLM (K := ℂ)).integrable_comp
      ((htot_lp i).integrable_inner (htot_lp j))).const_mul ((α ^ 3 / 4) * (x i * x j) * ν)
  have hquad : star x ⬝ᵥ ((mptIMatrix B α ν θ0Tilde θ1) *ᵥ x) =
      ∫ ξ in B, ∑ i : Fin 3, ∑ j : Fin 3, g i j ξ := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    simp only [dotProduct, Matrix.mulVec, mptIMatrix_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change x i * ((α ^ 3 / 4) * (∫ ξ in B, ν * RCLike.re ⟪u i ξ, u j ξ⟫_ℂ) * x j) =
      ∫ ξ in B, ((α ^ 3 / 4) * (x i * x j) * ν) * RCLike.re ⟪u i ξ, u j ξ⟫_ℂ
    rw [integral_const_mul, integral_const_mul]; ring
  rw [hquad]
  refine integral_nonneg fun ξ ↦ ?_
  have hpt : (∑ i : Fin 3, ∑ j : Fin 3, g i j ξ) =
      (α ^ 3 / 4) * ν *
        (∑ i : Fin 3, ∑ j : Fin 3, x i * RCLike.re ⟪u i ξ, u j ξ⟫_ℂ * x j) := by
    simp only [g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  exact mul_nonneg (mul_nonneg (by positivity) hν) (re_inner_sum_Vec3C_nonneg x _)

/-- Parameter-dependent MPT commutator
$\mathcal{Z}(\nu) := [\mathcal{R}(\nu), \mathcal{I}(\nu)]$. -/
def mptCommZ (R I : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := R * I - I * R

/-- Definitional unfolding of `mptCommZ`. -/
@[grind =]
lemma mptCommZ_def (R I : Matrix (Fin 3) (Fin 3) ℝ) :
    mptCommZ R I = R * I - I * R := by rw [mptCommZ]

/-- Parameter-dependent magnetostatic-imaginary MPT commutator
$\mathcal{Z}^{(0)}(\nu) := [\mathcal{N}^{(0)}, \mathcal{I}(\nu)]$. -/
def mptCommZ0 (N0 I : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := N0 * I - I * N0

/-- Definitional unfolding of `mptCommZ0`. -/
@[grind =]
lemma mptCommZ0_def (N0 I : Matrix (Fin 3) (Fin 3) ℝ) :
    mptCommZ0 N0 I = N0 * I - I * N0 := by rw [mptCommZ0]

/-- Combined real-imaginary MPT commutator
$\tilde{\mathcal{Z}}(\nu) := [\tilde{\mathcal{R}}(\nu), \mathcal{I}(\nu)]$. -/
def mptCommZtilde (Rtilde I : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Rtilde * I - I * Rtilde

/-- Definitional unfolding of `mptCommZtilde`. -/
@[grind =]
lemma mptCommZtilde_def (Rtilde I : Matrix (Fin 3) (Fin 3) ℝ) :
    mptCommZtilde Rtilde I = Rtilde * I - I * Rtilde := by rw [mptCommZtilde]

/-- Skew-symmetry $(\mathcal{Z})^\top = -\mathcal{Z}$ of the commutator of symmetric matrices. -/
theorem transpose_mptCommZ {R I : Matrix (Fin 3) (Fin 3) ℝ} (hR : R.IsSymm) (hI : I.IsSymm) :
    (mptCommZ R I)ᵀ = -mptCommZ R I := by
  rw [mptCommZ_def, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    hR.eq, hI.eq, neg_sub]

/-- Diagonal entries of `mptCommZ` vanish for symmetric `R` and `I`. -/
@[simp]
theorem mptCommZ_diag_eq_zero {R I : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R.IsSymm) (hI : I.IsSymm) (i : Fin 3) : mptCommZ R I i i = 0 := by
  have h := congrFun (congrFun (transpose_mptCommZ hR hI) i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith

/-- Additive decomposition $\tilde{\mathcal{Z}}(\nu) = \mathcal{Z}(\nu) + \mathcal{Z}^{(0)}(\nu)$
for $\tilde{\mathcal{R}} = \mathcal{N}^{(0)} + \mathcal{R}$. -/
theorem mptCommZtilde_add (N0 R I : Matrix (Fin 3) (Fin 3) ℝ) :
    mptCommZtilde (N0 + R) I = mptCommZ R I + mptCommZ0 N0 I := by
  rw [mptCommZtilde_def, mptCommZ_def, mptCommZ0_def, add_mul, mul_add]; abel

/-- Symmetry-induced commutator vanishing: if $\mathcal{N}^0$, $\mathcal{R}$, and $\mathcal{I}$ are
simultaneously diagonalized in a common orthogonal frame $Q \in O(3)$, then $\mathcal{Z}$,
$\mathcal{Z}^{(0)}$, and $\tilde{\mathcal{Z}}$ vanish identically. -/
theorem mptCommutators_eq_zero_of_common_eigenframe
    {N0 R I Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q * Qᵀ = 1) {dN0 dR dI : Fin 3 → ℝ}
    (hN0 : N0 = Qᵀ * Matrix.diagonal dN0 * Q) (hR : R = Qᵀ * Matrix.diagonal dR * Q)
    (hI : I = Qᵀ * Matrix.diagonal dI * Q) :
    mptCommZ R I = 0 ∧ mptCommZ0 N0 I = 0 ∧ mptCommZtilde (N0 + R) I = 0 := by
  have hcomm_diag (d₁ d₂ : Fin 3 → ℝ) :
      (Qᵀ * Matrix.diagonal d₁ * Q) * (Qᵀ * Matrix.diagonal d₂ * Q) -
        (Qᵀ * Matrix.diagonal d₂ * Q) * (Qᵀ * Matrix.diagonal d₁ * Q) = 0 := by
    have hmul (a b : Fin 3 → ℝ) :
        (Qᵀ * Matrix.diagonal a * Q) * (Qᵀ * Matrix.diagonal b * Q) =
          Qᵀ * Matrix.diagonal (a * b) * Q := by
      calc (Qᵀ * Matrix.diagonal a * Q) * (Qᵀ * Matrix.diagonal b * Q)
          = Qᵀ * Matrix.diagonal a * (Q * Qᵀ) * Matrix.diagonal b * Q := by simp [Matrix.mul_assoc]
        _ = Qᵀ * (Matrix.diagonal a * Matrix.diagonal b) * Q := by
              rw [hQ, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = Qᵀ * Matrix.diagonal (a * b) * Q := by rw [Matrix.diagonal_mul_diagonal]; rfl
    rw [hmul d₁ d₂, hmul d₂ d₁, mul_comm d₁ d₂, sub_self]
  have hZ : mptCommZ R I = 0 := by rw [mptCommZ_def, hR, hI]; exact hcomm_diag dR dI
  have hZ0 : mptCommZ0 N0 I = 0 := by rw [mptCommZ0_def, hN0, hI]; exact hcomm_diag dN0 dI
  exact ⟨hZ, hZ0, by rw [mptCommZtilde_add, hZ, hZ0, add_zero]⟩

/-! ### Weak Variational Formulations and Unconditional Commutator Growth Bounds -/

/-- $L^2(S; \mathbb{C}^3)$ norm $(\int_S \|u(\boldsymbol{\xi})\|^2 \, d\boldsymbol{\xi})^{1/2}$. -/
noncomputable def l2NormOn (S : Set Euclid3) (u : Euclid3 → Vec3C) : ℝ :=
  Real.sqrt (∫ ξ in S, ‖u ξ‖ ^ 2)

/-- Definitional unfolding of `l2NormOn`. -/
@[grind =]
lemma l2NormOn_def (S : Set Euclid3) (u : Euclid3 → Vec3C) :
    l2NormOn S u = Real.sqrt (∫ ξ in S, ‖u ξ‖ ^ 2) := by rw [l2NormOn]

/-- Nonnegativity of `l2NormOn`. -/
lemma l2NormOn_nonneg (S : Set Euclid3) (u : Euclid3 → Vec3C) : 0 ≤ l2NormOn S u :=
  Real.sqrt_nonneg _

/-- Squared $L^2(S)$ norm identity `l2NormOn S u ^ 2 = ∫ ξ in S, ‖u ξ‖ ^ 2`. -/
lemma sq_l2NormOn (S : Set Euclid3) (u : Euclid3 → Vec3C) :
    l2NormOn S u ^ 2 = ∫ ξ in S, ‖u ξ‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- $\mathbf{H}(\mathrm{curl}, \Omega)$ graph norm
$(\int_\Omega \|u\|^2 + \int_\Omega \|\nabla \times u\|^2)^{1/2}$. -/
noncomputable def hcurlNormOn (Ω : Set Euclid3) (u curlu : Euclid3 → Vec3C) : ℝ :=
  Real.sqrt ((∫ ξ in Ω, ‖u ξ‖ ^ 2) + (∫ ξ in Ω, ‖curlu ξ‖ ^ 2))

/-- Definitional unfolding of `hcurlNormOn`. -/
@[grind =]
lemma hcurlNormOn_def (Ω : Set Euclid3) (u curlu : Euclid3 → Vec3C) :
    hcurlNormOn Ω u curlu =
      Real.sqrt ((∫ ξ in Ω, ‖u ξ‖ ^ 2) + (∫ ξ in Ω, ‖curlu ξ‖ ^ 2)) := by rw [hcurlNormOn]

/-- Nonnegativity of `hcurlNormOn`. -/
lemma hcurlNormOn_nonneg (Ω : Set Euclid3) (u curlu : Euclid3 → Vec3C) :
    0 ≤ hcurlNormOn Ω u curlu := Real.sqrt_nonneg _

/-- `l2NormOn Ω u` is bounded above by `hcurlNormOn Ω u curlu`. -/
lemma l2NormOn_le_hcurlNormOn (Ω : Set Euclid3) (u curlu : Euclid3 → Vec3C) :
    l2NormOn Ω u ≤ hcurlNormOn Ω u curlu :=
  Real.sqrt_le_sqrt
    (by linarith [integral_nonneg (μ := volume.restrict Ω) fun ξ ↦ sq_nonneg ‖curlu ξ‖])

/-- `l2NormOn Ω curlu` is bounded above by `hcurlNormOn Ω u curlu`. -/
lemma l2NormOn_curl_le_hcurlNormOn (Ω : Set Euclid3) (u curlu : Euclid3 → Vec3C) :
    l2NormOn Ω curlu ≤ hcurlNormOn Ω u curlu :=
  Real.sqrt_le_sqrt
    (by linarith [integral_nonneg (μ := volume.restrict Ω) fun ξ ↦ sq_nonneg ‖u ξ‖])

/-- Domain monotonicity `l2NormOn B u ≤ l2NormOn Ω u` for $B \subseteq \Omega$ and
$u \in L^2(\Omega)$. -/
lemma l2NormOn_mono {B Ω : Set Euclid3} (hsub : B ⊆ Ω) {u : Euclid3 → Vec3C}
    (hu : MemLp u 2 (volume.restrict Ω)) : l2NormOn B u ≤ l2NormOn Ω u :=
  Real.sqrt_le_sqrt (setIntegral_mono_set (hu.integrable_norm_pow two_ne_zero)
    (.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub))

/-- On $B \subseteq \Omega$, `l2NormOn B u ≤ hcurlNormOn Ω u curlu` for $u \in L^2(\Omega)$. -/
lemma l2NormOn_subset_le_hcurlNormOn {B Ω : Set Euclid3} (hsub : B ⊆ Ω)
    {u : Euclid3 → Vec3C} (hu : MemLp u 2 (volume.restrict Ω)) (curlu : Euclid3 → Vec3C) :
    l2NormOn B u ≤ hcurlNormOn Ω u curlu :=
  (l2NormOn_mono hsub hu).trans (l2NormOn_le_hcurlNormOn Ω u curlu)

private lemma lp_norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {μ : Measure Euclid3} (f : Lp E 2 μ) : ‖f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 ∂μ := by
  have h : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp
  have hre : ‖f‖ ^ 2 = (⟪f, f⟫_ℂ).re := by rw [← h]; exact (Complex.ofReal_re _).symm
  have hcomm := (Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)).symm
  simp only [Complex.reCLM_apply] at hcomm
  rw [hre, L2.inner_def, hcomm]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have hξ : ((‖f ξ‖ ^ 2 : ℝ) : ℂ) = ⟪f ξ, f ξ⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [← hξ]; exact Complex.ofReal_re _

private lemma norm_toLp_eq_l2NormOn {S : Set Euclid3} {u : Euclid3 → Vec3C}
    (hu : MemLp u 2 (volume.restrict S)) : ‖hu.toLp u‖ = l2NormOn S u := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (l2NormOn_nonneg S u), lp_norm_sq_eq_integral, sq_l2NormOn]
  exact integral_congr_ae (hu.coeFn_toLp.mono fun _ hξ ↦ by dsimp only; rw [hξ])

/-- Cauchy--Schwarz inequality for complex $L^2(S; \mathbb{C}^3)$ inner products. -/
lemma norm_setIntegral_inner_le_l2NormOn {S : Set Euclid3} {u v : Euclid3 → Vec3C}
    (hu : MemLp u 2 (volume.restrict S)) (hv : MemLp v 2 (volume.restrict S)) :
    ‖∫ ξ in S, ⟪u ξ, v ξ⟫_ℂ‖ ≤ l2NormOn S u * l2NormOn S v := by
  have heq : (∫ ξ in S, ⟪u ξ, v ξ⟫_ℂ) = ⟪hu.toLp u, hv.toLp v⟫_ℂ := by
    rw [L2.inner_toLp (𝕜 := ℂ) (hu.toLp u) hv]
    exact integral_congr_ae (hu.coeFn_toLp.mono fun _ hξ ↦ by dsimp only; rw [hξ])
  rw [heq, ← norm_toLp_eq_l2NormOn hu, ← norm_toLp_eq_l2NormOn hv]
  exact norm_inner_le_norm _ _

/-- Triangle inequality `l2NormOn S (u + v) ≤ l2NormOn S u + l2NormOn S v` on $L^2(S)$. -/
lemma l2NormOn_add_le {S : Set Euclid3} {u v : Euclid3 → Vec3C}
    (hu : MemLp u 2 (volume.restrict S)) (hv : MemLp v 2 (volume.restrict S)) :
    l2NormOn S (u + v) ≤ l2NormOn S u + l2NormOn S v := by
  rw [← norm_toLp_eq_l2NormOn hu, ← norm_toLp_eq_l2NormOn hv,
    ← norm_toLp_eq_l2NormOn (hu.add hv), MemLp.toLp_add]
  exact norm_add_le (hu.toLp u) (hv.toLp v)

/-- Pointwise weighted Cauchy--Schwarz bound on real-part inner products over $S$:
$|\int_S w(\boldsymbol{\xi}) \mathrm{Re}\langle u, v \rangle| \le M \|u\|_{L^2(S)}
\|v\|_{L^2(S)}$ whenever $|w(\boldsymbol{\xi})| \le M$. -/
lemma abs_setIntegral_weighted_re_inner_le {S : Set Euclid3} {w : Euclid3 → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hw_bdd : ∀ ξ, |w ξ| ≤ M)
    {u v : Euclid3 → Vec3C} (hu : MemLp u 2 (volume.restrict S))
    (hv : MemLp v 2 (volume.restrict S)) :
    |∫ ξ in S, w ξ * RCLike.re ⟪u ξ, v ξ⟫_ℂ| ≤ M * l2NormOn S u * l2NormOn S v := by
  have hnorm_uv : Integrable (fun ξ ↦ ‖u ξ‖ * ‖v ξ‖) (volume.restrict S) := by
    refine Integrable.mono'
      (((hu.integrable_norm_pow two_ne_zero).add (hv.integrable_norm_pow two_ne_zero)).div_const 2)
      (hu.aestronglyMeasurable.norm.mul hv.aestronglyMeasurable.norm) (.of_forall fun ξ ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖u ξ‖ - ‖v ξ‖)]
  have hcs_norm : (∫ ξ in S, ‖u ξ‖ * ‖v ξ‖) ≤ l2NormOn S u * l2NormOn S v := by
    let uC : Euclid3 → ℂ := fun ξ ↦ (‖u ξ‖ : ℂ)
    let vC : Euclid3 → ℂ := fun ξ ↦ (‖v ξ‖ : ℂ)
    have huC : MemLp uC 2 (volume.restrict S) :=
      MemLp.of_le_mul (hu.norm)
        (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable.norm)
        (c := 1) (.of_forall fun ξ ↦ by simp [uC])
    have hvC : MemLp vC 2 (volume.restrict S) :=
      MemLp.of_le_mul (hv.norm)
        (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable.norm)
        (c := 1) (.of_forall fun ξ ↦ by simp [vC])
    have hint_uvC : Integrable (fun ξ ↦ ⟪(huC.toLp uC) ξ, vC ξ⟫_ℂ) (volume.restrict S) :=
      (L2.integrable_inner (𝕜 := ℂ) (huC.toLp uC) (hvC.toLp vC)).congr
        (hvC.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])
    have hcomm := (Complex.reCLM.integral_comp_comm hint_uvC).symm
    simp only [Complex.reCLM_apply] at hcomm
    have heq_inner : (∫ ξ in S, ‖u ξ‖ * ‖v ξ‖) = (⟪huC.toLp uC, hvC.toLp vC⟫_ℂ).re := by
      rw [L2.inner_toLp (𝕜 := ℂ) (huC.toLp uC) hvC, hcomm]
      refine integral_congr_ae (huC.coeFn_toLp.mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [hξ]; simp [uC, vC, RCLike.inner_apply, mul_comm]
    have hnu : ‖huC.toLp uC‖ = l2NormOn S u := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (l2NormOn_nonneg S u), lp_norm_sq_eq_integral, sq_l2NormOn]
      exact integral_congr_ae (huC.coeFn_toLp.mono fun ξ hξ ↦ by simp [hξ, uC])
    have hnv : ‖hvC.toLp vC‖ = l2NormOn S v := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (l2NormOn_nonneg S v), lp_norm_sq_eq_integral, sq_l2NormOn]
      exact integral_congr_ae (hvC.coeFn_toLp.mono fun ξ hξ ↦ by simp [hξ, vC])
    rw [heq_inner, ← hnu, ← hnv]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  calc |∫ ξ in S, w ξ * RCLike.re ⟪u ξ, v ξ⟫_ℂ|
      = ‖∫ ξ in S, w ξ * RCLike.re ⟪u ξ, v ξ⟫_ℂ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ξ in S, ‖w ξ * RCLike.re ⟪u ξ, v ξ⟫_ℂ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ in S, M * (‖u ξ‖ * ‖v ξ‖) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (hnorm_uv.const_mul M) (.of_forall fun ξ ↦ ?_)
        dsimp only; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (hw_bdd ξ) ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
          (abs_nonneg _) hM
    _ = M * ∫ ξ in S, ‖u ξ‖ * ‖v ξ‖ := integral_const_mul M _
    _ ≤ M * (l2NormOn S u * l2NormOn S v) := mul_le_mul_of_nonneg_left hcs_norm hM
    _ = M * l2NormOn S u * l2NormOn S v := (mul_assoc _ _ _).symm

/-- On a bounded domain $\Omega$, `MemH0CurlOn Ω` is closed under pointwise addition. -/
lemma memH0CurlOn_add_of_isBounded {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {u₁ w₁ u₂ w₂ : Euclid3 → Vec3C}
    (h₁ : MemH0CurlOn Ω u₁ w₁) (h₂ : MemH0CurlOn Ω u₂ w₂) :
    MemH0CurlOn Ω (u₁ + u₂) (w₁ + w₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun Φ hΦ ↦ ?_⟩
  have hΦ_lp := memLp_two_of_continuous_on_bounded hbdd hΦ.continuous
  have hcΦ_lp := memLp_two_of_continuous_on_bounded hbdd (contDiff_classicalCurlVec3C hΦ).continuous
  have hadd1 : (fun x ↦ ⟪(u₁ + u₂) x, classicalCurlVec3C Φ x⟫_ℂ) =
      fun x ↦ ⟪u₁ x, classicalCurlVec3C Φ x⟫_ℂ + ⟪u₂ x, classicalCurlVec3C Φ x⟫_ℂ :=
    funext fun x ↦ inner_add_left _ _ _
  have hadd2 : (fun x ↦ ⟪(w₁ + w₂) x, Φ x⟫_ℂ) =
      fun x ↦ ⟪w₁ x, Φ x⟫_ℂ + ⟪w₂ x, Φ x⟫_ℂ :=
    funext fun x ↦ inner_add_left _ _ _
  rw [hadd1, hadd2, integral_add (h₁.1.integrable_inner hcΦ_lp) (h₂.1.integrable_inner hcΦ_lp),
    integral_add (h₁.2.1.integrable_inner hΦ_lp) (h₂.2.1.integrable_inner hΦ_lp),
    h₁.2.2 Φ hΦ, h₂.2.2 Φ hΦ]

/-- Any smooth compactly supported complex vector field supported inside an open domain $\Omega$
belongs to `MemH0CurlOn Ω` with its classical curl. -/
lemma memH0CurlOn_of_contDiff_hasCompactSupport {Ω : Set Euclid3}
    {v : Euclid3 → Vec3C} (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v)
    (hv_cs : HasCompactSupport v) (hv_sub : tsupport v ⊆ Ω) :
    MemH0CurlOn Ω v (classicalCurlVec3C v) := by
  let w := classicalCurlVec3C v
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_classicalCurlVec3C hv_cd
  have hw_sub_v : tsupport w ⊆ tsupport v := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport v)
    rw [Function.mem_support] at hx; by_contra hnot; apply hx
    have hz : v =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hpz (i k : Fin 3) : partialDerivComplex i (fun y ↦ v y k) x = 0 := by
      have hzk : (fun y ↦ v y k) =ᶠ[𝓝 x] 0 := hz.mono fun y hy ↦ by simp [hy]
      rw [partialDerivComplex_apply, hzk.fderiv_eq]; simp
    ext j; fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w, classicalCurlVec3C_apply_zero,
        classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, hpz, sub_self, PiLp.zero_apply]
  have hw_cs : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact hv_cs.isCompact
      ((subset_tsupport _).trans hw_sub_v)
  refine ⟨(hv_cd.continuous.memLp_of_hasCompactSupport hv_cs).restrict Ω,
    (hw_cd.continuous.memLp_of_hasCompactSupport hw_cs).restrict Ω, fun Φ hΦ ↦ ?_⟩
  obtain ⟨R, hR⟩ := hv_cs.isCompact.isBounded.subset_closedBall (0 : Euclid3)
  let R₁ : ℝ := max R 0 + 1
  have hR₁ : 0 < R₁ := by positivity
  have hsupp_ball : tsupport v ⊆ ball (0 : Euclid3) R₁ := fun x hx ↦ by
    have hb := mem_closedBall.mp (hR hx); rw [mem_ball]; linarith [le_max_left R 0]
  have hid := (hasTangentialTraceOn_of_contDiff isOpen_ball isBounded_ball
    (isGaussGreenBoundaryDomain_ball3 0 hR₁) hv_cd).2.2.2.2 Φ hΦ
  have hbd0 : ∫ x in frontier (ball (0 : Euclid3) R₁),
      ⟪crossVec3C (v x) (realToVec3C ((ballGaussGreenBundle3 0 R₁).outwardNormal x)),
        Φ x⟫_ℂ ∂(ballGaussGreenBundle3 0 R₁).boundaryMeasure = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [isOpen_ball.frontier_eq] at hx
    simp [image_eq_zero_of_notMem_tsupport (f := v) fun hm ↦ hx.2 (hsupp_ball hm)]
  rw [hbd0] at hid
  have heq1 : (∫ x in Ω, ⟪v x, classicalCurlVec3C Φ x⟫_ℂ) =
      ∫ x in ball (0 : Euclid3) R₁, ⟪v x, classicalCurlVec3C Φ x⟫_ℂ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (f := v) fun hm ↦ hx (hv_sub hm)]).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (f := v) fun hm ↦ hx (hsupp_ball hm)]).symm
  have heq2 : (∫ x in Ω, ⟪w x, Φ x⟫_ℂ) = ∫ x in ball (0 : Euclid3) R₁, ⟪w x, Φ x⟫_ℂ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (f := w) fun hm ↦ hx (hv_sub (hw_sub_v hm))]).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (f := w) fun hm ↦
        hx (hsupp_ball (hw_sub_v hm))]).symm
  rw [heq1, heq2, sub_eq_zero.mp hid]

/-- Unregularized weak eddy-current variational problem in $\mathbf{H}_0(\mathrm{curl}, \Omega)$
with Coulomb gauge $\nabla \cdot \boldsymbol{\theta}_i^{(1)} = 0$ in
$\Omega \setminus \overline{B}$. -/
def IsMPTEddyWeakSol (B Ω : Set Euclid3) (μr ν : ℝ)
    (θ0Tilde θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C) : Prop :=
  (∀ i : Fin 3, MemH0CurlOn Ω (θ1 i) (curlθ1 i)) ∧
  (∀ i : Fin 3, HasWeakDivOn (Ω \ closure B) (θ1 i) 0) ∧
  ∀ (i : Fin 3) (w curlw : Euclid3 → Vec3C), MemH0CurlOn Ω w curlw →
    (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ1 i ξ⟫_ℂ) -
      Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪w ξ, θ1 i ξ⟫_ℂ) =
      Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪w ξ, theta0Total θ0Tilde i ξ⟫_ℂ)

/-- Unfolding characterization of `IsMPTEddyWeakSol`. -/
@[grind =]
lemma isMPTEddyWeakSol_iff {B Ω : Set Euclid3} {μr ν : ℝ}
    {θ0Tilde θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C} :
    IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1 ↔
      (∀ i : Fin 3, MemH0CurlOn Ω (θ1 i) (curlθ1 i)) ∧
      (∀ i : Fin 3, HasWeakDivOn (Ω \ closure B) (θ1 i) 0) ∧
      ∀ (i : Fin 3) (w curlw : Euclid3 → Vec3C), MemH0CurlOn Ω w curlw →
        (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ1 i ξ⟫_ℂ) -
          Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪w ξ, θ1 i ξ⟫_ℂ) =
          Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪w ξ, theta0Total θ0Tilde i ξ⟫_ℂ) := by
  rw [IsMPTEddyWeakSol]

/-- Regularized weak eddy-current variational problem in $\mathbf{H}_0(\mathrm{curl}, \Omega)$
with parameter $\varepsilon$. -/
def IsMPTRegEddyWeakSol (B Ω : Set Euclid3) (μr ν ε : ℝ)
    (θ0Tildeε θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C) : Prop :=
  (∀ i : Fin 3, MemH0CurlOn Ω (θ1ε i) (curlθ1ε i)) ∧
  ∀ (i : Fin 3) (w curlw : Euclid3 → Vec3C), MemH0CurlOn Ω w curlw →
    (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ1ε i ξ⟫_ℂ) -
      Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪w ξ, θ1ε i ξ⟫_ℂ) +
      (ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪w ξ, θ1ε i ξ⟫_ℂ) =
      Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪w ξ, theta0Total θ0Tildeε i ξ⟫_ℂ)

/-- Unfolding characterization of `IsMPTRegEddyWeakSol`. -/
@[grind =]
lemma isMPTRegEddyWeakSol_iff {B Ω : Set Euclid3} {μr ν ε : ℝ}
    {θ0Tildeε θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C} :
    IsMPTRegEddyWeakSol B Ω μr ν ε θ0Tildeε θ1ε curlθ1ε ↔
      (∀ i : Fin 3, MemH0CurlOn Ω (θ1ε i) (curlθ1ε i)) ∧
      ∀ (i : Fin 3) (w curlw : Euclid3 → Vec3C), MemH0CurlOn Ω w curlw →
        (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ1ε i ξ⟫_ℂ) -
          Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪w ξ, θ1ε i ξ⟫_ℂ) +
          (ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪w ξ, θ1ε i ξ⟫_ℂ) =
          Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪w ξ, theta0Total θ0Tildeε i ξ⟫_ℂ) := by
  rw [IsMPTRegEddyWeakSol]

private lemma self_weighted_curl_integral_eq_ofReal {B Ω : Set Euclid3} {μr : ℝ}
    (u : Euclid3 → Vec3C) :
    (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪u ξ, u ξ⟫_ℂ) =
      ((∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * ‖u ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hpt (ξ : Euclid3) : ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪u ξ, u ξ⟫_ℂ =
      (((piecewisePermeability B μr ξ)⁻¹ * ‖u ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  simp_rw [hpt]; exact integral_ofReal

/-- Exact Pythagorean $L^2(B)$ energy identity for weak solutions of the eddy-current problem:
$\|\boldsymbol{\theta}_i^{(1)} + \boldsymbol{\theta}_i^{(0)}\|_{L^2(B)}^2 +
\|\boldsymbol{\theta}_i^{(1)}\|_{L^2(B)}^2 = \|\boldsymbol{\theta}_i^{(0)}\|_{L^2(B)}^2$
for all $0 < \nu$. -/
theorem pythagorean_l2NormOn_of_isMPTEddyWeakSol {B Ω : Set Euclid3}
    (hsub : B ⊆ Ω) (hbddB : Bornology.IsBounded B) {μr ν : ℝ} (hν : 0 < ν)
    {θ0Tilde θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C}
    (hθ0_lp : ∀ i, MemLp (θ0Tilde i) 2 (volume.restrict B))
    (hsol : IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1) (i : Fin 3) :
    l2NormOn B (fun ξ ↦ θ1 i ξ + theta0Total θ0Tilde i ξ) ^ 2 + l2NormOn B (θ1 i) ^ 2 =
      l2NormOn B (theta0Total θ0Tilde i) ^ 2 := by
  have htest := hsol.2.2 i (θ1 i) (curlθ1 i) (hsol.1 i)
  rw [self_weighted_curl_integral_eq_ofReal] at htest
  have hθ1_B : MemLp (θ1 i) 2 (volume.restrict B) :=
    (hsol.1 i).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hθ0tot_B : MemLp (theta0Total θ0Tilde i) 2 (volume.restrict B) :=
    (hθ0_lp i).add (memLp_two_of_continuous_on_bounded hbddB
      (contDiff_coordCrossField i).continuous)
  have h11_eq : (∫ ξ in B, ⟪θ1 i ξ, θ1 i ξ⟫_ℂ) = ((l2NormOn B (θ1 i) ^ 2 : ℝ) : ℂ) := by
    rw [sq_l2NormOn]
    have hpt (ξ : Euclid3) : ⟪θ1 i ξ, θ1 i ξ⟫_ℂ = ((‖θ1 i ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    simp_rw [hpt]; exact integral_ofReal
  have him : (∫ ξ in B, (⟪θ1 i ξ, theta0Total θ0Tilde i ξ⟫_ℂ).re) = -(l2NormOn B (θ1 i) ^ 2) := by
    have him_eq := congrArg Complex.im htest
    rw [h11_eq] at him_eq
    set a : ℝ := ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * ‖curlθ1 i ξ‖ ^ 2
    set b : ℝ := l2NormOn B (θ1 i) ^ 2
    set z : ℂ := ∫ ξ in B, ⟪θ1 i ξ, theta0Total θ0Tilde i ξ⟫_ℂ
    change ((a : ℂ) - Complex.I * (ν : ℂ) * (b : ℂ)).im = (Complex.I * (ν : ℂ) * z).im at him_eq
    simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero,
      zero_add, zero_sub] at him_eq
    have hre_comm : z.re = ∫ ξ in B, (⟪θ1 i ξ, theta0Total θ0Tilde i ξ⟫_ℂ).re := by
      simpa [z] using (Complex.reCLM.integral_comp_comm (hθ1_B.integrable_inner hθ0tot_B)).symm
    rw [hre_comm] at him_eq
    nlinarith
  have hexp (ξ : Euclid3) : ‖θ1 i ξ + theta0Total θ0Tilde i ξ‖ ^ 2 =
      ‖θ1 i ξ‖ ^ 2 + 2 * (⟪θ1 i ξ, theta0Total θ0Tilde i ξ⟫_ℂ).re +
        ‖theta0Total θ0Tilde i ξ‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ)]; simp only [RCLike.re_eq_complex_re]
  have hint1 : Integrable (fun ξ ↦ ‖θ1 i ξ‖ ^ 2) (volume.restrict B) :=
    hθ1_B.integrable_norm_pow two_ne_zero
  have hint0 : Integrable (fun ξ ↦ ‖theta0Total θ0Tilde i ξ‖ ^ 2) (volume.restrict B) :=
    hθ0tot_B.integrable_norm_pow two_ne_zero
  have hint_re : Integrable (fun ξ ↦ 2 * (⟪θ1 i ξ, theta0Total θ0Tilde i ξ⟫_ℂ).re)
      (volume.restrict B) :=
    (Complex.reCLM.integrable_comp (hθ1_B.integrable_inner hθ0tot_B)).const_mul 2
  rw [sq_l2NormOn, sq_l2NormOn, sq_l2NormOn]
  have hint_lhs : (∫ ξ in B, ‖θ1 i ξ + theta0Total θ0Tilde i ξ‖ ^ 2) =
      (∫ ξ in B, ‖θ1 i ξ‖ ^ 2) + 2 * (∫ ξ in B, (⟪θ1 i ξ, theta0Total θ0Tilde i ξ⟫_ℂ).re) +
        (∫ ξ in B, ‖theta0Total θ0Tilde i ξ‖ ^ 2) := by
    simp_rw [hexp]
    have h12 := integral_add hint1 hint_re
    have h120 := integral_add (hint1.add hint_re) hint0
    dsimp only [Pi.add_apply] at h12 h120
    rw [h120, h12, integral_const_mul]
  rw [hint_lhs, him, sq_l2NormOn]
  ring

/-- Uniform-in-$\nu$ $L^2(B)$ bounds $\|\boldsymbol{\theta}_i^{(1)} +
\boldsymbol{\theta}_i^{(0)}\|_{L^2(B)} \le \|\boldsymbol{\theta}_i^{(0)}\|_{L^2(B)}$ and
$\|\boldsymbol{\theta}_i^{(1)}\|_{L^2(B)} \le \|\boldsymbol{\theta}_i^{(0)}\|_{L^2(B)}$. -/
theorem l2NormOn_total_le_of_isMPTEddyWeakSol {B Ω : Set Euclid3}
    (hsub : B ⊆ Ω) (hbddB : Bornology.IsBounded B) {μr ν : ℝ} (hν : 0 < ν)
    {θ0Tilde θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C}
    (hθ0_lp : ∀ i, MemLp (θ0Tilde i) 2 (volume.restrict B))
    (hsol : IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1) (i : Fin 3) :
    l2NormOn B (fun ξ ↦ θ1 i ξ + theta0Total θ0Tilde i ξ) ≤ l2NormOn B (theta0Total θ0Tilde i) ∧
      l2NormOn B (θ1 i) ≤ l2NormOn B (theta0Total θ0Tilde i) := by
  have hpyth := pythagorean_l2NormOn_of_isMPTEddyWeakSol hsub hbddB hν hθ0_lp hsol i
  exact ⟨(sq_le_sq₀ (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _)).mp
      (by nlinarith [sq_nonneg (l2NormOn B (θ1 i))]),
    (sq_le_sq₀ (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _)).mp
      (by nlinarith [sq_nonneg (l2NormOn B (fun ξ ↦ θ1 i ξ + theta0Total θ0Tilde i ξ))])⟩

/-- Uniform-in-$\nu$ entrywise linear growth bound on `mptIMatrix` for weak eddy-current
solutions. -/
theorem abs_mptIMatrix_le_of_isMPTEddyWeakSol {B Ω : Set Euclid3}
    (hsub : B ⊆ Ω) (hbddB : Bornology.IsBounded B) {α μr ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {θ0Tilde θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C}
    (hθ0_lp : ∀ i, MemLp (θ0Tilde i) 2 (volume.restrict B))
    (hsol : IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1) (i j : Fin 3) :
    |mptIMatrix B α ν θ0Tilde θ1 i j| ≤
      (α ^ 3 / 4) * ν *
        l2NormOn B (theta0Total θ0Tilde i) * l2NormOn B (theta0Total θ0Tilde j) := by
  have htot_lp (k : Fin 3) :
      MemLp (fun ξ ↦ θ1 k ξ + theta0Total θ0Tilde k ξ) 2 (volume.restrict B) :=
    ((hsol.1 k).1.mono_measure (Measure.restrict_mono hsub le_rfl)).add
      ((hθ0_lp k).add (memLp_two_of_continuous_on_bounded hbddB
        (contDiff_coordCrossField k).continuous))
  have hcs := abs_setIntegral_weighted_re_inner_le (S := B) (w := fun _ ↦ ν) hν.le
    (fun _ ↦ by rw [abs_of_pos hν]) (htot_lp i) (htot_lp j)
  have hi := (l2NormOn_total_le_of_isMPTEddyWeakSol hsub hbddB hν hθ0_lp hsol i).1
  have hj := (l2NormOn_total_le_of_isMPTEddyWeakSol hsub hbddB hν hθ0_lp hsol j).1
  have h0i : 0 ≤ l2NormOn B (theta0Total θ0Tilde i) := l2NormOn_nonneg _ _
  have hprod : ν * l2NormOn B (fun ξ ↦ θ1 i ξ + theta0Total θ0Tilde i ξ) *
      l2NormOn B (fun ξ ↦ θ1 j ξ + theta0Total θ0Tilde j ξ) ≤
      ν * l2NormOn B (theta0Total θ0Tilde i) * l2NormOn B (theta0Total θ0Tilde j) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hi hν.le) hj (l2NormOn_nonneg _ _) (by positivity)
  rw [mptIMatrix_apply, abs_mul, abs_of_pos (by positivity : 0 < α ^ 3 / 4)]
  calc (α ^ 3 / 4) * |∫ ξ in B,
          ν * RCLike.re ⟪θ1 i ξ + theta0Total θ0Tilde i ξ, θ1 j ξ + theta0Total θ0Tilde j ξ⟫_ℂ|
      ≤ (α ^ 3 / 4) * (ν * l2NormOn B (theta0Total θ0Tilde i) *
          l2NormOn B (theta0Total θ0Tilde j)) :=
        mul_le_mul_of_nonneg_left (hcs.trans hprod) (by positivity)
    _ = (α ^ 3 / 4) * ν *
          l2NormOn B (theta0Total θ0Tilde i) * l2NormOn B (theta0Total θ0Tilde j) := by ring

/-- Uniform-in-$\nu$ $L^2(\Omega)$ curl bound for weak eddy-current solutions on any open bounded
domain $\Omega$ containing $\overline{B}$. -/
theorem exists_uniform_curl_bound_of_isMPTEddyWeakSol {B Ω : Set Euclid3}
    (hB_meas : MeasurableSet B) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hB_sub : closure B ⊆ Ω) {μr : ℝ} (hμr : 0 < μr)
    {θ0Tilde curlθ0Tilde : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ i, MemH0CurlOn Ω (θ0Tilde i) (curlθ0Tilde i)) :
    ∃ C_curl : ℝ, 0 < C_curl ∧
      ∀ (ν : ℝ) (θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C),
        IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1 →
        ∀ i : Fin 3, l2NormOn Ω (curlθ1 i) ≤ C_curl := by
  have hK : IsCompact (closure B) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_closure (hB_sub.trans subset_closure)
  obtain ⟨χ, hχ_cd, _, hχ_one_int, hχ_cs, hχ_ts⟩ := hK.exists_contDiff_cutoff hΩ_open hB_sub
  let vExt : Fin 3 → Euclid3 → Vec3C := fun i ξ ↦ (χ ξ : ℂ) • coordCrossField i ξ
  let w : Fin 3 → Euclid3 → Vec3C := fun i ↦ θ0Tilde i + vExt i
  let curlw : Fin 3 → Euclid3 → Vec3C := fun i ↦ curlθ0Tilde i + classicalCurlVec3C (vExt i)
  have hvExt_cd (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (vExt i) :=
    (Complex.ofRealCLM.contDiff.comp hχ_cd).smul (contDiff_coordCrossField i)
  have hvExt_ts (i : Fin 3) : tsupport (vExt i) ⊆ tsupport χ :=
    closure_minimal (fun ξ hξ ↦ subset_tsupport χ fun h0 ↦ hξ (by simp [vExt, h0]))
      (isClosed_tsupport χ)
  have hvExt_cs (i : Fin 3) : HasCompactSupport (vExt i) :=
    HasCompactSupport.of_support_subset_isCompact hχ_cs.isCompact
      ((subset_tsupport _).trans (hvExt_ts i))
  have hw_h0 (i : Fin 3) : MemH0CurlOn Ω (w i) (curlw i) :=
    memH0CurlOn_add_of_isBounded hΩ_bdd (hθ0 i)
      (memH0CurlOn_of_contDiff_hasCompactSupport (hvExt_cd i) (hvExt_cs i)
        ((hvExt_ts i).trans hχ_ts))
  have hw_eq_on_B (i : Fin 3) {ξ : Euclid3} (hξ : ξ ∈ B) : w i ξ = theta0Total θ0Tilde i ξ := by
    have h1 : χ ξ = 1 := by simpa using interior_subset (hχ_one_int (subset_closure hξ))
    simp [w, vExt, theta0Total_apply, h1]
  let m_min : ℝ := min 1 μr⁻¹
  let m_max : ℝ := max 1 μr⁻¹
  have hm_min_pos : 0 < m_min := lt_min zero_lt_one (inv_pos.mpr hμr)
  have hm_max_pos : 0 < m_max := lt_of_lt_of_le zero_lt_one (le_max_left 1 μr⁻¹)
  let S_w : ℝ := ∑ k : Fin 3, l2NormOn Ω (curlw k)
  have hSw_nn : 0 ≤ S_w := Finset.sum_nonneg fun k _ ↦ l2NormOn_nonneg Ω (curlw k)
  let C_curl : ℝ := 1 + (m_max / m_min) * S_w
  refine ⟨C_curl, by positivity, fun ν θ1 curlθ1 hsol i ↦ ?_⟩
  have hcurl1_lp : MemLp (curlθ1 i) 2 (volume.restrict Ω) := (hsol.1 i).2.1
  have hcurlw_lp : MemLp (curlw i) 2 (volume.restrict Ω) := (hw_h0 i).2.1
  have htest := hsol.2.2 i (θ1 i + w i) (curlθ1 i + curlw i)
    (memH0CurlOn_add_of_isBounded hΩ_bdd (hsol.1 i) (hw_h0 i))
  have hB_eq : (∫ ξ in B, ⟪(θ1 i + w i) ξ, θ1 i ξ⟫_ℂ) +
      (∫ ξ in B, ⟪(θ1 i + w i) ξ, theta0Total θ0Tilde i ξ⟫_ℂ) =
      ((l2NormOn B (fun ξ ↦ θ1 i ξ + theta0Total θ0Tilde i ξ) ^ 2 : ℝ) : ℂ) := by
    have hB_sub_Ω : B ⊆ Ω := subset_closure.trans hB_sub
    have hu1 : MemLp (fun ξ ↦ (θ1 i + w i) ξ) 2 (volume.restrict B) :=
      ((hsol.1 i).1.add (hw_h0 i).1).mono_measure (Measure.restrict_mono hB_sub_Ω le_rfl)
    have hu2 : MemLp (θ1 i) 2 (volume.restrict B) :=
      (hsol.1 i).1.mono_measure (Measure.restrict_mono hB_sub_Ω le_rfl)
    have hu3 : MemLp (theta0Total θ0Tilde i) 2 (volume.restrict B) :=
      ((hθ0 i).1.mono_measure (Measure.restrict_mono hB_sub_Ω le_rfl)).add
        (memLp_two_of_continuous_on_bounded (hΩ_bdd.subset hB_sub_Ω)
          (contDiff_coordCrossField i).continuous)
    have hofReal : (((∫ ξ in B, ‖θ1 i ξ + theta0Total θ0Tilde i ξ‖ ^ 2) : ℝ) : ℂ) =
        ∫ ξ in B, ((‖θ1 i ξ + theta0Total θ0Tilde i ξ‖ ^ 2 : ℝ) : ℂ) := integral_ofReal.symm
    rw [← integral_add (hu1.integrable_inner hu2) (hu1.integrable_inner hu3), sq_l2NormOn, hofReal]
    refine setIntegral_congr_fun hB_meas fun ξ hξ ↦ ?_
    dsimp only [Pi.add_apply]
    rw [hw_eq_on_B i hξ, ← inner_add_right, inner_self_eq_norm_sq_to_K]; norm_cast
  have hcurl_re : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
      ⟪(curlθ1 i + curlw i) ξ, curlθ1 i ξ⟫_ℂ).re = 0 := by
    have hmove : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
        ⟪(curlθ1 i + curlw i) ξ, curlθ1 i ξ⟫_ℂ) =
        Complex.I * (ν : ℂ) * ((∫ ξ in B, ⟪(θ1 i + w i) ξ, θ1 i ξ⟫_ℂ) +
          (∫ ξ in B, ⟪(θ1 i + w i) ξ, theta0Total θ0Tilde i ξ⟫_ℂ)) := by linear_combination htest
    rw [hmove, hB_eq]
    set r : ℝ := l2NormOn B (fun ξ ↦ θ1 i ξ + theta0Total θ0Tilde i ξ) ^ 2
    change (Complex.I * (ν : ℂ) * (r : ℂ)).re = 0; simp
  have hmeas_inv : AEStronglyMeasurable (fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹)
      (volume.restrict Ω) :=
    ((measurable_piecewisePermeability hB_meas μr).inv).aestronglyMeasurable
  have hmeas_invC : AEStronglyMeasurable (fun ξ ↦ ((piecewisePermeability B μr ξ)⁻¹ : ℂ))
      (volume.restrict Ω) := by
    have hc : (fun ξ ↦ ((piecewisePermeability B μr ξ)⁻¹ : ℂ)) =
        fun ξ ↦ Complex.ofRealCLM ((piecewisePermeability B μr ξ)⁻¹) := by ext ξ; simp
    rw [hc]; exact Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hmeas_inv
  have hbdd_inv : ∀ ξ, |(piecewisePermeability B μr ξ)⁻¹| ≤ m_max := fun ξ ↦ by
    rw [abs_of_pos (inv_piecewisePermeability_pos B hμr ξ)]
    exact inv_piecewisePermeability_le_max B μr ξ
  have hint_c11 : Integrable
      (fun ξ ↦ ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlθ1 i ξ, curlθ1 i ξ⟫_ℂ)
      (volume.restrict Ω) :=
    (hcurl1_lp.integrable_inner hcurl1_lp).bdd_mul (c := m_max) hmeas_invC (.of_forall fun ξ ↦ by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hbdd_inv ξ)
  have hint_cw1 : Integrable
      (fun ξ ↦ ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw i ξ, curlθ1 i ξ⟫_ℂ)
      (volume.restrict Ω) :=
    (hcurlw_lp.integrable_inner hcurl1_lp).bdd_mul (c := m_max) hmeas_invC (.of_forall fun ξ ↦ by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hbdd_inv ξ)
  have hsplit : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
      ⟪(curlθ1 i + curlw i) ξ, curlθ1 i ξ⟫_ℂ) =
      (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlθ1 i ξ, curlθ1 i ξ⟫_ℂ) +
        (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw i ξ, curlθ1 i ξ⟫_ℂ) := by
    rw [← integral_add hint_c11 hint_cw1]
    exact integral_congr_ae
      (.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; rw [inner_add_left, mul_add])
  rw [hsplit, Complex.add_re, self_weighted_curl_integral_eq_ofReal, Complex.ofReal_re] at hcurl_re
  have hre_cw : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
      ⟪curlw i ξ, curlθ1 i ξ⟫_ℂ).re =
      ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlw i ξ, curlθ1 i ξ⟫_ℂ := by
    have hcomm := (Complex.reCLM.integral_comp_comm hint_cw1).symm
    simp only [Complex.reCLM_apply] at hcomm; rw [hcomm]
    exact integral_congr_ae (.of_forall fun _ ↦ by
      dsimp only; rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, RCLike.re_eq_complex_re])
  rw [hre_cw] at hcurl_re
  have hcoerc : m_min * l2NormOn Ω (curlθ1 i) ^ 2 ≤
      ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * ‖curlθ1 i ξ‖ ^ 2 := by
    rw [sq_l2NormOn, ← integral_const_mul]
    have hint_rhs := (hcurl1_lp.integrable_norm_pow two_ne_zero).bdd_mul (c := m_max) hmeas_inv
      (.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using hbdd_inv ξ)
    exact integral_mono ((hcurl1_lp.integrable_norm_pow two_ne_zero).const_mul m_min) hint_rhs
      fun ξ ↦ mul_le_mul_of_nonneg_right (min_le_inv_piecewisePermeability B μr ξ) (sq_nonneg _)
  have hcs := abs_setIntegral_weighted_re_inner_le (S := Ω) hm_max_pos.le hbdd_inv
    hcurlw_lp hcurl1_lp
  have hquad_le : m_min * l2NormOn Ω (curlθ1 i) ^ 2 ≤
      m_max * l2NormOn Ω (curlw i) * l2NormOn Ω (curlθ1 i) := by
    have hneg : ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * ‖curlθ1 i ξ‖ ^ 2 =
        -(∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
          RCLike.re ⟪curlw i ξ, curlθ1 i ξ⟫_ℂ) := by linarith
    exact hcoerc.trans ((hneg ▸ neg_le_abs _).trans hcs)
  have hi_le_sum : l2NormOn Ω (curlw i) ≤ S_w :=
    Finset.single_le_sum (fun k _ ↦ l2NormOn_nonneg Ω (curlw k)) (Finset.mem_univ i)
  by_cases hzero : l2NormOn Ω (curlθ1 i) = 0
  · rw [hzero]; positivity
  · have hpos : 0 < l2NormOn Ω (curlθ1 i) :=
      lt_of_le_of_ne (l2NormOn_nonneg Ω (curlθ1 i)) (Ne.symm hzero)
    have hle1 : l2NormOn Ω (curlθ1 i) ≤ (m_max / m_min) * l2NormOn Ω (curlw i) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm_min_pos]; nlinarith
    exact (hle1.trans (mul_le_mul_of_nonneg_left hi_le_sum (by positivity))).trans
      (by dsimp [C_curl]; linarith)

private lemma abs_commutator_entry_le_of_entry_bounds {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {MA MB : ℝ} (hMA : 0 ≤ MA) (hA : ∀ i j, |A i j| ≤ MA) (hB : ∀ i j, |B i j| ≤ MB)
    (i j : Fin 3) : |(A * B - B * A) i j| ≤ 6 * MA * MB := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hMB : 0 ≤ MB := (abs_nonneg (B 0 0)).trans (hB 0 0)
  have hterm1 (k : Fin 3) : |A i k * B k j| ≤ MA * MB := by
    rw [abs_mul]; exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) hMA
  have hterm2 (k : Fin 3) : |B i k * A k j| ≤ MB * MA := by
    rw [abs_mul]; exact mul_le_mul (hB i k) (hA k j) (abs_nonneg _) hMB
  have h1 : |∑ k : Fin 3, A i k * B k j| ≤ 3 * (MA * MB) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [hterm1 0, hterm1 1, hterm1 2]
  have h2 : |∑ k : Fin 3, B i k * A k j| ≤ 3 * (MB * MA) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [hterm2 0, hterm2 1, hterm2 2]
  exact (abs_sub _ _).trans (by linarith)

/-- Unconditional proof of the MPT commutator growth estimates
(`mptnumanalpaperv8.tex`). -/
theorem mptCommutatorGrowthBounds {B Ω : Set Euclid3}
    (hB_meas : MeasurableSet B) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hB_sub : closure B ⊆ Ω) {μr : ℝ} (hμr : 0 < μr)
    {θ0Tilde curlθ0Tilde : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ i, MemH0CurlOn Ω (θ0Tilde i) (curlθ0Tilde i)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {α ν : ℝ}, 0 < α → 0 < ν → ∀ {θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C},
        IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1 →
        ∀ i j : Fin 3,
          |mptCommZ (mptRMatrix B Ω α μr curlθ1) (mptIMatrix B α ν θ0Tilde θ1) i j| ≤
            C * α ^ 6 * ν) ∧
      (∀ {α ν₁ ν₂ : ℝ}, 0 < α → 0 < ν₁ → 0 < ν₂ →
        ∀ {θ1a curlθ1a θ1b curlθ1b : Fin 3 → Euclid3 → Vec3C},
        IsMPTEddyWeakSol B Ω μr ν₁ θ0Tilde θ1a curlθ1a →
        IsMPTEddyWeakSol B Ω μr ν₂ θ0Tilde θ1b curlθ1b →
        ∀ i j : Fin 3,
          |((mptRMatrix B Ω α μr curlθ1a) * (mptRMatrix B Ω α μr curlθ1b) -
            (mptRMatrix B Ω α μr curlθ1b) * (mptRMatrix B Ω α μr curlθ1a)) i j| ≤
            C * α ^ 6) ∧
      (∀ {α ν₁ ν₂ : ℝ}, 0 < α → 0 < ν₁ → 0 < ν₂ →
        ∀ {θ1a curlθ1a θ1b curlθ1b : Fin 3 → Euclid3 → Vec3C},
        IsMPTEddyWeakSol B Ω μr ν₁ θ0Tilde θ1a curlθ1a →
        IsMPTEddyWeakSol B Ω μr ν₂ θ0Tilde θ1b curlθ1b →
        ∀ i j : Fin 3,
          |((mptIMatrix B α ν₁ θ0Tilde θ1a) * (mptIMatrix B α ν₂ θ0Tilde θ1b) -
            (mptIMatrix B α ν₂ θ0Tilde θ1b) * (mptIMatrix B α ν₁ θ0Tilde θ1a)) i j| ≤
            C * α ^ 6 * ν₁ * ν₂) := by
  have hsub : B ⊆ Ω := subset_closure.trans hB_sub
  have hbddB : Bornology.IsBounded B := hΩ_bdd.subset hsub
  have hθ0_B (i : Fin 3) : MemLp (θ0Tilde i) 2 (volume.restrict B) :=
    (hθ0 i).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  obtain ⟨C_curl, hC_curl_pos, hC_curl⟩ :=
    exists_uniform_curl_bound_of_isMPTEddyWeakSol hB_meas hΩ_open hΩ_bdd hB_sub hμr hθ0
  let m_max : ℝ := max 1 μr⁻¹
  have hm_max_pos : 0 < m_max := lt_of_lt_of_le zero_lt_one (le_max_left 1 μr⁻¹)
  let M_R : ℝ := (m_max / 4) * C_curl ^ 2
  let S0 : ℝ := ∑ k : Fin 3, l2NormOn B (theta0Total θ0Tilde k)
  have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun k _ ↦ l2NormOn_nonneg B _
  let M_I : ℝ := (1 / 4) * S0 ^ 2
  have hMR_pos : 0 < M_R := by positivity
  have hMI_nn : 0 ≤ M_I := by positivity
  have hR_entry {α ν : ℝ} (hα : 0 < α) {θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C}
      (hsol : IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1) (i j : Fin 3) :
      |mptRMatrix B Ω α μr curlθ1 i j| ≤ M_R * α ^ 3 := by
    rw [mptRMatrix_apply, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < α ^ 3 / 4)]
    have hbdd_inv : ∀ ξ, |(piecewisePermeability B μr ξ)⁻¹| ≤ m_max := fun ξ ↦ by
      rw [abs_of_pos (inv_piecewisePermeability_pos B hμr ξ)]
      exact inv_piecewisePermeability_le_max B μr ξ
    have hcs := abs_setIntegral_weighted_re_inner_le (S := Ω) hm_max_pos.le hbdd_inv
      (hsol.1 i).2.1 (hsol.1 j).2.1
    have hprod : m_max * l2NormOn Ω (curlθ1 i) * l2NormOn Ω (curlθ1 j) ≤ m_max * C_curl * C_curl :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hC_curl ν θ1 curlθ1 hsol i) hm_max_pos.le)
        (hC_curl ν θ1 curlθ1 hsol j) (l2NormOn_nonneg _ _) (by positivity)
    exact (mul_le_mul_of_nonneg_left (hcs.trans hprod) (by positivity)).trans_eq
      (by dsimp [M_R]; ring)
  have hI_entry {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) {θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C}
      (hsol : IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1) (i j : Fin 3) :
      |mptIMatrix B α ν θ0Tilde θ1 i j| ≤ M_I * α ^ 3 * ν := by
    have hij := abs_mptIMatrix_le_of_isMPTEddyWeakSol hsub hbddB hα hν hθ0_B hsol i j
    have hi : l2NormOn B (theta0Total θ0Tilde i) ≤ S0 :=
      Finset.single_le_sum (fun k _ ↦ l2NormOn_nonneg B _) (Finset.mem_univ i)
    have hj : l2NormOn B (theta0Total θ0Tilde j) ≤ S0 :=
      Finset.single_le_sum (fun k _ ↦ l2NormOn_nonneg B _) (Finset.mem_univ j)
    have hprod : (α ^ 3 / 4) * ν *
        l2NormOn B (theta0Total θ0Tilde i) * l2NormOn B (theta0Total θ0Tilde j) ≤
        (α ^ 3 / 4) * ν * S0 * S0 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) hj
        (l2NormOn_nonneg _ _) (by positivity)
    exact (hij.trans hprod).trans_eq (by dsimp [M_I]; ring)
  let C : ℝ := 1 + 6 * M_R * M_I + 6 * M_R ^ 2 + 6 * M_I ^ 2
  refine ⟨C, by positivity, ?_, ?_, ?_⟩
  · intro α ν hα hν θ1 curlθ1 hsol i j
    rw [mptCommZ_def]
    refine (abs_commutator_entry_le_of_entry_bounds (by positivity) (hR_entry hα hsol)
      (hI_entry hα hν hsol) i j).trans ?_
    calc 6 * (M_R * α ^ 3) * (M_I * α ^ 3 * ν)
        = (6 * M_R * M_I) * (α ^ 6 * ν) := by ring
      _ ≤ C * (α ^ 6 * ν) := mul_le_mul_of_nonneg_right
          (by dsimp [C]; nlinarith [sq_nonneg M_R, sq_nonneg M_I]) (by positivity)
      _ = C * α ^ 6 * ν := by ring
  · intro α ν₁ ν₂ hα _ _ θ1a curlθ1a θ1b curlθ1b hsol1 hsol2 i j
    refine (abs_commutator_entry_le_of_entry_bounds (by positivity) (hR_entry hα hsol1)
      (hR_entry hα hsol2) i j).trans ?_
    calc 6 * (M_R * α ^ 3) * (M_R * α ^ 3)
        = (6 * M_R ^ 2) * α ^ 6 := by ring
      _ ≤ C * α ^ 6 := mul_le_mul_of_nonneg_right
          (by dsimp [C]; nlinarith [mul_nonneg hMR_pos.le hMI_nn, sq_nonneg M_I]) (by positivity)
  · intro α ν₁ ν₂ hα hν₁ hν₂ θ1a curlθ1a θ1b curlθ1b hsol1 hsol2 i j
    refine (abs_commutator_entry_le_of_entry_bounds (by positivity) (hI_entry hα hν₁ hsol1)
      (hI_entry hα hν₂ hsol2) i j).trans ?_
    calc 6 * (M_I * α ^ 3 * ν₁) * (M_I * α ^ 3 * ν₂)
        = (6 * M_I ^ 2) * (α ^ 6 * ν₁ * ν₂) := by ring
      _ ≤ C * (α ^ 6 * ν₁ * ν₂) := mul_le_mul_of_nonneg_right
          (by dsimp [C]; nlinarith [mul_nonneg hMR_pos.le hMI_nn, sq_nonneg M_R]) (by positivity)
      _ = C * α ^ 6 * ν₁ * ν₂ := by ring

/-- Unconditional proof of the extended MPT commutator growth estimates for $\mathcal{Z}^{(0)}(\nu)$
and $\tilde{\mathcal{Z}}(\nu)$ (`mptnumanalpaperv8.tex`). -/
theorem mptExtendedCommutatorGrowthBounds {B Ω : Set Euclid3}
    (hB_meas : MeasurableSet B) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hB_sub : closure B ⊆ Ω) {μr : ℝ} (hμr : 0 < μr)
    {θ0Tilde curlθ0Tilde : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ i, MemH0CurlOn Ω (θ0Tilde i) (curlθ0Tilde i)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α ν : ℝ}, 0 < α → 0 < ν → ∀ {θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C},
        IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1 →
        ∀ i j : Fin 3,
          |mptCommZ0 (mptN0Matrix B Ω α μr curlθ0Tilde) (mptIMatrix B α ν θ0Tilde θ1) i j| ≤
            C * α ^ 6 * ν ∧
          |mptCommZtilde (mptRtildeMatrix B Ω α μr curlθ0Tilde curlθ1)
              (mptIMatrix B α ν θ0Tilde θ1) i j| ≤
            C * α ^ 6 * ν := by
  have hsub : B ⊆ Ω := subset_closure.trans hB_sub
  have hbddB : Bornology.IsBounded B := hΩ_bdd.subset hsub
  have hθ0_B (i : Fin 3) : MemLp (θ0Tilde i) 2 (volume.restrict B) :=
    (hθ0 i).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  obtain ⟨C₁, hC₁_pos, hZ_bound, _, _⟩ :=
    mptCommutatorGrowthBounds hB_meas hΩ_open hΩ_bdd hB_sub hμr hθ0
  let m_max : ℝ := max 1 μr⁻¹
  have hm_max_pos : 0 < m_max := lt_of_lt_of_le zero_lt_one (le_max_left 1 μr⁻¹)
  let S_curl0 : ℝ := ∑ k : Fin 3, l2NormOn Ω (curlθ0Tilde k)
  have hS_curl0_nn : 0 ≤ S_curl0 := Finset.sum_nonneg fun k _ ↦ l2NormOn_nonneg Ω _
  let S_N0 : ℝ := |∫ _ in B, (1 - μr⁻¹)| + (m_max / 4) * S_curl0 ^ 2
  let S0 : ℝ := ∑ k : Fin 3, l2NormOn B (theta0Total θ0Tilde k)
  have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun k _ ↦ l2NormOn_nonneg B _
  let M_I : ℝ := (1 / 4) * S0 ^ 2
  have hSN0_nn : 0 ≤ S_N0 := by positivity
  have hMI_nn : 0 ≤ M_I := by positivity
  have hN0_entry {α : ℝ} (hα : 0 < α) (i j : Fin 3) :
      |mptN0Matrix B Ω α μr curlθ0Tilde i j| ≤ S_N0 * α ^ 3 := by
    rw [mptN0Matrix_apply]
    have h1 : |α ^ 3 * (if i = j then ∫ _ in B, (1 - μr⁻¹) else 0)| ≤
        α ^ 3 * |∫ _ in B, (1 - μr⁻¹)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < α ^ 3)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
    have hbdd_inv : ∀ ξ, |(piecewisePermeability B μr ξ)⁻¹| ≤ m_max := fun ξ ↦ by
      rw [abs_of_pos (inv_piecewisePermeability_pos B hμr ξ)]
      exact inv_piecewisePermeability_le_max B μr ξ
    have hcs := abs_setIntegral_weighted_re_inner_le (S := Ω) hm_max_pos.le hbdd_inv
      (hθ0 i).2.1 (hθ0 j).2.1
    have hi : l2NormOn Ω (curlθ0Tilde i) ≤ S_curl0 :=
      Finset.single_le_sum (fun k _ ↦ l2NormOn_nonneg Ω _) (Finset.mem_univ i)
    have hj : l2NormOn Ω (curlθ0Tilde j) ≤ S_curl0 :=
      Finset.single_le_sum (fun k _ ↦ l2NormOn_nonneg Ω _) (Finset.mem_univ j)
    have hprod : m_max * l2NormOn Ω (curlθ0Tilde i) * l2NormOn Ω (curlθ0Tilde j) ≤
        m_max * S_curl0 * S_curl0 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hi hm_max_pos.le) hj
        (l2NormOn_nonneg _ _) (by positivity)
    have h2 : |(α ^ 3 / 4) * ∫ ξ in Ω,
        (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ0Tilde i ξ, curlθ0Tilde j ξ⟫_ℂ| ≤
        α ^ 3 * ((m_max / 4) * S_curl0 ^ 2) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < α ^ 3 / 4)]
      exact (mul_le_mul_of_nonneg_left (hcs.trans hprod) (by positivity)).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [S_N0]; ring))
  let C₀ : ℝ := 1 + 6 * S_N0 * M_I
  refine ⟨C₁ + C₀, by positivity, fun {α ν} hα hν {θ1 curlθ1} hsol i j ↦ ?_⟩
  have hI_entry (p q : Fin 3) : |mptIMatrix B α ν θ0Tilde θ1 p q| ≤ M_I * α ^ 3 * ν := by
    have hpq := abs_mptIMatrix_le_of_isMPTEddyWeakSol hsub hbddB hα hν hθ0_B hsol p q
    have hp : l2NormOn B (theta0Total θ0Tilde p) ≤ S0 :=
      Finset.single_le_sum (fun k _ ↦ l2NormOn_nonneg B _) (Finset.mem_univ p)
    have hq : l2NormOn B (theta0Total θ0Tilde q) ≤ S0 :=
      Finset.single_le_sum (fun k _ ↦ l2NormOn_nonneg B _) (Finset.mem_univ q)
    have hprod : (α ^ 3 / 4) * ν *
        l2NormOn B (theta0Total θ0Tilde p) * l2NormOn B (theta0Total θ0Tilde q) ≤
        (α ^ 3 / 4) * ν * S0 * S0 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hq
        (l2NormOn_nonneg _ _) (by positivity)
    exact (hpq.trans hprod).trans_eq (by dsimp [M_I]; ring)
  have hZ0_ij :
      |mptCommZ0 (mptN0Matrix B Ω α μr curlθ0Tilde) (mptIMatrix B α ν θ0Tilde θ1) i j| ≤
        C₀ * α ^ 6 * ν := by
    rw [mptCommZ0_def]
    refine (abs_commutator_entry_le_of_entry_bounds (by positivity) (hN0_entry hα)
      hI_entry i j).trans ?_
    calc 6 * (S_N0 * α ^ 3) * (M_I * α ^ 3 * ν)
        = (6 * S_N0 * M_I) * (α ^ 6 * ν) := by ring
      _ ≤ C₀ * (α ^ 6 * ν) := mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith) (by positivity)
      _ = C₀ * α ^ 6 * ν := by ring
  have hZ_ij := hZ_bound hα hν hsol i j
  have hpos_c1 : 0 ≤ C₁ * α ^ 6 * ν := by positivity
  refine ⟨hZ0_ij.trans (by nlinarith), ?_⟩
  rw [mptRtildeMatrix_def, mptCommZtilde_add, Matrix.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add hZ_ij hZ0_ij).trans_eq (by ring))

/-! ### Non-Vacuity Witnesses for the Weak Eddy-Current Problems -/

private lemma tsupport_classicalCurlVec3C_subset (v : Euclid3 → Vec3C) :
    tsupport (classicalCurlVec3C v) ⊆ tsupport v :=
  closure_minimal (fun x hx ↦ by
    by_contra hnot; apply hx
    have hpz (i k : Fin 3) : partialDerivComplex i (fun y ↦ v y k) x = 0 := by
      have hzk : (fun y ↦ v y k) =ᶠ[𝓝 x] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun y hy ↦ by simp [hy]
      rw [partialDerivComplex_apply, hzk.fderiv_eq]; simp
    ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.zero_apply,
      classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
      classicalCurlVec3C_apply_two, hpz, sub_self]) (isClosed_tsupport v)

private lemma classicalCurlVec3C_const_smul (c : ℂ) {v : Euclid3 → Vec3C}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (x : Euclid3) :
    classicalCurlVec3C (fun y ↦ c • v y) x = c • classicalCurlVec3C v x := by
  have hpd (i k : Fin 3) : partialDerivComplex i (fun y ↦ c * v y k) x =
      c * partialDerivComplex i (fun y ↦ v y k) x := by
    have hd : DifferentiableAt ℝ (fun y ↦ v y k) x :=
      ((((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp
        hv).differentiable (by simp) x
    have hsm : fderiv ℝ (fun y ↦ c * v y k) x = c • fderiv ℝ (fun y ↦ v y k) x :=
      fderiv_const_smul hd c
    simpa [partialDerivComplex_apply, smul_eq_mul] using
      congrArg (fun L : Euclid3 →L[ℝ] ℂ ↦ L (EuclideanSpace.single i 1)) hsm
  ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.smul_apply,
    smul_eq_mul, classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
    classicalCurlVec3C_apply_two, hpd, mul_sub]

/-- Explicit non-vanishing weak-solution witness on concentric balls $B = B_1(0) \Subset \Omega =
B_2(0)$ satisfying `IsMPTEddyWeakSol` and every `IsMPTRegEddyWeakSol` for $\mu_r, \nu > 0$. -/
theorem exists_nonzero_isMPTEddyWeakSol_concentric_balls {μr ν : ℝ} (hμr : 0 < μr) (hν : 0 < ν) :
    let B : Set Euclid3 := ball (0 : Euclid3) 1; let Ω : Set Euclid3 := ball (0 : Euclid3) 2
    ∃ θ0Tilde curlθ0Tilde θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C,
      MeasurableSet B ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ closure B ⊆ Ω ∧
      (∀ i : Fin 3, MemH0CurlOn Ω (θ0Tilde i) (curlθ0Tilde i)) ∧
      IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1 ∧
      (∀ ε : ℝ, IsMPTRegEddyWeakSol B Ω μr ν ε θ0Tilde θ1 curlθ1) ∧
      (∀ i : Fin 3, ∃ ξ ∈ B, θ1 i ξ ≠ 0) ∧
      (∀ i : Fin 3, ¬ (θ1 i =ᵐ[volume.restrict B] 0)) := by
  dsimp only; set B : Set Euclid3 := ball 0 1; set Ω : Set Euclid3 := ball 0 2
  have hB_sub_Ω : B ⊆ Ω := ball_subset_ball (by norm_num)
  have hcb1 : closedBall (0 : Euclid3) (1 / 2) ⊆ B := closedBall_subset_ball (by norm_num)
  obtain ⟨ψ, hψ_cd, _, hψ_one, hψ_cs, hψ_sub⟩ :=
    (isCompact_closedBall (0 : Euclid3) (1 / 2)).exists_contDiff_cutoff isOpen_ball hcb1
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cs, hχ_sub⟩ := (isCompact_closedBall (0 : Euclid3)
    1).exists_contDiff_cutoff isOpen_ball (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
  let θ1 : Fin 3 → Euclid3 → Vec3C := fun i ξ ↦ (ψ ξ : ℂ) • coordCrossField i ξ
  let curlθ1 := fun i ↦ classicalCurlVec3C (θ1 i); let c : ℂ := -(Complex.I / ((μr * ν : ℝ) : ℂ))
  let θ0Tilde : Fin 3 → Euclid3 → Vec3C := fun i ξ ↦
    c • classicalCurlVec3C (curlθ1 i) ξ - θ1 i ξ - (χ ξ : ℂ) • coordCrossField i ξ
  have hθ1_cd (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (θ1 i) :=
    (Complex.ofRealCLM.contDiff.comp hψ_cd).smul (contDiff_coordCrossField i)
  have hθ1_tsupp (i : Fin 3) : tsupport (θ1 i) ⊆ tsupport ψ := closure_minimal
    (fun ξ hξ ↦ subset_tsupport ψ fun h0 ↦ hξ (by simp [θ1, h0])) (isClosed_tsupport ψ)
  have hcurl2_tsupp (i) := (tsupport_classicalCurlVec3C_subset (curlθ1 i)).trans
    ((tsupport_classicalCurlVec3C_subset _).trans (hθ1_tsupp i))
  have hθ0_cd (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (θ0Tilde i) :=
    (((contDiff_classicalCurlVec3C (contDiff_classicalCurlVec3C (hθ1_cd i))).const_smul c).sub
      (hθ1_cd i)).sub ((Complex.ofRealCLM.contDiff.comp hχ_cd).smul (contDiff_coordCrossField i))
  have hθ0_tsupp (i : Fin 3) : tsupport (θ0Tilde i) ⊆ tsupport ψ ∪ tsupport χ := closure_minimal
    (fun ξ hξ ↦ by by_contra hnot; apply hξ; simp [θ0Tilde,
      image_eq_zero_of_notMem_tsupport (f := classicalCurlVec3C (curlθ1 i)) fun hm ↦
        hnot (Or.inl (hcurl2_tsupp i hm)), image_eq_zero_of_notMem_tsupport (f := θ1 i) fun hm ↦
        hnot (Or.inl (hθ1_tsupp i hm)), image_eq_zero_of_notMem_tsupport (f := χ) (hnot ∘ Or.inr)])
    ((isClosed_tsupport ψ).union (isClosed_tsupport χ))
  have hmem {v : Euclid3 → Vec3C} (hv : ContDiff ℝ (⊤ : ℕ∞) v) {K : Set Euclid3} (hK : IsCompact K)
      (hK' : tsupport v ⊆ K) (hΩ' : tsupport v ⊆ Ω) := memH0CurlOn_of_contDiff_hasCompactSupport hv
    (HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans hK')) hΩ'
  have hθ0_mem (i : Fin 3) := hmem (hθ0_cd i) (hψ_cs.isCompact.union hχ_cs.isCompact) (hθ0_tsupp i)
    ((hθ0_tsupp i).trans (union_subset (hψ_sub.trans hB_sub_Ω) hχ_sub))
  have hθ1_mem (i : Fin 3) := hmem (hθ1_cd i) hψ_cs.isCompact (hθ1_tsupp i)
    ((hθ1_tsupp i).trans (hψ_sub.trans hB_sub_Ω))
  have hθ1_zero_ext (i : Fin 3) {ξ : Euclid3} (hξ : ξ ∈ Ω \ closure B) : θ1 i ξ = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hξ.2 (subset_closure (hψ_sub (hθ1_tsupp i hm)))
  have hdiv (i) : HasWeakDivOn (Ω \ closure B) (θ1 i) 0 :=
    ⟨by simpa using (hθ1_cd i).continuous.locallyIntegrable.locallyIntegrableOn _,
      continuous_const.locallyIntegrable.locallyIntegrableOn _, fun _ _ ↦ by
      rw [setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ by simp [hθ1_zero_ext i hξ]]; simp⟩
  have hc_mul : Complex.I * (ν : ℂ) * c = ((μr⁻¹ : ℝ) : ℂ) := by
    dsimp only [c]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hμr.ne', Complex.ofReal_ne_zero.mpr hν.ne']; simp
  have hweak (i : Fin 3) (w curlw : Euclid3 → Vec3C) (hw : MemH0CurlOn Ω w curlw) :
      (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ1 i ξ⟫_ℂ) -
        Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪w ξ, θ1 i ξ⟫_ℂ) =
        Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪w ξ, theta0Total θ0Tilde i ξ⟫_ℂ) := by
    let Φ : Euclid3 → Vec3C := fun ξ ↦ ((μr⁻¹ : ℝ) : ℂ) • curlθ1 i ξ
    have hcurlΦ (ξ) : classicalCurlVec3C Φ ξ = ((μr⁻¹ : ℝ) : ℂ) • classicalCurlVec3C (curlθ1 i) ξ :=
      classicalCurlVec3C_const_smul _ (contDiff_classicalCurlVec3C (hθ1_cd i)) ξ
    have hlhs : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ1 i ξ⟫_ℂ) =
        ∫ ξ in Ω, ⟪curlw ξ, Φ ξ⟫_ℂ := setIntegral_congr_fun isOpen_ball.measurableSet fun ξ _ ↦ by
      by_cases hξ : ξ ∈ B
      · simp [Φ, hξ, inner_smul_right]
      · simp [Φ, image_eq_zero_of_notMem_tsupport (f := curlθ1 i) fun hm ↦
          hξ (hψ_sub (hθ1_tsupp i (tsupport_classicalCurlVec3C_subset _ hm)))]
    have hzB {ξ : Euclid3} (hξ : ξ ∉ B) : classicalCurlVec3C (curlθ1 i) ξ = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hξ (hψ_sub (hcurl2_tsupp i hm))
    have htoB : (∫ ξ in Ω, ⟪w ξ, classicalCurlVec3C Φ ξ⟫_ℂ) =
      ∫ ξ in B, ⟪w ξ, classicalCurlVec3C Φ ξ⟫_ℂ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
        simp [hcurlΦ, hzB fun h ↦ hξ (hB_sub_Ω h)]).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by simp [hcurlΦ, hzB hξ]).symm
    have honB : (∫ ξ in B, ⟪w ξ, classicalCurlVec3C Φ ξ⟫_ℂ) = ∫ ξ in B, (Complex.I * (ν : ℂ)) *
        (⟪w ξ, θ1 i ξ⟫_ℂ + ⟪w ξ, theta0Total θ0Tilde i ξ⟫_ℂ) :=
      setIntegral_congr_fun measurableSet_ball fun ξ hξ ↦ by
        have hχ1 : χ ξ = 1 := interior_subset (hχ_one (ball_subset_closedBall hξ))
        have hsum : θ1 i ξ + theta0Total θ0Tilde i ξ = c • classicalCurlVec3C (curlθ1 i) ξ := by
          simp [theta0Total_apply, θ0Tilde, hχ1]
        rw [hcurlΦ, ← hc_mul, mul_smul, ← hsum, inner_smul_right, inner_add_right]
    have hwB := hw.1.mono_measure (Measure.restrict_mono hB_sub_Ω le_rfl)
    have hlp {f : Euclid3 → Vec3C} (hf : Continuous f) :=
      hwB.integrable_inner (𝕜 := ℂ) (memLp_two_of_continuous_on_bounded isBounded_ball hf)
    rw [hlhs, ← hw.2.2 Φ ((contDiff_classicalCurlVec3C (hθ1_cd i)).const_smul _), htoB, honB,
      integral_const_mul, integral_add (hlp (hθ1_cd i).continuous) (hlp (f := theta0Total θ0Tilde i)
        ((hθ0_cd i).continuous.add (contDiff_coordCrossField i).continuous))]; ring
  have hne (i : Fin 3) : ∃ ξ ∈ B, θ1 i ξ ≠ 0 := by
    let ξ₀ : Euclid3 := (1 / 4 : ℝ) • EuclideanSpace.single (i + 1) (1 : ℝ)
    have hcb : ξ₀ ∈ closedBall (0 : Euclid3) (1 / 2) := by
      rw [mem_closedBall, dist_zero_right]; simp [ξ₀, norm_smul, PiLp.norm_single]; norm_num
    refine ⟨ξ₀, hcb1 hcb, fun h0 ↦ ?_⟩
    have hψ1 : ψ ξ₀ = 1 := interior_subset (hψ_one hcb)
    have hc (k : Fin 3) : coordCrossField i ξ₀ k = 0 := by
      simpa [θ1, hψ1] using congrArg (fun v : Vec3C ↦ v k) h0
    fin_cases i <;> [have h := hc 2; have h := hc 0; have h := hc 1] <;>
      simp [coordCrossField_def, ξ₀, PiLp.smul_apply] at h
  have hnot_ae (i : Fin 3) : ¬ (θ1 i =ᵐ[volume.restrict B] 0) := fun hae ↦ by
    obtain ⟨ξ₀, hξ₀_B, hξ₀_ne⟩ := hne i
    have ho : IsOpen {ξ | θ1 i ξ ≠ 0} := isOpen_ne_fun (hθ1_cd i).continuous continuous_const
    exact ((ho.inter isOpen_ball).measure_pos volume ⟨ξ₀, hξ₀_ne, hξ₀_B⟩).ne'
      (by simpa [Measure.restrict_apply ho.measurableSet] using ae_iff.mp hae)
  refine ⟨θ0Tilde, fun i ↦ classicalCurlVec3C (θ0Tilde i), θ1, curlθ1, measurableSet_ball,
    isOpen_ball, isBounded_ball, closure_ball_subset_closedBall.trans (closedBall_subset_ball
      (by norm_num)), hθ0_mem, ⟨hθ1_mem, hdiv, hweak⟩, fun ε ↦ ⟨hθ1_mem, fun i w curlw hw ↦ by
    rw [setIntegral_eq_zero_of_forall_eq_zero (t := Ω \ closure B) fun ξ hξ ↦ by
      simp [hθ1_zero_ext i hξ], mul_zero, add_zero]; exact hweak i w curlw hw⟩, hne, hnot_ae⟩

/-- Joint non-vacuity witness for `mptCommutatorGrowthBounds` and
`mptExtendedCommutatorGrowthBounds` on concentric balls for arbitrary $\alpha, \mu_r, \nu > 0$. -/
theorem mptCommutatorGrowthBounds_nonvacuous {α μr ν : ℝ} (hα : 0 < α) (hμr : 0 < μr) (hν : 0 < ν) :
    let B : Set Euclid3 := ball (0 : Euclid3) 1; let Ω : Set Euclid3 := ball (0 : Euclid3) 2
    ∃ (θ0Tilde curlθ0Tilde θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C) (C₁ C₂ : ℝ),
      0 < C₁ ∧ 0 < C₂ ∧ (∀ i : Fin 3, ¬ (θ1 i =ᵐ[volume.restrict B] 0)) ∧
      IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1 ∧ (∀ i j : Fin 3,
        |mptCommZ (mptRMatrix B Ω α μr curlθ1) (mptIMatrix B α ν θ0Tilde θ1) i j| ≤ C₁ * α ^ 6 * ν ∧
        |mptCommZ0 (mptN0Matrix B Ω α μr curlθ0Tilde) (mptIMatrix B α ν θ0Tilde θ1) i j| ≤
          C₂ * α ^ 6 * ν ∧ |mptCommZtilde (mptRtildeMatrix B Ω α μr curlθ0Tilde curlθ1)
            (mptIMatrix B α ν θ0Tilde θ1) i j| ≤ C₂ * α ^ 6 * ν) := by
  obtain ⟨θ0Tilde, curlθ0Tilde, θ1, curlθ1, hB_meas, hΩ_open, hΩ_bdd, hB_sub, hθ0, hsol, _, _,
    hnot_ae⟩ := exists_nonzero_isMPTEddyWeakSol_concentric_balls hμr hν
  obtain ⟨C₁, hC₁, hZ, _, _⟩ := mptCommutatorGrowthBounds hB_meas hΩ_open hΩ_bdd hB_sub hμr hθ0
  obtain ⟨C₂, hC₂, hExt⟩ := mptExtendedCommutatorGrowthBounds hB_meas hΩ_open hΩ_bdd hB_sub hμr hθ0
  exact ⟨θ0Tilde, curlθ0Tilde, θ1, curlθ1, C₁, C₂, hC₁, hC₂, hnot_ae, hsol, fun i j ↦
    ⟨hZ hα hν hsol i j, (hExt hα hν hsol i j).1, (hExt hα hν hsol i j).2⟩⟩

end Papers.arxiv_2502_13038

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

public import PaperLib.Analysis.Bifurcation.Basic
public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.LotkaVolterra.Logistic
public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import PaperLib.Dynamics.Flow.LotkaVolterra.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2509_12243.MixtureAndNestedBinomial
public import Papers.arxiv_2509_12243.MultiModalAlgorithm

import PaperLib.InformationTheory.Extractor.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.LinearAlgebra.Vandermonde
import Papers.arxiv_2509_12243.LinearOperatorID
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Bimodal Toy Example, Gaussian Convolution Operator, and Synthetic Benchmarks

This module formalizes under standard Lean axioms the analytical toy example (§3.4, §5.1.A) and
synthetic ODE benchmarks (§5.1.B–C) from Cutforth, Fan, Zahtila, Doostan, and Darve
(`arXiv:2509.12243v1`), building on `Papers.«arxiv-2509.12243».MultiModalAlgorithm` and
`Papers.«arxiv-2509.12243».MixtureAndNestedBinomial`:

1. **Bimodal quadratic toy example & Gaussian convolution operator** (`§3.4`, `§5.1.A`, `§5.2`):
   `bimodalQuadraticMatrix` rank `≤ 3` and exact rank `3` theorems with an explicit `3 × 4`
   rank-`3` witness (`exists_bimodal_toy_exact_witness`), `gaussianKernelMatrix` identified with
   `RKHS.gramMatrix (RKHS.gaussianKernel (Real.sqrt 2 * σ)) x`, strict positive definiteness via
   `RKHS.isStrictPdKernel_gaussianKernel`, row-stochastic `gaussianConvMatrix` (`IsUnit`), and
   exact bi-fidelity / multi-modal ID recovery (`toy_gaussian_bifidelity_exact_of_same_modes`,
   `toy_gaussian_multiModalID_exact`).
2. **Pitchfork bifurcation ODE benchmark** (`§5.1.B`): `pitchforkRHS` equilibria and stability
   derivatives, supercritical pitchfork bifurcation at `0` via `Bifurcation.IsBifurcationPoint`
   and coupled branch `exists_pitchfork_supercritical_pitchforkRHS`, exact closed-form forward
   solution `pitchforkSol` with uniqueness via `ODE.eqOn_Ici_of_contDiffOn_open`, branch limits
   `tendsto_pitchforkSol_pos` / `_neg` to `±√ξ`, and initial law
   `pitchforkInitMeasure = 10⁻³ × Uniform{-1, 1}` reaching `+√ξ` and `-√ξ` with probability `1/2`.
3. **Stochastic Lotka–Volterra ODE benchmark** (`§5.1.C`): `lotkaVolterraRHS` linked to
   `Dynamics.lotkaVolterraField` and `ODE.IsLogisticLotkaVolterraSol`, `lotkaModeParams`, `[0, 1]²`
   counterexample for `lotkaPrintedPhi`, smooth logistic repair `lotkaLogisticPhi`, global positive
   ODE existence and convergence to `ODE.logisticLotkaVolterraEquil` on branch `0` and supercritical
   branch `1` (`2/5 < ξ₀ + ξ₁`, plus global existence for `0 < ξ₀ + ξ₁`), and the discrete mixture
   measure `lotkaMixtureMeasure` on `Fin 4 → ℝ` with exact mode probabilities `lotkaLogisticPhi ξ`
   and `1 - lotkaLogisticPhi ξ`.

## Main declarations

- **Toy bimodal & Gaussian operator**: `bimodalSignedParam`, `bimodalQuadraticQoI_eq_sq_add_signed`,
  `bimodalQuadraticMatrix`, `bimodalQuadraticMatrix_eq_dataMatrix`,
  `rank_bimodalQuadraticMatrix_le_three`, `rank_bimodalQuadraticMatrix_eq_three`,
  `rank_bimodalQuadraticMatrix_eq_three_of_nonneg`, `gaussianKernelMatrix`,
  `gaussianKernelMatrix_eq_gramMatrix`, `posDef_gaussianKernelMatrix`, `gaussianRowNorm`,
  `gaussianConvMatrix`, `sum_gaussianConvMatrix_row`, `isUnit_gaussianConvMatrix`,
  `toy_gaussian_bifidelity_exact_of_same_modes`, `toy_gaussian_multiModalID_exact`,
  `exists_bimodal_toy_exact_witness`.
- **Pitchfork benchmark**: `pitchforkRHS`, `setOf_pitchforkRHS_eq_zero_of_nonpos`,
  `pitchforkRHS_eq_zero_iff_of_pos`, `setOf_pitchforkRHS_eq_zero`, `deriv_pitchforkRHS`,
  `deriv_pitchforkRHS_zero`, `deriv_pitchforkRHS_sqrt`, `deriv_pitchforkRHS_neg_sqrt`,
  `isBifurcationPoint_pitchforkRHS_zero`, `exists_pitchfork_supercritical_pitchforkRHS`,
  `pitchforkSol`, `hasDerivAt_pitchforkSol`, `eqOn_pitchforkSol_of_hasDerivWithinAt`,
  `tendsto_pitchforkSol_pos`, `tendsto_pitchforkSol_neg`, `pitchforkInitMeasure`,
  `isProbabilityMeasure_pitchforkInitMeasure`, `pitchforkInitMeasure_tendsto_pos`,
  `pitchforkInitMeasure_tendsto_neg`.
- **Lotka–Volterra benchmark**: `lotkaVolterraRHS`, `lotkaVolterraRHS_eq_field`,
  `isLogisticLotkaVolterraSol_iff_lotkaVolterraRHS`, `lotkaVolterraRHS_coexistence_eq_zero`,
  `lotkaModeParams`, `lotkaModeParams_zero_ne_one`, `lotkaHyperplaneScore`, `lotkaPrintedPhi`,
  `lotkaPrintedPhi_not_unitInterval_on_unitSquare`, `lotkaLogisticPhi`,
  `one_sub_lotkaLogisticPhi`, `isSimplexWeights_lotkaLogistic`,
  `integral_condMixtureDensity_lotkaLogistic_eq_one`, `HasUniqueLotkaGlobalPos`,
  `existsUnique_lotkaMode0_global_conv`, `existsUnique_lotkaMode1_global_conv`,
  `existsUnique_lotkaMode1_global_pos`, `lotkaMixtureMeasure`,
  `isProbabilityMeasure_lotkaMixtureMeasure`, `lotkaMixtureMeasure_apply_mode_zero`,
  `lotkaMixtureMeasure_apply_mode_one`.

## Source correspondence

- `sections/3-method.tex`, §3.4 (Eqs. (19)–(20), lines 191–227) & `sections/5-experiments.tex`,
  §5.1.A, §5.2 (lines 15–26, 87): `bimodalSignedParam`, `bimodalQuadraticMatrix`,
  `rank_bimodalQuadraticMatrix_*`, `gaussianKernelMatrix`, `posDef_gaussianKernelMatrix`,
  `gaussianConvMatrix`, `isUnit_gaussianConvMatrix`, `toy_gaussian_*`,
  `exists_bimodal_toy_exact_witness`.
- `sections/5-experiments.tex`, §5.1.B (lines 27–38): `pitchforkRHS`, `setOf_pitchforkRHS_eq_zero`,
  `deriv_pitchforkRHS_*`, `isBifurcationPoint_pitchforkRHS_zero`,
  `exists_pitchfork_supercritical_pitchforkRHS`, `pitchforkSol`, `hasDerivAt_pitchforkSol`,
  `eqOn_pitchforkSol_of_hasDerivWithinAt`, `tendsto_pitchforkSol_{pos,neg}`,
  `pitchforkInitMeasure`, `pitchforkInitMeasure_tendsto_{pos,neg}`.
- `sections/5-experiments.tex`, §5.1.C (lines 39–79, Eq. (33)): `lotkaVolterraRHS`,
  `lotkaVolterraRHS_eq_field`, `isLogisticLotkaVolterraSol_iff_lotkaVolterraRHS`,
  `lotkaModeParams`, `lotkaHyperplaneScore`, `lotkaPrintedPhi`,
  `lotkaPrintedPhi_not_unitInterval_on_unitSquare`, `lotkaLogisticPhi`,
  `isSimplexWeights_lotkaLogistic`, `HasUniqueLotkaGlobalPos`,
  `existsUnique_lotkaMode{0,1}_global_{conv,pos}`, `lotkaMixtureMeasure`,
  `lotkaMixtureMeasure_apply_mode_{zero,one}`.

## Formalization Notes

- `sections/5-experiments.tex`, Section 5.1.C, lines 74–75 (`arXiv:2509.12243v1`): the text
  describes $\phi(\bm{\xi})$ as "a sigmoid transformation of a hyperplane in the $\bm{\xi}$-space",
  while the displayed formula omits the exponential and prints
  $\phi(\bm{\xi}) = 1 / (1 + \bm{n} \cdot \bm{\xi} - m)$ with $\bm{n} = [10, 10]/\sqrt{2}$ and
  $m = 5\sqrt{2} - 0.5$ on $[0, 1]^2$. On $[0, 1]^2$, this expression is negative at $(0, 0)$,
  exceeds $1$ at $(9/20, 9/20)$, and has a zero denominator along
  $\xi_1 + \xi_2 = 1 - 3 / (10\sqrt{2})$ (`lotkaPrintedPhi_not_unitInterval_on_unitSquare`), so
  $(\phi, 1 - \phi)$ is not a probability weight vector on $[0, 1]^2$. Restoring the logistic
  exponential $\phi_{\mathrm{sig}}(\bm{\xi}) = 1 / (1 + \exp(-(\bm{n} \cdot \bm{\xi} - m)))$
  (`lotkaLogisticPhi`, with $1 - \phi_{\mathrm{sig}}(\bm{\xi}) =
  1 / (1 + \exp(\bm{n} \cdot \bm{\xi} - m))$ in `one_sub_lotkaLogisticPhi`) takes values strictly
  in $(0, 1)$ and yields valid simplex weights across $\mathbb{R}^2$ (`lotkaLogisticPhi_mem_Ioo`,
  `isSimplexWeights_lotkaLogistic`) and the probability measure `lotkaMixtureMeasure`.
-/

public section

namespace Papers.arxiv_2509_12243

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### 1. Bimodal Quadratic Toy Example and Gaussian Convolution Operator -/

section ToyBimodalAndGaussian

/-- Mode-signed parameter `(-ξ)` in mode `0` and `(+ξ)` in mode `1` for `bimodalQuadraticQoI`. -/
@[expose, nolint defsWithUnderscore]
def bimodalSignedParam (ξ : ℝ) (ω : Fin 2) : ℝ :=
  if ω = 0 then -ξ else ξ

/-- Definitional formula for `bimodalSignedParam`. -/
theorem bimodalSignedParam_def (ξ : ℝ) (ω : Fin 2) :
    bimodalSignedParam ξ ω = if ω = 0 then -ξ else ξ := rfl

/-- Evaluation of `bimodalSignedParam` at mode `0`. -/
@[simp, grind =]
theorem bimodalSignedParam_zero (ξ : ℝ) : bimodalSignedParam ξ 0 = -ξ := rfl

/-- Evaluation of `bimodalSignedParam` at mode `1`. -/
@[simp, grind =]
theorem bimodalSignedParam_one (ξ : ℝ) : bimodalSignedParam ξ 1 = ξ := rfl

/-- The absolute value of `bimodalSignedParam ξ ω` equals `|ξ|` for every mode `ω`. -/
@[simp, grind =]
theorem abs_bimodalSignedParam (ξ : ℝ) (ω : Fin 2) : |bimodalSignedParam ξ ω| = |ξ| := by
  fin_cases ω <;> simp [bimodalSignedParam_def]

/-- Unified representation `bimodalQuadraticQoI x ξ ω i = (x i + bimodalSignedParam ξ ω)^2`. -/
theorem bimodalQuadraticQoI_eq_sq_add_signed {M : ℕ} (x : Fin M → ℝ) (ξ : ℝ) (ω : Fin 2)
    (i : Fin M) :
    bimodalQuadraticQoI x ξ ω i = (x i + bimodalSignedParam ξ ω) ^ 2 := by
  fin_cases ω <;> simp [bimodalQuadraticQoI_apply, sub_eq_add_neg]

/-- Bimodal quadratic snapshot matrix assembling `N` evaluations across `M` spatial grid nodes. -/
@[expose, nolint defsWithUnderscore]
def bimodalQuadraticMatrix {M N : ℕ} (x : Fin M → ℝ) (ξ : Fin N → ℝ)
    (ω : Fin N → Fin 2) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun i j ↦ bimodalQuadraticQoI x (ξ j) (ω j) i

/-- Definitional formula for `bimodalQuadraticMatrix`. -/
theorem bimodalQuadraticMatrix_def {M N : ℕ} (x : Fin M → ℝ) (ξ : Fin N → ℝ)
    (ω : Fin N → Fin 2) :
    bimodalQuadraticMatrix x ξ ω = Matrix.of fun i j ↦ bimodalQuadraticQoI x (ξ j) (ω j) i := rfl

/-- Entrywise evaluation of `bimodalQuadraticMatrix`. -/
@[simp, grind =]
theorem bimodalQuadraticMatrix_apply {M N : ℕ} (x : Fin M → ℝ) (ξ : Fin N → ℝ)
    (ω : Fin N → Fin 2) (i : Fin M) (j : Fin N) :
    bimodalQuadraticMatrix x ξ ω i j = bimodalQuadraticQoI x (ξ j) (ω j) i := rfl

/-- Column `j` of `bimodalQuadraticMatrix x ξ ω` equals `bimodalQuadraticQoI x (ξ j) (ω j)`. -/
@[simp, grind =]
theorem col_bimodalQuadraticMatrix {M N : ℕ} (x : Fin M → ℝ) (ξ : Fin N → ℝ)
    (ω : Fin N → Fin 2) (j : Fin N) :
    (bimodalQuadraticMatrix x ξ ω).col j = bimodalQuadraticQoI x (ξ j) (ω j) := rfl

/-- Equivalence between `bimodalQuadraticMatrix` and `dataMatrix` on joint `(ξ, ω)` pairs. -/
theorem bimodalQuadraticMatrix_eq_dataMatrix {M N : ℕ} (x : Fin M → ℝ) (ξ : Fin N → ℝ)
    (ω : Fin N → Fin 2) :
    bimodalQuadraticMatrix x ξ ω =
      dataMatrix (fun p : ℝ × Fin 2 ↦ bimodalQuadraticQoI x p.1 p.2) (fun j ↦ (ξ j, ω j)) := rfl

private def bimodalLeftFactor {M : ℕ} (x : Fin M → ℝ) : Matrix (Fin M) (Fin 3) ℝ :=
  Matrix.of fun i k ↦ (x i) ^ (k : ℕ)

private def bimodalRightFactor {N : ℕ} (ξ : Fin N → ℝ) (ω : Fin N → Fin 2) :
    Matrix (Fin 3) (Fin N) ℝ :=
  Matrix.of fun k j ↦
    if (k : ℕ) = 0 then (bimodalSignedParam (ξ j) (ω j)) ^ 2
    else if (k : ℕ) = 1 then 2 * bimodalSignedParam (ξ j) (ω j) else 1

private lemma bimodalQuadraticMatrix_eq_mul_factors {M N : ℕ} (x : Fin M → ℝ) (ξ : Fin N → ℝ)
    (ω : Fin N → Fin 2) :
    bimodalQuadraticMatrix x ξ ω = bimodalLeftFactor x * bimodalRightFactor ξ ω := by
  ext i j
  rw [bimodalQuadraticMatrix_apply, bimodalQuadraticQoI_eq_sq_add_signed, Matrix.mul_apply,
    Fin.sum_univ_three]
  simp only [bimodalLeftFactor, bimodalRightFactor, Matrix.of_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  ring

/-- Universal rank-`3` upper bound: `(bimodalQuadraticMatrix x ξ ω).rank ≤ 3`. -/
theorem rank_bimodalQuadraticMatrix_le_three {M N : ℕ} (x : Fin M → ℝ) (ξ : Fin N → ℝ)
    (ω : Fin N → Fin 2) :
    (bimodalQuadraticMatrix x ξ ω).rank ≤ 3 :=
  ((bimodalQuadraticMatrix x ξ ω).rank_le_iff_exists_eq_mul 3).mpr
    ⟨bimodalLeftFactor x, bimodalRightFactor ξ ω, bimodalQuadraticMatrix_eq_mul_factors x ξ ω⟩

/-- Exact rank-`3` theorem for `bimodalQuadraticMatrix` on three distinct grid nodes and three
distinct signed parameter draws. -/
theorem rank_bimodalQuadraticMatrix_eq_three {M N : ℕ} {x : Fin M → ℝ} {ξ : Fin N → ℝ}
    {ω : Fin N → Fin 2} {iEmb : Fin 3 ↪ Fin M} {jEmb : Fin 3 ↪ Fin N}
    (hx : Function.Injective (x ∘ iEmb))
    (hs : Function.Injective (fun k : Fin 3 ↦ bimodalSignedParam (ξ (jEmb k)) (ω (jEmb k)))) :
    (bimodalQuadraticMatrix x ξ ω).rank = 3 := by
  refine le_antisymm (rank_bimodalQuadraticMatrix_le_three x ξ ω) ?_
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨iEmb, jEmb, ?_⟩
  have hsub : (bimodalQuadraticMatrix x ξ ω).submatrix iEmb jEmb =
      Matrix.vandermonde (x ∘ iEmb) * (bimodalRightFactor ξ ω).submatrix id jEmb := by
    rw [bimodalQuadraticMatrix_eq_mul_factors]; ext a b; simp [Matrix.mul_apply, bimodalLeftFactor]
  have hdetU : (Matrix.vandermonde (x ∘ iEmb)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hx
  let s : Fin 3 → ℝ := fun k ↦ bimodalSignedParam (ξ (jEmb k)) (ω (jEmb k))
  have hdetV_eq : ((bimodalRightFactor ξ ω).submatrix id jEmb).det =
      -2 * (s 1 - s 0) * (s 2 - s 0) * (s 2 - s 1) := by
    rw [Matrix.det_fin_three]
    simp only [bimodalRightFactor, s, Matrix.submatrix_apply, id_eq, Matrix.of_apply, Fin.val_zero,
      Fin.val_one, Fin.val_two, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    ring
  have hs10 : s 1 - s 0 ≠ 0 := sub_ne_zero.mpr fun h ↦ absurd (hs h) (by decide)
  have hs20 : s 2 - s 0 ≠ 0 := sub_ne_zero.mpr fun h ↦ absurd (hs h) (by decide)
  have hs21 : s 2 - s 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ absurd (hs h) (by decide)
  have hdetV : ((bimodalRightFactor ξ ω).submatrix id jEmb).det ≠ 0 := by
    rw [hdetV_eq]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs10) hs20) hs21
  rw [hsub, Matrix.det_mul]
  exact mul_ne_zero hdetU hdetV

/-- Deterministic exact rank `3` across all mode realizations `ω : Fin N → Fin 2` whenever `x` has
three distinct grid nodes and `ξ` takes three distinct nonnegative values. -/
theorem rank_bimodalQuadraticMatrix_eq_three_of_nonneg {M N : ℕ} {x : Fin M → ℝ}
    {ξ : Fin N → ℝ} (ω : Fin N → Fin 2) {iEmb : Fin 3 ↪ Fin M} {jEmb : Fin 3 ↪ Fin N}
    (hx : Function.Injective (x ∘ iEmb)) (hξ_nonneg : ∀ k : Fin 3, 0 ≤ ξ (jEmb k))
    (hξ_inj : Function.Injective (ξ ∘ jEmb)) :
    (bimodalQuadraticMatrix x ξ ω).rank = 3 := by
  refine rank_bimodalQuadraticMatrix_eq_three (iEmb := iEmb) (jEmb := jEmb) hx
    fun a b hab ↦ hξ_inj ?_
  have habs := congrArg abs hab
  simpa only [Function.comp_apply, abs_bimodalSignedParam, abs_of_nonneg (hξ_nonneg a),
    abs_of_nonneg (hξ_nonneg b)] using habs

/-- Unnormalized Gaussian kernel matrix `K_{ij} = exp(-(x_i - x_j)^2 / (2 σ^2))`, realized as the
canonical RKHS Gram matrix `RKHS.gramMatrix (RKHS.gaussianKernel (Real.sqrt 2 * σ)) x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gaussianKernelMatrix {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  RKHS.gramMatrix (RKHS.gaussianKernel (Real.sqrt 2 * σ)) x

/-- Definitional formula for `gaussianKernelMatrix` via `RKHS.gramMatrix`. -/
theorem gaussianKernelMatrix_def {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) :
    gaussianKernelMatrix x σ = RKHS.gramMatrix (RKHS.gaussianKernel (Real.sqrt 2 * σ)) x := rfl

/-- Canonical RKHS bridge: `gaussianKernelMatrix x σ` equals
`RKHS.gramMatrix (RKHS.gaussianKernel (Real.sqrt 2 * σ)) x`. -/
theorem gaussianKernelMatrix_eq_gramMatrix {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) :
    gaussianKernelMatrix x σ = RKHS.gramMatrix (RKHS.gaussianKernel (Real.sqrt 2 * σ)) x := rfl

/-- Entrywise evaluation of `gaussianKernelMatrix`. -/
@[simp, grind =]
theorem gaussianKernelMatrix_apply {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) (i j : Fin M) :
    gaussianKernelMatrix x σ i j = Real.exp (-((x i - x j) ^ 2) / (2 * σ ^ 2)) := by
  rw [gaussianKernelMatrix_def, RKHS.gramMatrix_apply, RKHS.gaussianKernel_def, mul_pow,
    Real.sq_sqrt zero_le_two, Real.norm_eq_abs, sq_abs]
  congr 1; ring

/-- Diagonal entries of `gaussianKernelMatrix` equal `1`. -/
theorem gaussianKernelMatrix_diag {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) (i : Fin M) :
    gaussianKernelMatrix x σ i i = 1 := by simp [gaussianKernelMatrix_apply]

/-- Every entry of `gaussianKernelMatrix` is strictly positive. -/
theorem gaussianKernelMatrix_pos {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) (i j : Fin M) :
    0 < gaussianKernelMatrix x σ i j := by
  rw [gaussianKernelMatrix_apply]
  exact Real.exp_pos _

/-- `gaussianKernelMatrix x σ` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_gaussianKernelMatrix {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) :
    (gaussianKernelMatrix x σ).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, gaussianKernelMatrix_apply]
  congr 1; ring

/-- Strict positive definiteness of `gaussianKernelMatrix x σ` for injective `x` and `σ ≠ 0`, via
`RKHS.isStrictPdKernel_gaussianKernel`. -/
theorem posDef_gaussianKernelMatrix {M : ℕ} {x : Fin M → ℝ} (hx : Function.Injective x)
    {σ : ℝ} (hσ : σ ≠ 0) :
    (gaussianKernelMatrix x σ).PosDef := by
  have hbw : 0 < Real.sqrt 2 * |σ| := mul_pos (Real.sqrt_pos.mpr two_pos) (abs_pos.mpr hσ)
  have hgram : gaussianKernelMatrix x σ =
      RKHS.gramMatrix (RKHS.gaussianKernel (Real.sqrt 2 * |σ|)) x := by
    ext i j
    rw [gaussianKernelMatrix_apply, RKHS.gramMatrix_apply, RKHS.gaussianKernel_def, mul_pow,
      Real.sq_sqrt zero_le_two, sq_abs, Real.norm_eq_abs, sq_abs]
    congr 1; ring
  rw [hgram]
  exact (RKHS.isStrictPdKernel_gaussianKernel hbw).posDef_gramMatrix hx

/-- Row-normalization factor `Z_i = ∑ j, exp(-(x_i - x_j)^2 / (2 σ^2))` at spatial node `i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gaussianRowNorm {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) (i : Fin M) : ℝ :=
  ∑ j : Fin M, Real.exp (-((x i - x j) ^ 2) / (2 * σ ^ 2))

/-- Definitional formula for `gaussianRowNorm`. -/
theorem gaussianRowNorm_def {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) (i : Fin M) :
    gaussianRowNorm x σ i = ∑ j : Fin M, Real.exp (-((x i - x j) ^ 2) / (2 * σ ^ 2)) := rfl

/-- Every row normalization factor satisfies `1 ≤ gaussianRowNorm x σ i`. -/
theorem one_le_gaussianRowNorm {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) (i : Fin M) :
    1 ≤ gaussianRowNorm x σ i := by
  have hdiag : (1 : ℝ) = Real.exp (-((x i - x i) ^ 2) / (2 * σ ^ 2)) := by simp
  rw [hdiag, gaussianRowNorm_def]
  exact Finset.single_le_sum (f := fun j : Fin M ↦ Real.exp (-((x i - x j) ^ 2) / (2 * σ ^ 2)))
    (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)

/-- Every row normalization factor `gaussianRowNorm x σ i` is strictly positive. -/
theorem gaussianRowNorm_pos {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) (i : Fin M) :
    0 < gaussianRowNorm x σ i :=
  lt_of_lt_of_le zero_lt_one (one_le_gaussianRowNorm x σ i)

/-- Row-normalized Gaussian convolution matrix `T_{ij} = exp(-(x_i - x_j)^2 / (2 σ^2)) / Z_i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gaussianConvMatrix {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-((x i - x j) ^ 2) / (2 * σ ^ 2)) / gaussianRowNorm x σ i

/-- Definitional formula for `gaussianConvMatrix`. -/
theorem gaussianConvMatrix_def {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) :
    gaussianConvMatrix x σ =
      Matrix.of fun i j ↦
        Real.exp (-((x i - x j) ^ 2) / (2 * σ ^ 2)) / gaussianRowNorm x σ i := rfl

/-- Entrywise evaluation of `gaussianConvMatrix`. -/
@[simp, grind =]
theorem gaussianConvMatrix_apply {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) (i j : Fin M) :
    gaussianConvMatrix x σ i j =
      Real.exp (-((x i - x j) ^ 2) / (2 * σ ^ 2)) / gaussianRowNorm x σ i := rfl

/-- Every entry of `gaussianConvMatrix x σ` is strictly positive. -/
theorem gaussianConvMatrix_pos {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) (i j : Fin M) :
    0 < gaussianConvMatrix x σ i j :=
  div_pos (Real.exp_pos _) (gaussianRowNorm_pos x σ i)

/-- Each row of `gaussianConvMatrix x σ` sums to `1` (row-stochasticity). -/
theorem sum_gaussianConvMatrix_row {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) (i : Fin M) :
    ∑ j : Fin M, gaussianConvMatrix x σ i j = 1 := by
  simp_rw [gaussianConvMatrix_apply]
  rw [← Finset.sum_div, ← gaussianRowNorm_def]
  exact div_self (gaussianRowNorm_pos x σ i).ne'

/-- Factorization `gaussianConvMatrix x σ = diagonal(Z⁻¹) * gaussianKernelMatrix x σ`. -/
theorem gaussianConvMatrix_eq_diagonal_mul {M : ℕ} (x : Fin M → ℝ) (σ : ℝ) :
    gaussianConvMatrix x σ =
      Matrix.diagonal (fun i ↦ (gaussianRowNorm x σ i)⁻¹) * gaussianKernelMatrix x σ := by
  ext i j
  rw [Matrix.diagonal_mul, gaussianConvMatrix_apply, gaussianKernelMatrix_apply, div_eq_inv_mul]

/-- Unconditional nonsingularity `IsUnit (gaussianConvMatrix x σ)` for injective `x` and `σ ≠ 0`. -/
theorem isUnit_gaussianConvMatrix {M : ℕ} {x : Fin M → ℝ} (hx : Function.Injective x)
    {σ : ℝ} (hσ : σ ≠ 0) :
    IsUnit (gaussianConvMatrix x σ) := by
  rw [gaussianConvMatrix_eq_diagonal_mul]
  have hdiag : IsUnit (Matrix.diagonal fun i : Fin M ↦ (gaussianRowNorm x σ i)⁻¹) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      inv_ne_zero (gaussianRowNorm_pos x σ i).ne')
  exact hdiag.mul (posDef_gaussianKernelMatrix hx hσ).isUnit

private lemma rank_unit_mul_eq {M : ℕ} {r : Type*} [Fintype r] {T : Matrix (Fin M) (Fin M) ℝ}
    (hT : IsUnit T) (A : Matrix (Fin M) r ℝ) : (T * A).rank = A.rank := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  refine le_antisymm (Matrix.rank_mul_le_right T A) ?_
  calc A.rank = (T⁻¹ * (T * A)).rank := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul T hdet, Matrix.one_mul]
    _ ≤ (T * A).rank := Matrix.rank_mul_le_right T⁻¹ (T * A)

/-- Toy bimodal benchmark without mode mismatch: when `x` is injective, `σ ≠ 0`, both fidelities
share mode draws `ω` (`L = gaussianConvMatrix x σ * H`), and `J` selects a rank-`r` skeleton of
`H`, Moore–Penrose bi-fidelity ID recovers `H` without error. -/
theorem toy_gaussian_bifidelity_exact_of_same_modes {M N r : ℕ} {x : Fin M → ℝ}
    (hx : Function.Injective x) {σ : ℝ} (hσ : σ ≠ 0) (ξ : Fin N → ℝ) (ω : Fin N → Fin 2)
    {J : Fin r → Fin N} (hRank : (bimodalQuadraticMatrix x ξ ω).rank = r)
    (hSkelH : (skeletonMatrix (bimodalQuadraticMatrix x ξ ω) J).rank = r) :
    let H := bimodalQuadraticMatrix x ξ ω
    let L := gaussianConvMatrix x σ * H
    (skeletonMatrix L J).rank = r ∧
      bifidelityApprox (skeletonMatrix H J) (leastSquaresInterpMatrix L J) = H := by
  intro H L
  have hT : IsUnit (gaussianConvMatrix x σ) := isUnit_gaussianConvMatrix hx hσ
  have hLr : (skeletonMatrix L J).rank = r := by
    dsimp [L]; rw [← mul_skeletonMatrix, rank_unit_mul_eq hT]; exact hSkelH
  exact ⟨hLr, leastSquaresInterpMatrix_def L J ▸
    bifidelityApprox_pinv_eq_of_linear_op_full_col_rank rfl hRank hLr⟩

/-- Toy bimodal benchmark under independent low-fidelity mode draws `ωL`: once `resampleMatrix`
matches the high-fidelity basis modes `ωH` on an injective rank-`r` basis `J`,
`multiModalIDUnregRealization` recovers the resampled high-fidelity bimodal quadratic matrix. -/
theorem toy_gaussian_multiModalID_exact {N_S M N r : ℕ} {x : Fin M → ℝ}
    (hx : Function.Injective x) {σ : ℝ} (hσ : σ ≠ 0) (ξ : Fin N → ℝ)
    (ωL : Fin N_S → Fin N → Fin 2) (ωH : Fin r → Fin 2) {J : Fin r → Fin N}
    (hJ : Function.Injective J) {basisChoice : Fin r → Fin N_S}
    (nonBasisChoice : Fin N → Fin N_S)
    (hmatch : ∀ l : Fin r, basisChoice l ∈ matchingSampleIndices ωL (J l) (ωH l))
    (hRank : (bimodalQuadraticMatrix x ξ
      (resampledModeLabel J ωL basisChoice nonBasisChoice)).rank = r)
    (hSkelH : (skeletonMatrix (bimodalQuadraticMatrix x ξ
      (resampledModeLabel J ωL basisChoice nonBasisChoice)) J).rank = r) :
    let samples : Fin N_S → Matrix (Fin M) (Fin N) ℝ :=
      fun i ↦ gaussianConvMatrix x σ * bimodalQuadraticMatrix x ξ (ωL i)
    let H_r : Matrix (Fin M) (Fin r) ℝ :=
      Matrix.of fun k l ↦ bimodalQuadraticQoI x (ξ (J l)) (ωH l) k
    multiModalIDUnregRealization H_r J samples basisChoice nonBasisChoice =
      bimodalQuadraticMatrix x ξ (resampledModeLabel J ωL basisChoice nonBasisChoice) := by
  intro samples H_r
  have hT : IsUnit (gaussianConvMatrix x σ) := isUnit_gaussianConvMatrix hx hσ
  let ωtilde := resampledModeLabel J ωL basisChoice nonBasisChoice
  have hmul (ωvec : Fin N → Fin 2) (i : Fin M) (j : Fin N) :
      (gaussianConvMatrix x σ * bimodalQuadraticMatrix x ξ ωvec) i j =
        (gaussianConvMatrix x σ *ᵥ bimodalQuadraticQoI x (ξ j) (ωvec j)) i := by
    have h := congrFun (Matrix.col_mul_eq_mulVec_col (M := gaussianConvMatrix x σ)
      (N := bimodalQuadraticMatrix x ξ ωvec) (i := j)) i
    simpa only [Matrix.col_apply, col_bimodalQuadraticMatrix] using h
  have hL_eq : resampleMatrix J samples basisChoice nonBasisChoice =
      gaussianConvMatrix x σ * bimodalQuadraticMatrix x ξ ωtilde := by
    ext i j
    rw [resampleMatrix_apply, hmul ωtilde i j]
    dsimp only [samples, ωtilde]
    rw [resampledModeLabel_def]
    split_ifs with hex
    · exact hmul (ωL (basisChoice hex.choose)) i j
    · exact hmul (ωL (nonBasisChoice j)) i j
  have hSkelL :
      (skeletonMatrix (resampleMatrix J samples basisChoice nonBasisChoice) J).rank = r := by
    rw [hL_eq, ← mul_skeletonMatrix, rank_unit_mul_eq hT]; exact hSkelH
  exact multiModalIDRealization_exact_of_mode_linear_op (gaussianConvMatrix x σ)
    (bimodalQuadraticQoI x) ξ ωL ωH samples H_r hJ nonBasisChoice
    (fun i j ↦ by
      have h := Matrix.col_mul_eq_mulVec_col (M := gaussianConvMatrix x σ)
        (N := bimodalQuadraticMatrix x ξ (ωL i)) (i := j)
      simpa only [samples, col_bimodalQuadraticMatrix] using h)
    (fun _ ↦ rfl) hmatch hRank hSkelL

/-- Non-degenerate `3 × 4` (`M = 3`, `N = 4`, `r = 3`, `N_S = 2`, `σ = 1/2`) witness for the
bimodal quadratic toy problem (`rank = 3` and exact `multiModalIDUnregRealization` recovery). -/
theorem exists_bimodal_toy_exact_witness :
    let x : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let ξ : Fin 4 → ℝ := ![0, 1 / 3, 2 / 3, 1]
    let σ : ℝ := 1 / 2
    let ωL : Fin 2 → Fin 4 → Fin 2 := fun i _ ↦ i
    let ωH : Fin 3 → Fin 2 := ![0, 1, 0]
    let J : Fin 3 → Fin 4 := Fin.castSucc
    let basisChoice : Fin 3 → Fin 2 := ωH
    let nonBasisChoice : Fin 4 → Fin 2 := fun _ ↦ 1
    let samples : Fin 2 → Matrix (Fin 3) (Fin 4) ℝ :=
      fun i ↦ gaussianConvMatrix x σ * bimodalQuadraticMatrix x ξ (ωL i)
    let H_r : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun k l ↦ bimodalQuadraticQoI x (ξ (J l)) (ωH l) k
    Function.Injective x ∧ σ ≠ 0 ∧ Function.Injective J ∧
      (∀ l : Fin 3, basisChoice l ∈ matchingSampleIndices ωL (J l) (ωH l)) ∧
      (bimodalQuadraticMatrix x ξ
        (resampledModeLabel J ωL basisChoice nonBasisChoice)).rank = 3 ∧
      (skeletonMatrix (bimodalQuadraticMatrix x ξ
        (resampledModeLabel J ωL basisChoice nonBasisChoice)) J).rank = 3 ∧
      multiModalIDUnregRealization H_r J samples basisChoice nonBasisChoice =
        bimodalQuadraticMatrix x ξ (resampledModeLabel J ωL basisChoice nonBasisChoice) := by
  intro x ξ σ ωL ωH J basisChoice nonBasisChoice samples H_r
  have hx : Function.Injective x := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [x] at hab ⊢
  have hσ : σ ≠ 0 := by norm_num [σ]
  have hJ : Function.Injective J := Fin.castSucc_injective 3
  have hmatch : ∀ l : Fin 3, basisChoice l ∈ matchingSampleIndices ωL (J l) (ωH l) := fun l ↦ by
    simp [matchingSampleIndices_def, ωL, basisChoice]
  have hξ_nn : ∀ k : Fin 3, 0 ≤ ξ (k.castSucc) := fun k ↦ by fin_cases k <;> norm_num [ξ]
  have hξ_inj : Function.Injective (ξ ∘ ((Fin.castSuccEmb : Fin 3 ↪ Fin 4) : Fin 3 → Fin 4)) :=
    fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp [ξ] at hab ⊢ <;> norm_num at hab
  have hRank : (bimodalQuadraticMatrix x ξ
      (resampledModeLabel J ωL basisChoice nonBasisChoice)).rank = 3 :=
    rank_bimodalQuadraticMatrix_eq_three_of_nonneg
      (iEmb := (Equiv.refl (Fin 3)).toEmbedding) (jEmb := (Fin.castSuccEmb : Fin 3 ↪ Fin 4))
      (resampledModeLabel J ωL basisChoice nonBasisChoice) hx hξ_nn hξ_inj
  have hSkelH : (skeletonMatrix (bimodalQuadraticMatrix x ξ
      (resampledModeLabel J ωL basisChoice nonBasisChoice)) J).rank = 3 := by
    have hsub : skeletonMatrix (bimodalQuadraticMatrix x ξ
          (resampledModeLabel J ωL basisChoice nonBasisChoice)) J =
        bimodalQuadraticMatrix x (ξ ∘ J)
          (fun l ↦ resampledModeLabel J ωL basisChoice nonBasisChoice (J l)) := rfl
    rw [hsub]
    exact rank_bimodalQuadraticMatrix_eq_three_of_nonneg
      (iEmb := (Equiv.refl (Fin 3)).toEmbedding) (jEmb := (Equiv.refl (Fin 3)).toEmbedding)
      (fun l ↦ resampledModeLabel J ωL basisChoice nonBasisChoice (J l)) hx hξ_nn hξ_inj
  exact ⟨hx, hσ, hJ, hmatch, hRank, hSkelH,
    toy_gaussian_multiModalID_exact hx hσ ξ ωL ωH hJ nonBasisChoice hmatch hRank hSkelH⟩

end ToyBimodalAndGaussian

/-! ### 4. Pitchfork Bifurcation and Stochastic Lotka–Volterra Benchmarks -/

section PitchforkBenchmark

/-- Scalar pitchfork bifurcation vector field `f_ξ(x) = ξ * x - x^3`. -/
@[expose, nolint defsWithUnderscore]
def pitchforkRHS (ξ x : ℝ) : ℝ :=
  ξ * x - x ^ 3

/-- Definitional formula for `pitchforkRHS`. -/
theorem pitchforkRHS_def (ξ x : ℝ) : pitchforkRHS ξ x = ξ * x - x ^ 3 := rfl

/-- `0` is an equilibrium of `pitchforkRHS ξ` for every parameter `ξ`. -/
@[simp, grind =]
theorem pitchforkRHS_zero_right (ξ : ℝ) : pitchforkRHS ξ 0 = 0 := by simp [pitchforkRHS_def]

/-- Odd symmetry `pitchforkRHS ξ (-x) = -pitchforkRHS ξ x`. -/
theorem pitchforkRHS_neg (ξ x : ℝ) : pitchforkRHS ξ (-x) = -pitchforkRHS ξ x := by
  rw [pitchforkRHS_def, pitchforkRHS_def]; ring

/-- For `ξ ≤ 0`, `0` is the unique equilibrium of `pitchforkRHS ξ`. -/
theorem setOf_pitchforkRHS_eq_zero_of_nonpos {ξ : ℝ} (hξ : ξ ≤ 0) :
    {x : ℝ | pitchforkRHS ξ x = 0} = {0} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, pitchforkRHS_def]
  refine ⟨fun h ↦ ?_, fun hx ↦ by rw [hx]; ring⟩
  by_contra hx0
  have hsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
  have hfac : x * (ξ - x ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with rfl | hsub
  · exact hx0 rfl
  · linarith

/-- For `0 < ξ`, `pitchforkRHS ξ x = 0` holds if and only if `x ∈ {0, √ξ, -√ξ}`. -/
theorem pitchforkRHS_eq_zero_iff_of_pos {ξ : ℝ} (hξ : 0 < ξ) {x : ℝ} :
    pitchforkRHS ξ x = 0 ↔ x = 0 ∨ x = Real.sqrt ξ ∨ x = -Real.sqrt ξ := by
  have hfac : pitchforkRHS ξ x = x * (x - Real.sqrt ξ) * (-(x + Real.sqrt ξ)) := by
    calc pitchforkRHS ξ x = (Real.sqrt ξ ^ 2) * x - x ^ 3 := by
          rw [pitchforkRHS_def, Real.sq_sqrt hξ.le]
      _ = x * (x - Real.sqrt ξ) * (-(x + Real.sqrt ξ)) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero, neg_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

/-- Equilibrium set `{0, √ξ, -√ξ}` of the supercritical pitchfork ODE for `0 < ξ`. -/
theorem setOf_pitchforkRHS_eq_zero {ξ : ℝ} (hξ : 0 < ξ) :
    {x : ℝ | pitchforkRHS ξ x = 0} = {0, Real.sqrt ξ, -Real.sqrt ξ} := by
  ext x
  simpa only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using
    pitchforkRHS_eq_zero_iff_of_pos hξ

/-- Exact derivative `HasDerivAt (pitchforkRHS ξ) (ξ - 3 * x^2) x` at every state `x : ℝ`. -/
theorem hasDerivAt_pitchforkRHS (ξ x : ℝ) :
    HasDerivAt (pitchforkRHS ξ) (ξ - 3 * x ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ ξ * y) (ξ * 1) x := (hasDerivAt_id x).const_mul ξ
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 3) ((3 : ℕ) * x ^ (3 - 1)) x := hasDerivAt_pow 3 x
  have hsub := h1.fun_sub h2
  simpa only [mul_one, Nat.cast_ofNat, Nat.reduceSub, (funext (pitchforkRHS_def ξ)).symm] using hsub

/-- Closed-form linearization derivative `deriv (pitchforkRHS ξ) x = ξ - 3 * x^2`. -/
@[simp, grind =]
theorem deriv_pitchforkRHS (ξ x : ℝ) :
    deriv (pitchforkRHS ξ) x = ξ - 3 * x ^ 2 :=
  (hasDerivAt_pitchforkRHS ξ x).deriv

/-- Linearization derivative at `x = 0` equals `ξ` (unstable for `0 < ξ`). -/
theorem deriv_pitchforkRHS_zero (ξ : ℝ) : deriv (pitchforkRHS ξ) 0 = ξ := by simp

/-- Linearization derivative at `x = √ξ` equals `-2 * ξ` (asymptotically stable for `0 < ξ`). -/
theorem deriv_pitchforkRHS_sqrt {ξ : ℝ} (hξ : 0 ≤ ξ) :
    deriv (pitchforkRHS ξ) (Real.sqrt ξ) = -2 * ξ := by
  rw [deriv_pitchforkRHS, Real.sq_sqrt hξ]; ring

/-- Linearization derivative at `x = -√ξ` equals `-2 * ξ` (asymptotically stable for `0 < ξ`). -/
theorem deriv_pitchforkRHS_neg_sqrt {ξ : ℝ} (hξ : 0 ≤ ξ) :
    deriv (pitchforkRHS ξ) (-Real.sqrt ξ) = -2 * ξ := by
  rw [deriv_pitchforkRHS, neg_sq, Real.sq_sqrt hξ]; ring

/-- On `(0, √ξ)`, `0 < pitchforkRHS ξ x` drives positive trajectories upward toward `+√ξ`. -/
theorem pitchforkRHS_pos_of_mem_Ioo {ξ x : ℝ} (hξ : 0 < ξ)
    (hx : x ∈ Set.Ioo 0 (Real.sqrt ξ)) :
    0 < pitchforkRHS ξ x := by
  have hx_sq : x ^ 2 < ξ := by
    calc x ^ 2 < Real.sqrt ξ ^ 2 := (sq_lt_sq₀ hx.1.le (Real.sqrt_nonneg ξ)).mpr hx.2
      _ = ξ := Real.sq_sqrt hξ.le
  have hfac : pitchforkRHS ξ x = x * (ξ - x ^ 2) := by rw [pitchforkRHS_def]; ring
  rw [hfac]; exact mul_pos hx.1 (sub_pos.mpr hx_sq)

/-- Above `+√ξ`, `pitchforkRHS ξ x < 0` restores trajectories downward toward `+√ξ`. -/
theorem pitchforkRHS_neg_of_gt_sqrt {ξ x : ℝ} (hξ : 0 < ξ) (hx : Real.sqrt ξ < x) :
    pitchforkRHS ξ x < 0 := by
  have hsqrt_pos : 0 < Real.sqrt ξ := Real.sqrt_pos.mpr hξ
  have hx_sq : ξ < x ^ 2 := by
    calc ξ = Real.sqrt ξ ^ 2 := (Real.sq_sqrt hξ.le).symm
      _ < x ^ 2 := (sq_lt_sq₀ hsqrt_pos.le (hsqrt_pos.trans hx).le).mpr hx
  have hfac : pitchforkRHS ξ x = x * (ξ - x ^ 2) := by rw [pitchforkRHS_def]; ring
  rw [hfac]; exact mul_neg_of_pos_of_neg (hsqrt_pos.trans hx) (sub_neg.mpr hx_sq)

/-- `0` is a bifurcation point of `fun p : ℝ × ℝ ↦ pitchforkRHS p.1 p.2` along the trivial branch,
certified via `Bifurcation.IsBifurcationPoint.of_real_curve` along `s ↦ (s ^ 2, s)`. -/
theorem isBifurcationPoint_pitchforkRHS_zero :
    Bifurcation.IsBifurcationPoint (fun p : ℝ × ℝ ↦ pitchforkRHS p.1 p.2) 0 := by
  refine Bifurcation.IsBifurcationPoint.of_real_curve
    (μ := fun s : ℝ ↦ s ^ 2) (x := fun s : ℝ ↦ s)
    (pitchforkRHS_zero_right 0) (by fun_prop) continuousAt_id (by norm_num) rfl ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ⟨by rw [pitchforkRHS_def]; ring, hs⟩

/-- Supercritical pitchfork normal-form bifurcation theorem specialized to `pitchforkRHS`:
local `C^∞` branch `μCurve` satisfying `f (μCurve u, u) = 0` with `μCurve 0 = 0`,
`deriv μCurve 0 = 0`, `deriv (deriv μCurve) 0 = 2 > 0`, and `1`-to-`3` equilibrium multiplicity
across `ξ = 0`. -/
theorem exists_pitchfork_supercritical_pitchforkRHS :
    let f : ℝ × ℝ → ℝ := fun p ↦ pitchforkRHS p.1 p.2
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ μCurve : ℝ → ℝ,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μCurve (Ioo (-ε) ε) ∧
      μCurve 0 = 0 ∧ deriv μCurve 0 = 0 ∧ deriv (deriv μCurve) 0 = 2 ∧
      (∀ u ∈ Ioo (-ε) ε, f (μCurve u, u) = 0) ∧
      (∀ μ ∈ Ioc (-η) 0, {u ∈ Ioo (-ε) ε | f (μ, u) = 0} = {0}) ∧
      (∃ η₀ ∈ Ioo 0 η, ∀ μ ∈ Ioo 0 η₀,
        ∃ u₁ ∈ Ioo (-ε) 0, ∃ u₂ ∈ Ioo 0 ε, {u ∈ Ioo (-ε) ε | f (μ, u) = 0} = {0, u₁, u₂}) := by
  intro f
  let μCurve : ℝ → ℝ := fun u ↦ u ^ 2
  have hderiv1 : ∀ x : ℝ, deriv μCurve x = 2 * x := fun x ↦ by
    simp [μCurve]
  have hd1 : deriv μCurve = fun x : ℝ ↦ 2 * x := funext hderiv1
  have hderiv2 : deriv (deriv μCurve) 0 = 2 := by
    rw [hd1]
    simp
  refine ⟨1, one_pos, 1, one_pos, μCurve, (contDiff_id.pow 2).contDiffOn,
    by norm_num [μCurve], by simp [hderiv1], hderiv2, fun u _ ↦ ?_, fun μ hμ ↦ ?_,
    1 / 2, by norm_num, fun μ hμ ↦ ?_⟩
  · simp [f, μCurve, pitchforkRHS_def]; ring
  · ext u
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hf0⟩ ↦ ?_, fun hu ↦ ⟨⟨by linarith, by linarith⟩, by rw [hu]; simp [f]⟩⟩
    have hmem : u ∈ ({x : ℝ | pitchforkRHS μ x = 0} : Set ℝ) := hf0
    rw [setOf_pitchforkRHS_eq_zero_of_nonpos hμ.2] at hmem
    exact hmem
  · have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ.1
    have hsqrt_lt : Real.sqrt μ < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hμ.1.le (by linarith [hμ.2])
    refine ⟨-Real.sqrt μ, ⟨by linarith, by linarith⟩, Real.sqrt μ, ⟨hsqrt_pos, hsqrt_lt⟩, ?_⟩
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hf0⟩ ↦ ?_, fun hu ↦ ?_⟩
    · have heq := (pitchforkRHS_eq_zero_iff_of_pos hμ.1 (x := u)).mp hf0
      rcases heq with rfl | rfl | rfl <;> [left; right; right] <;> simp
    · refine ⟨?_, ?_⟩
      · rcases hu with rfl | rfl | rfl <;> constructor <;> linarith
      · exact (pitchforkRHS_eq_zero_iff_of_pos hμ.1 (x := u)).mpr
          (by rcases hu with rfl | rfl | rfl <;> [left; (right; right); (right; left)] <;> rfl)

/-- Exact closed-form forward solution `x(t) = x₀ / √(x₀² / ξ + (1 - x₀² / ξ) exp(-2 ξ t))` of
the pitchfork ODE `x'(t) = ξ x - x^3` with `x(0) = x₀`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pitchforkSol (ξ x₀ t : ℝ) : ℝ :=
  x₀ / Real.sqrt (x₀ ^ 2 / ξ + (1 - x₀ ^ 2 / ξ) * Real.exp (-2 * ξ * t))

/-- Definitional formula for `pitchforkSol`. -/
theorem pitchforkSol_def (ξ x₀ t : ℝ) :
    pitchforkSol ξ x₀ t =
      x₀ / Real.sqrt (x₀ ^ 2 / ξ + (1 - x₀ ^ 2 / ξ) * Real.exp (-2 * ξ * t)) := rfl

/-- At `t = 0`, `pitchforkSol ξ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem pitchforkSol_zero (ξ x₀ : ℝ) : pitchforkSol ξ x₀ 0 = x₀ := by
  rw [pitchforkSol_def, mul_zero, Real.exp_zero, mul_one, add_sub_cancel, Real.sqrt_one, div_one]

/-- When `x₀ = 0`, `pitchforkSol ξ 0 t = 0` for all `t`. -/
@[simp, grind =]
theorem pitchforkSol_zero_init (ξ t : ℝ) : pitchforkSol ξ 0 t = 0 := by simp [pitchforkSol_def]

private lemma pitchforkDenom_pos {ξ x₀ t : ℝ} (hξ : 0 < ξ) (hx₀ : x₀ ≠ 0) (ht : 0 ≤ t) :
    0 < x₀ ^ 2 / ξ + (1 - x₀ ^ 2 / ξ) * Real.exp (-2 * ξ * t) := by
  have he : 0 < Real.exp (-2 * ξ * t) := Real.exp_pos _
  have h1e : 0 ≤ 1 - Real.exp (-2 * ξ * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hfrac : 0 < x₀ ^ 2 / ξ := div_pos (sq_pos_of_ne_zero hx₀) hξ
  rw [show x₀ ^ 2 / ξ + (1 - x₀ ^ 2 / ξ) * Real.exp (-2 * ξ * t) =
    (x₀ ^ 2 / ξ) * (1 - Real.exp (-2 * ξ * t)) + Real.exp (-2 * ξ * t) by ring]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hfrac.le h1e) he

/-- Exact global forward ODE verification for `pitchforkSol`: for `0 < ξ`,
`HasDerivAt (pitchforkSol ξ x₀) (pitchforkRHS ξ (pitchforkSol ξ x₀ t)) t` holds for all `t ≥ 0`. -/
theorem hasDerivAt_pitchforkSol {ξ : ℝ} (hξ : 0 < ξ) (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (pitchforkSol ξ x₀) (pitchforkRHS ξ (pitchforkSol ξ x₀ t)) t := by
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    rw [show pitchforkSol ξ 0 = fun _ ↦ (0 : ℝ) from funext (pitchforkSol_zero_init ξ)]
    dsimp only
    rw [pitchforkRHS_zero_right]
    exact hasDerivAt_const t (0 : ℝ)
  · let D : ℝ → ℝ := fun s ↦ x₀ ^ 2 / ξ + (1 - x₀ ^ 2 / ξ) * Real.exp (-2 * ξ * s)
    have hD_pos : 0 < D t := pitchforkDenom_pos hξ hx₀ ht
    have hD_ne : D t ≠ 0 := hD_pos.ne'
    have hsqrt_ne : Real.sqrt (D t) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    have hD_deriv : HasDerivAt D (-2 * ξ * (1 - x₀ ^ 2 / ξ) * Real.exp (-2 * ξ * t)) t :=
      ((hasDerivAt_const t (x₀ ^ 2 / ξ)).add
        ((((hasDerivAt_id' t).const_mul (-2 * ξ)).exp).const_mul (1 - x₀ ^ 2 / ξ))).congr_deriv
        (by simp; ring)
    have hsol_deriv := ((hD_deriv.sqrt hD_ne).inv hsqrt_ne).const_mul x₀
    have hsol_eq : (fun s : ℝ ↦ x₀ * (Real.sqrt (D s))⁻¹) = pitchforkSol ξ x₀ :=
      funext fun s ↦ by rw [pitchforkSol_def, div_eq_mul_inv]
    change HasDerivAt (fun s : ℝ ↦ x₀ * (Real.sqrt (D s))⁻¹) _ t at hsol_deriv
    rw [hsol_eq] at hsol_deriv
    refine hsol_deriv.congr_deriv ?_
    have hsq : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt hD_pos.le
    have hpow3 : Real.sqrt (D t) ^ 3 = Real.sqrt (D t) * D t := by
      calc Real.sqrt (D t) ^ 3 = Real.sqrt (D t) * Real.sqrt (D t) ^ 2 := by ring
        _ = Real.sqrt (D t) * D t := by rw [hsq]
    have hD_split : (1 - x₀ ^ 2 / ξ) * Real.exp (-2 * ξ * t) = D t - x₀ ^ 2 / ξ := by
      dsimp [D]; ring
    rw [pitchforkRHS_def, pitchforkSol_def, div_pow, hpow3]
    calc x₀ * (-((-2 * ξ * (1 - x₀ ^ 2 / ξ) * Real.exp (-2 * ξ * t)) / (2 * Real.sqrt (D t))) /
          Real.sqrt (D t) ^ 2)
        = x₀ * (ξ * (D t - x₀ ^ 2 / ξ)) / (Real.sqrt (D t) * D t) := by
          rw [← hD_split, hsq]; field_simp [hsqrt_ne]
      _ = ξ * (x₀ / Real.sqrt (D t)) - x₀ ^ 3 / (Real.sqrt (D t) * D t) := by
          field_simp [hξ.ne', hD_ne, hsqrt_ne]

/-- Uniqueness of forward solutions to the pitchfork ODE `x'(t) = ξ x - x^3` via
`ODE.eqOn_Ici_of_contDiffOn_open`: any forward solution `γ` on `[0, ∞)` with `γ 0 = x₀` equals
`pitchforkSol ξ x₀` on `[0, ∞)`. -/
theorem eqOn_pitchforkSol_of_hasDerivWithinAt {ξ : ℝ} (hξ : 0 < ξ) {x₀ : ℝ} {γ : ℝ → ℝ}
    (hγ0 : γ 0 = x₀)
    (hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (pitchforkRHS ξ (γ t)) (Ici 0) t) :
    EqOn γ (pitchforkSol ξ x₀) (Ici 0) := by
  have hv : ContDiffOn ℝ 1 (pitchforkRHS ξ) univ := by
    rw [show pitchforkRHS ξ = fun x : ℝ ↦ ξ * x - x ^ 3 from funext (pitchforkRHS_def ξ)]
    exact ((contDiff_const.mul contDiff_id).sub (contDiff_id.pow 3)).contDiffOn
  exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv
    (fun t ht ↦ ⟨mem_univ _, hγ t ht⟩)
    (fun t ht ↦ ⟨mem_univ _, (hasDerivAt_pitchforkSol hξ x₀ ht).hasDerivWithinAt⟩)
    (by simp [hγ0])

private lemma tendsto_pitchforkDenom {ξ : ℝ} (hξ : 0 < ξ) (x₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ x₀ ^ 2 / ξ + (1 - x₀ ^ 2 / ξ) * Real.exp (-2 * ξ * t))
      atTop (𝓝 (x₀ ^ 2 / ξ)) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * ξ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)

/-- For `0 < ξ` and `0 < x₀`, `pitchforkSol ξ x₀ t → +√ξ` as `t → +∞`. -/
theorem tendsto_pitchforkSol_pos {ξ x₀ : ℝ} (hξ : 0 < ξ) (hx₀ : 0 < x₀) :
    Tendsto (pitchforkSol ξ x₀) atTop (𝓝 (Real.sqrt ξ)) := by
  have hsqrt_pos : 0 < Real.sqrt (x₀ ^ 2 / ξ) :=
    Real.sqrt_pos.mpr (div_pos (sq_pos_of_ne_zero hx₀.ne') hξ)
  have hdiv := (tendsto_const_nhds (x := x₀)).div
    ((Real.continuous_sqrt.continuousAt.tendsto).comp (tendsto_pitchforkDenom hξ x₀)) hsqrt_pos.ne'
  rwa [show x₀ / Real.sqrt (x₀ ^ 2 / ξ) = Real.sqrt ξ by
    rw [Real.sqrt_div (sq_nonneg x₀), Real.sqrt_sq hx₀.le, div_div_eq_mul_div,
      mul_div_cancel_left₀ _ hx₀.ne']] at hdiv

/-- For `0 < ξ` and `x₀ < 0`, `pitchforkSol ξ x₀ t → -√ξ` as `t → +∞`. -/
theorem tendsto_pitchforkSol_neg {ξ x₀ : ℝ} (hξ : 0 < ξ) (hx₀ : x₀ < 0) :
    Tendsto (pitchforkSol ξ x₀) atTop (𝓝 (-Real.sqrt ξ)) := by
  have hpos := (tendsto_pitchforkSol_pos hξ (neg_pos.mpr hx₀)).neg
  rwa [show (fun t : ℝ ↦ -pitchforkSol ξ (-x₀) t) = pitchforkSol ξ x₀ from
    funext fun t ↦ by simp [pitchforkSol_def, neg_div]] at hpos

/-- Initial-data law `10⁻³ × Uniform{-1, 1}` on `ℝ` (`sections/5-experiments.tex`, §5.1.B line 32).
-/
@[expose, nolint defsWithUnderscore]
noncomputable def pitchforkInitMeasure : Measure ℝ :=
  Measure.map (fun s : ℝ ↦ (10 : ℝ) ^ (-3 : ℤ) * s)
    (Measure.uniformOfFinset ({(-1 : ℝ), 1} : Finset ℝ))

/-- Definitional formula for `pitchforkInitMeasure`. -/
theorem pitchforkInitMeasure_def :
    pitchforkInitMeasure =
      Measure.map (fun s : ℝ ↦ (10 : ℝ) ^ (-3 : ℤ) * s)
        (Measure.uniformOfFinset ({(-1 : ℝ), 1} : Finset ℝ)) := rfl

/-- `pitchforkInitMeasure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_pitchforkInitMeasure : IsProbabilityMeasure pitchforkInitMeasure := by
  have hprob : IsProbabilityMeasure (Measure.uniformOfFinset ({(-1 : ℝ), 1} : Finset ℝ)) :=
    InformationTheory.isProbabilityMeasure_uniformOfFinset _ ⟨1, by simp⟩
  rw [pitchforkInitMeasure_def]; infer_instance

private lemma pitchforkInitMeasure_apply_set {A : Set ℝ} (hA : MeasurableSet A)
    [DecidablePred fun s : ℝ ↦ (10 : ℝ) ^ (-3 : ℤ) * s ∈ A] :
    pitchforkInitMeasure.real A =
      ((({(-1 : ℝ), 1} : Finset ℝ).filter fun s ↦ (10 : ℝ) ^ (-3 : ℤ) * s ∈ A).card : ℝ) / 2 := by
  have hm : Measurable (fun s : ℝ ↦ (10 : ℝ) ^ (-3 : ℤ) * s) := measurable_const.mul measurable_id
  have hcard : ({(-1 : ℝ), 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
  rw [measureReal_def, pitchforkInitMeasure_def, Measure.map_apply hm hA,
    Measure.uniformOfFinset_apply, hcard]
  simp only [Set.mem_preimage, ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_ofNat]
  congr 2

/-- For every `0 < ξ`, trajectories initialized under `pitchforkInitMeasure` converge to `+√ξ` and
`-√ξ` on `{x₀ > 0}` and `{x₀ < 0}` respectively. -/
private lemma pitchfork_tendsto_pos_iff {ξ : ℝ} (hξ : 0 < ξ) (x₀ : ℝ) :
    Tendsto (pitchforkSol ξ x₀) atTop (𝓝 (Real.sqrt ξ)) ↔ 0 < x₀ := by
  have hsqrt_pos : 0 < Real.sqrt ξ := Real.sqrt_pos.mpr hξ
  refine ⟨fun hlim ↦ ?_, fun hx₀ ↦ tendsto_pitchforkSol_pos hξ hx₀⟩
  rcases lt_trichotomy x₀ 0 with hxlt | rfl | hxgt
  · have h := tendsto_nhds_unique hlim (tendsto_pitchforkSol_neg hξ hxlt); linarith
  · have hfun : pitchforkSol ξ 0 = fun _ ↦ (0 : ℝ) := funext (pitchforkSol_zero_init ξ)
    rw [hfun] at hlim
    have h := tendsto_nhds_unique hlim tendsto_const_nhds; linarith
  · exact hxgt

private lemma pitchfork_tendsto_neg_iff {ξ : ℝ} (hξ : 0 < ξ) (x₀ : ℝ) :
    Tendsto (pitchforkSol ξ x₀) atTop (𝓝 (-Real.sqrt ξ)) ↔ x₀ < 0 := by
  have hsqrt_pos : 0 < Real.sqrt ξ := Real.sqrt_pos.mpr hξ
  refine ⟨fun hlim ↦ ?_, fun hx₀ ↦ tendsto_pitchforkSol_neg hξ hx₀⟩
  rcases lt_trichotomy x₀ 0 with hxlt | rfl | hxgt
  · exact hxlt
  · have hfun : pitchforkSol ξ 0 = fun _ ↦ (0 : ℝ) := funext (pitchforkSol_zero_init ξ)
    rw [hfun] at hlim
    have h := tendsto_nhds_unique hlim tendsto_const_nhds; linarith
  · have h := tendsto_nhds_unique hlim (tendsto_pitchforkSol_pos hξ hxgt); linarith

/-- For every `0 < ξ`, trajectories initialized under `pitchforkInitMeasure` converge to the upper
branch `+√ξ` with probability `1 / 2`. -/
theorem pitchforkInitMeasure_tendsto_pos {ξ : ℝ} (hξ : 0 < ξ) :
    pitchforkInitMeasure.real {x₀ | Tendsto (pitchforkSol ξ x₀) atTop (𝓝 (Real.sqrt ξ))} =
      1 / 2 := by
  have hset : {x₀ : ℝ | Tendsto (pitchforkSol ξ x₀) atTop (𝓝 (Real.sqrt ξ))} = Set.Ioi 0 :=
    Set.ext fun x₀ ↦ pitchfork_tendsto_pos_iff hξ x₀
  rw [hset, pitchforkInitMeasure_apply_set measurableSet_Ioi]
  have hfilt : (({(-1 : ℝ), 1} : Finset ℝ).filter fun s ↦ (10 : ℝ) ^ (-3 : ℤ) * s ∈ Set.Ioi 0) =
      {1} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_Ioi]
    exact ⟨fun ⟨hs, hpos⟩ ↦ hs.elim (fun h ↦ by subst h; norm_num at hpos) id,
      fun h ↦ ⟨Or.inr h, by subst h; norm_num⟩⟩
  rw [hfilt, Finset.card_singleton]; norm_num

/-- For every `0 < ξ`, trajectories initialized under `pitchforkInitMeasure` converge to the lower
branch `-√ξ` with probability `1 / 2`. -/
theorem pitchforkInitMeasure_tendsto_neg {ξ : ℝ} (hξ : 0 < ξ) :
    pitchforkInitMeasure.real {x₀ | Tendsto (pitchforkSol ξ x₀) atTop (𝓝 (-Real.sqrt ξ))} =
      1 / 2 := by
  have hset : {x₀ : ℝ | Tendsto (pitchforkSol ξ x₀) atTop (𝓝 (-Real.sqrt ξ))} = Set.Iio 0 :=
    Set.ext fun x₀ ↦ pitchfork_tendsto_neg_iff hξ x₀
  rw [hset, pitchforkInitMeasure_apply_set measurableSet_Iio]
  have hfilt : (({(-1 : ℝ), 1} : Finset ℝ).filter fun s ↦ (10 : ℝ) ^ (-3 : ℤ) * s ∈ Set.Iio 0) =
      {-1} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_Iio]
    exact ⟨fun ⟨hs, hneg⟩ ↦ hs.elim id (fun h ↦ by subst h; norm_num at hneg),
      fun h ↦ ⟨Or.inl h, by subst h; norm_num⟩⟩
  rw [hfilt, Finset.card_singleton]; norm_num

end PitchforkBenchmark

section LotkaVolterraBenchmark

open PaperLib

/-- Predator–prey Lotka–Volterra vector field with logistic prey carrying capacity. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lotkaVolterraRHS (α K β γ : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![α * u 0 * (1 - u 0 / K) - β * u 0 * u 1, β * u 0 * u 1 - γ * u 1]

/-- Definitional formula for `lotkaVolterraRHS`. -/
theorem lotkaVolterraRHS_def (α K β γ : ℝ) (u : Fin 2 → ℝ) :
    lotkaVolterraRHS α K β γ u =
      ![α * u 0 * (1 - u 0 / K) - β * u 0 * u 1, β * u 0 * u 1 - γ * u 1] := rfl

/-- Canonical `Dynamics.lotkaVolterraField` bridge for `lotkaVolterraRHS`. -/
theorem lotkaVolterraRHS_eq_field (α K β γ : ℝ) (u : Fin 2 → ℝ) :
    lotkaVolterraRHS α K β γ u =
      Dynamics.lotkaVolterraField ![α, -γ] ![![-α / K, -β], ![β, 0]] u := by
  change lotkaVolterraRHS α K β γ u =
    Dynamics.lotkaVolterraField ![α, -γ] (Matrix.of ![![-α / K, -β], ![β, 0]]) u
  rw [Dynamics.lotkaVolterraField_def]
  ext i
  fin_cases i <;>
    simp [lotkaVolterraRHS_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring_nf

/-- Equivalence between `lotkaVolterraRHS` solutions on `[0, ∞)` and the canonical
`ODE.IsLogisticLotkaVolterraSol` predicate (`PaperLib.Analysis.ODE.LotkaVolterra.Logistic`). -/
theorem isLogisticLotkaVolterraSol_iff_lotkaVolterraRHS {α K β γ : ℝ} (x y : ℝ → ℝ) :
    (∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ ![x s, y s]) (lotkaVolterraRHS α K β γ ![x t, y t]) t) ↔
      ODE.IsLogisticLotkaVolterraSol α K β γ β x y := by
  rw [ODE.isLogisticLotkaVolterraSol_iff]
  refine forall₂_congr fun t _ ↦ ?_
  have hpi :
      HasDerivAt (fun s ↦ ![x s, y s]) (lotkaVolterraRHS α K β γ ![x t, y t]) t ↔
        HasDerivAt x (lotkaVolterraRHS α K β γ ![x t, y t] 0) t ∧
        HasDerivAt y (lotkaVolterraRHS α K β γ ![x t, y t] 1) t := by
    rw [hasDerivAt_iff_hasFDerivAt,
      show (fun s ↦ ![x s, y s]) = fun s i ↦ (![x, y] : Fin 2 → ℝ → ℝ) i s from
        funext fun s ↦ funext fun i ↦ by fin_cases i <;> rfl]
    have hclm :
        ContinuousLinearMap.toSpanSingleton ℝ (lotkaVolterraRHS α K β γ ![x t, y t]) =
          ContinuousLinearMap.pi fun i : Fin 2 ↦
            ContinuousLinearMap.toSpanSingleton ℝ (lotkaVolterraRHS α K β γ ![x t, y t] i) := by
      ext v; simp
    rw [hclm, hasFDerivAt_pi, Fin.forall_fin_two]
    simp_rw [← hasDerivAt_iff_hasFDerivAt]
    rfl
  rw [hpi]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lotkaVolterraRHS_def]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0.congr_deriv (by ring), h1.congr_deriv (by ring)⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0.congr_deriv (by ring), h1.congr_deriv (by ring)⟩

/-- Extinction state `(0, 0)` is an equilibrium of `lotkaVolterraRHS`. -/
@[simp, grind =]
theorem lotkaVolterraRHS_zero (α K β γ : ℝ) : lotkaVolterraRHS α K β γ 0 = 0 :=
  funext (Fin.forall_fin_two.mpr ⟨by simp [lotkaVolterraRHS_def], by simp [lotkaVolterraRHS_def]⟩)

/-- Interior predator–prey coexistence equilibrium `(γ / β, (α / β) * (1 - γ / (β * K)))` of
`lotkaVolterraRHS` for `K ≠ 0` and `β ≠ 0`. -/
theorem lotkaVolterraRHS_coexistence_eq_zero {α K β γ : ℝ} (hK : K ≠ 0) (hβ : β ≠ 0) :
    lotkaVolterraRHS α K β γ ![γ / β, (α / β) * (1 - γ / (β * K))] = 0 := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [lotkaVolterraRHS_def, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    field_simp [hK, hβ]; ring
  · simp only [lotkaVolterraRHS_def, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    field_simp [hβ]; ring

/-- Two-mode parameter branches `(α, K, β, γ) : Fin 4 → ℝ` of the stochastic Lotka–Volterra
mixture. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lotkaModeParams (ξ : Fin 2 → ℝ) (k : Fin 2) : Fin 4 → ℝ :=
  if k = 0 then ![1 / 2, 5, 2 + (1 / 2) * (ξ 0 + ξ 1), 1]
  else ![1 / 2, 10, (1 / 4) * (ξ 0 + ξ 1), 1]

/-- Definitional formula for `lotkaModeParams`. -/
theorem lotkaModeParams_def (ξ : Fin 2 → ℝ) (k : Fin 2) :
    lotkaModeParams ξ k =
      if k = 0 then ![1 / 2, 5, 2 + (1 / 2) * (ξ 0 + ξ 1), 1]
      else ![1 / 2, 10, (1 / 4) * (ξ 0 + ξ 1), 1] := rfl

/-- Mode `0` evaluation of `lotkaModeParams`. -/
@[simp, grind =]
theorem lotkaModeParams_zero (ξ : Fin 2 → ℝ) :
    lotkaModeParams ξ 0 = ![1 / 2, 5, 2 + (1 / 2) * (ξ 0 + ξ 1), 1] := rfl

/-- Mode `1` evaluation of `lotkaModeParams`. -/
@[simp, grind =]
theorem lotkaModeParams_one (ξ : Fin 2 → ℝ) :
    lotkaModeParams ξ 1 = ![1 / 2, 10, (1 / 4) * (ξ 0 + ξ 1), 1] := rfl

/-- Distinctness of the two Lotka–Volterra parameter mode branches for every `ξ : Fin 2 → ℝ`
(since carrying capacities `K₀ = 5 ≠ 10 = K₁`). -/
theorem lotkaModeParams_zero_ne_one (ξ : Fin 2 → ℝ) :
    lotkaModeParams ξ 0 ≠ lotkaModeParams ξ 1 := by
  intro heq
  have h1 := congrFun heq 1
  norm_num [lotkaModeParams_zero, lotkaModeParams_one] at h1

/-- Affine hyperplane score `(10 / √2) * (ξ₀ + ξ₁) - (5√2 - 1/2)` on `ξ : Fin 2 → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lotkaHyperplaneScore (ξ : Fin 2 → ℝ) : ℝ :=
  (10 / Real.sqrt 2) * (ξ 0 + ξ 1) - (5 * Real.sqrt 2 - 1 / 2)

/-- Definitional formula for `lotkaHyperplaneScore`. -/
theorem lotkaHyperplaneScore_def (ξ : Fin 2 → ℝ) :
    lotkaHyperplaneScore ξ =
      (10 / Real.sqrt 2) * (ξ 0 + ξ 1) - (5 * Real.sqrt 2 - 1 / 2) := rfl

/-- Simplified centered form `5 * √2 * (ξ₀ + ξ₁ - 1) + 1 / 2` of `lotkaHyperplaneScore`. -/
theorem lotkaHyperplaneScore_eq (ξ : Fin 2 → ℝ) :
    lotkaHyperplaneScore ξ = 5 * Real.sqrt 2 * (ξ 0 + ξ 1 - 1) + 1 / 2 := by
  have h10 : 10 / Real.sqrt 2 = 5 * Real.sqrt 2 := by
    rw [div_eq_iff (Real.sqrt_ne_zero'.mpr two_pos), mul_assoc, Real.mul_self_sqrt zero_le_two]
    norm_num
  rw [lotkaHyperplaneScore_def, h10]; ring

/-- Literal rational expression `1 / (1 + lotkaHyperplaneScore ξ)` printed without the logistic
exponential. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lotkaPrintedPhi (ξ : Fin 2 → ℝ) : ℝ :=
  1 / (1 + lotkaHyperplaneScore ξ)

/-- Definitional formula for `lotkaPrintedPhi`. -/
theorem lotkaPrintedPhi_def (ξ : Fin 2 → ℝ) :
    lotkaPrintedPhi ξ = 1 / (1 + lotkaHyperplaneScore ξ) := rfl

private lemma one_lt_sqrt_two_and_lt_two : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  · calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
      _ = 2 := Real.sqrt_sq zero_le_two

/-- Counterexample on `[0, 1] × [0, 1]` showing that `lotkaPrintedPhi` is negative at `(0, 0)`,
strictly exceeds `1` at `(9/20, 9/20)`, has a vanishing denominator inside `[0, 1]²`, and fails to
generate simplex weights. -/
theorem lotkaPrintedPhi_not_unitInterval_on_unitSquare :
    ((∀ i : Fin 2, (![(0 : ℝ), 0] : Fin 2 → ℝ) i ∈ Set.Icc (0 : ℝ) 1) ∧
        lotkaPrintedPhi ![0, 0] < 0 ∧
        ¬ IsSimplexWeights ![lotkaPrintedPhi ![0, 0], 1 - lotkaPrintedPhi ![0, 0]]) ∧
      ((∀ i : Fin 2, (![(9 / 20 : ℝ), 9 / 20] : Fin 2 → ℝ) i ∈ Set.Icc (0 : ℝ) 1) ∧
        1 < lotkaPrintedPhi ![9 / 20, 9 / 20] ∧
        ¬ IsSimplexWeights
          ![lotkaPrintedPhi ![9 / 20, 9 / 20], 1 - lotkaPrintedPhi ![9 / 20, 9 / 20]]) ∧
      ∃ ξ : Fin 2 → ℝ, (∀ i : Fin 2, ξ i ∈ Set.Icc (0 : ℝ) 1) ∧
        1 + lotkaHyperplaneScore ξ = 0 := by
  obtain ⟨hgt1, hlt2⟩ := one_lt_sqrt_two_and_lt_two
  have hneg0 : lotkaPrintedPhi ![0, 0] < 0 := by
    rw [lotkaPrintedPhi_def, lotkaHyperplaneScore_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact div_neg_of_pos_of_neg zero_lt_one (by linarith)
  have hgt920 : 1 < lotkaPrintedPhi ![9 / 20, 9 / 20] := by
    rw [lotkaPrintedPhi_def, lotkaHyperplaneScore_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (one_lt_div (by linarith)).mpr (by linarith)
  refine ⟨⟨Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, hneg0, fun hS ↦ ?_⟩,
    ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, hgt920, fun hS ↦ ?_⟩, ?_⟩
  · have h0 := (isSimplexWeights_iff.mp hS).1 0
    simp only [Matrix.cons_val_zero] at h0; linarith
  · have h1 := (isSimplexWeights_iff.mp hS).1 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1; linarith
  · let t : ℝ := (1 - 3 / (10 * Real.sqrt 2)) / 2
    have hsqrt_pos : 0 < Real.sqrt 2 := zero_lt_one.trans hgt1
    have hfrac_pos : 0 < 3 / (10 * Real.sqrt 2) := by positivity
    have hfrac_lt : 3 / (10 * Real.sqrt 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    refine ⟨![t, t], Fin.forall_fin_two.mpr ⟨⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩,
      ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩⟩, ?_⟩
    rw [lotkaHyperplaneScore_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [t]; field_simp [hsqrt_pos.ne']; ring

/-- Smooth logistic sigmoid mixture weight `1 / (1 + exp(-lotkaHyperplaneScore ξ))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lotkaLogisticPhi (ξ : Fin 2 → ℝ) : ℝ :=
  1 / (1 + Real.exp (-lotkaHyperplaneScore ξ))

/-- Definitional formula for `lotkaLogisticPhi`. -/
theorem lotkaLogisticPhi_def (ξ : Fin 2 → ℝ) :
    lotkaLogisticPhi ξ = 1 / (1 + Real.exp (-lotkaHyperplaneScore ξ)) := rfl

/-- For every `ξ : Fin 2 → ℝ`, `lotkaLogisticPhi ξ` lies strictly in `(0, 1)`. -/
theorem lotkaLogisticPhi_mem_Ioo (ξ : Fin 2 → ℝ) :
    0 < lotkaLogisticPhi ξ ∧ lotkaLogisticPhi ξ < 1 := by
  rw [lotkaLogisticPhi_def]
  have hexp : 0 < Real.exp (-lotkaHyperplaneScore ξ) := Real.exp_pos _
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Complementary logistic identity: `1 - lotkaLogisticPhi ξ` equals
`1 / (1 + exp(lotkaHyperplaneScore ξ))`. -/
theorem one_sub_lotkaLogisticPhi (ξ : Fin 2 → ℝ) :
    1 - lotkaLogisticPhi ξ = 1 / (1 + Real.exp (lotkaHyperplaneScore ξ)) := by
  rw [lotkaLogisticPhi_def, Real.exp_neg]
  have hexp_ne : Real.exp (lotkaHyperplaneScore ξ) ≠ 0 := Real.exp_ne_zero _
  have hd1 : 1 + (Real.exp (lotkaHyperplaneScore ξ))⁻¹ ≠ 0 := by
    linarith [inv_pos.mpr (Real.exp_pos (lotkaHyperplaneScore ξ))]
  have hd2 : 1 + Real.exp (lotkaHyperplaneScore ξ) ≠ 0 := by
    linarith [Real.exp_pos (lotkaHyperplaneScore ξ)]
  field_simp [hexp_ne, hd1, hd2]; ring

/-- `![lotkaLogisticPhi ξ, 1 - lotkaLogisticPhi ξ]` is a valid probability simplex weight vector. -/
theorem isSimplexWeights_lotkaLogistic (ξ : Fin 2 → ℝ) :
    IsSimplexWeights ![lotkaLogisticPhi ξ, 1 - lotkaLogisticPhi ξ] := by
  obtain ⟨hpos, hlt1⟩ := lotkaLogisticPhi_mem_Ioo ξ
  exact isSimplexWeights_binary ⟨lotkaLogisticPhi ξ, hpos.le, hlt1.le⟩

/-- On `lotkaHyperplaneScore ξ = 0`, `lotkaLogisticPhi ξ = 1 / 2`. -/
theorem lotkaLogisticPhi_eq_half_of_score_zero {ξ : Fin 2 → ℝ}
    (h0 : lotkaHyperplaneScore ξ = 0) : lotkaLogisticPhi ξ = 1 / 2 := by
  rw [lotkaLogisticPhi_def, h0, neg_zero, Real.exp_zero]; norm_num

/-- Strict monotonicity of `lotkaLogisticPhi` along the normal coordinate sum `ξ₀ + ξ₁`. -/
theorem lotkaLogisticPhi_lt_of_sum_lt {ξ₁ ξ₂ : Fin 2 → ℝ}
    (hsum : ξ₁ 0 + ξ₁ 1 < ξ₂ 0 + ξ₂ 1) :
    lotkaLogisticPhi ξ₁ < lotkaLogisticPhi ξ₂ := by
  rw [lotkaLogisticPhi_def, lotkaLogisticPhi_def]
  have hsqrt : 0 < 5 * Real.sqrt 2 := by positivity
  have hscore : lotkaHyperplaneScore ξ₁ < lotkaHyperplaneScore ξ₂ := by
    rw [lotkaHyperplaneScore_eq, lotkaHyperplaneScore_eq]; nlinarith
  have hexp : Real.exp (-lotkaHyperplaneScore ξ₂) < Real.exp (-lotkaHyperplaneScore ξ₁) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hscore)
  have hd2 : 0 < 1 + Real.exp (-lotkaHyperplaneScore ξ₂) := by
    linarith [Real.exp_pos (-lotkaHyperplaneScore ξ₂)]
  exact one_div_lt_one_div_of_lt hd2 (by linarith)

/-- Combining `lotkaLogisticPhi` with any two unit-mass `μ`-integrable component densities yields a
`μ`-integrable conditional mixture density integrating to `1`. -/
theorem integral_condMixtureDensity_lotkaLogistic_eq_one {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {f : Fin 2 → (Fin 2 → ℝ) → E → ℝ} (ξ : Fin 2 → ℝ)
    (hf_int : ∀ k, Integrable (f k ξ) μ) (hf_one : ∀ k, (∫ v, f k ξ v ∂μ) = 1) :
    Integrable
        (condMixtureDensity (fun z ↦ ![lotkaLogisticPhi z, 1 - lotkaLogisticPhi z]) f ξ) μ ∧
      (∫ v,
        condMixtureDensity (fun z ↦ ![lotkaLogisticPhi z, 1 - lotkaLogisticPhi z]) f ξ v ∂μ) = 1 :=
  integral_condMixtureDensity_eq_one (isSimplexWeights_lotkaLogistic ξ) hf_int hf_one

/-- Predicate asserting global existence, strict positivity, and uniqueness of the forward
solution to `lotkaVolterraRHS (p 0) (p 1) (p 2) (p 3)` starting from `(1 / 2, 1 / 2)`. -/
@[expose, nolint defsWithUnderscore]
def HasUniqueLotkaGlobalPos (p : Fin 4 → ℝ) : Prop :=
  ∃ x y : ℝ → ℝ, x 0 = 1 / 2 ∧ y 0 = 1 / 2 ∧
    (∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ ![x s, y s])
        (lotkaVolterraRHS (p 0) (p 1) (p 2) (p 3) ![x t, y t]) t) ∧
    (∀ t ≥ (0 : ℝ), 0 < x t ∧ 0 < y t) ∧
    (∀ x' y' : ℝ → ℝ, x' 0 = 1 / 2 → y' 0 = 1 / 2 →
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun s ↦ ![x' s, y' s])
          (lotkaVolterraRHS (p 0) (p 1) (p 2) (p 3) ![x' t, y' t]) t) →
      EqOn x' x (Ici 0) ∧ EqOn y' y (Ici 0))

/-- Defining equality for `HasUniqueLotkaGlobalPos`. -/
theorem hasUniqueLotkaGlobalPos_def (p : Fin 4 → ℝ) :
    HasUniqueLotkaGlobalPos p =
      (∃ x y : ℝ → ℝ, x 0 = 1 / 2 ∧ y 0 = 1 / 2 ∧
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivAt (fun s ↦ ![x s, y s])
            (lotkaVolterraRHS (p 0) (p 1) (p 2) (p 3) ![x t, y t]) t) ∧
        (∀ t ≥ (0 : ℝ), 0 < x t ∧ 0 < y t) ∧
        (∀ x' y' : ℝ → ℝ, x' 0 = 1 / 2 → y' 0 = 1 / 2 →
          (∀ t ∈ Ici (0 : ℝ),
            HasDerivAt (fun s ↦ ![x' s, y' s])
              (lotkaVolterraRHS (p 0) (p 1) (p 2) (p 3) ![x' t, y' t]) t) →
          EqOn x' x (Ici 0) ∧ EqOn y' y (Ici 0))) := rfl

private lemma hasUniqueLotkaGlobalPos_of_params {p : Fin 4 → ℝ}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hp2 : 0 < p 2) (hp3 : 0 < p 3) :
    HasUniqueLotkaGlobalPos p := by
  obtain ⟨x, y, hx0, hy0, hsol⟩ := ODE.exists_isLogisticLotkaVolterraSol
    (α := p 0) (K := p 1) (β := p 2) (δ := p 3) (γ := p 2) (x₀ := 1 / 2) (y₀ := 1 / 2)
    hp0 hp1 hp2 hp3 hp2 (by norm_num) (by norm_num)
  have hpos := ODE.pos_of_isLogisticLotkaVolterraSol hsol (by linarith [hx0]) (by linarith [hy0])
  refine ⟨x, y, hx0, hy0, (isLogisticLotkaVolterraSol_iff_lotkaVolterraRHS x y).mpr hsol, hpos,
    fun x' y' hx'0 hy'0 hsol' ↦ ?_⟩
  exact ODE.eqOn_of_isLogisticLotkaVolterraSol
    ((isLogisticLotkaVolterraSol_iff_lotkaVolterraRHS x' y').mp hsol') hsol
    (hx'0.trans hx0.symm) (hy'0.trans hy0.symm)

private lemma hasUniqueLotkaGlobalConv_of_params {p : Fin 4 → ℝ}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hp2 : 0 < p 2) (hp3 : 0 < p 3) (hcoex : p 3 < p 2 * p 1) :
    HasUniqueLotkaGlobalPos p ∧
      ∀ x y : ℝ → ℝ, x 0 = 1 / 2 → y 0 = 1 / 2 →
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivAt (fun s ↦ ![x s, y s])
            (lotkaVolterraRHS (p 0) (p 1) (p 2) (p 3) ![x t, y t]) t) →
        Tendsto (fun t ↦ (x t, y t)) atTop
          (𝓝 (ODE.logisticLotkaVolterraEquil (p 0) (p 1) (p 2) (p 3) (p 2))) := by
  have hpos := hasUniqueLotkaGlobalPos_of_params hp0 hp1 hp2 hp3
  refine ⟨hpos, fun x y hx0 hy0 hsol_rhs ↦ ?_⟩
  have hsol := (isLogisticLotkaVolterraSol_iff_lotkaVolterraRHS x y).mp hsol_rhs
  obtain ⟨hx_lim, hy_lim⟩ := ODE.tendsto_equil_of_isLogisticLotkaVolterraSol
    hp0 hp1 hp2 hp3 hp2 hcoex hsol (by linarith [hx0]) (by linarith [hy0])
  exact hx_lim.prodMk_nhds hy_lim

/-- Global positive ODE well-posedness and convergence to the unique coexistence equilibrium
`ODE.logisticLotkaVolterraEquil` for branch `0` of `lotkaModeParams` (`α = 1/2, K = 5,
β = 2 + (1/2)*(ξ₀ + ξ₁), γ = 1`) from initial condition `(1/2, 1/2)`, valid uniformly for all
`ξ ∈ [0, 1]²`. -/
theorem existsUnique_lotkaMode0_global_conv {ξ : Fin 2 → ℝ} (hξ₀ : 0 ≤ ξ 0) (hξ₁ : 0 ≤ ξ 1) :
    let p := lotkaModeParams ξ 0
    HasUniqueLotkaGlobalPos p ∧
      ∀ x y : ℝ → ℝ, x 0 = 1 / 2 → y 0 = 1 / 2 →
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivAt (fun s ↦ ![x s, y s])
            (lotkaVolterraRHS (p 0) (p 1) (p 2) (p 3) ![x t, y t]) t) →
        Tendsto (fun t ↦ (x t, y t)) atTop
          (𝓝 (ODE.logisticLotkaVolterraEquil (p 0) (p 1) (p 2) (p 3) (p 2))) := by
  intro p
  have hp2 : p 2 = 2 + (1 / 2) * (ξ 0 + ξ 1) := by simp [p]
  have hp1 : p 1 = 5 := by simp [p]
  have hp3 : p 3 = 1 := by simp [p]
  exact hasUniqueLotkaGlobalConv_of_params
    (by simp [p]) (by simp [p]) (by rw [hp2]; linarith)
    (by simp [p]) (by rw [hp3, hp2, hp1]; linarith)

/-- Global positive ODE well-posedness and convergence to `ODE.logisticLotkaVolterraEquil` for
branch `1` of `lotkaModeParams` (`α = 1/2, K = 10, β = (1/4)*(ξ₀ + ξ₁), γ = 1`) from initial
condition `(1/2, 1/2)` whenever `2/5 < ξ₀ + ξ₁` (coexistence threshold `γ < β * K`). -/
theorem existsUnique_lotkaMode1_global_conv {ξ : Fin 2 → ℝ} (hξ_coex : (2 / 5 : ℝ) < ξ 0 + ξ 1) :
    let p := lotkaModeParams ξ 1
    HasUniqueLotkaGlobalPos p ∧
      ∀ x y : ℝ → ℝ, x 0 = 1 / 2 → y 0 = 1 / 2 →
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivAt (fun s ↦ ![x s, y s])
            (lotkaVolterraRHS (p 0) (p 1) (p 2) (p 3) ![x t, y t]) t) →
        Tendsto (fun t ↦ (x t, y t)) atTop
          (𝓝 (ODE.logisticLotkaVolterraEquil (p 0) (p 1) (p 2) (p 3) (p 2))) := by
  intro p
  have hp2 : p 2 = (1 / 4) * (ξ 0 + ξ 1) := by simp [p]
  have hp1 : p 1 = 10 := by simp [p]
  have hp3 : p 3 = 1 := by simp [p]
  exact hasUniqueLotkaGlobalConv_of_params
    (by simp [p]) (by simp [p]) (by rw [hp2]; linarith)
    (by simp [p]) (by rw [hp3, hp2, hp1]; linarith)

/-- Global forward existence, uniqueness, and strict positivity on `[0, ∞)` for branch `1` of
`lotkaModeParams` across the entire positive-interaction locus `0 < ξ₀ + ξ₁` (including the
sub-threshold regime `0 < ξ₀ + ξ₁ ≤ 2/5` where `β * K ≤ γ`). -/
theorem existsUnique_lotkaMode1_global_pos {ξ : Fin 2 → ℝ} (hξ_pos : 0 < ξ 0 + ξ 1) :
    HasUniqueLotkaGlobalPos (lotkaModeParams ξ 1) := by
  have hp2 : (lotkaModeParams ξ 1) 2 = (1 / 4) * (ξ 0 + ξ 1) := by simp
  exact hasUniqueLotkaGlobalPos_of_params
    (by simp) (by simp) (by rw [hp2]; linarith) (by simp)

/-- Discrete two-mode mixture probability measure on parameter space `(α, K, β, γ) : Fin 4 → ℝ`
(`sections/5-experiments.tex`, §5.1.C, Eq. (33)) using the smooth logistic weight
`lotkaLogisticPhi ξ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lotkaMixtureMeasure (ξ : Fin 2 → ℝ) : Measure (Fin 4 → ℝ) :=
  Measure.map (lotkaModeParams ξ) (simplexFinMeasure (isSimplexWeights_lotkaLogistic ξ))

/-- Definitional formula for `lotkaMixtureMeasure`. -/
theorem lotkaMixtureMeasure_def (ξ : Fin 2 → ℝ) :
    lotkaMixtureMeasure ξ =
      Measure.map (lotkaModeParams ξ) (simplexFinMeasure (isSimplexWeights_lotkaLogistic ξ)) := rfl

/-- `lotkaMixtureMeasure ξ` is a probability measure on `Fin 4 → ℝ` for every `ξ : Fin 2 → ℝ`. -/
instance isProbabilityMeasure_lotkaMixtureMeasure (ξ : Fin 2 → ℝ) :
    IsProbabilityMeasure (lotkaMixtureMeasure ξ) := by
  rw [lotkaMixtureMeasure_def]
  infer_instance

private lemma preimage_lotkaModeParams_zero (ξ : Fin 2 → ℝ) :
    lotkaModeParams ξ ⁻¹' {lotkaModeParams ξ 0} = {0} := by
  ext k
  fin_cases k
  · simp
  · simp

private lemma preimage_lotkaModeParams_one (ξ : Fin 2 → ℝ) :
    lotkaModeParams ξ ⁻¹' {lotkaModeParams ξ 1} = {1} := by
  ext k
  fin_cases k
  · simp
  · simp

/-- Mode `0` probability under `lotkaMixtureMeasure ξ` equals `lotkaLogisticPhi ξ`. -/
theorem lotkaMixtureMeasure_apply_mode_zero (ξ : Fin 2 → ℝ) :
    (lotkaMixtureMeasure ξ).real {lotkaModeParams ξ 0} = lotkaLogisticPhi ξ := by
  rw [measureReal_def, lotkaMixtureMeasure_def,
    Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton _),
    preimage_lotkaModeParams_zero, simplexFinMeasure_def,
    PMF.toMeasure_apply_singleton _ 0 (MeasurableSet.singleton 0), PMF.ofFintype_apply]
  simp [(lotkaLogisticPhi_mem_Ioo ξ).1.le]

/-- Mode `1` probability under `lotkaMixtureMeasure ξ` equals `1 - lotkaLogisticPhi ξ`. -/
theorem lotkaMixtureMeasure_apply_mode_one (ξ : Fin 2 → ℝ) :
    (lotkaMixtureMeasure ξ).real {lotkaModeParams ξ 1} = 1 - lotkaLogisticPhi ξ := by
  rw [measureReal_def, lotkaMixtureMeasure_def,
    Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton _),
    preimage_lotkaModeParams_one, simplexFinMeasure_def,
    PMF.toMeasure_apply_singleton _ 1 (MeasurableSet.singleton 1), PMF.ofFintype_apply]
  simp [sub_nonneg.mpr (lotkaLogisticPhi_mem_Ioo ξ).2.le]

end LotkaVolterraBenchmark

end Papers.arxiv_2509_12243

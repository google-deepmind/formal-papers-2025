module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungwoo Jeong, Alex Townsend, Christopher
   Wang, "Convergence of pivoted Cholesky for Lipschitz kernels", arXiv:2509.13582 (v3),
   https://arxiv.org/abs/2509.13582. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2509_13582.CompletePivoting

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic Fill-Distance Convergence for Pivoted Cholesky on Smooth Kernels

Formalization of Section 5 of Jeong, Townsend, and Wang
(`arXiv:2509.13582v3`):

1. **Coordinate partial derivatives and smooth diagonal kernel regularity (`partialCoord`,
   `partialFirst`, `partialSecond`, `IsSmoothDiagonalKernel`, `main.tex:431-450`)**:
   coordinate partial derivatives along `EuclideanSpace.single j 1`, first- and second-argument
   partials of bivariate kernels, differentiability on $\Omega \times \Omega$, and Lipschitz
   regularity of diagonal partial derivatives.
2. **Single-step linear gradient bound (`partialCoord_choleskyResidual_one_diag_abs_le`)**:
after one Cholesky step at pivot $z_0 \in \Omega$,
   $$|\partial_j D_1(x)| \le \left(4L + \frac{2L_0^2}{K(z_0, z_0)}\right)\mathrm{dist}(x, z_0).$$
3. **Multi-step quadratic diagonal control (`choleskyResidual_diag_le_quadratic_dist`,
   `choleskyResidual_diag_le_quadratic_infDist`)**:
   $$0 \le R_n(x, x) \le \sqrt{d}\left(2L + \frac{L_0^2}{K_{\min}}\right)
     \mathrm{infDist}(x, Z_n)^2.$$
4. **Quadratic fill-distance bound and $\mathcal{O}(n^{-2/d})$ convergence rates
   (`choleskyResidual_diag_le_quadratic_fillDistance`, `residualSupNorm_le_quadratic_fillDistance`,
   `unitCube_grid_residualSupNorm_quadratic_le`,
   `residualSupNorm_le_quadratic_of_completePivoting`,
   `residualSupNorm_isBigO_quadratic_completePivoting`)**:
   uniform tensor-grid and complete-pivoting rates of order $\mathcal{O}(n^{-2/d})$.
5. **Gaussian kernel SPD and quadratic lower-bound sharpness (`gaussianKernel1D`,
   `gaussianKernel1D_eq_gaussianKernel`, `isStrictlyPosDefKernel_gaussianKernel1D`,
   `gaussianKernel1D_choleskyResidual_one_diag`,
   `gaussianKernel1D_choleskyResidual_one_diag_bounds`,
   `gaussianKernel1D_choleskyResidual_one_diag_lower`, `main.tex:567-585`)**:
   identification with `RadialBasis.gaussianKernel`, strict positive definiteness, and explicit
   one-step diagonal expansion showing $R_1(x, x) = \Theta(|x - z|^2)$ even for $C^\infty$ kernels.

## Source correspondence

`main.tex` (`arXiv:2509.13582v3`), Section 5:
* Coordinate partial derivatives (`main.tex:431`): `partialCoord`, `partialFirst`, `partialSecond`.
* Lemma 5.1: `IsSmoothDiagonalKernel`,
  `partialCoord_choleskyResidual_one_diag_abs_le`.
* Lemma 5.2: `choleskyResidual_diag_le_quadratic_dist`,
  `choleskyResidual_diag_le_quadratic_infDist`.
* Theorem 5.3 & $\mathcal{O}(n^{-2/d})$ rates:
  `choleskyResidual_diag_le_quadratic_fillDistance`, `residualSupNorm_le_quadratic_fillDistance`,
  `unitCube_grid_residualSupNorm_quadratic_le`,
  `residualSupNorm_le_quadratic_of_completePivoting`,
  `residualSupNorm_isBigO_quadratic_completePivoting`.
* Gaussian sharpness example (`main.tex:567-585`): `gaussianKernel1D`,
  `gaussianKernel1D_eq_gaussianKernel`, `isStrictlyPosDefKernel_gaussianKernel1D`,
  `gaussianKernel1D_choleskyResidual_one_diag`,
  `gaussianKernel1D_choleskyResidual_one_diag_bounds`,
  `gaussianKernel1D_choleskyResidual_one_diag_lower`.

## Formalization notes

* In Lemma 5.2 (`\label{lem:boundedregiondiff2}`, `main.tex:491-498`) and Theorem 5.3
  (`\label{thm:filldistance-squared}`, `main.tex:523-529`), the proof integrates along the line
  segment $\gamma(t) = z_i + t(x - z_i)$, which requires $\Omega$ to be convex (with nonempty
  interior for interior approximation of the coordinate partial derivatives); necessity of
  convexity is witnessed by `smoothKernel_nonconvex_counterexample`
  (`NonconvexCounterexample.lean`).
* On `main.tex:544`, complete pivoting is cited as ensuring $h_{Z_n} \le 2R / (n^{1/d} - 1)$ on
  general domains $\Omega$; as noted in `CompletePivoting.lean`,
  `residualSupNorm_le_quadratic_of_completePivoting` is proved directly from
  `choleskyResidual_diag_le_quadratic_dist` and minimum pairwise pivot separation
  (`exists_distinct_pivots_dist_le`) without needing that intermediate fill-distance claim.
-/

public section

open Set Function Filter

namespace Papers.arxiv_2509_13582

/-! ### 1. Coordinate Partial Derivatives and Smooth Diagonal Kernels -/

section PartialDerivatives

/-- The $j$th coordinate partial derivative $\partial_j f(x)$ of a scalar function
$f : \mathbb{R}^d \to \mathbb{R}$ at $x \in \mathbb{R}^d$, defined as the Fréchet derivative
evaluated on the $j$th standard basis vector `EuclideanSpace.single j 1`. -/
@[expose] noncomputable def partialCoord {d : ℕ} (j : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

/-- Definitional unfolding of `partialCoord`. -/
theorem partialCoord_def {d : ℕ} (j : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialCoord j f x = fderiv ℝ f x (EuclideanSpace.single j 1) := rfl

/-- The $j$th coordinate partial derivative $\partial_j^1 K(x, y)$ of a bivariate kernel $K$ with
respect to its first argument at $(x, y)$. -/
@[expose] noncomputable def partialFirst {d : ℕ} (j : Fin d)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  partialCoord j (fun u ↦ K u y) x

/-- Definitional unfolding of `partialFirst`. -/
theorem partialFirst_def {d : ℕ} (j : Fin d)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    partialFirst j K x y = partialCoord j (fun u ↦ K u y) x := rfl

/-- The $j$th coordinate partial derivative $\partial_j^2 K(x, y)$ of a bivariate kernel $K$ with
respect to its second argument at $(x, y)$. -/
@[expose] noncomputable def partialSecond {d : ℕ} (j : Fin d)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  partialCoord j (fun v ↦ K x v) y

/-- Definitional unfolding of `partialSecond`. -/
theorem partialSecond_def {d : ℕ} (j : Fin d)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    partialSecond j K x y = partialCoord j (fun v ↦ K x v) y := rfl

/-- Smoothness and diagonal derivative Lipschitz regularity of a kernel $K$ on $\Omega \subset
\mathbb{R}^d$ (`main.tex:436-450`). -/
@[expose] def IsSmoothDiagonalKernel {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (L L₀ : ℝ) : Prop :=
  (0 < L ∧ ∀ j : Fin d, ∀ x ∈ Ω, ∀ y ∈ Ω,
      |partialFirst j K x y - partialFirst j K x x| ≤ L * dist x y ∧
      |partialSecond j K x y - partialSecond j K x x| ≤ L * dist x y) ∧
    (0 < L₀ ∧ ∀ x ∈ Ω, ∀ x' ∈ Ω, ∀ y ∈ Ω, |K x y - K x' y| ≤ L₀ * dist x x') ∧
    ∀ x ∈ Ω, ∀ y ∈ Ω, DifferentiableAt ℝ (Function.uncurry K) (x, y)

/-- Definitional unfolding of `IsSmoothDiagonalKernel`. -/
theorem isSmoothDiagonalKernel_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (L L₀ : ℝ) :
    IsSmoothDiagonalKernel Ω K L L₀ ↔
      (0 < L ∧ ∀ j : Fin d, ∀ x ∈ Ω, ∀ y ∈ Ω,
          |partialFirst j K x y - partialFirst j K x x| ≤ L * dist x y ∧
          |partialSecond j K x y - partialSecond j K x x| ≤ L * dist x y) ∧
        (0 < L₀ ∧ ∀ x ∈ Ω, ∀ x' ∈ Ω, ∀ y ∈ Ω, |K x y - K x' y| ≤ L₀ * dist x x') ∧
        ∀ x ∈ Ω, ∀ y ∈ Ω, DifferentiableAt ℝ (Function.uncurry K) (x, y) :=
  Iff.rfl

/-- Characterization of `IsSmoothDiagonalKernel`. -/
@[simp, grind =]
theorem isSmoothDiagonalKernel_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L L₀ : ℝ} :
    IsSmoothDiagonalKernel Ω K L L₀ ↔
      (0 < L ∧ ∀ j : Fin d, ∀ x ∈ Ω, ∀ y ∈ Ω,
          |partialFirst j K x y - partialFirst j K x x| ≤ L * dist x y ∧
          |partialSecond j K x y - partialSecond j K x x| ≤ L * dist x y) ∧
        (0 < L₀ ∧ ∀ x ∈ Ω, ∀ x' ∈ Ω, ∀ y ∈ Ω, |K x y - K x' y| ≤ L₀ * dist x x') ∧
        ∀ x ∈ Ω, ∀ y ∈ Ω, DifferentiableAt ℝ (Function.uncurry K) (x, y) :=
  Iff.rfl

private lemma partialSecond_self_eq_partialFirst_self_of_mem_interior {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior Ω) (j : Fin d) :
    partialSecond j K x x = partialFirst j K x x := by
  have hxΩ : x ∈ Ω := interior_subset hx
  have hev : (fun v ↦ K x v) =ᶠ[nhds x] (fun u ↦ K u x) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with u hu
    exact hK.symm ⟨x, hxΩ⟩ ⟨u, hu⟩
  simp only [partialSecond_def, partialFirst_def, partialCoord_def, hev.fderiv_eq]

private lemma differentiableAt_first {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ (Function.uncurry K) (x, y)) :
    DifferentiableAt ℝ (fun u ↦ K u y) x :=
  DifferentiableAt.comp (x := x) (g := Function.uncurry K) (f := fun u ↦ (u, y))
    hdiff (differentiableAt_id.prodMk (differentiableAt_const y))

private lemma differentiableAt_diag {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ (Function.uncurry K) (x, x)) :
    DifferentiableAt ℝ (fun u ↦ K u u) x :=
  DifferentiableAt.comp (x := x) (g := Function.uncurry K) (f := fun u ↦ (u, u))
    hdiff (differentiableAt_id.prodMk differentiableAt_id)

private lemma partialCoord_diag {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ (Function.uncurry K) (x, x))
    (j : Fin d) :
    partialCoord j (fun u ↦ K u u) x = partialFirst j K x x + partialSecond j K x x := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hKxx : HasFDerivAt (Function.uncurry K) (fderiv ℝ (Function.uncurry K) (x, x)) (x, x) :=
    hdiff.hasFDerivAt
  have hf1 : fderiv ℝ (fun u ↦ K u x) x v = fderiv ℝ (Function.uncurry K) (x, x) (v, 0) := by
    have h1 := HasFDerivAt.comp (g := Function.uncurry K) (f := fun u ↦ (u, x)) x
      hKxx ((hasFDerivAt_id x).prodMk (hasFDerivAt_const x x))
    have h1' : fderiv ℝ (fun u ↦ K u x) x = _ := h1.fderiv
    rw [h1']
    simp
  have hf2 : fderiv ℝ (fun w ↦ K x w) x v = fderiv ℝ (Function.uncurry K) (x, x) (0, v) := by
    have h2 := HasFDerivAt.comp (g := Function.uncurry K) (f := fun w ↦ (x, w)) x
      hKxx ((hasFDerivAt_const x x).prodMk (hasFDerivAt_id x))
    have h2' : fderiv ℝ (fun w ↦ K x w) x = _ := h2.fderiv
    rw [h2']
    simp
  have hfd : fderiv ℝ (fun u ↦ K u u) x v = fderiv ℝ (Function.uncurry K) (x, x) (v, v) := by
    have hd := HasFDerivAt.comp (g := Function.uncurry K) (f := fun u ↦ (u, u)) x
      hKxx ((hasFDerivAt_id x).prodMk (hasFDerivAt_id x))
    have hd' : fderiv ℝ (fun u ↦ K u u) x = _ := hd.fderiv
    rw [hd']
    simp
  simp only [partialCoord_def, partialFirst_def, partialSecond_def, v] at hf1 hf2 hfd ⊢
  rw [hfd, hf1, hf2, ← map_add]
  congr 1
  ext <;> simp

private lemma partialCoord_choleskyResidual_one_diag {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hdiff : ∀ a ∈ Ω, ∀ b ∈ Ω, DifferentiableAt ℝ (Function.uncurry K) (a, b))
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hz₀ : z 0 ∈ Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior Ω) (j : Fin d) :
    partialCoord j (fun u ↦ choleskyResidual K z 1 u u) x =
      partialFirst j K x x + partialSecond j K x x -
        (2 / K (z 0) (z 0)) * K x (z 0) * partialFirst j K x (z 0) := by
  have hxΩ : x ∈ Ω := interior_subset hx
  have hev : (fun u ↦ choleskyResidual K z 1 u u) =ᶠ[nhds x]
      (fun u ↦ K u u - (K (z 0) (z 0))⁻¹ * (K u (z 0) * K u (z 0))) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with u hu
    simp only [choleskyResidual_succ, choleskyResidual_zero,
      hK.symm ⟨z 0, hz₀⟩ ⟨u, hu⟩]
    ring
  have hf : HasFDerivAt (fun u ↦ K u u) (fderiv ℝ (fun u ↦ K u u) x) x :=
    (differentiableAt_diag (hdiff x hxΩ x hxΩ)).hasFDerivAt
  have hg : HasFDerivAt (fun u ↦ K u (z 0)) (fderiv ℝ (fun u ↦ K u (z 0)) x) x :=
    (differentiableAt_first (hdiff x hxΩ (z 0) hz₀)).hasFDerivAt
  have hres := hf.sub ((hg.mul hg).const_mul (K (z 0) (z 0))⁻¹)
  have hres' : fderiv ℝ (fun u ↦ K u u - (K (z 0) (z 0))⁻¹ * (K u (z 0) * K u (z 0))) x = _ :=
    hres.fderiv
  rw [partialCoord_def, hev.fderiv_eq, hres']
  simp only [sub_apply, smul_apply, add_apply, smul_eq_mul]
  have hdiag : (fderiv ℝ (fun u ↦ K u u) x) (EuclideanSpace.single j 1) =
      partialFirst j K x x + partialSecond j K x x :=
    partialCoord_diag (hdiff x hxΩ x hxΩ) j
  rw [hdiag]
  change partialFirst j K x x + partialSecond j K x x -
      (K (z 0) (z 0))⁻¹ * (K x (z 0) * partialFirst j K x (z 0) +
        K x (z 0) * partialFirst j K x (z 0)) = _
  ring

private lemma abs_partialFirst_le_of_mem_interior {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L L₀ : ℝ}
    (hSmooth : IsSmoothDiagonalKernel Ω K L L₀)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior Ω) (hy : y ∈ Ω) (j : Fin d) :
    |partialFirst j K x y| ≤ L₀ := by
  have hxΩ : x ∈ Ω := interior_subset hx
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • e
  let φ : ℝ → ℝ := fun t ↦ K (γ t) y
  have hγ_deriv : HasDerivAt γ e 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hK_fderiv : HasFDerivAt (fun u ↦ K u y) (fderiv ℝ (fun u ↦ K u y) x) (γ 0) := by
    simpa [γ] using (differentiableAt_first (hSmooth.2.2 x hxΩ y hy)).hasFDerivAt
  have hφ_deriv : HasDerivAt φ (partialFirst j K x y) 0 :=
    hK_fderiv.comp_hasDerivAt (0 : ℝ) hγ_deriv
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (φ t - φ 0)) (nhdsWithin 0 {0}ᶜ)
      (nhds (partialFirst j K x y)) := by
    simpa only [zero_add] using hφ_deriv.tendsto_slope_zero
  have hnorm_e : ‖e‖ ≤ 1 := by simp [e, PiLp.norm_single]
  have hev_mem : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, γ t ∈ Ω := by
    have hcont : ContinuousAt γ 0 := hγ_deriv.continuousAt
    rw [ContinuousAt, show γ 0 = x by simp [γ]] at hcont
    exact nhdsWithin_le_nhds (hcont (mem_interior_iff_mem_nhds.mp hx))
  have hev_bound : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, |t⁻¹ • (φ t - φ 0)| ≤ L₀ := by
    filter_upwards [hev_mem, self_mem_nhdsWithin] with t ht ht0
    have hlip : |φ t - φ 0| ≤ L₀ * dist (γ t) x := by
      simpa [φ, γ] using hSmooth.2.1.2 (γ t) ht x hxΩ y hy
    have hdist : dist (γ t) x ≤ |t| := by
      rw [dist_eq_norm, show γ t - x = t • e by simp [γ], norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg t) hnorm_e
    rw [smul_eq_mul, abs_mul, abs_inv]
    calc
      |t|⁻¹ * |φ t - φ 0| ≤ |t|⁻¹ * (L₀ * dist (γ t) x) :=
        mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg t))
      _ ≤ |t|⁻¹ * (L₀ * |t|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hSmooth.2.1.1.le)
          (inv_nonneg.mpr (abs_nonneg t))
      _ = L₀ := by rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr ht0), mul_one]
  exact le_of_tendsto hslope.norm hev_bound

end PartialDerivatives

/-! ### 2. Single-Step Linear Gradient Bound -/

section SingleStepGradient

/-- **Lemma 5.1**:
under `IsSmoothDiagonalKernel Ω K L L₀` for a kernel $K$ strictly positive definite on $\Omega$,
after one Cholesky step at pivot $z_0 \in \Omega$, the diagonal residual $D_1(x) = R_1(x, x)$
satisfies
$$|\partial_j D_1(x)| \le \left(4L + \frac{2L_0^2}{K(z_0, z_0)}\right)\mathrm{dist}(x, z_0)$$
for all $x \in \mathrm{interior}(\Omega)$ and $j \in \{0, \dots, d - 1\}$. -/
theorem partialCoord_choleskyResidual_one_diag_abs_le {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L L₀ : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hSmooth : IsSmoothDiagonalKernel Ω K L L₀)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hz₀ : z 0 ∈ Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior Ω) (j : Fin d) :
    |partialCoord j (fun u ↦ choleskyResidual K z 1 u u) x| ≤
      (4 * L + 2 * L₀ ^ 2 / K (z 0) (z 0)) * dist x (z 0) := by
  have hxΩ : x ∈ Ω := interior_subset hx
  have hinj₁ : Set.InjOn z (Finset.range 1) := by
    intro a ha b hb _
    simp only [Finset.coe_range, mem_Iio, Nat.lt_one_iff] at ha hb
    omega
  have hz₁ : ∀ k < 1, z k ∈ Ω := fun k hk ↦ by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact hz₀
  have hk0_pos : 0 < K (z 0) (z 0) :=
    choleskyResidual_pivot_diag_pos_on hK z 1 hinj₁ hz₁ Nat.zero_lt_one
  rw [partialCoord_choleskyResidual_one_diag hK hSmooth.2.2 z hz₀ hx j,
    partialSecond_self_eq_partialFirst_self_of_mem_interior hK hx j]
  have hid :
      partialFirst j K x x + partialFirst j K x x -
          (2 / K (z 0) (z 0)) * K x (z 0) * partialFirst j K x (z 0) =
        2 * (partialFirst j K x x - partialFirst j K x (z 0)) -
          (2 / K (z 0) (z 0)) * (K x (z 0) - K (z 0) (z 0)) * partialFirst j K x (z 0) := by
    field_simp
    ring
  rw [hid]
  have hb1 : |partialFirst j K x x - partialFirst j K x (z 0)| ≤ L * dist x (z 0) := by
    rw [abs_sub_comm]
    exact (hSmooth.1.2 j x hxΩ (z 0) hz₀).1
  have hb3 : |K x (z 0) - K (z 0) (z 0)| ≤ L₀ * dist x (z 0) :=
    hSmooth.2.1.2 x hxΩ (z 0) hz₀ (z 0) hz₀
  have hb4 : |partialFirst j K x (z 0)| ≤ L₀ :=
    abs_partialFirst_le_of_mem_interior hSmooth hx hz₀ j
  have hb_term1 :
      |2 * (partialFirst j K x x - partialFirst j K x (z 0))| ≤ 4 * L * dist x (z 0) := by
    rw [abs_mul, abs_of_pos two_pos]
    have hLdist : 0 ≤ L * dist x (z 0) := mul_nonneg hSmooth.1.1.le dist_nonneg
    linarith
  have hb_term2 :
      |(2 / K (z 0) (z 0)) * (K x (z 0) - K (z 0) (z 0)) * partialFirst j K x (z 0)| ≤
        (2 * L₀ ^ 2 / K (z 0) (z 0)) * dist x (z 0) := by
    rw [abs_mul, abs_mul, abs_of_pos (div_pos two_pos hk0_pos)]
    calc
      (2 / K (z 0) (z 0)) * |K x (z 0) - K (z 0) (z 0)| * |partialFirst j K x (z 0)|
        ≤ (2 / K (z 0) (z 0)) * (L₀ * dist x (z 0)) * |partialFirst j K x (z 0)| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hb3 (div_nonneg two_pos.le hk0_pos.le)) (abs_nonneg _)
      _ ≤ (2 / K (z 0) (z 0)) * (L₀ * dist x (z 0)) * L₀ :=
          mul_le_mul_of_nonneg_left hb4
            (mul_nonneg (div_nonneg two_pos.le hk0_pos.le)
              (mul_nonneg hSmooth.2.1.1.le dist_nonneg))
      _ = (2 * L₀ ^ 2 / K (z 0) (z 0)) * dist x (z 0) := by ring
  set t1 := 2 * (partialFirst j K x x - partialFirst j K x (z 0))
  set t2 := (2 / K (z 0) (z 0)) * (K x (z 0) - K (z 0) (z 0)) * partialFirst j K x (z 0)
  linarith [abs_sub t1 t2]

end SingleStepGradient

/-! ### 3. Multi-Step Quadratic Diagonal Control -/

section QuadraticControl

private lemma continuousWithinAt_choleskyResidual_one_diag {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hdiff : ∀ a ∈ Ω, ∀ b ∈ Ω, DifferentiableAt ℝ (Function.uncurry K) (a, b))
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hz₀ : z 0 ∈ Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ContinuousWithinAt (fun u ↦ choleskyResidual K z 1 u u) Ω x := by
  let D₁tilde : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u ↦ K u u - (K (z 0) (z 0))⁻¹ * (K u (z 0) * K u (z 0))
  have hD₁_diff : DifferentiableAt ℝ D₁tilde x := by
    have h1 : DifferentiableAt ℝ (fun u ↦ K u u) x :=
      differentiableAt_diag (hdiff x hx x hx)
    have h2 : DifferentiableAt ℝ (fun u ↦ K u (z 0)) x :=
      differentiableAt_first (hdiff x hx (z 0) hz₀)
    exact h1.sub ((h2.mul h2).const_mul _)
  refine hD₁_diff.continuousAt.continuousWithinAt.congr ?_ ?_
  · intro u hu
    simp only [choleskyResidual_succ, choleskyResidual_zero, D₁tilde,
      hK.symm ⟨z 0, hz₀⟩ ⟨u, hu⟩]
    ring
  · simp only [choleskyResidual_succ, choleskyResidual_zero, D₁tilde,
      hK.symm ⟨z 0, hz₀⟩ ⟨x, hx⟩]
    ring

private lemma abs_fderiv_le_sqrt_mul_norm {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {u v : EuclideanSpace ℝ (Fin d)}
    {M : ℝ} (hM : 0 ≤ M) (hcoord : ∀ j : Fin d, |partialCoord j f u| ≤ M) :
    |fderiv ℝ f u v| ≤ Real.sqrt d * M * ‖v‖ := by
  classical
  have hrepr : ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) = v := by
    simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  have hlin : fderiv ℝ f u v = ∑ j : Fin d, partialCoord j f u * v j := by
    conv_lhs => rw [← hrepr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm, partialCoord_def]
  have hcs : |∑ j : Fin d, partialCoord j f u * v j| ^ 2 ≤
      (∑ j : Fin d, |partialCoord j f u| ^ 2) * (∑ j : Fin d, |v j| ^ 2) := by
    calc
      |∑ j : Fin d, partialCoord j f u * v j| ^ 2
        ≤ (∑ j : Fin d, |partialCoord j f u * v j|) ^ 2 := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ = (∑ j : Fin d, |partialCoord j f u| * |v j|) ^ 2 := by simp_rw [abs_mul]
      _ ≤ (∑ j : Fin d, |partialCoord j f u| ^ 2) * (∑ j : Fin d, |v j| ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hsum1 : (∑ j : Fin d, |partialCoord j f u| ^ 2) ≤ (d : ℝ) * M ^ 2 := by
    calc
      (∑ j : Fin d, |partialCoord j f u| ^ 2) ≤ ∑ _j : Fin d, M ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ sq_le_sq.mpr (by simpa [abs_of_nonneg hM] using hcoord j)
      _ = (d : ℝ) * M ^ 2 := by simp
  have hsum2 : (∑ j : Fin d, |v j| ^ 2) = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs]
  have hsq : |fderiv ℝ f u v| ^ 2 ≤ (Real.sqrt d * M * ‖v‖) ^ 2 := by
    rw [hlin]
    calc
      |∑ j : Fin d, partialCoord j f u * v j| ^ 2
        ≤ (∑ j : Fin d, |partialCoord j f u| ^ 2) * (∑ j : Fin d, |v j| ^ 2) := hcs
      _ ≤ ((d : ℝ) * M ^ 2) * ‖v‖ ^ 2 := by
          rw [hsum2]; exact mul_le_mul_of_nonneg_right hsum1 (sq_nonneg _)
      _ = (Real.sqrt d * M * ‖v‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hrhs_nonneg : 0 ≤ Real.sqrt d * M * ‖v‖ := by positivity
  nlinarith [abs_nonneg (fderiv ℝ f u v)]

private lemma intervalIntegrable_of_hasDerivAt_on_Ioo_of_bound {f f' : ℝ → ℝ} {C : ℝ}
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f' t‖ ≤ C) :
    IntervalIntegrable f' MeasureTheory.volume 0 1 := by
  let f₀ : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) f
  have hf₀_aem : MeasureTheory.AEStronglyMeasurable f₀ MeasureTheory.volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
      (hcont.aestronglyMeasurable measurableSet_Icc)
  let seq : ℕ → ℝ → ℝ := fun n ↦
    Set.indicator (Set.Ioo (0 : ℝ) 1)
      (fun t ↦ ((n : ℝ) + 1) • (f₀ (t + ((n : ℝ) + 1)⁻¹) - f₀ t))
  have hseq_aem : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (seq n) MeasureTheory.volume := by
    intro n
    have hshift : MeasureTheory.AEStronglyMeasurable
        (fun t ↦ f₀ (t + ((n : ℝ) + 1)⁻¹)) MeasureTheory.volume :=
      hf₀_aem.comp_measurePreserving
        (MeasureTheory.measurePreserving_add_right MeasureTheory.volume _)
    exact ((hshift.sub hf₀_aem).const_smul ((n : ℝ) + 1)).indicator measurableSet_Ioo
  let f'₀ : ℝ → ℝ := Set.indicator (Set.Ioo (0 : ℝ) 1) f'
  have htend : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ seq n t) atTop (nhds (f'₀ t)) := by
    intro t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · simp only [seq, f'₀, Set.indicator_of_mem ht]
      have hinv_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhdsWithin 0 {0}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop),
          Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
      have hslope :
          Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) • (f (t + ((n : ℝ) + 1)⁻¹) - f t))
            atTop (nhds (f' t)) := by
        simpa [Function.comp_def, add_comm] using
          (hderiv t ht).tendsto_slope_zero.comp hinv_tendsto
      have hadd_tendsto : Tendsto (fun n : ℕ ↦ t + ((n : ℝ) + 1)⁻¹) atTop (nhds t) := by
        simpa using tendsto_const_nhds.add (tendsto_nhdsWithin_iff.mp hinv_tendsto).1
      have hev_mem : ∀ᶠ n : ℕ in atTop, t + ((n : ℝ) + 1)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
        hadd_tendsto (isOpen_Ioo.mem_nhds ht)
      refine hslope.congr' ?_
      filter_upwards [hev_mem] with n hn
      dsimp only [f₀]
      rw [Set.indicator_of_mem (Set.Ioo_subset_Icc_self hn),
        Set.indicator_of_mem (Set.Ioo_subset_Icc_self ht)]
    · simp [seq, f'₀, ht]
  have hf'₀_aem : MeasureTheory.AEStronglyMeasurable f'₀ MeasureTheory.volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hseq_aem (Eventually.of_forall htend)
  have hae : f'₀ =ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)] f' := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc, MeasureTheory.ae_iff]
    have hsub : {t : ℝ | ¬ (t ∈ Set.Ioc (0 : ℝ) 1 → f'₀ t = f' t)} ⊆ ({1} : Set ℝ) := by
      intro t ht
      change ¬ (t ∈ Set.Ioc (0 : ℝ) 1 → f'₀ t = f' t) at ht
      push Not at ht
      rcases eq_or_lt_of_le ht.1.2 with rfl | ht_lt
      · exact Set.mem_singleton 1
      · have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1.1, ht_lt⟩
        exact (ht.2 (Set.indicator_of_mem ht_ioo f')).elim
    exact MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_singleton 1)
  have hf'_aem :
      MeasureTheory.AEStronglyMeasurable f' (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (hf'₀_aem.mono_measure MeasureTheory.Measure.restrict_le_self).congr hae
  have hint : MeasureTheory.IntegrableOn f' (Set.Ioc 0 1) MeasureTheory.volume :=
    MeasureTheory.IntegrableOn.of_bound (by simp) hf'_aem C
      (Filter.eventually_of_mem (MeasureTheory.ae_restrict_mem measurableSet_Ioc) fun t ht ↦
        hbound t (Set.Ioc_subset_Icc_self ht))
  exact ⟨hint, by simp⟩

private lemma choleskyResidual_one_diag_le_quadratic_of_mem_interior {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L L₀ Kmin : ℝ}
    (hKmin_pos : 0 < Kmin) (hKmin : ∀ w ∈ Ω, Kmin ≤ K w w)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hSmooth : IsSmoothDiagonalKernel Ω K L L₀)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hz₀ : z 0 ∈ Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior Ω) :
    choleskyResidual K z 1 x x ≤
      Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist x (z 0) ^ 2 := by
  have hxΩ : x ∈ Ω := interior_subset hx
  have hinj₁ : Set.InjOn z (Finset.range 1) := by
    intro a ha b hb _
    simp only [Finset.coe_range, mem_Iio, Nat.lt_one_iff] at ha hb
    omega
  have hz₁ : ∀ k < 1, z k ∈ Ω := fun k hk ↦ by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact hz₀
  have hk0_pos : 0 < K (z 0) (z 0) :=
    choleskyResidual_pivot_diag_pos_on hK z 1 hinj₁ hz₁ Nat.zero_lt_one
  let D₁tilde : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u ↦ K u u - (K (z 0) (z 0))⁻¹ * (K u (z 0) * K u (z 0))
  have hD₁tilde_diff : ∀ u ∈ Ω, DifferentiableAt ℝ D₁tilde u := by
    intro u hu
    have h1 : DifferentiableAt ℝ (fun w ↦ K w w) u :=
      differentiableAt_diag (hSmooth.2.2 u hu u hu)
    have h2 : DifferentiableAt ℝ (fun w ↦ K w (z 0)) u :=
      differentiableAt_first (hSmooth.2.2 u hu (z 0) hz₀)
    exact h1.sub ((h2.mul h2).const_mul _)
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • z 0 + t • x
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦
    hΩ_conv hz₀ hxΩ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - z 0) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • z 0) (((0 : ℝ) - 1) • z 0) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const (z 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ s • x) ((1 : ℝ) • x) t :=
      (hasDerivAt_id t).smul_const x
    have hvec : ((0 : ℝ) - 1) • z 0 + (1 : ℝ) • x = x - z 0 := by
      rw [zero_sub, neg_one_smul, one_smul, sub_eq_add_neg, add_comm]
    rw [← hvec]
    exact h1.add h2
  let g : ℝ → ℝ := fun t ↦ D₁tilde (γ t)
  let g' : ℝ → ℝ :=
    fun t ↦ if t ∈ Set.Ioo (0 : ℝ) 1 then fderiv ℝ D₁tilde (γ t) (x - z 0) else 0
  have hg_deriv_on : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (fderiv ℝ D₁tilde (γ t) (x - z 0)) t := fun t ht ↦
    (hD₁tilde_diff (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hg_deriv_on t ht).continuousAt.continuousWithinAt
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    simp only [g', ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
    exact hg_deriv_on t (Set.Ioo_subset_Icc_self ht)
  let C₁ : ℝ := 4 * L + 2 * L₀ ^ 2 / K (z 0) (z 0)
  have hC₁_nonneg : 0 ≤ C₁ := by
    dsimp only [C₁]
    have : 0 < L := hSmooth.1.1
    have : 0 ≤ 2 * L₀ ^ 2 / K (z 0) (z 0) := div_nonneg (by positivity) hk0_pos.le
    linarith
  have hg'_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖g' t‖ ≤ Real.sqrt d * C₁ * t * dist x (z 0) ^ 2 := by
    intro t ht
    rw [Real.norm_eq_abs]
    by_cases ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1
    · simp only [g', ite_eq_left_iff.mpr fun h ↦ (h ht_ioo).elim]
      have hγ_int : γ t ∈ interior Ω :=
        hΩ_conv.combo_self_interior_mem_interior hz₀ hx (sub_nonneg.mpr ht_ioo.2.le)
          ht_ioo.1 (sub_add_cancel 1 t)
      have hev_eq : D₁tilde =ᶠ[nhds (γ t)] (fun u ↦ choleskyResidual K z 1 u u) := by
        filter_upwards [mem_interior_iff_mem_nhds.mp hγ_int] with u hu
        simp only [D₁tilde, choleskyResidual_succ, choleskyResidual_zero,
          hK.symm ⟨z 0, hz₀⟩ ⟨u, hu⟩]
        ring
      have hdist_γ : dist (γ t) (z 0) = t * dist x (z 0) := by
        rw [dist_eq_norm, dist_eq_norm,
          show γ t - z 0 = t • (x - z 0) by
            dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel,
          norm_smul, Real.norm_of_nonneg ht.1]
      have hcoord : ∀ j : Fin d, |partialCoord j D₁tilde (γ t)| ≤ C₁ * (t * dist x (z 0)) := by
        intro j
        rw [partialCoord_def, hev_eq.fderiv_eq, ← partialCoord_def, ← hdist_γ]
        exact partialCoord_choleskyResidual_one_diag_abs_le hK hSmooth z hz₀ hγ_int j
      have hstep := abs_fderiv_le_sqrt_mul_norm (v := x - z 0)
        (mul_nonneg hC₁_nonneg (mul_nonneg ht.1 dist_nonneg)) hcoord
      rw [← dist_eq_norm] at hstep
      calc
        |fderiv ℝ D₁tilde (γ t) (x - z 0)|
          ≤ Real.sqrt d * (C₁ * (t * dist x (z 0))) * dist x (z 0) := hstep
        _ = Real.sqrt d * C₁ * t * dist x (z 0) ^ 2 := by ring
    · simp only [g', ite_eq_right_iff.mpr fun h ↦ (ht_ioo h).elim, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC₁_nonneg) ht.1)
        (sq_nonneg _)
  have hg'_bound_const : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖g' t‖ ≤ Real.sqrt d * C₁ * dist x (z 0) ^ 2 := by
    intro t ht
    calc
      ‖g' t‖ ≤ Real.sqrt d * C₁ * t * dist x (z 0) ^ 2 := hg'_bound t ht
      _ ≤ Real.sqrt d * C₁ * 1 * dist x (z 0) ^ 2 := by
        have hcoeff : 0 ≤ Real.sqrt d * C₁ := mul_nonneg (Real.sqrt_nonneg _) hC₁_nonneg
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hcoeff) (sq_nonneg _)
      _ = Real.sqrt d * C₁ * dist x (z 0) ^ 2 := by ring
  have hint_g' : IntervalIntegrable g' MeasureTheory.volume 0 1 :=
    intervalIntegrable_of_hasDerivAt_on_Ioo_of_bound hg_cont hg_deriv hg'_bound_const
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ Real.sqrt d * C₁ * t * dist x (z 0) ^ 2) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hftc_g : ∫ t in (0 : ℝ)..1, g' t = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg_cont hg_deriv hint_g'
  have hftc_rhs : ∫ t in (0 : ℝ)..1, Real.sqrt d * C₁ * t * dist x (z 0) ^ 2 =
      Real.sqrt d * C₁ * dist x (z 0) ^ 2 * (1 / 2) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ Real.sqrt d * C₁ * dist x (z 0) ^ 2 * (t ^ 2 / 2))
      (f' := fun t : ℝ ↦ Real.sqrt d * C₁ * t * dist x (z 0) ^ 2)
      (fun t _ ↦ by
        convert ((hasDerivAt_pow 2 t).div_const 2).const_mul
          (Real.sqrt d * C₁ * dist x (z 0) ^ 2) using 1
        ring)
      hint_rhs
    simpa using h1
  have hg0 : g 0 = 0 := by
    have hγ0 : γ 0 = z 0 := by simp [γ]
    dsimp only [g, D₁tilde]
    rw [hγ0]
    field_simp
    ring
  have hg1 : g 1 = choleskyResidual K z 1 x x := by
    have hγ1 : γ 1 = x := by simp [γ]
    dsimp only [g, D₁tilde]
    rw [hγ1]
    simp only [choleskyResidual_succ, choleskyResidual_zero, hK.symm ⟨z 0, hz₀⟩ ⟨x, hxΩ⟩]
    ring
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_g' hint_rhs
    fun t ht ↦ (le_abs_self (g' t)).trans (by simpa [Real.norm_eq_abs] using hg'_bound t ht)
  rw [hftc_g, hg1, hg0, sub_zero, hftc_rhs] at hmono
  have hKmin_le : L₀ ^ 2 / K (z 0) (z 0) ≤ L₀ ^ 2 / Kmin :=
    div_le_div_of_nonneg_left (sq_nonneg _) hKmin_pos (hKmin (z 0) hz₀)
  have hcoeff_eq : C₁ * (1 / 2) = 2 * L + L₀ ^ 2 / K (z 0) (z 0) := by
    dsimp only [C₁]; ring
  have hcoeff_le : C₁ * (1 / 2) ≤ 2 * L + L₀ ^ 2 / Kmin := by linarith
  calc
    choleskyResidual K z 1 x x ≤ Real.sqrt d * C₁ * dist x (z 0) ^ 2 * (1 / 2) := hmono
    _ = Real.sqrt d * (C₁ * (1 / 2)) * dist x (z 0) ^ 2 := by ring
    _ ≤ Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist x (z 0) ^ 2 := by gcongr

private lemma choleskyResidual_one_diag_le_quadratic {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω)
    (hΩ_int : (interior Ω).Nonempty)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L L₀ Kmin : ℝ}
    (hKmin_pos : 0 < Kmin) (hKmin : ∀ w ∈ Ω, Kmin ≤ K w w)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hSmooth : IsSmoothDiagonalKernel Ω K L L₀)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hz₀ : z 0 ∈ Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    choleskyResidual K z 1 x x ≤
      Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist x (z 0) ^ 2 := by
  obtain ⟨w₀, hw₀⟩ := hΩ_int
  let seq : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦
    (1 - ((m : ℝ) + 2)⁻¹) • x + ((m : ℝ) + 2)⁻¹ • w₀
  have hseq_int : ∀ m : ℕ, seq m ∈ interior Ω := by
    intro m
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hinv_lt_one : ((m : ℝ) + 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact hΩ_conv.combo_self_interior_mem_interior hx hw₀
      (sub_nonneg.mpr hinv_lt_one.le) (inv_pos.mpr hm_pos) (sub_add_cancel 1 _)
  have hseq_tendsto : Tendsto seq atTop (nhds x) := by
    have hinv_tendsto : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa [seq] using (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_tendsto).smul_const x).add
      (hinv_tendsto.smul_const w₀)
  have hseq_within : Tendsto seq atTop (nhdsWithin x Ω) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tendsto
      (Eventually.of_forall fun m ↦ interior_subset (hseq_int m))
  have hlim_lhs : Tendsto (fun m : ℕ ↦ choleskyResidual K z 1 (seq m) (seq m)) atTop
      (nhds (choleskyResidual K z 1 x x)) :=
    (continuousWithinAt_choleskyResidual_one_diag hK hSmooth.2.2 z hz₀ hx).tendsto.comp
      hseq_within
  have hlim_rhs : Tendsto
      (fun m : ℕ ↦ Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist (seq m) (z 0) ^ 2) atTop
      (nhds (Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist x (z 0) ^ 2)) :=
    ((hseq_tendsto.dist tendsto_const_nhds).pow 2).const_mul _
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun m ↦
    choleskyResidual_one_diag_le_quadratic_of_mem_interior
      hΩ_conv hKmin_pos hKmin hK hSmooth z hz₀ (hseq_int m))

/-- **Lemma 5.2 (`\label{lem:boundedregiondiff2}`, pointwise form)**:
on a convex domain $\Omega \subset \mathbb{R}^d$ with nonempty interior, for a kernel $K$
strictly positive definite on $\Omega$ satisfying `IsSmoothDiagonalKernel Ω K L L₀` with
$K(w, w) \ge K_{\min} > 0$ on $\Omega$, after $n$ Cholesky steps with pairwise distinct pivots
$z_0, \dots, z_{n-1} \in \Omega$,
$$0 \le R_n(x, x) \le \sqrt{d}\left(2L + \frac{L_0^2}{K_{\min}}\right)\mathrm{dist}(x, z_i)^2$$
for every $i < n$ and $x \in \Omega$. -/
theorem choleskyResidual_diag_le_quadratic_dist {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω)
    (hΩ_int : (interior Ω).Nonempty)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L L₀ Kmin : ℝ}
    (hKmin_pos : 0 < Kmin) (hKmin : ∀ w ∈ Ω, Kmin ≤ K w w)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hSmooth : IsSmoothDiagonalKernel Ω K L L₀)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (hinj : Set.InjOn z (Finset.range n))
    (hz : ∀ k < n, z k ∈ Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    {i : ℕ} (hi : i < n) :
    0 ≤ choleskyResidual K z n x x ∧
      choleskyResidual K z n x x ≤
        Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist x (z i) ^ 2 := by
  refine ⟨choleskyResidual_diag_nonneg_on hK z n hinj hz hx, ?_⟩
  let e : Fin n ≃ Fin n := Equiv.swap ⟨0, Nat.zero_lt_of_lt hi⟩ ⟨i, hi⟩
  let z' : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ if hk : k < n then z (e ⟨k, hk⟩) else z k
  have hz'0 : z' 0 = z i := by simp [z', Nat.zero_lt_of_lt hi, e]
  have hz' : ∀ k < n, z' k ∈ Ω := by
    intro k hk
    simp only [z', dite_eq_left hk]
    exact hz (e ⟨k, hk⟩) (e ⟨k, hk⟩).isLt
  have hinj' : Set.InjOn z' (Finset.range n) := by
    intro a ha b hb hab
    have ha' : a < n := Finset.mem_range.mp ha
    have hb' : b < n := Finset.mem_range.mp hb
    simp only [z', dite_eq_left ha', dite_eq_left hb'] at hab
    have heq := hinj (Finset.mem_range.mpr (e ⟨a, ha'⟩).isLt)
      (Finset.mem_range.mpr (e ⟨b, hb'⟩).isLt) hab
    exact congrArg Fin.val (e.injective (Fin.ext heq))
  have hperm : choleskyResidual K z' n x x = choleskyResidual K z n x x :=
    choleskyResidual_perm_invariant_on hK z' z n hinj' hz' e.symm (fun j ↦ by simp [z']) hx hx
  have hanti : choleskyResidual K z' n x x ≤ choleskyResidual K z' 1 x x :=
    choleskyResidual_diag_anti_on hK z' (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hi)) hinj' hz' hx
  have hone : choleskyResidual K z' 1 x x ≤
      Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist x (z' 0) ^ 2 :=
    choleskyResidual_one_diag_le_quadratic hΩ_conv hΩ_int hKmin_pos hKmin hK hSmooth z'
      (hz'0 ▸ hz i hi) hx
  rw [← hperm]
  calc
    choleskyResidual K z' n x x ≤ choleskyResidual K z' 1 x x := hanti
    _ ≤ Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist x (z' 0) ^ 2 := hone
    _ = Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist x (z i) ^ 2 := by rw [hz'0]

/-- **Lemma 5.2 (`\label{lem:boundedregiondiff2}`, inf-distance form)**:
under the hypotheses of `choleskyResidual_diag_le_quadratic_dist` with $n \ge 1$,
$$0 \le R_n(x, x) \le \sqrt{d}\left(2L + \frac{L_0^2}{K_{\min}}\right)
  \mathrm{infDist}(x, \{z_0, \dots, z_{n-1}\})^2 \qquad \forall x \in \Omega.$$ -/
theorem choleskyResidual_diag_le_quadratic_infDist {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω)
    (hΩ_int : (interior Ω).Nonempty)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L L₀ Kmin : ℝ}
    (hKmin_pos : 0 < Kmin) (hKmin : ∀ w ∈ Ω, Kmin ≤ K w w)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hSmooth : IsSmoothDiagonalKernel Ω K L L₀)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n)
    (hinj : Set.InjOn z (Finset.range n))
    (hz : ∀ k < n, z k ∈ Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    0 ≤ choleskyResidual K z n x x ∧
      choleskyResidual K z n x x ≤
        Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) *
          Metric.infDist x (z '' (Finset.range n : Set ℕ)) ^ 2 := by
  refine ⟨choleskyResidual_diag_nonneg_on hK z n hinj hz hx, ?_⟩
  let Z : Set (EuclideanSpace ℝ (Fin d)) := z '' (Finset.range n : Set ℕ)
  have hZ_ne : Z.Nonempty := ⟨z 0, ⟨0, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), rfl⟩⟩
  obtain ⟨i, hi_mem, hi_min⟩ :=
    Finset.exists_min_image (Finset.range n) (fun j ↦ dist x (z j)) ⟨0, Finset.mem_range.mpr hn⟩
  have hle_inf : dist x (z i) ≤ Metric.infDist x Z := by
    refine (Metric.le_infDist hZ_ne).mpr fun y hy ↦ ?_
    rcases hy with ⟨j, hj_mem, rfl⟩
    exact hi_min j (Finset.mem_coe.mp hj_mem)
  have hsq : dist x (z i) ^ 2 ≤ Metric.infDist x Z ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg Metric.infDist_nonneg]; exact hle_inf)
  have hcoeff_nonneg : 0 ≤ Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) := by
    have : 0 < L := hSmooth.1.1
    have : 0 ≤ L₀ ^ 2 / Kmin := div_nonneg (sq_nonneg _) hKmin_pos.le
    positivity
  exact (choleskyResidual_diag_le_quadratic_dist hΩ_conv hΩ_int hKmin_pos hKmin hK hSmooth
    z n hinj hz hx (Finset.mem_range.mp hi_mem)).2.trans
    (mul_le_mul_of_nonneg_left hsq hcoeff_nonneg)

end QuadraticControl

/-! ### 4. Quadratic Fill-Distance Theorem and Rates -/

section QuadraticRates

private lemma diag_bddAbove_of_smooth {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L L₀ : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hSmooth : IsSmoothDiagonalKernel Ω K L L₀) :
    BddAbove ((fun x ↦ K x x) '' Ω) := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall x₀
  refine ⟨K x₀ x₀ + 2 * L₀ * max R 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := (abs_le.mp (hSmooth.2.1.2 x hx x₀ hx₀ x hx)).2
  have h2 : |K x₀ x - K x₀ x₀| ≤ L₀ * dist x x₀ := by
    rw [hK.symm ⟨x₀, hx₀⟩ ⟨x, hx⟩, hK.symm ⟨x₀, hx₀⟩ ⟨x₀, hx₀⟩]
    exact hSmooth.2.1.2 x hx x₀ hx₀ x₀ hx₀
  have h2' := (abs_le.mp h2).2
  have hdist : dist x x₀ ≤ max R 0 := (Metric.mem_closedBall.mp (hR hx)).trans (le_max_left R 0)
  have hmul : L₀ * dist x x₀ ≤ L₀ * max R 0 := mul_le_mul_of_nonneg_left hdist hSmooth.2.1.1.le
  linarith

/-- **Theorem 5.3 (`\label{thm:filldistance-squared}`, diagonal form)**:
under the hypotheses of `choleskyResidual_diag_le_quadratic_infDist` on a bounded domain $\Omega$,
$$0 \le R_n(x, x) \le \sqrt{d}\left(2L + \frac{L_0^2}{K_{\min}}\right) h_{Z_n, \Omega}^2
  \qquad \forall x \in \Omega.$$ -/
theorem choleskyResidual_diag_le_quadratic_fillDistance {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω)
    (hΩ_int : (interior Ω).Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L L₀ Kmin : ℝ}
    (hKmin_pos : 0 < Kmin) (hKmin : ∀ w ∈ Ω, Kmin ≤ K w w)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hSmooth : IsSmoothDiagonalKernel Ω K L L₀)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n)
    (hinj : Set.InjOn z (Finset.range n))
    (hz : ∀ k < n, z k ∈ Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    0 ≤ choleskyResidual K z n x x ∧
      choleskyResidual K z n x x ≤
        Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) *
          Metric.fillDistance (z '' (Finset.range n : Set ℕ)) Ω ^ 2 := by
  refine ⟨choleskyResidual_diag_nonneg_on hK z n hinj hz hx, ?_⟩
  let Z : Set (EuclideanSpace ℝ (Fin d)) := z '' (Finset.range n : Set ℕ)
  change choleskyResidual K z n x x ≤
    Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * Metric.fillDistance Z Ω ^ 2
  have hsq : Metric.infDist x Z ^ 2 ≤ Metric.fillDistance Z Ω ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg (Metric.fillDistance_nonneg Z Ω)]
      exact Metric.le_fillDistance_of_mem hΩ_bdd hx)
  have hcoeff_nonneg : 0 ≤ Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) := by
    have : 0 < L := hSmooth.1.1
    have : 0 ≤ L₀ ^ 2 / Kmin := div_nonneg (sq_nonneg _) hKmin_pos.le
    positivity
  exact (choleskyResidual_diag_le_quadratic_infDist hΩ_conv hΩ_int hKmin_pos hKmin hK hSmooth
    z hn hinj hz hx).2.trans (mul_le_mul_of_nonneg_left hsq hcoeff_nonneg)

/-- **Theorem 5.3 (`\label{thm:filldistance-squared}`, supremum norm form)**:
under the hypotheses of `choleskyResidual_diag_le_quadratic_fillDistance`,
$$\|R_n\|_\infty \le \sqrt{d}\left(2L + \frac{L_0^2}{K_{\min}}\right) h_{Z_n, \Omega}^2.$$ -/
theorem residualSupNorm_le_quadratic_fillDistance {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω)
    (hΩ_int : (interior Ω).Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L L₀ Kmin : ℝ}
    (hKmin_pos : 0 < Kmin) (hKmin : ∀ w ∈ Ω, Kmin ≤ K w w)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hSmooth : IsSmoothDiagonalKernel Ω K L L₀)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n)
    (hinj : Set.InjOn z (Finset.range n))
    (hz : ∀ k < n, z k ∈ Ω) :
    residualSupNorm Ω (choleskyResidual K z n) ≤
      Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) *
        Metric.fillDistance (z '' (Finset.range n : Set ℕ)) Ω ^ 2 := by
  let Z : Set (EuclideanSpace ℝ (Fin d)) := z '' (Finset.range n : Set ℕ)
  have hΩ_ne : Ω.Nonempty := hΩ_int.mono interior_subset
  have hbdd := choleskyResidual_bddAbove_of_diag_bddAbove_on hK z n hinj hz
    (diag_bddAbove_of_smooth hΩ_ne hΩ_bdd hK hSmooth)
  rw [residualSupNorm_le_iff hΩ_ne hbdd]
  intro x hx y hy
  have hx_diag := (choleskyResidual_diag_le_quadratic_fillDistance
    hΩ_conv hΩ_int hΩ_bdd hKmin_pos hKmin hK hSmooth z hn hinj hz hx).2
  have hy_diag := (choleskyResidual_diag_le_quadratic_fillDistance
    hΩ_conv hΩ_int hΩ_bdd hKmin_pos hKmin hK hSmooth z hn hinj hz hy).2
  have hM_nonneg : 0 ≤ Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * Metric.fillDistance Z Ω ^ 2 := by
    have : 0 < L := hSmooth.1.1
    have : 0 ≤ L₀ ^ 2 / Kmin := div_nonneg (sq_nonneg _) hKmin_pos.le
    positivity
  calc
    |choleskyResidual K z n x y|
      ≤ Real.sqrt (choleskyResidual K z n x x * choleskyResidual K z n y y) :=
        abs_choleskyResidual_le_sqrt_mul_on hK z n hinj hz hx hy
    _ ≤ Real.sqrt
          ((Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * Metric.fillDistance Z Ω ^ 2) *
            (Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * Metric.fillDistance Z Ω ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul hx_diag hy_diag
          (choleskyResidual_diag_nonneg_on hK z n hinj hz hy) hM_nonneg)
    _ = Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * Metric.fillDistance Z Ω ^ 2 :=
        Real.sqrt_mul_self hM_nonneg

private lemma convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := by
  intro x hx y hy a b ha hb hab j
  have hxj : 0 ≤ x j ∧ x j ≤ 1 := hx j
  have hyj : 0 ≤ y j ∧ y j ≤ 1 := hy j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma interior_unitCube_nonempty (d : ℕ) : (interior (unitCube d)).Nonempty := by
  let center : EuclideanSpace ℝ (Fin d) :=
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ (1 / 2 : ℝ)
  refine ⟨center, mem_interior.mpr ⟨Metric.ball center (1 / 4), fun x hx j ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
  have hcoord : |x j - (1 / 2 : ℝ)| ≤ dist x center := by
    have h1 : ‖(x - center) j‖ ≤ ‖x - center‖ := PiLp.norm_apply_le (x - center) j
    simpa [center, Real.norm_eq_abs, dist_eq_norm] using h1
  have hsub := abs_lt.mp (lt_of_le_of_lt hcoord (Metric.mem_ball.mp hx))
  simp only [mem_Icc]
  constructor <;> linarith

/-- **Uniform tensor-grid quadratic convergence rate (`main.tex:537-542`)**:
for an $m^d$-point uniform tensor grid on $[0, 1]^d$ ($d \ge 1$, $m \ge 1$) and a kernel
strictly positive definite on $[0, 1]^d$ satisfying `IsSmoothDiagonalKernel (unitCube d) K L L₀`
with $K(w, w) \ge K_{\min} > 0$,
$$\|R_n\|_\infty \le \frac{2L + L_0^2 / K_{\min}}{4}\,d^{3/2}\,n^{-2/d} \qquad (n = m^d).$$ -/
theorem unitCube_grid_residualSupNorm_quadratic_le {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L L₀ Kmin : ℝ}
    (hKmin_pos : 0 < Kmin) (hKmin : ∀ w ∈ unitCube d, Kmin ≤ K w w)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : unitCube d ↦ K a b))
    (hSmooth : IsSmoothDiagonalKernel (unitCube d) K L L₀)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hinj : Set.InjOn z (Finset.range (m ^ d)))
    (hrange : z '' (Finset.range (m ^ d) : Set ℕ) = Set.range (unitCubeGridPoint d m)) :
    residualSupNorm (unitCube d) (choleskyResidual K z (m ^ d)) ≤
      ((2 * L + L₀ ^ 2 / Kmin) / 4) * (d : ℝ) ^ ((3 : ℝ) / 2) *
        ((m ^ d : ℕ) : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by
  have hn_pos : 1 ≤ m ^ d := Nat.one_le_pow d m hm
  have hz_mem : ∀ k < m ^ d, z k ∈ unitCube d := by
    intro k hk
    have hmem : z k ∈ z '' (Finset.range (m ^ d) : Set ℕ) :=
      ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), rfl⟩
    rw [hrange] at hmem
    obtain ⟨a, ha⟩ := hmem
    rw [← ha]
    exact unitCubeGridPoint_mem_unitCube hm a
  have hmain := residualSupNorm_le_quadratic_fillDistance (convex_unitCube d)
    (interior_unitCube_nonempty d) (isCompact_unitCube d).isBounded
    hKmin_pos hKmin hK hSmooth z hn_pos hinj hz_mem
  rw [hrange] at hmain
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hfill_sq :
      Metric.fillDistance (Set.range (unitCubeGridPoint d m)) (unitCube d) ^ 2 ≤
        (Real.sqrt d / (2 * (m : ℝ))) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (Metric.fillDistance_nonneg _ _), abs_of_nonneg (by positivity)]
      exact unitCube_grid_fillDistance_le hm)
  have hcoeff_nonneg : 0 ≤ Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) := by
    have : 0 < L := hSmooth.1.1
    have : 0 ≤ L₀ ^ 2 / Kmin := div_nonneg (sq_nonneg _) hKmin_pos.le
    positivity
  have hpow_d : Real.sqrt d * (Real.sqrt d) ^ 2 = (d : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sq_sqrt (Nat.cast_nonneg d), Real.sqrt_eq_rpow, ← Real.rpow_add_one hd_pos.ne']
    norm_num
  have hpow_n : ((m : ℝ)⁻¹) ^ (2 : ℕ) = ((m ^ d : ℕ) : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_neg hm_pos.le,
      Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_mul hm_pos.le]
    congr 1
    norm_num
    field_simp
  calc
    residualSupNorm (unitCube d) (choleskyResidual K z (m ^ d))
      ≤ Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) *
          Metric.fillDistance (Set.range (unitCubeGridPoint d m)) (unitCube d) ^ 2 := hmain
    _ ≤ Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * (Real.sqrt d / (2 * (m : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left hfill_sq hcoeff_nonneg
    _ = ((2 * L + L₀ ^ 2 / Kmin) / 4) * (Real.sqrt d * (Real.sqrt d) ^ 2) *
          ((m : ℝ)⁻¹) ^ (2 : ℕ) := by ring
    _ = ((2 * L + L₀ ^ 2 / Kmin) / 4) * (d : ℝ) ^ ((3 : ℝ) / 2) *
          ((m ^ d : ℕ) : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by rw [hpow_d, hpow_n]

/-- **Complete pivoting quadratic convergence bound (`main.tex:544-547`)**:
let $\Omega \subseteq \overline{B}(c, R) \subset \mathbb{R}^d$ ($d \ge 1$, $R > 0$) be convex with
nonempty interior, and let $K$ be a kernel strictly positive definite on $\Omega$ satisfying
`IsSmoothDiagonalKernel Ω K L L₀` with $K(w, w) \ge K_{\min} > 0$ on $\Omega$. Then for every
$n \ge 2$, the $n$th Cholesky residual under complete pivoting satisfies
$$\|R_n\|_\infty \le \sqrt{d}\left(2L + \frac{L_0^2}{K_{\min}}\right)
  \left(\frac{2R}{n^{1/d} - 1}\right)^2.$$ -/
theorem residualSupNorm_le_quadratic_of_completePivoting {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω)
    (hΩ_int : (interior Ω).Nonempty)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.closedBall c R)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L L₀ Kmin : ℝ}
    (hKmin_pos : 0 < Kmin) (hKmin : ∀ w ∈ Ω, Kmin ≤ K w w)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hSmooth : IsSmoothDiagonalKernel Ω K L L₀)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hcp : IsCompletePivoting Ω K z n) :
    residualSupNorm Ω (choleskyResidual K z n) ≤
      Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) *
        (2 * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)) ^ 2 := by
  classical
  have hΩ_ne : Ω.Nonempty := hΩ_int.mono interior_subset
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_closedBall.subset hΩ_sub
  have hcoeff_nonneg : 0 ≤ Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) := by
    have : 0 < L := hSmooth.1.1
    have : 0 ≤ L₀ ^ 2 / Kmin := div_nonneg (sq_nonneg _) hKmin_pos.le
    positivity
  obtain ⟨i, hi, j, hj, hij, hdist⟩ :=
    exists_distinct_pivots_dist_le hd hn hR z (fun k hk ↦ hΩ_sub (hcp.1 k hk))
  have hdist_sq : dist (z i) (z j) ^ 2 ≤ (2 * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)) ^ 2 := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
    have hden_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow hn_gt_one (div_pos zero_lt_one hd_pos))
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (div_nonneg (by linarith) hden_pos.le)]
      exact hdist)
  suffices hpair : residualSupNorm Ω (choleskyResidual K z n) ≤
      Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist (z i) (z j) ^ 2 from
    hpair.trans (mul_le_mul_of_nonneg_left hdist_sq hcoeff_nonneg)
  by_cases hpos : ∀ k < n, 0 < choleskyResidual K z k (z k) (z k)
  · have hinj_n : Set.InjOn z (Finset.range n) :=
      IsCompletePivoting.injOn_of_diag_pos_on hK hcp.1 hpos
    have hbdd := choleskyResidual_bddAbove_of_diag_bddAbove_on hK z n hinj_n hcp.1
      (diag_bddAbove_of_smooth hΩ_ne hΩ_bdd hK hSmooth)
    suffices hlt : ∀ {a b : ℕ}, a < b → b < n →
        residualSupNorm Ω (choleskyResidual K z n) ≤
          Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist (z a) (z b) ^ 2 by
      rcases lt_trichotomy i j with h1 | rfl | h2
      · exact hlt h1 hj
      · exact (hij rfl).elim
      · rw [dist_comm]; exact hlt h2 hi
    intro a b hab hb
    have hzb_bound : choleskyResidual K z b (z b) (z b) ≤
        Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist (z a) (z b) ^ 2 := by
      rw [dist_comm]
      exact (choleskyResidual_diag_le_quadratic_dist hΩ_conv hΩ_int hKmin_pos hKmin hK hSmooth
        z b (hinj_n.mono (Finset.range_mono hb.le))
        (fun k hk ↦ hcp.1 k (hk.trans hb)) (hcp.1 b hb) hab).2
    rw [residualSupNorm_le_iff hΩ_ne hbdd]
    intro x hx y hy
    have hdiag_le : ∀ w ∈ Ω, choleskyResidual K z n w w ≤
        Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist (z a) (z b) ^ 2 := fun w hw ↦
      calc
        choleskyResidual K z n w w
          ≤ choleskyResidual K z b w w :=
            choleskyResidual_diag_anti_on hK z hb.le hinj_n hcp.1 hw
        _ ≤ choleskyResidual K z b (z b) (z b) := hcp.2 b hb w hw
        _ ≤ Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist (z a) (z b) ^ 2 := hzb_bound
    have hM_nonneg : 0 ≤ Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist (z a) (z b) ^ 2 :=
      mul_nonneg hcoeff_nonneg (sq_nonneg _)
    calc
      |choleskyResidual K z n x y|
        ≤ Real.sqrt (choleskyResidual K z n x x * choleskyResidual K z n y y) :=
          abs_choleskyResidual_le_sqrt_mul_on hK z n hinj_n hcp.1 hx hy
      _ ≤ Real.sqrt
            ((Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist (z a) (z b) ^ 2) *
              (Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist (z a) (z b) ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul (hdiag_le x hx) (hdiag_le y hy)
            (choleskyResidual_diag_nonneg_on hK z n hinj_n hcp.1 hy) hM_nonneg)
      _ = Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) * dist (z a) (z b) ^ 2 :=
          Real.sqrt_mul_self hM_nonneg
  · push Not at hpos
    let m : ℕ := Nat.find hpos
    have hm_spec : m < n ∧ choleskyResidual K z m (z m) (z m) ≤ 0 := Nat.find_spec hpos
    have hpos_lt : ∀ k < m, 0 < choleskyResidual K z k (z k) (z k) := fun k hk ↦ by
      by_contra hle; push Not at hle; exact Nat.find_min hpos hk ⟨hk.trans hm_spec.1, hle⟩
    have hz_m : ∀ k < m, z k ∈ Ω := fun k hk ↦ hcp.1 k (hk.trans hm_spec.1)
    have hinj_m : Set.InjOn z (Finset.range m) :=
      IsCompletePivoting.injOn_of_diag_pos_on hK hz_m hpos_lt
    have hm_zero : choleskyResidual K z m (z m) (z m) = 0 :=
      le_antisymm hm_spec.2
        (choleskyResidual_diag_nonneg_on hK z m hinj_m hz_m (hcp.1 m hm_spec.1))
    have hzero_n : ∀ x ∈ Ω, ∀ y ∈ Ω, choleskyResidual K z n x y = 0 :=
      choleskyResidual_eq_zero_of_step_eq_zero hm_spec.1.le hcp.1
        (fun x hx y hy ↦ hcp.eq_zero_of_pivot_diag_eq_zero hK hm_spec.1 hm_zero hx hy)
    have hsup_zero : residualSupNorm Ω (choleskyResidual K z n) = 0 := by
      apply le_antisymm _ (residualSupNorm_nonneg _ _)
      rw [residualSupNorm_def]
      refine csSup_le ((hΩ_ne.prod hΩ_ne).image _) ?_
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      simp [hzero_n x hx y hy]
    rw [hsup_zero]
    exact mul_nonneg hcoeff_nonneg (sq_nonneg _)

/-- **Complete pivoting asymptotic $\mathcal{O}(n^{-2/d})$ rate (`main.tex:546`)**:
under the hypotheses of `residualSupNorm_le_quadratic_of_completePivoting`, if `z` is a complete
pivoting sequence for all steps $n$, then $\|R_n\|_\infty = \mathcal{O}(n^{-2/d})$ as
$n \to \infty$. -/
theorem residualSupNorm_isBigO_quadratic_completePivoting {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω)
    (hΩ_int : (interior Ω).Nonempty)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.closedBall c R)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L L₀ Kmin : ℝ}
    (hKmin_pos : 0 < Kmin) (hKmin : ∀ w ∈ Ω, Kmin ≤ K w w)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hSmooth : IsSmoothDiagonalKernel Ω K L L₀)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hcp : ∀ n : ℕ, IsCompletePivoting Ω K z n) :
    (fun n : ℕ ↦ residualSupNorm Ω (choleskyResidual K z n)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ) / (d : ℝ))) := by
  rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hcoeff_nonneg : 0 ≤ Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin) := by
    have : 0 < L := hSmooth.1.1
    have : 0 ≤ L₀ ^ 2 / Kmin := div_nonneg (sq_nonneg _) hKmin_pos.le
    positivity
  let C : ℝ := Real.sqrt d * (2 * L + L₀ ^ 2 / Kmin)
  refine Filter.eventually_atTop.mpr ⟨max 2 (Nat.ceil ((2 : ℝ) ^ d)), fun n hn ↦ ?_⟩
  refine ⟨16 * R ^ 2 * C, fun m hm ↦ ?_⟩
  have hm2 : 2 ≤ m := (le_max_left 2 _).trans (hn.trans hm)
  have hm_ge_pow : (2 : ℝ) ^ d ≤ (m : ℝ) :=
    Nat.ceil_le.mp ((le_max_right 2 _).trans (hn.trans hm))
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hm2)
  have hpow_ge_two : (2 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    calc
      (2 : ℝ) = ((2 : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul (by norm_num)]
        have hmul : (d : ℝ) * ((1 : ℝ) / (d : ℝ)) = 1 := by field_simp
        rw [hmul, Real.rpow_one]
      _ ≤ (m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hm_ge_pow (div_nonneg zero_le_one hd_pos.le)
  have hden_ge : (1 / 2 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤
      (m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1 := by linarith
  have hden_pos : 0 < (1 / 2 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by positivity
  have hquot : 2 * R / ((m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1) ≤
      4 * R * ((m : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ := by
    calc
      2 * R / ((m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)
        ≤ 2 * R / ((1 / 2 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (d : ℝ))) :=
          div_le_div_of_nonneg_left (by linarith) hden_pos hden_ge
      _ = 4 * R * ((m : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ := by ring
  have hquot_sq : (2 * R / ((m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)) ^ 2 ≤
      16 * R ^ 2 * (m : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by
    have hsq : (2 * R / ((m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)) ^ 2 ≤
        (4 * R * ((m : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), abs_of_nonneg (by positivity)]
        exact hquot)
    have hpow : (((m : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹) ^ 2 = (m : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_neg hm_pos.le, ← Real.rpow_mul hm_pos.le]
      congr 1; ring
    calc
      (2 * R / ((m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)) ^ 2
        ≤ (4 * R * ((m : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹) ^ 2 := hsq
      _ = 16 * R ^ 2 * (((m : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹) ^ 2 := by ring
      _ = 16 * R ^ 2 * (m : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by rw [hpow]
  have hbound := residualSupNorm_le_quadratic_of_completePivoting hd hm2 hΩ_conv hΩ_int
    hR hΩ_sub hKmin_pos hKmin hK hSmooth z (hcp m)
  rw [Real.norm_of_nonneg (residualSupNorm_nonneg _ _),
    Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le _)]
  calc
    residualSupNorm Ω (choleskyResidual K z m)
      ≤ C * (2 * R / ((m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)) ^ 2 := hbound
    _ ≤ C * (16 * R ^ 2 * (m : ℝ) ^ (-(2 : ℝ) / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hquot_sq hcoeff_nonneg
    _ = 16 * R ^ 2 * C * (m : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by ring

end QuadraticRates

/-! ### 5. Gaussian Kernel Quadratic Lower-Bound Sharpness Example (`main.tex:567-585`) -/

section GaussianSharpness

/-- The one-dimensional Gaussian kernel $K(x, y) = \exp(-(x - y)^2 / (2\sigma^2))$
(`main.tex:569`). -/
@[expose] noncomputable def gaussianKernel1D (σ x y : ℝ) : ℝ :=
  Real.exp (-((x - y) ^ 2 / (2 * σ ^ 2)))

/-- Definitional unfolding of `gaussianKernel1D`. -/
theorem gaussianKernel1D_def (σ x y : ℝ) :
    gaussianKernel1D σ x y = Real.exp (-((x - y) ^ 2 / (2 * σ ^ 2))) := rfl

/-- Pointwise identification of `gaussianKernel1D` with `RadialBasis.gaussianKernel`. -/
theorem gaussianKernel1D_eq_gaussianKernel (σ x y : ℝ) :
    gaussianKernel1D σ x y = RadialBasis.gaussianKernel (1 / (2 * σ ^ 2)) x y := by
  rw [gaussianKernel1D_def, RadialBasis.gaussianKernel_def, Real.norm_eq_abs, sq_abs]
  ring_nf

/-- For every $\sigma > 0$, `gaussianKernel1D σ` is strictly positive definite on $\mathbb{R}$. -/
theorem isStrictlyPosDefKernel_gaussianKernel1D {σ : ℝ} (hσ : 0 < σ) :
    Matrix.IsStrictlyPosDefKernel (gaussianKernel1D σ) := by
  have hfun :
      gaussianKernel1D σ = RadialBasis.gaussianKernel (1 / (2 * σ ^ 2)) (E := ℝ) := by
    ext x y
    exact gaussianKernel1D_eq_gaussianKernel σ x y
  rw [hfun]
  exact RadialBasis.isStrictlyPosDefKernel_gaussianKernel (by positivity)

private lemma exp_neg_le_one_sub_add_half_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (-1 + t + Real.exp (-t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (0 - 1 + 2 * t ^ (2 - 1) / 2) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2))
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      HasDerivAt.comp t (Real.hasDerivAt_exp (-t)) (hasDerivAt_id t).neg
    convert h1.sub h2 using 1
    ring
  have hf_mono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf_deriv t (interior_subset ht)).deriv]
      linarith [Real.one_sub_le_exp_neg t]
  have hle : f 0 ≤ f u := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  dsimp only [f] at hle
  norm_num at hle
  linarith

/-- **One-step diagonal residual of the $1\mathrm{D}$ Gaussian kernel (`main.tex:573-574`)**:
after a single Cholesky step at pivot $z \in \mathbb{R}$,
$$R_1(x, x) = 1 - \exp\!\left(-\frac{(x - z)^2}{\sigma^2}\right).$$ -/
theorem gaussianKernel1D_choleskyResidual_one_diag (σ x z : ℝ) :
    choleskyResidual (gaussianKernel1D σ) (fun _ ↦ z) 1 x x =
      1 - Real.exp (-((x - z) ^ 2 / σ ^ 2)) := by
  simp only [choleskyResidual_succ, choleskyResidual_zero, gaussianKernel1D_def,
    sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, div_one]
  rw [← Real.exp_add]
  congr 2
  have hsq : (z - x) ^ 2 = (x - z) ^ 2 := by ring
  rw [hsq]
  ring

/-- **Quadratic two-sided Taylor bounds for the Gaussian kernel (`main.tex:578-579`)**:
$$\frac{(x - z)^2}{\sigma^2} - \frac{(x - z)^4}{2\sigma^4}
  \le R_1(x, x) \le \frac{(x - z)^2}{\sigma^2}.$$ -/
theorem gaussianKernel1D_choleskyResidual_one_diag_bounds (σ x z : ℝ) :
    (x - z) ^ 2 / σ ^ 2 - (x - z) ^ 4 / (2 * σ ^ 4) ≤
        choleskyResidual (gaussianKernel1D σ) (fun _ ↦ z) 1 x x ∧
      choleskyResidual (gaussianKernel1D σ) (fun _ ↦ z) 1 x x ≤
        (x - z) ^ 2 / σ ^ 2 := by
  rw [gaussianKernel1D_choleskyResidual_one_diag]
  let u : ℝ := (x - z) ^ 2 / σ ^ 2
  have hu_nonneg : 0 ≤ u := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hu_sq : u ^ 2 / 2 = (x - z) ^ 4 / (2 * σ ^ 4) := by dsimp only [u]; ring
  have hlower_exp : 1 - u ≤ Real.exp (-u) := Real.one_sub_le_exp_neg u
  have hupper_exp : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := exp_neg_le_one_sub_add_half_sq hu_nonneg
  rw [← hu_sq]
  exact ⟨by linarith, by linarith⟩

/-- **Quadratic lower-bound sharpness (`main.tex:581-584`)**:
for any $\sigma > 0$, there exist constants $c_\sigma > 0$ and $r_\sigma > 0$ such that
$$c_\sigma |x - z|^2 \le R_1(x, x) \qquad \text{whenever } |x - z| \le r_\sigma.$$ -/
theorem gaussianKernel1D_choleskyResidual_one_diag_lower {σ : ℝ} (hσ : 0 < σ) :
    ∃ c > 0, ∃ r > 0, ∀ x z : ℝ, |x - z| ≤ r →
      c * |x - z| ^ 2 ≤ choleskyResidual (gaussianKernel1D σ) (fun _ ↦ z) 1 x x := by
  refine ⟨1 / (2 * σ ^ 2), by positivity, σ, hσ, fun x z hxz ↦ ?_⟩
  have hlower := (gaussianKernel1D_choleskyResidual_one_diag_bounds σ x z).1
  have hsq_le : (x - z) ^ 2 ≤ σ ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos hσ]; exact hxz)
  have hquart : (x - z) ^ 4 / (2 * σ ^ 4) ≤ (x - z) ^ 2 / (2 * σ ^ 2) := by
    have hnum : (x - z) ^ 4 ≤ (x - z) ^ 2 * σ ^ 2 := by
      have : (x - z) ^ 4 = (x - z) ^ 2 * (x - z) ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
    calc
      (x - z) ^ 4 / (2 * σ ^ 4)
        ≤ ((x - z) ^ 2 * σ ^ 2) / (2 * σ ^ 4) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = (x - z) ^ 2 / (2 * σ ^ 2) := by field_simp
  have hhalf : (1 / (2 * σ ^ 2)) * |x - z| ^ 2 =
      (x - z) ^ 2 / σ ^ 2 - (x - z) ^ 2 / (2 * σ ^ 2) := by
    rw [sq_abs]
    ring
  linarith

end GaussianSharpness

end Papers.arxiv_2509_13582

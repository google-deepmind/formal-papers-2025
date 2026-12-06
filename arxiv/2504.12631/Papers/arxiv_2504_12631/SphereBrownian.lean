module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Geometry-preserving
   Numerical Scheme for Riemannian Stochastic Differential Equations", arXiv:2504.12631v1,
   https://arxiv.org/abs/2504.12631v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12631.Convergence
public import Papers.arxiv_2504_12631.ManifoldItoFormula
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace

import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical Brownian Motion Itô Formula, Benchmark Observable, and Curved-Sphere Witness

This module specializes the manifold SDE Itô formula to Brownian motion on the unit sphere
`S^n ⊂ ℝ^{n+1}`, evaluates the benchmark observable `f(x) = (1/2) x_{n+1}^2`, and constructs an
explicit curved-sphere `IsManifoldSDESolution` witness on `S^{n+1} ⊂ ℝ^{n+2}` over canonical
Wiener space `MultiWienerSpace (Fin 1)` together with its joint-hypothesis Theorem 2 strong
convergence instantiation under standard Lean axioms.

## Main declarations

* `sphereProjMatrix`, `sum_sphereDiff_mul_eq_sphereProjMatrix`,
  `sum_fderiv_fderiv_sphereDiff_eq_trace`: ambient tangent projection matrix `P(x) = I - x xᵀ` and
  spherical quadratic-variation trace identity.
* `sphereItoProcessRHS`, `sphere_brownian_ito_formula`: spherical Brownian motion Itô formula
  (`eq:BW-ISDE`, `eq:def_ST`).
* `sphereLastCoordSqHalf`, `sphere_brownian_ito_lastCoordSqHalf`: Section 6.2 benchmark
  observable `f(x) = (1/2) x_{n+1}^2`.
* `isFilteredIndepPreBrownian_multiWienerCoord`, `greatCircleDiff`, `greatCirclePath`,
  `isManifoldSDESolution_greatCircle`, `greatCircle_ito_formula`,
  `greatCircle_strongOrder_expEMPath_le`, `greatCircle_strongOrder_expEMPathAlg1_le`:
  curved-sphere (`S^{n+1}`) non-vacuity witness on canonical Wiener space.

## Source correspondence

* Section 6.1 (`eq:BW-ISDE`, `eq:def_ST`) and Section 6.2 (`f(x) = (1/2) x_{n+1}^2`) of Wang and
  Solo (arXiv:2504.12631v1).

## Formalization Notes

* None in this module.
-/

public section
noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2504_12631

/-! ### 1. Spherical tangent projection matrix and quadratic-variation trace identity -/
section SphericalProjectionMatrix

/-- Ambient tangent projection matrix `P(x) = I - x xᵀ` on `ℝ^{n+1}`. -/
def sphereProjMatrix (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) - x.ofLp i * x.ofLp j

/-- Definitional unfolding of `sphereProjMatrix`. -/
theorem sphereProjMatrix_def (n : ℕ) : sphereProjMatrix n =
    fun x ↦ Matrix.of fun i j ↦ (if i = j then 1 else 0) - x.ofLp i * x.ofLp j := by
  ext x i j; rfl

/-- Entrywise evaluation of `sphereProjMatrix n x`. -/
@[simp, grind =] theorem sphereProjMatrix_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (i j : Fin (n + 1)) :
    sphereProjMatrix n x i j = (if i = j then 1 else 0) - x.ofLp i * x.ofLp j := by
  simp [sphereProjMatrix_def]

/-- Rank-one outer-product representation `sphereProjMatrix n x = 1 - x xᵀ`. -/
theorem sphereProjMatrix_eq_one_sub_vecMulVec (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereProjMatrix n x = 1 - Matrix.vecMulVec x.ofLp x.ofLp := by
  ext i j; simp [Matrix.one_apply, Matrix.vecMulVec_apply]

/-- Symmetry of the spherical projection matrix `sphereProjMatrix n x`. -/
@[simp] theorem sphereProjMatrix_transpose (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (sphereProjMatrix n x)ᵀ = sphereProjMatrix n x := by
  ext i j; simp only [Matrix.transpose_apply, sphereProjMatrix_apply, eq_comm, mul_comm]

/-- Entrywise quadratic-variation identity `∑_j (P(x)e_j)_i (P(x)e_j)_{i'} = P(x)_{i, i'}` on
`S^n`. -/
theorem sum_sphereDiff_mul_eq_sphereProjMatrix {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ zeroLocus (sphereConstraint n)) (i i' : Fin (n + 1)) :
    (∑ j : Fin (n + 1), (sphereDiff n j x).ofLp i * (sphereDiff n j x).ofLp i') =
      sphereProjMatrix n x i i' := by
  have h := sum_inner_sphereDiff_mul hx (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1)
  have hlhs (j : Fin (n + 1)) : inner ℝ (EuclideanSpace.single i 1) (sphereDiff n j x) *
      inner ℝ (EuclideanSpace.single i' 1) (sphereDiff n j x) =
      (sphereDiff n j x).ofLp i * (sphereDiff n j x).ofLp i' := by
    simp [EuclideanSpace.inner_single_left]
  simp_rw [hlhs] at h
  rw [h, tangentProj_sphereConstraint hx, inner_sub_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, real_inner_smul_right, EuclideanSpace.inner_single_left]
  simp [sphereProjMatrix_apply, EuclideanSpace.single, mul_comm]

/-- Spherical Hessian-projection trace identity: on `S^n`,
`∑_j D²f(x)(P(x)e_j, P(x)e_j) = tr(∇²f(x) P(x))`. -/
theorem sum_fderiv_fderiv_sphereDiff_eq_trace {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ zeroLocus (sphereConstraint n)) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    (∑ j : Fin (n + 1), fderiv ℝ (fderiv ℝ f) x (sphereDiff n j x) (sphereDiff n j x)) =
      Matrix.trace (hessianMatrix f x * sphereProjMatrix n x) := by
  simp_rw [fderiv_fderiv_eq_sum_hessianMatrix]; rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans ?_
  have hpull (i i' : Fin (n + 1)) : (∑ j : Fin (n + 1),
      hessianMatrix f x i i' * (sphereDiff n j x).ofLp i * (sphereDiff n j x).ofLp i') =
      hessianMatrix f x i i' * sphereProjMatrix n x i' i := by
    rw [show (∑ j : Fin (n + 1), hessianMatrix f x i i' * (sphereDiff n j x).ofLp i *
        (sphereDiff n j x).ofLp i') = hessianMatrix f x i i' * ∑ j : Fin (n + 1),
        (sphereDiff n j x).ofLp i * (sphereDiff n j x).ofLp i' by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      sum_sphereDiff_mul_eq_sphereProjMatrix hx]
    congr 1; simp only [sphereProjMatrix_apply, eq_comm, mul_comm]
  simp_rw [hpull, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
end SphericalProjectionMatrix

/-! ### 2. Spherical Brownian motion Itô formula (`eq:def_ST`) -/
section SphericalItoFormula

/-- Right-hand side `S_t` of the spherical Brownian motion Itô formula (`eq:def_ST`). -/
def sphereItoProcessRHS {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin (n + 1) → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : Ω → EuclideanSpace ℝ (Fin (n + 1))) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (t : ℝ≥0) (ω₀ : Ω) : ℝ :=
  f (x₀ ω₀) +
    ∑ j : Fin (n + 1), (hW.coord_isFilteredPreBrownianReal j).itoIntegral
      (fun s ω' ↦ inner ℝ (gradient f (x s ω')) (sphereDiff n j (x s ω'))) t ω₀ +
    ∫ s in Set.Ioc 0 t,
      (- ((n : ℝ) / 2) * inner ℝ (gradient f (x s ω₀)) (x s ω₀) +
        (1 / 2 : ℝ) * Matrix.trace (hessianMatrix f (x s ω₀) * sphereProjMatrix n (x s ω₀)))
      ∂nnvolume

/-- Definitional unfolding of `sphereItoProcessRHS`. -/
theorem sphereItoProcessRHS_def {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin (n + 1) → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : Ω → EuclideanSpace ℝ (Fin (n + 1))) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    sphereItoProcessRHS hW x x₀ f = fun t ω₀ ↦
      f (x₀ ω₀) +
        ∑ j : Fin (n + 1), (hW.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ inner ℝ (gradient f (x s ω')) (sphereDiff n j (x s ω'))) t ω₀ +
        ∫ s in Set.Ioc 0 t,
          (- ((n : ℝ) / 2) * inner ℝ (gradient f (x s ω₀)) (x s ω₀) +
            (1 / 2 : ℝ) *
              Matrix.trace (hessianMatrix f (x s ω₀) * sphereProjMatrix n (x s ω₀)))
          ∂nnvolume := by
  rfl

/-- Pointwise evaluation of `sphereItoProcessRHS`. -/
@[simp] theorem sphereItoProcessRHS_apply {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin (n + 1) → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : Ω → EuclideanSpace ℝ (Fin (n + 1))) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (t : ℝ≥0) (ω₀ : Ω) :
    sphereItoProcessRHS hW x x₀ f t ω₀ =
      f (x₀ ω₀) +
        ∑ j : Fin (n + 1), (hW.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ inner ℝ (gradient f (x s ω')) (sphereDiff n j (x s ω'))) t ω₀ +
        ∫ s in Set.Ioc 0 t,
          (- ((n : ℝ) / 2) * inner ℝ (gradient f (x s ω₀)) (x s ω₀) +
            (1 / 2 : ℝ) *
              Matrix.trace (hessianMatrix f (x s ω₀) * sphereProjMatrix n (x s ω₀)))
          ∂nnvolume := by
  rfl

/-- Spherical Brownian motion Itô formula (`eq:def_ST`): for any `C²` test function
`f : ℝ^{n+1} → ℝ` and any solution `x` of the spherical Brownian motion SDE (`eq:BW-ISDE`) on
`S^n`, `f(x_t) = sphereItoProcessRHS hW x x₀ f t` `P`-almost surely simultaneously for all `t`. -/
theorem sphere_brownian_ito_formula {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin (n + 1) → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin (n + 1), ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀))
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + 1))}
    {x₀ : Ω → EuclideanSpace ℝ (Fin (n + 1))}
    (hsol : IsManifoldSDESolution (sphereConstraint n) ℱ W P
      (fun j ↦ hW.coord_isFilteredPreBrownianReal j) (sphereDrift n) (sphereDiff n) x x₀)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω₀ ∂P, ∀ t : ℝ≥0, f (x t ω₀) = sphereItoProcessRHS hW x x₀ f t ω₀ := by
  have hbdd : ∀ y ∈ zeroLocus (sphereConstraint n), ‖y‖ ≤ 1 := fun y hy ↦
    (mem_zeroLocus_sphereConstraint_iff.mp hy).le
  have hito := manifold_sde_ito_formula hW hW_cont hbdd (hasCoeffBound_sphere n) hsol hf
  filter_upwards [hito, hsol.mem_zeroLocus] with ω₀ hω hmem t
  rw [hω t, sphereItoProcessRHS_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  have hs := hmem s
  rw [sphereDrift_apply, zero_add, stratToItoDrift_sphereDiff hs, real_inner_smul_right,
    sum_fderiv_fderiv_sphereDiff_eq_trace hs f]
end SphericalItoFormula

/-! ### 3. Section 6.2 benchmark observable `f(x) = (1/2) x_{n+1}^2` -/
section BenchmarkObservable

/-- Section 6.2 benchmark observable `f(x) = (1/2) x_{n+1}^2` on `ℝ^{n+1}`. -/
def sphereLastCoordSqHalf (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (1 / 2 : ℝ) * (x.ofLp (Fin.last n)) ^ 2

/-- Definitional unfolding of `sphereLastCoordSqHalf`. -/
theorem sphereLastCoordSqHalf_def (n : ℕ) :
    sphereLastCoordSqHalf n = fun x ↦ (1 / 2 : ℝ) * (x.ofLp (Fin.last n)) ^ 2 := by
  rfl

/-- Pointwise evaluation of `sphereLastCoordSqHalf`. -/
@[simp, grind =] theorem sphereLastCoordSqHalf_apply (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereLastCoordSqHalf n x = (1 / 2 : ℝ) * (x.ofLp (Fin.last n)) ^ 2 := by
  rfl

/-- Global `C²` regularity of `sphereLastCoordSqHalf n`. -/
theorem contDiff_sphereLastCoordSqHalf (n : ℕ) : ContDiff ℝ 2 (sphereLastCoordSqHalf n) := by
  rw [sphereLastCoordSqHalf_def]
  exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).contDiff.pow 2).const_smul
    (1 / 2 : ℝ))

private lemma hasFDerivAt_sphereLastCoordSqHalf (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (sphereLastCoordSqHalf n)
      (x.ofLp (Fin.last n) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)) x := by
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have hsq := ((p.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
  refine hsq.congr_fderiv ?_
  ext v; simp [p]; ring

/-- Gradient `∇(sphereLastCoordSqHalf n)(x) = x_{n+1} • e_{n+1}`. -/
theorem gradient_sphereLastCoordSqHalf (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    gradient (sphereLastCoordSqHalf n) x =
      x.ofLp (Fin.last n) • EuclideanSpace.single (Fin.last n) 1 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, (hasFDerivAt_sphereLastCoordSqHalf n x).fderiv,
    real_inner_smul_left, EuclideanSpace.inner_single_left, RCLike.conj_to_real]
  simp

/-- Hessian matrix `(∇²(sphereLastCoordSqHalf n)(x))_{i, j} = δ_{i, n+1} δ_{j, n+1}`. -/
theorem hessianMatrix_sphereLastCoordSqHalf (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (i j : Fin (n + 1)) :
    hessianMatrix (sphereLastCoordSqHalf n) x i j =
      if i = Fin.last n ∧ j = Fin.last n then 1 else 0 := by
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  let B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    p.smulRight p
  have hdf : fderiv ℝ (sphereLastCoordSqHalf n) = B := by
    ext y v; rw [(hasFDerivAt_sphereLastCoordSqHalf n y).fderiv]; simp [B, p]
  rw [hessianMatrix_apply, hdf, B.fderiv]
  simp only [B, p, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
    smul_apply, smul_eq_mul, EuclideanSpace.single]
  by_cases hi : i = Fin.last n <;> by_cases hj : j = Fin.last n <;> simp [hi, hj]

/-- Simplified spherical Brownian motion Itô formula for the Section 6.2 benchmark observable
`f(x) = (1/2) x_{n+1}^2`:
`tr(∇²f(x) P(x)) = 1 - x_{n+1}^2` and `-(n/2) ⟪∇f(x), x⟫ = -(n/2) x_{n+1}^2`, yielding
drift integrand `(1/2)(1 - (n + 1) x_{n+1}^2)`. -/
theorem sphere_brownian_ito_lastCoordSqHalf {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin (n + 1) → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin (n + 1), ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀))
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + 1))}
    {x₀ : Ω → EuclideanSpace ℝ (Fin (n + 1))}
    (hsol : IsManifoldSDESolution (sphereConstraint n) ℱ W P
      (fun j ↦ hW.coord_isFilteredPreBrownianReal j) (sphereDrift n) (sphereDiff n) x x₀) :
    ∀ᵐ ω₀ ∂P, ∀ t : ℝ≥0,
      sphereLastCoordSqHalf n (x t ω₀) = sphereLastCoordSqHalf n (x₀ ω₀) +
        ∑ j : Fin (n + 1), (hW.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ (x s ω').ofLp (Fin.last n) *
            ((if j = Fin.last n then (1 : ℝ) else 0) -
              (x s ω').ofLp j * (x s ω').ofLp (Fin.last n))) t ω₀ +
        ∫ s in Set.Ioc 0 t,
          (1 / 2 : ℝ) * (1 - ((n : ℝ) + 1) * ((x s ω₀).ofLp (Fin.last n)) ^ 2) ∂nnvolume := by
  have hito := sphere_brownian_ito_formula hW hW_cont hsol (contDiff_sphereLastCoordSqHalf n)
  have hstoch (j : Fin (n + 1)) :
      (fun s ω' ↦ inner ℝ (gradient (sphereLastCoordSqHalf n) (x s ω'))
        (sphereDiff n j (x s ω'))) =
      fun s ω' ↦ (x s ω').ofLp (Fin.last n) *
        ((if j = Fin.last n then (1 : ℝ) else 0) -
          (x s ω').ofLp j * (x s ω').ofLp (Fin.last n)) := by
    ext s ω'
    rw [gradient_sphereLastCoordSqHalf, real_inner_smul_left, sphereDiff_apply, inner_sub_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left, EuclideanSpace.single]
    simp [eq_comm]
  have hinner (y : EuclideanSpace ℝ (Fin (n + 1))) :
      inner ℝ (gradient (sphereLastCoordSqHalf n) y) y = (y.ofLp (Fin.last n)) ^ 2 := by
    rw [gradient_sphereLastCoordSqHalf, real_inner_smul_left, EuclideanSpace.inner_single_left,
      RCLike.conj_to_real, one_mul, sq]
  have htrace (y : EuclideanSpace ℝ (Fin (n + 1))) :
      Matrix.trace (hessianMatrix (sphereLastCoordSqHalf n) y * sphereProjMatrix n y) =
        1 - (y.ofLp (Fin.last n)) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      hessianMatrix_sphereLastCoordSqHalf, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (Fin.last n) (fun i _ hi ↦ Finset.sum_eq_zero fun k _ ↦ by
        simp [hi]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (Fin.last n) (fun k _ hk ↦ by simp [hk])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [sphereProjMatrix_apply, sq]
  filter_upwards [hito] with ω₀ hω t
  have ht := hω t
  rw [sphereItoProcessRHS_apply] at ht
  simp_rw [hstoch, hinner, htrace] at ht
  rw [ht]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  ring
end BenchmarkObservable

/-! ### 4. Curved-sphere (`S^{n+1} ⊂ ℝ^{n+2}`) non-vacuity witness on canonical Wiener space -/
section CurvedSphereWitness

/-- The coordinate Brownian motions on `MultiWienerSpace κ` form an `IsFilteredIndepPreBrownian`
family relative to `multiWienerFiltration κ` under `multiWienerMeasure κ`. -/
theorem isFilteredIndepPreBrownian_multiWienerCoord (κ : Type*) [Fintype κ] :
    IsFilteredIndepPreBrownian (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) := by
  refine ⟨isProbabilityMeasure_multiWienerMeasure κ,
    fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
    fun k ↦ adapted_multiWienerCoord k, fun s t hst ↦ ⟨iIndepFun_sub_multiWienerCoord, ?_⟩⟩
  have hcm : MeasurableSpace.comap
      (fun (ω : MultiWienerSpace κ) (k : κ) ↦
        multiWienerCoord k t ω - multiWienerCoord k s ω) inferInstance =
      ⨆ k : κ, MeasurableSpace.comap (multiWienerCoord k t - multiWienerCoord k s)
        inferInstance := by
    change MeasurableSpace.comap
      (fun (ω : MultiWienerSpace κ) (k : κ) ↦ (multiWienerCoord k t - multiWienerCoord k s) ω)
      (⨆ k : κ, MeasurableSpace.comap (fun v : κ → ℝ ↦ v k) inferInstance) = _
    rw [MeasurableSpace.comap_iSup]; congr 1; ext k; rw [MeasurableSpace.comap_comp]
  rw [hcm]
  exact indep_iSup_comap_sub_multiWienerFiltration hst

private lemma sum_ite_two_fin (n : ℕ) (a b : ℝ) :
    (∑ i : Fin (n + 2), if i = 0 then a else if i = 1 then b else 0) = a + b := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 2)))]
  simp only [ite_true]
  rw [Finset.sum_eq_single (1 : Fin (n + 2))]
  · simp [h01.symm]
  · intro i hi hne; simp [(Finset.mem_erase.mp hi).1, hne]
  · intro h1; exact absurd (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩) h1

private lemma norm_sq_smul_zero_add_smul_one (n : ℕ) (a b : ℝ) :
    ‖a • EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ) +
      b • EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm (i : Fin (n + 2)) :
      ((a • EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ) +
        b • EuclideanSpace.single 1 1).ofLp i) ^ 2 =
        if i = 0 then a ^ 2 else if i = 1 then b ^ 2 else 0 := by
    by_cases hi0 : i = 0
    · subst hi0; simp [EuclideanSpace.single, h01]
    · by_cases hi1 : i = 1
      · subst hi1; simp [EuclideanSpace.single, h01.symm]
      · simp [EuclideanSpace.single, hi0, hi1]
  simp_rw [hterm, sum_ite_two_fin]

private lemma sq_zero_add_sq_one_le_norm_sq (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 ≤ ‖x‖ ^ 2 := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
  rw [EuclideanSpace.real_norm_sq_eq]
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (n + 2)))
    (fun i ↦ (x.ofLp i) ^ 2) (Finset.mem_univ (0 : Fin (n + 2)))
  have h2 := Finset.single_le_sum (f := fun i ↦ (x.ofLp i) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)
  linarith

/-- Planar rotation diffusion field `α₀(x) = -x₁ e₀ + x₀ e₁` tangent to `S^{n+1} ⊂ ℝ^{n+2}`. -/
def greatCircleDiff (n : ℕ) (_ : Fin 1) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  (- x.ofLp 1) • EuclideanSpace.single 0 1 + x.ofLp 0 • EuclideanSpace.single 1 1

/-- Definitional unfolding of `greatCircleDiff`. -/
theorem greatCircleDiff_def (n : ℕ) (j : Fin 1) :
    greatCircleDiff n j = fun x ↦
      (- x.ofLp 1) • EuclideanSpace.single 0 1 + x.ofLp 0 • EuclideanSpace.single 1 1 := by
  rfl

/-- Pointwise evaluation of `greatCircleDiff`. -/
@[simp, grind =] theorem greatCircleDiff_apply (n : ℕ) (j : Fin 1)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    greatCircleDiff n j x =
      (- x.ofLp 1) • EuclideanSpace.single 0 1 + x.ofLp 0 • EuclideanSpace.single 1 1 := by
  rfl

/-- Coordinate representation of `greatCircleDiff n j x`. -/
theorem greatCircleDiff_ofLp (n : ℕ) (j : Fin 1) (x : EuclideanSpace ℝ (Fin (n + 2)))
    (i : Fin (n + 2)) :
    (greatCircleDiff n j x).ofLp i =
      if i = 0 then - x.ofLp 1 else if i = 1 then x.ofLp 0 else 0 := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
  rw [greatCircleDiff_apply]
  by_cases hi0 : i = 0
  · subst hi0; simp [EuclideanSpace.single, h01]
  · by_cases hi1 : i = 1
    · subst hi1; simp [EuclideanSpace.single, h01.symm]
    · simp [EuclideanSpace.single, hi0, hi1]

/-- Global differentiability of `greatCircleDiff n j`. -/
theorem differentiable_greatCircleDiff (n : ℕ) (j : Fin 1) :
    Differentiable ℝ (greatCircleDiff n j) := by
  rw [greatCircleDiff_def]
  have hp0 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin (n + 2)) ↦ x.ofLp 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 2) ↦ ℝ) 0).differentiable
  have hp1 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin (n + 2)) ↦ x.ofLp 1) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 2) ↦ ℝ) 1).differentiable
  exact (hp1.neg.smul (differentiable_const _)).add (hp0.smul (differentiable_const _))

/-- Explicit Fréchet derivative of `greatCircleDiff n j`. -/
theorem fderiv_greatCircleDiff (n : ℕ) (j : Fin 1) (x v : EuclideanSpace ℝ (Fin (n + 2))) :
    fderiv ℝ (greatCircleDiff n j) x v = greatCircleDiff n j v := by
  let L : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
    (- (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 2) ↦ ℝ) 1)).smulRight
        (EuclideanSpace.single 0 1) +
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 2) ↦ ℝ) 0).smulRight
        (EuclideanSpace.single 1 1)
  have hL : greatCircleDiff n j = L := by
    ext y i
    simp [L, greatCircleDiff_apply]
  rw [hL, L.fderiv]

/-- Stratonovich-to-Itô correction drift for `greatCircleDiff n`:
`α_d(x) = - (1/2) (x₀ e₀ + x₁ e₁)`. -/
theorem stratToItoDrift_greatCircleDiff (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    stratToItoDrift (greatCircleDiff n) x =
      (- (1 / 2 : ℝ)) • (x.ofLp 0 • EuclideanSpace.single 0 1 +
        x.ofLp 1 • EuclideanSpace.single 1 1) := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
  rw [stratToItoDrift_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, fderiv_greatCircleDiff]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, greatCircleDiff_ofLp]
  by_cases hi0 : i = 0
  · subst hi0; simp [EuclideanSpace.single, h01]
  · by_cases hi1 : i = 1
    · subst hi1; simp [EuclideanSpace.single, h01.symm]
    · simp [EuclideanSpace.single, hi0, hi1]

private lemma stratToItoDrift_greatCircleDiff_eq (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1 + 1))) :
    @stratToItoDrift (n + 1) 1 1 (greatCircleDiff n) x =
      stratToItoDrift (greatCircleDiff n) x := by
  rw [stratToItoDrift_apply, stratToItoDrift_apply]

/-- Tangency of `(sphereDrift (n + 1), greatCircleDiff n)` along `S^{n+1} ⊂ ℝ^{n+2}`. -/
theorem isTangentCoeff_greatCircle (n : ℕ) :
    IsTangentCoeff (sphereConstraint (n + 1)) (sphereDrift (n + 1)) (greatCircleDiff n) := by
  rw [isTangentCoeff_iff]
  intro (x : EuclideanSpace ℝ (Fin (n + 2))) _
  refine ⟨by simp [(tangentSpace (sphereConstraint (n + 1)) x).zero_mem], fun _ ↦ ?_⟩
  rw [mem_tangentSpace_sphereConstraint_iff, greatCircleDiff_apply, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]
  simp only [RCLike.conj_to_real]
  ring

/-- Norm bound `‖greatCircleDiff n j x‖ ≤ ‖x‖` in `ℝ^{n+2}`. -/
theorem norm_greatCircleDiff_le (n : ℕ) (j : Fin 1) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖greatCircleDiff n j x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  have hterm (i : Fin (n + 2)) : ((greatCircleDiff n j x).ofLp i) ^ 2 =
      if i = 0 then (x.ofLp 1) ^ 2 else if i = 1 then (x.ofLp 0) ^ 2 else 0 := by
    rw [greatCircleDiff_ofLp]
    by_cases hi0 : i = 0
    · simp [hi0]
    · by_cases hi1 : i = 1
      · simp [hi1]
      · simp [hi0, hi1]
  simp_rw [hterm, sum_ite_two_fin]
  linarith [sq_zero_add_sq_one_le_norm_sq n x]

/-- Uniform coefficient bound (`C = 1`) for `(sphereDrift (n + 1), greatCircleDiff n)` on
`S^{n+1}`. -/
theorem hasCoeffBound_greatCircle (n : ℕ) :
    HasCoeffBound (sphereConstraint (n + 1)) (sphereDrift (n + 1))
      (stratToItoDrift (greatCircleDiff n)) (greatCircleDiff n) 1 := by
  rw [hasCoeffBound_iff]
  refine ⟨one_pos, fun (x : EuclideanSpace ℝ (Fin (n + 2))) hx ↦ ⟨?_, ?_, ?_⟩⟩
  · simp only [sphereDrift_apply, norm_zero]; positivity
  · have hx1 : ‖x‖ = 1 := mem_zeroLocus_sphereConstraint_iff.mp hx
    have hnorm_sub : ‖x.ofLp 0 • EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ) +
        x.ofLp 1 • EuclideanSpace.single 1 1‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_smul_zero_add_smul_one]
      calc (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 ≤ ‖x‖ ^ 2 := sq_zero_add_sq_one_le_norm_sq n x
        _ = 1 := by rw [hx1, one_pow]
    rw [stratToItoDrift_greatCircleDiff_eq, stratToItoDrift_greatCircleDiff, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    linarith
  · intro j
    exact (norm_greatCircleDiff_le n j x).trans_eq (mem_zeroLocus_sphereConstraint_iff.mp hx)

/-- Uniform Lipschitz continuity (`L = 1`) for `(sphereDrift (n + 1), greatCircleDiff n)` on
`S^{n+1}`. -/
theorem hasCoeffLipschitz_greatCircle (n : ℕ) :
    HasCoeffLipschitz (sphereConstraint (n + 1)) (sphereDrift (n + 1))
      (stratToItoDrift (greatCircleDiff n)) (greatCircleDiff n) 1 := by
  rw [hasCoeffLipschitz_iff]
  refine ⟨one_pos, fun (x : EuclideanSpace ℝ (Fin (n + 2))) _
      (x' : EuclideanSpace ℝ (Fin (n + 2))) _ ↦ ⟨?_, ?_, ?_⟩⟩
  · simp only [sphereDrift_apply, sub_self, norm_zero]; positivity
  · have hsub : @stratToItoDrift (n + 1) 1 1 (greatCircleDiff n) x -
        @stratToItoDrift (n + 1) 1 1 (greatCircleDiff n) x' =
        (- (1 / 2 : ℝ)) • ((x - x').ofLp 0 • EuclideanSpace.single 0 1 +
          (x - x').ofLp 1 • EuclideanSpace.single 1 1) := by
      rw [stratToItoDrift_greatCircleDiff_eq, stratToItoDrift_greatCircleDiff_eq,
        stratToItoDrift_greatCircleDiff, stratToItoDrift_greatCircleDiff]
      ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    have hnorm : ‖(x - x').ofLp 0 • EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ) +
        (x - x').ofLp 1 • EuclideanSpace.single 1 1‖ ≤ ‖x - x'‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_smul_zero_add_smul_one]
      exact sq_zero_add_sq_one_le_norm_sq n (x - x')
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans hnorm
  · intro j
    have hsub : greatCircleDiff n j x - greatCircleDiff n j x' = greatCircleDiff n j (x - x') := by
      ext i
      simp only [greatCircleDiff_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [hsub, one_mul]
    exact norm_greatCircleDiff_le n j (x - x')

/-- Great-circle Brownian motion `x_t(ω) = cos(W_t(ω)) e₀ + sin(W_t(ω)) e₁` on
`S^{n+1} ⊂ ℝ^{n+2}` over canonical one-dimensional Wiener space `MultiWienerSpace (Fin 1)`. -/
def greatCirclePath (n : ℕ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  Real.cos (multiWienerCoord 0 t ω) • EuclideanSpace.single 0 1 +
    Real.sin (multiWienerCoord 0 t ω) • EuclideanSpace.single 1 1

/-- Definitional unfolding of `greatCirclePath`. -/
theorem greatCirclePath_def (n : ℕ) : greatCirclePath n = fun t ω ↦
    Real.cos (multiWienerCoord 0 t ω) • EuclideanSpace.single 0 1 +
      Real.sin (multiWienerCoord 0 t ω) • EuclideanSpace.single 1 1 := by
  rfl

/-- Pointwise evaluation of `greatCirclePath`. -/
@[simp, grind =] theorem greatCirclePath_apply (n : ℕ) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin 1)) :
    greatCirclePath n t ω =
      Real.cos (multiWienerCoord 0 t ω) • EuclideanSpace.single 0 1 +
        Real.sin (multiWienerCoord 0 t ω) • EuclideanSpace.single 1 1 := by
  rfl

/-- `greatCirclePath n t ω` lies on `S^{n+1}` for every `n`, `t`, and `ω`. -/
theorem greatCirclePath_mem_zeroLocus (n : ℕ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) :
    greatCirclePath n t ω ∈ zeroLocus (sphereConstraint (n + 1)) := by
  rw [mem_zeroLocus_sphereConstraint_iff]
  have hsq : ‖greatCirclePath n t ω‖ ^ 2 = 1 := by
    rw [greatCirclePath_apply, norm_sq_smul_zero_add_smul_one, Real.cos_sq_add_sin_sq]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact h1
  · linarith [norm_nonneg (greatCirclePath n t ω)]

private lemma isMultiItoProcess_of_bounded_local {κ : Type*} [Fintype κ]
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hloc : IsMultiLocalItoProcess X X₀ a b)
    (hX₀_sm : StronglyMeasurable[multiWienerFiltration κ 0] X₀)
    {MX₀ MX Ma Mb : ℝ} (hMX₀ : ∀ ω, |X₀ ω| ≤ MX₀) (hMX : ∀ t ω, |X t ω| ≤ MX)
    (hMa : ∀ t ω, |a t ω| ≤ Ma) (hMb : ∀ k t ω, |b k t ω| ≤ Mb) :
    IsMultiItoProcess (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      X X₀ a b := by
  let P := multiWienerMeasure κ; let ℱ := multiWienerFiltration κ
  have hX₀_lp : MemLp X₀ 2 P :=
    MemLp.of_bound (hX₀_sm.mono (ℱ.le 0)).aestronglyMeasurable MX₀
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hMX₀ ω)
  have hX_lp (t : ℝ≥0) : MemLp (X t) 2 P :=
    MemLp.of_bound ((hloc.isStronglyPredictable_X.stronglyAdapted t).mono
      (ℱ.le t)).aestronglyMeasurable MX (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hMX t ω)
  have ha_bi : BrownianIntegrable ℱ P a :=
    brownianIntegrable_of_bound hloc.isStronglyPredictable_drift hMa
  have hb_bi (k : κ) : BrownianIntegrable ℱ P (b k) :=
    brownianIntegrable_of_bound
      ((locallyBrownianIntegrable_iff_nat.mp (hloc.locallyBrownianIntegrable_diff k)).1) (hMb k)
  refine (isMultiItoProcess_iff).mpr ⟨hX₀_sm, hX₀_lp, hloc.isStronglyPredictable_X,
    hloc.ae_continuous_X, hX_lp, ha_bi, hb_bi, fun t ↦ ?_⟩
  filter_upwards [hloc.eq_indist.ae_eq_eval t,
    (multiWienerLocalItoIntegral_eq_multiItoIntegral hb_bi).ae_eq_eval t] with ω h1 h2
  rw [h1, h2, multiItoIntegral_apply]

private lemma greatCirclePath_ofLp (n : ℕ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1))
    (i : Fin (n + 2)) :
    (greatCirclePath n t ω).ofLp i =
      if i = 0 then Real.cos (multiWienerCoord 0 t ω)
      else if i = 1 then Real.sin (multiWienerCoord 0 t ω) else 0 := by
  rw [greatCirclePath_apply]
  by_cases hi0 : i = 0
  · subst hi0; simp [EuclideanSpace.single]
  · by_cases hi1 : i = 1
    · subst hi1; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hi0, hi1]

/-- Non-vacuity curved-sphere witness: `greatCirclePath n` solves the Stratonovich-to-Itô SDE on
`S^{n+1} ⊂ ℝ^{n+2}` driven by `greatCircleDiff n` over canonical Wiener space
`MultiWienerSpace (Fin 1)`. -/
theorem isManifoldSDESolution_greatCircle (n : ℕ) :
    IsManifoldSDESolution (sphereConstraint (n + 1)) (multiWienerFiltration (Fin 1))
      (multiWienerCoord (κ := Fin 1)) (multiWienerMeasure (Fin 1))
      (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord j)
      (sphereDrift (n + 1)) (greatCircleDiff n) (greatCirclePath n)
      (fun _ ↦ EuclideanSpace.single 0 1) := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
  rw [isManifoldSDESolution_iff]
  refine ⟨.of_forall fun _ ↦ by simp [EuclideanSpace.single],
    .of_forall fun _ t ↦ greatCirclePath_mem_zeroLocus n t _, fun (i : Fin (n + 2)) ↦ ?_⟩
  have hW₀ := IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 1) (0 : Fin 1)
  by_cases hi0 : i = 0
  · subst hi0
    have ha_val (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) :
        (sphereDrift (n + 1) (greatCirclePath n t ω) +
          @stratToItoDrift (n + 1) 1 1 (greatCircleDiff n) (greatCirclePath n t ω)).ofLp 0 =
          -(1 / 2 : ℝ) * Real.cos (multiWienerCoord 0 t ω) := by
      rw [sphereDrift_apply, zero_add, stratToItoDrift_greatCircleDiff_eq,
        stratToItoDrift_greatCircleDiff]
      simp [EuclideanSpace.single]
    have hcos_loc : IsMultiLocalItoProcess (κ := Fin 1)
        (fun t ω ↦ (greatCirclePath n t ω).ofLp 0)
        (fun _ ↦ (EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ)).ofLp 0)
        (fun t ω ↦ (sphereDrift (n + 1) (greatCirclePath n t ω) +
          @stratToItoDrift (n + 1) 1 1 (greatCircleDiff n) (greatCirclePath n t ω)).ofLp 0)
        (fun j t ω ↦ (greatCircleDiff n j (greatCirclePath n t ω)).ofLp 0) := by
      convert hW₀.comp_contDiff Real.contDiff_cos using 1
      · ext t ω; rw [greatCirclePath_ofLp]; simp
      · ext ω; simp [EuclideanSpace.single]
      · ext t ω
        have hd1 : deriv Real.cos = -Real.sin := funext fun _ ↦ Real.deriv_cos
        have hd2 : deriv (deriv Real.cos) = -Real.cos := by
          rw [hd1]; ext r; simp [Real.deriv_sin]
        rw [hd2, ha_val]
        simp [Finset.univ_unique]
      · ext j t ω
        have hj0 : j = 0 := Subsingleton.elim j 0
        rw [hj0, Real.deriv_cos, greatCircleDiff_ofLp, greatCirclePath_ofLp]
        simp [h01.symm]
    exact isMultiItoProcess_of_bounded_local hcos_loc stronglyMeasurable_const
      (MX₀ := 1) (MX := 1) (Ma := 1 / 2) (Mb := 1)
      (fun _ ↦ by simp [EuclideanSpace.single])
      (fun t ω ↦ by rw [greatCirclePath_ofLp]; simp [Real.abs_cos_le_one])
      (fun t ω ↦ by
        rw [ha_val, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        calc (1 / 2 : ℝ) * |Real.cos (multiWienerCoord 0 t ω)| ≤ (1 / 2 : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
          _ = 1 / 2 := mul_one _)
      (fun j t ω ↦ by
        rw [greatCircleDiff_ofLp, greatCirclePath_ofLp]
        simp [h01.symm, Real.abs_sin_le_one])
  · by_cases hi1 : i = 1
    · subst hi1
      have ha_val (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) :
          (sphereDrift (n + 1) (greatCirclePath n t ω) +
            @stratToItoDrift (n + 1) 1 1 (greatCircleDiff n) (greatCirclePath n t ω)).ofLp 1 =
            -(1 / 2 : ℝ) * Real.sin (multiWienerCoord 0 t ω) := by
        rw [sphereDrift_apply, zero_add, stratToItoDrift_greatCircleDiff_eq,
          stratToItoDrift_greatCircleDiff]
        simp [EuclideanSpace.single, h01.symm]
      have hsin_loc : IsMultiLocalItoProcess (κ := Fin 1)
          (fun t ω ↦ (greatCirclePath n t ω).ofLp 1)
          (fun _ ↦ (EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ)).ofLp 1)
          (fun t ω ↦ (sphereDrift (n + 1) (greatCirclePath n t ω) +
            @stratToItoDrift (n + 1) 1 1 (greatCircleDiff n) (greatCirclePath n t ω)).ofLp 1)
          (fun j t ω ↦ (greatCircleDiff n j (greatCirclePath n t ω)).ofLp 1) := by
        convert hW₀.comp_contDiff Real.contDiff_sin using 1
        · ext t ω; rw [greatCirclePath_ofLp]; simp [h01.symm]
        · ext ω; simp [EuclideanSpace.single]
        · ext t ω
          have hd1 : deriv Real.sin = Real.cos := Real.deriv_sin
          have hd2 : deriv (deriv Real.sin) = -Real.sin := by
            rw [hd1]; ext r; exact Real.deriv_cos
          rw [hd2, ha_val]
          simp [Finset.univ_unique]
        · ext j t ω
          have hj0 : j = 0 := Subsingleton.elim j 0
          rw [hj0, Real.deriv_sin, greatCircleDiff_ofLp, greatCirclePath_ofLp]
          simp [h01.symm]
      exact isMultiItoProcess_of_bounded_local hsin_loc stronglyMeasurable_const
        (MX₀ := 1) (MX := 1) (Ma := 1 / 2) (Mb := 1)
        (fun _ ↦ by simp [EuclideanSpace.single])
        (fun t ω ↦ by rw [greatCirclePath_ofLp]; simp [h01.symm, Real.abs_sin_le_one])
        (fun t ω ↦ by
          rw [ha_val, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
          calc (1 / 2 : ℝ) * |Real.sin (multiWienerCoord 0 t ω)| ≤ (1 / 2 : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
            _ = 1 / 2 := mul_one _)
        (fun j t ω ↦ by
          rw [greatCircleDiff_ofLp, greatCirclePath_ofLp]
          simp [h01.symm, Real.abs_cos_le_one])
    · have hzero_loc : IsMultiLocalItoProcess (κ := Fin 1)
          (fun t ω ↦ (greatCirclePath n t ω).ofLp i)
          (fun _ ↦ (EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ)).ofLp i)
          (fun t ω ↦ (sphereDrift (n + 1) (greatCirclePath n t ω) +
            @stratToItoDrift (n + 1) 1 1 (greatCircleDiff n) (greatCirclePath n t ω)).ofLp i)
          (fun j t ω ↦ (greatCircleDiff n j (greatCirclePath n t ω)).ofLp i) := by
        convert IsMultiLocalItoProcess.const (κ := Fin 1)
          (ξ := fun _ ↦ (0 : ℝ)) stronglyMeasurable_const using 1
        · ext t ω; rw [greatCirclePath_ofLp]; simp [hi0, hi1]
        · ext ω; simp [EuclideanSpace.single, hi0]
        · ext t ω
          rw [sphereDrift_apply, zero_add, stratToItoDrift_greatCircleDiff_eq,
            stratToItoDrift_greatCircleDiff]
          simp [EuclideanSpace.single, hi0, hi1]
        · ext j t ω; rw [greatCircleDiff_ofLp]; simp [hi0, hi1]
      exact isMultiItoProcess_of_bounded_local hzero_loc stronglyMeasurable_const
        (MX₀ := 0) (MX := 0) (Ma := 0) (Mb := 0)
        (fun _ ↦ by simp [EuclideanSpace.single, hi0])
        (fun t ω ↦ by rw [greatCirclePath_ofLp]; simp [hi0, hi1])
        (fun t ω ↦ by
          rw [sphereDrift_apply, zero_add, stratToItoDrift_greatCircleDiff_eq,
            stratToItoDrift_greatCircleDiff]
          simp [EuclideanSpace.single, hi0, hi1])
        (fun j t ω ↦ by rw [greatCircleDiff_ofLp]; simp [hi0, hi1])

/-- Instantiation of `manifold_sde_ito_formula` on the curved-sphere great-circle witness
`greatCirclePath n` on `S^{n+1} ⊂ ℝ^{n+2}` for any `C²` function `f : ℝ^{n+2} → ℝ`. -/
theorem greatCircle_ito_formula (n : ℕ) {f : EuclideanSpace ℝ (Fin (n + 2)) → ℝ}
    (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω₀ ∂(multiWienerMeasure (Fin 1)), ∀ t : ℝ≥0,
      f (greatCirclePath n t ω₀) = f (EuclideanSpace.single 0 1) +
        (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) 0).itoIntegral
          (fun s ω' ↦ inner ℝ (gradient f (greatCirclePath n s ω'))
            (greatCircleDiff n 0 (greatCirclePath n s ω'))) t ω₀ +
        ∫ s in Set.Ioc 0 t,
          (inner ℝ (gradient f (greatCirclePath n s ω₀))
              (stratToItoDrift (greatCircleDiff n) (greatCirclePath n s ω₀)) +
            (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) (greatCirclePath n s ω₀)
              (greatCircleDiff n 0 (greatCirclePath n s ω₀))
              (greatCircleDiff n 0 (greatCirclePath n s ω₀))) ∂nnvolume := by
  have hW := isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)
  have hW_cont : ∀ j : Fin 1, ∀ᵐ ω₀ ∂(multiWienerMeasure (Fin 1)),
      Continuous (fun t ↦ multiWienerCoord j t ω₀) :=
    fun j ↦ .of_forall (continuous_multiWienerCoord j)
  have hbdd : ∀ y ∈ zeroLocus (sphereConstraint (n + 1)), ‖y‖ ≤ 1 := fun y hy ↦
    (mem_zeroLocus_sphereConstraint_iff.mp hy).le
  have hito := manifold_sde_ito_formula hW hW_cont hbdd (hasCoeffBound_greatCircle n)
    (isManifoldSDESolution_greatCircle n) hf
  filter_upwards [hito] with ω₀ hω t
  have ht := hω t
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sphereDrift_apply,
    zero_add] at ht
  simp_rw [stratToItoDrift_greatCircleDiff_eq] at ht
  exact ht

/-- Joint-hypothesis curved-sphere witness for **Theorem 2** (`thm:cov-rate`): on `S^{n+1}`
(`n : ℕ`), all assumptions of `strongOrder_expEMPath_sub_sol_le_of_one` hold simultaneously for
the great-circle Brownian motion `greatCirclePath n`, yielding explicit `O(δ^{(1 - ε) / 2})`
strong convergence of the Exponential Euler--Maruyama scheme `expEMPath` over
`MultiWienerSpace (Fin 1)`. -/
theorem greatCircle_strongOrder_expEMPath_le (n : ℕ) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    (∫ ω₀, (sSup ((fun t : ℝ≥0 ↦
      ‖expEMPath (sphereConstraint (n + 1)) (sphereDrift (n + 1)) (greatCircleDiff n)
          (multiWienerCoord (κ := Fin 1)) T M (fun _ ↦ EuclideanSpace.single 0 1) t ω₀ -
        greatCirclePath n t ω₀‖) '' Set.Icc 0 T)) ^ 2 ∂(multiWienerMeasure (Fin 1))) ^
      (1 / 2 : ℝ) ≤
      Real.sqrt (expEMConvConst (n + 1) 1 1 2 2 1 1 1 T ε) *
        (gridStep T M : ℝ) ^ ((1 - ε) / 2) := by
  refine strongOrder_expEMPath_sub_sol_le_of_one (contDiff_sphereConstraint (n + 1))
    (hasGradLowerBound_sphereConstraint (n + 1)) (hasHigherDerivBounds_sphereConstraint (n + 1))
    (isTangentCoeff_greatCircle n) (fun _ _ j ↦ (differentiable_greatCircleDiff n j) _)
    (hasCoeffLipschitz_greatCircle n) (hasCoeffBound_greatCircle n)
    (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1))
    (fun j ↦ .of_forall (continuous_multiWienerCoord j)) hT hε hM
    (isManifoldSDESolution_greatCircle n)
    fun _ ↦ by rw [mem_zeroLocus_sphereConstraint_iff]; simp [EuclideanSpace.single]

/-- Joint-hypothesis curved-sphere witness for **Theorem 2** (`thm:cov-rate`) using Algorithm 1's
literal right-endpoint interpolation `expEMPathAlg1`. -/
theorem greatCircle_strongOrder_expEMPathAlg1_le (n : ℕ) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    (∫ ω₀, (sSup ((fun t : ℝ≥0 ↦
      ‖expEMPathAlg1 (sphereConstraint (n + 1)) (sphereDrift (n + 1)) (greatCircleDiff n)
          (multiWienerCoord (κ := Fin 1)) T M (fun _ ↦ EuclideanSpace.single 0 1) t ω₀ -
        greatCirclePath n t ω₀‖) '' Set.Icc 0 T)) ^ 2 ∂(multiWienerMeasure (Fin 1))) ^
      (1 / 2 : ℝ) ≤
      Real.sqrt (expEMAlg1ConvConst (n + 1) 1 1 2 2 1 1 1 T ε) *
        (gridStep T M : ℝ) ^ ((1 - ε) / 2) := by
  refine strongOrder_expEMPathAlg1_sub_sol_le_of_one (contDiff_sphereConstraint (n + 1))
    (hasGradLowerBound_sphereConstraint (n + 1)) (hasHigherDerivBounds_sphereConstraint (n + 1))
    (isTangentCoeff_greatCircle n) (fun _ _ j ↦ (differentiable_greatCircleDiff n j) _)
    (hasCoeffLipschitz_greatCircle n) (hasCoeffBound_greatCircle n)
    (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1))
    (fun j ↦ .of_forall (continuous_multiWienerCoord j)) hT hε hM
    (isManifoldSDESolution_greatCircle n)
    fun _ ↦ by rw [mem_zeroLocus_sphereConstraint_iff]; simp [EuclideanSpace.single]
end CurvedSphereWitness

end Papers.arxiv_2504_12631

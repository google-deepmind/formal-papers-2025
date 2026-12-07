module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phanindra Tallapragada, "Flow primitives
   and infinitesimal generators of Perron-Frobenius and Koopman operators", arXiv:2511.07832
   (v2), https://arxiv.org/abs/2511.07832. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.Koopman
public import PaperLib.NumericalAnalysis.TimeIntegration.VolumePreserving
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Dynamics.Flow.Variational
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Perron-Frobenius and Koopman Operators, Generators, and Liouville PDE

This module formalizes Section 2, the second-iterate identities of Section 3, and the
$L^1$--$L^\infty$ duality of Section 4 of Phanindra Tallapragada, *"Flow primitives and
infinitesimal generators of Perron-Frobenius and Koopman operators"* (`arXiv:2511.07832v2`), in
standard Lean axioms on `EuclideanSpace ℝ (Fin n)`, `TauCeti.flowOfLipschitz`,
`Dynamics.Semigroup.koopmanOp`, and Lebesgue `MeasureTheory.volume`.

## Main declarations

- **Coordinate calculus & divergence**: `coordDeriv`, `coordDeriv_comm`, `vecDiv`,
  `vecDiv_eq_trace_fderiv`, `vecDiv_const_smul_fun`, `IsDivFree`,
  `isDivFree_iff_isDivergenceFree`.
- **Perron-Frobenius operator & Liouville Jacobian theorem**: `pfDensity`, `pfDensity_zero`,
  `pfDensity_add`, `pfDensity_eq_div_det_fderiv`, `setIntegral_pfDensity_eq`,
  `integrableOn_pfDensity_iff`, `integral_pfDensity_eq`,
  `hasDerivAt_det_fderiv_flowOfLipschitz`, `det_fderiv_flowOfLipschitz_eq_exp`,
  `det_fderiv_flowOfLipschitz_pos`, `pfDensity_eq_self_of_isDivFree`.
- **Generators, PDEs & duality**: `pfGenerator`, `koopmanGenerator`, `koopmanDensity`,
  `hasDerivAt_pfDensity_zero`, `hasDerivAt_pfDensity`, `hasDerivAt_koopmanOp_zero`,
  `hasDerivAt_koopmanOp`, `integral_koopmanOp_mul_eq_integral_mul_pfDensity`,
  `integrable_koopmanOp_mul_and_mul_pfDensity`,
  `integral_koopmanGenerator_mul_eq_integral_mul_pfGenerator`.
- **Second iterates, source erratum & positive witness**: `koopmanGenerator_sq_eq`,
  `pfGenerator_sq_stated`, `pfGenerator_sq_eq`, `erratum_pfGenerator_sq_ne_stated`, and
  `harmonic_flow_positive_witness`.

## Source correspondence

Corresponds to `PFK_tallapragada_srep.tex` (`arXiv:2511.07832v2`):
- Section 2 (`\label{sec:1}`): Eq. `\eqref{eq:PF1}`, `\eqref{eq:jacobian}`,
  `\eqref{eq:density_evolve}` (lines 156, 160, 164); Eq. `\eqref{eq:gen}`, `\eqref{eq:gen1}`,
  `\eqref{eq:continuity}` (lines 180, 185, 189, 193); Eq. `\eqref{eq:koopman}`,
  `\eqref{eq:k_gen}`, `\eqref{eq:k_pde}` (lines 202, 207, 211).
- Section 3 (`\label{sec:exponentials}`): Eq. on line 232 ($\mathcal{A}^2$) and line 243
  ($\mathcal{C}^2 \theta$).
- Section 4 (`\label{sec:examples}`): Eq. `\eqref{eq:adjoint}` (line 484).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_2511_07832

/-! ### Coordinate Partial Derivatives and Divergence -/

section CoordCalculus

variable {n : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

private lemma contDiff_coord {m : WithTop ℕ∞} {k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hf : ContDiff ℝ m f) (i : Fin k) : ContDiff ℝ m (fun y ↦ f y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin k) i).contDiff.comp hf

private lemma differentiableAt_coord {k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (i : Fin k) :
    DifferentiableAt ℝ (fun y ↦ f y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin k) i).differentiableAt.comp x hf

/-- The `i`-th coordinate partial derivative of `g : EuclideanSpace ℝ (Fin n) → A` at `x`. -/
def coordDeriv (i : Fin n) (g : EuclideanSpace ℝ (Fin n) → A)
    (x : EuclideanSpace ℝ (Fin n)) : A :=
  fderiv ℝ g x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `coordDeriv`. -/
lemma coordDeriv_def (i : Fin n) (g : EuclideanSpace ℝ (Fin n) → A)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordDeriv i g x = fderiv ℝ g x (EuclideanSpace.single i 1) := rfl

/-- Evaluation of `coordDeriv` as a directional Fréchet derivative. -/
@[simp]
lemma coordDeriv_apply (i : Fin n) (g : EuclideanSpace ℝ (Fin n) → A)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordDeriv i g x = fderiv ℝ g x (EuclideanSpace.single i 1) := rfl

/-- Coordinate derivative of a constant function vanishes. -/
theorem coordDeriv_const (i : Fin n) (c : A) (x : EuclideanSpace ℝ (Fin n)) :
    coordDeriv i (fun _ ↦ c) x = 0 := by
  rw [coordDeriv_def, (hasFDerivAt_const c x).fderiv]; rfl

/-- Coordinate derivative of the zero function vanishes. -/
theorem coordDeriv_zero (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordDeriv i (0 : EuclideanSpace ℝ (Fin n) → A) x = 0 :=
  coordDeriv_const i 0 x

/-- Coordinate derivative commutes with negation. -/
theorem coordDeriv_neg (i : Fin n) (g : EuclideanSpace ℝ (Fin n) → A)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordDeriv i (fun y ↦ -g y) x = -coordDeriv i g x := by
  rw [coordDeriv_def, fderiv_fun_neg]; rfl

/-- Additivity of `coordDeriv` at a point of differentiability. -/
theorem coordDeriv_add {g₁ g₂ : EuclideanSpace ℝ (Fin n) → A}
    {x : EuclideanSpace ℝ (Fin n)} (hg₁ : DifferentiableAt ℝ g₁ x)
    (hg₂ : DifferentiableAt ℝ g₂ x) (i : Fin n) :
    coordDeriv i (fun y ↦ g₁ y + g₂ y) x = coordDeriv i g₁ x + coordDeriv i g₂ x := by
  rw [coordDeriv_def, fderiv_fun_add hg₁ hg₂]; rfl

/-- Subtractivity of `coordDeriv` at a point of differentiability. -/
theorem coordDeriv_sub {g₁ g₂ : EuclideanSpace ℝ (Fin n) → A}
    {x : EuclideanSpace ℝ (Fin n)} (hg₁ : DifferentiableAt ℝ g₁ x)
    (hg₂ : DifferentiableAt ℝ g₂ x) (i : Fin n) :
    coordDeriv i (fun y ↦ g₁ y - g₂ y) x = coordDeriv i g₁ x - coordDeriv i g₂ x := by
  rw [coordDeriv_def, fderiv_fun_sub hg₁ hg₂]; rfl

/-- Scalar homogeneity of `coordDeriv` for a constant scalar. -/
theorem coordDeriv_const_smul (c : ℝ) (g : EuclideanSpace ℝ (Fin n) → A) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordDeriv i (fun y ↦ c • g y) x = c • coordDeriv i g x := by
  rw [coordDeriv_def, show (fun y ↦ c • g y) = c • g from rfl, fderiv_const_smul_field]; rfl

/-- Product rule for `coordDeriv` of a scalar function scaling a vector-valued function. -/
theorem coordDeriv_smul {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → A} {x : EuclideanSpace ℝ (Fin n)}
    (hρ : DifferentiableAt ℝ ρ x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    coordDeriv i (fun y ↦ ρ y • g y) x = coordDeriv i ρ x • g x + ρ x • coordDeriv i g x := by
  rw [coordDeriv_def, show (fun y ↦ ρ y • g y) = ρ • g from rfl,
    (hρ.hasFDerivAt.smul hg.hasFDerivAt).fderiv, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, coordDeriv_def, coordDeriv_def, add_comm]

/-- Product rule for `coordDeriv` of a product of real-valued functions. -/
theorem coordDeriv_mul {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg₁ : DifferentiableAt ℝ g₁ x)
    (hg₂ : DifferentiableAt ℝ g₂ x) (i : Fin n) :
    coordDeriv i (fun y ↦ g₁ y * g₂ y) x = coordDeriv i g₁ x * g₂ x + g₁ x * coordDeriv i g₂ x := by
  rw [coordDeriv_def, fderiv_fun_mul hg₁ hg₂]
  simp only [add_apply, smul_apply, smul_eq_mul, coordDeriv_def]
  ring

/-- Finite-sum linearity of `coordDeriv` at a point of differentiability. -/
theorem coordDeriv_sum {ι : Type*} (s : Finset ι) {g : ι → EuclideanSpace ℝ (Fin n) → A}
    {x : EuclideanSpace ℝ (Fin n)} (hg : ∀ k ∈ s, DifferentiableAt ℝ (g k) x) (i : Fin n) :
    coordDeriv i (fun y ↦ ∑ k ∈ s, g k y) x = ∑ k ∈ s, coordDeriv i (g k) x := by
  have h : fderiv ℝ (fun y ↦ ∑ k ∈ s, g k y) x = ∑ k ∈ s, fderiv ℝ (g k) x := by
    rw [show (fun y ↦ ∑ k ∈ s, g k y) = ∑ k ∈ s, g k from (Finset.sum_fn s g).symm]
    exact fderiv_sum hg
  rw [coordDeriv_def, h, sum_apply]; rfl

/-- Expansion of a Fréchet derivative in `EuclideanSpace ℝ (Fin n)` into partial derivatives. -/
theorem fderiv_apply_eq_sum_coordDeriv (g : EuclideanSpace ℝ (Fin n) → A)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ g x v = ∑ i : Fin n, v i • coordDeriv i g x :=
  ContinuousLinearMap.apply_eq_sum_single (fderiv ℝ g x) v

/-- Coordinate partial derivative of a component equals the component of the derivative. -/
theorem coordDeriv_component {m : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x) (i : Fin n) (j : Fin m) :
    coordDeriv i (fun y ↦ φ y j) x = (fderiv ℝ φ x (EuclideanSpace.single i 1)) j := by
  have hproj : HasFDerivAt (fun y ↦ φ y j)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) j).comp (fderiv ℝ φ x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) j).hasFDerivAt.comp x hφ.hasFDerivAt
  rw [coordDeriv_def, hproj.fderiv]; rfl

/-- Chain rule for `coordDeriv` under composition with a map between Euclidean spaces. -/
theorem coordDeriv_comp {m : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin m) → A} {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g (φ x)) (hφ : DifferentiableAt ℝ φ x) (i : Fin n) :
    coordDeriv i (fun y ↦ g (φ y)) x =
      ∑ j : Fin m, coordDeriv i (fun y ↦ φ y j) x • coordDeriv j g (φ x) := by
  rw [coordDeriv_def, show (fun y ↦ g (φ y)) = g ∘ φ from rfl, fderiv_comp x hg hφ,
    ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_coordDeriv g (φ x)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coordDeriv_component hφ i j]

/-- Chain rule along a differentiable curve into `EuclideanSpace ℝ (Fin n)`. -/
theorem hasDerivAt_comp_coordDeriv {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hγ : HasDerivAt γ v t)
    {g : EuclideanSpace ℝ (Fin n) → A} (hg : DifferentiableAt ℝ g (γ t)) :
    HasDerivAt (fun s ↦ g (γ s)) (∑ i : Fin n, v i • coordDeriv i g (γ t)) t := by
  have h := hg.hasFDerivAt.comp_hasDerivAt t hγ
  rw [fderiv_apply_eq_sum_coordDeriv g (γ t)] at h
  exact h

/-- Symmetry of mixed second-order coordinate derivatives for `ContDiff ℝ 2` functions. -/
theorem coordDeriv_comm {g : EuclideanSpace ℝ (Fin n) → A} (hg : ContDiff ℝ 2 g)
    (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordDeriv i (coordDeriv j g) x = coordDeriv j (coordDeriv i g) x := by
  have h1 (k l : Fin n) : TauCeti.coordinateDeriv [k, l] g = coordDeriv k (coordDeriv l g) := by
    funext y
    have hl : TauCeti.coordinateDeriv [l] g = coordDeriv l g := funext fun z ↦ by
      rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]; rfl
    rw [TauCeti.coordinateDeriv_cons, hl]; rfl
  rw [← h1 i j, ← h1 j i]
  exact TauCeti.coordinateDeriv_pair_comm hg i j x

/-- A `ContDiff ℝ (m + 1)` function has `ContDiff ℝ m` coordinate partial derivatives. -/
theorem contDiff_coordDeriv {m : ℕ} {g : EuclideanSpace ℝ (Fin n) → A}
    (hg : ContDiff ℝ (m + 1 : ℕ) g) (i : Fin n) :
    ContDiff ℝ m (coordDeriv i g) := by
  change ContDiff ℝ m (fun x ↦ fderiv ℝ g x (EuclideanSpace.single i 1))
  exact (hg.fderiv_right le_rfl).clm_apply contDiff_const

/-- Euclidean divergence of `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`. -/
def vecDiv (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, coordDeriv i (fun y ↦ f y i) x

/-- Definitional unfolding of `vecDiv`. -/
lemma vecDiv_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    vecDiv f x = ∑ i : Fin n, coordDeriv i (fun y ↦ f y i) x := rfl

/-- Pointwise evaluation of `vecDiv`. -/
lemma vecDiv_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    vecDiv f x = ∑ i : Fin n, coordDeriv i (fun y ↦ f y i) x := rfl

/-- The divergence of a differentiable vector field equals the trace of its Fréchet derivative. -/
theorem vecDiv_eq_trace_fderiv {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    vecDiv f x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordDeriv_component hf i i]
  simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis]

/-- Additivity of divergence at a point of differentiability. -/
theorem vecDiv_add {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    vecDiv (fun y ↦ f y + g y) x = vecDiv f x + vecDiv g x := by
  simp only [vecDiv_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    coordDeriv_add (differentiableAt_coord hf i) (differentiableAt_coord hg i) i

/-- Scalar homogeneity of divergence for a constant scalar. -/
theorem vecDiv_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    vecDiv (fun y ↦ c • f y) x = c * vecDiv f x := by
  simp only [vecDiv_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ coordDeriv_const_smul c (fun y ↦ f y i) i x

/-- Divergence of a constant vector field vanishes. -/
theorem vecDiv_const (c : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    vecDiv (fun _ ↦ c) x = 0 := by
  simp [vecDiv_def]

/-- Product rule for the divergence of a scalar function multiplying a vector field:
$\nabla \cdot (\rho f) = \nabla \rho \cdot f + \rho (\nabla \cdot f)$. -/
theorem vecDiv_const_smul_fun {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hρ : DifferentiableAt ℝ ρ x)
    (hf : DifferentiableAt ℝ f x) :
    vecDiv (fun y ↦ ρ y • f y) x = (∑ i : Fin n, coordDeriv i ρ x * f x i) + ρ x * vecDiv f x := by
  simp only [vecDiv_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ coordDeriv_mul hρ (differentiableAt_coord hf i) i

/-- Smoothness of `vecDiv f` when `f` is `ContDiff ℝ (m + 1)`. -/
theorem contDiff_vecDiv {m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) : ContDiff ℝ m (vecDiv f) := by
  change ContDiff ℝ m (fun x ↦ ∑ i : Fin n, coordDeriv i (fun y ↦ f y i) x)
  exact ContDiff.sum fun i _ ↦ contDiff_coordDeriv (contDiff_coord hf i) i

/-- A vector field on `EuclideanSpace ℝ (Fin n)` is divergence-free if it is differentiable and
its divergence vanishes everywhere. -/
def IsDivFree (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  Differentiable ℝ f ∧ ∀ x : EuclideanSpace ℝ (Fin n), vecDiv f x = 0

/-- Definitional unfolding of `IsDivFree`. -/
lemma isDivFree_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsDivFree f = (Differentiable ℝ f ∧ ∀ x, vecDiv f x = 0) := rfl

/-- Equivalence characterization of `IsDivFree`. -/
@[simp, grind =]
lemma isDivFree_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsDivFree f ↔ Differentiable ℝ f ∧ ∀ x, vecDiv f x = 0 := Iff.rfl

/-- Constant vector fields are divergence-free. -/
theorem isDivFree_const (c : EuclideanSpace ℝ (Fin n)) : IsDivFree (fun _ ↦ c) :=
  ⟨differentiable_const c, fun x ↦ vecDiv_const c x⟩

/-- The sum of two divergence-free vector fields is divergence-free. -/
theorem isDivFree_add {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsDivFree f) (hg : IsDivFree g) : IsDivFree (fun y ↦ f y + g y) :=
  ⟨hf.1.add hg.1, fun x ↦ by rw [vecDiv_add (hf.1 x) (hg.1 x), hf.2 x, hg.2 x, add_zero]⟩

/-- Constant real scalar multiples preserve `IsDivFree`. -/
theorem isDivFree_smul (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsDivFree f) : IsDivFree (fun y ↦ c • f y) :=
  ⟨hf.1.const_smul c, fun x ↦ by rw [vecDiv_smul, hf.2 x, mul_zero]⟩

/-- Bridge between `IsDivFree` on `EuclideanSpace ℝ (Fin n)` and
`NumericalAnalysis.IsDivergenceFree` on `Fin n → ℝ` via `EuclideanSpace.equiv`. -/
theorem isDivFree_iff_isDivergenceFree
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsDivFree f ↔ NumericalAnalysis.IsDivergenceFree
      (fun y : Fin n → ℝ ↦ (EuclideanSpace.equiv (Fin n) ℝ)
        (f ((EuclideanSpace.equiv (Fin n) ℝ).symm y))) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ e (f (e.symm y))
  have hdiff : Differentiable ℝ f ↔ Differentiable ℝ g := by
    refine ⟨fun hf ↦ e.differentiable.comp (hf.comp e.symm.differentiable), fun hg ↦ ?_⟩
    have hfe : f = fun x ↦ e.symm (g (e x)) := by ext x i; simp [g]
    rw [hfe]
    exact e.symm.differentiable.comp (hg.comp e.differentiable)
  have htr (hf : Differentiable ℝ f) (y : Fin n → ℝ) :
      (NumericalAnalysis.jacobianMatrix g y).trace = vecDiv f (e.symm y) := by
    have hfd : HasFDerivAt g ((e : _ →L[ℝ] _).comp
        ((fderiv ℝ f (e.symm y)).comp (e.symm : _ →L[ℝ] _))) y :=
      e.hasFDerivAt.comp y ((hf (e.symm y)).hasFDerivAt.comp y e.symm.hasFDerivAt)
    rw [NumericalAnalysis.jacobianMatrix_of_hasFDerivAt hfd, Matrix.trace, vecDiv_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordDeriv_component (hf (e.symm y)) i i]
    have hes : e.symm (Pi.single i 1) = EuclideanSpace.single i 1 := by
      ext j; simp [e, EuclideanSpace.equiv, PiLp.single_apply]
    simp [LinearMap.toMatrix'_apply, e, hes]
  refine ⟨fun hf ↦ ⟨hdiff.mp hf.1, fun y ↦ by rw [htr hf.1 y, hf.2 (e.symm y)]⟩, fun hg ↦ ?_⟩
  have hf : Differentiable ℝ f := hdiff.mpr hg.1
  exact ⟨hf, fun x ↦ by have hx := hg.2 (e x); rw [htr hf (e x)] at hx; simpa [e] using hx⟩

end CoordCalculus

/-! ### Perron-Frobenius Operator, Change of Variables, and Liouville Theorem -/

section PerronFrobenius

variable {n : ℕ}

/-- The pointwise Perron-Frobenius operator along a flow `Φ` at time `t`, mapping a density `ρ`
to `x ↦ ρ (Φ (-t) x) * |det (DΦ_{-t}(x))|`. -/
def pfDensity (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ρ (Φ (-t) x) * |LinearMap.det (fderiv ℝ (Φ (-t)) x).toLinearMap|

/-- Definitional unfolding of `pfDensity`. -/
lemma pfDensity_def (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfDensity Φ t ρ x = ρ (Φ (-t) x) * |LinearMap.det (fderiv ℝ (Φ (-t)) x).toLinearMap| := rfl

/-- Pointwise evaluation of `pfDensity`. -/
lemma pfDensity_apply (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfDensity Φ t ρ x = ρ (Φ (-t) x) * |LinearMap.det (fderiv ℝ (Φ (-t)) x).toLinearMap| := rfl

/-- At time `0`, the Perron-Frobenius operator acts as the identity. -/
@[simp]
theorem pfDensity_zero (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n)))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfDensity Φ 0 ρ x = ρ x := by
  simp [pfDensity_def, Flow.map_zero, fderiv_id]

/-- Group/semigroup law `P^{s+t} ρ = P^s (P^t ρ)` for differentiable time maps. -/
theorem pfDensity_add (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) {s t : ℝ}
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ht : DifferentiableAt ℝ (Φ (-t)) (Φ (-s) x))
    (hs : DifferentiableAt ℝ (Φ (-s)) x) :
    pfDensity Φ (s + t) ρ x = pfDensity Φ s (pfDensity Φ t ρ) x := by
  rw [pfDensity_def, pfDensity_def, pfDensity_def, show -(s + t) = -t + (-s) from by ring,
    Φ.map_add (-t) (-s) x, Flow.fderiv_add ht hs]
  have hcomp : ((fderiv ℝ (Φ (-t)) (Φ (-s) x)).comp (fderiv ℝ (Φ (-s)) x)).toLinearMap =
      (fderiv ℝ (Φ (-t)) (Φ (-s) x)).toLinearMap.comp (fderiv ℝ (Φ (-s)) x).toLinearMap := rfl
  rw [hcomp, LinearMap.det_comp, abs_mul]; ring

/-- Reciprocal Jacobian formula `P^t ρ x = ρ (Φ (-t) x) / |det (DΦ_t(Φ_{-t} x))|`. -/
theorem pfDensity_eq_div_det_fderiv (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (h_neg : DifferentiableAt ℝ (Φ (-t)) x)
    (h_pos : DifferentiableAt ℝ (Φ t) (Φ (-t) x)) :
    pfDensity Φ t ρ x =
      ρ (Φ (-t) x) / |LinearMap.det (fderiv ℝ (Φ t) (Φ (-t) x)).toLinearMap| := by
  have hcomp := Flow.fderiv_neg_comp (ϕ := Φ) (t := t) (x := Φ (-t) x)
    (by simpa [Flow.map_apply_map_neg] using h_neg) h_pos
  have hdet : LinearMap.det (fderiv ℝ (Φ (-t)) x).toLinearMap *
      LinearMap.det (fderiv ℝ (Φ t) (Φ (-t) x)).toLinearMap = 1 := by
    have hcomp' : ((fderiv ℝ (Φ (-t)) x).comp (fderiv ℝ (Φ t) (Φ (-t) x))).toLinearMap =
        LinearMap.id := by
      simpa [Flow.map_apply_map_neg] using congrArg ContinuousLinearMap.toLinearMap hcomp
    rw [← LinearMap.det_comp]
    simpa using congrArg LinearMap.det hcomp'
  have habs : |LinearMap.det (fderiv ℝ (Φ (-t)) x).toLinearMap| *
      |LinearMap.det (fderiv ℝ (Φ t) (Φ (-t) x)).toLinearMap| = 1 := by
    rw [← abs_mul, hdet, abs_one]
  have hne : |LinearMap.det (fderiv ℝ (Φ t) (Φ (-t) x)).toLinearMap| ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at habs; exact zero_ne_one habs
  rw [pfDensity_def, eq_div_iff hne, mul_assoc, habs, mul_one]

/-- Additivity of `pfDensity` in the density argument. -/
theorem pfDensity_add_fun (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ρ₁ ρ₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfDensity Φ t (fun y ↦ ρ₁ y + ρ₂ y) x = pfDensity Φ t ρ₁ x + pfDensity Φ t ρ₂ x := by
  simp only [pfDensity_def]; ring

/-- Homogeneity of `pfDensity` in the density argument. -/
theorem pfDensity_smul (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t c : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfDensity Φ t (fun y ↦ c * ρ y) x = c * pfDensity Φ t ρ x := by
  simp only [pfDensity_def]; ring

/-- The Perron-Frobenius operator at time `t` bundled as a linear endomorphism on densities. -/
def pfDensityLinear (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    (EuclideanSpace ℝ (Fin n) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ) where
  toFun := pfDensity Φ t
  map_add' ρ₁ ρ₂ := funext fun x ↦ pfDensity_add_fun Φ t ρ₁ ρ₂ x
  map_smul' c ρ := funext fun x ↦ pfDensity_smul Φ t c ρ x

/-- Pointwise evaluation of `pfDensityLinear`. -/
lemma pfDensityLinear_apply (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfDensityLinear Φ t ρ x = pfDensity Φ t ρ x := rfl

/-- Integrability of `pfDensity Φ t ρ` on a measurable set `B` is equivalent to integrability of
`ρ` on `Φ t ⁻¹' B`. -/
theorem integrableOn_pfDensity_iff (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) (hΦ : ∀ x ∈ B, DifferentiableAt ℝ (Φ (-t)) x) :
    IntegrableOn (pfDensity Φ t ρ) B ↔ IntegrableOn ρ (Φ t ⁻¹' B) := by
  have him : Φ (-t) '' B = Φ t ⁻¹' B := by simpa using Φ.image_eq_preimage_symm (-t) B
  have h_eq := MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (μ := volume) (s := B) (f := Φ (-t)) (f' := fun x ↦ fderiv ℝ (Φ (-t)) x) hB
    (fun x hx ↦ (hΦ x hx).hasFDerivAt.hasFDerivWithinAt)
    ((Φ.toHomeomorph (-t)).injective.injOn) ρ
  rw [him] at h_eq
  have h_lhs : IntegrableOn (pfDensity Φ t ρ) B ↔
      IntegrableOn (fun x ↦ |(fderiv ℝ (Φ (-t)) x).det| • ρ (Φ (-t) x)) B := by
    have heq : pfDensity Φ t ρ = fun x ↦ |(fderiv ℝ (Φ (-t)) x).det| • ρ (Φ (-t) x) :=
      funext fun x ↦ by rw [pfDensity_def, smul_eq_mul, mul_comm]
    rw [heq]
  exact h_lhs.trans h_eq.symm

/-- Set-integral conservation law for the Perron-Frobenius operator:
$\int_B P^t \rho(x) \, dx = \int_{\Phi_t^{-1}(B)} \rho(x) \, dx$. -/
theorem setIntegral_pfDensity_eq (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) (hΦ : ∀ x ∈ B, DifferentiableAt ℝ (Φ (-t)) x) :
    ∫ x in B, pfDensity Φ t ρ x = ∫ x in Φ t ⁻¹' B, ρ x := by
  have him : Φ (-t) '' B = Φ t ⁻¹' B := by simpa using Φ.image_eq_preimage_symm (-t) B
  have h := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (s := B) (f := Φ (-t)) (f' := fun x ↦ fderiv ℝ (Φ (-t)) x) hB
    (fun x hx ↦ (hΦ x hx).hasFDerivAt.hasFDerivWithinAt)
    ((Φ.toHomeomorph (-t)).injective.injOn) ρ
  rw [him] at h
  have hlhs : ∫ x in B, pfDensity Φ t ρ x =
      ∫ x in B, |(fderiv ℝ (Φ (-t)) x).det| • ρ (Φ (-t) x) :=
    setIntegral_congr_fun hB fun x _ ↦ by rw [pfDensity_def, smul_eq_mul, mul_comm]
  rw [hlhs, ← h]

/-- Full-space mass conservation: $\int P^t \rho(x) \, dx = \int \rho(x) \, dx$. -/
theorem integral_pfDensity_eq (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (hΦ : Differentiable ℝ (Φ (-t))) :
    ∫ x, pfDensity Φ t ρ x = ∫ x, ρ x := by
  rw [← setIntegral_univ, setIntegral_pfDensity_eq Φ t ρ MeasurableSet.univ (fun x _ ↦ hΦ x),
    preimage_univ, setIntegral_univ]

/-- Mass conservation on measurable sets for the flow of a globally Lipschitz `C¹` vector field.
-/
theorem setIntegral_pfDensity_flowOfLipschitz_eq {K : NNReal}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) (hf_s : ContDiff ℝ 1 f) (t : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) :
    ∫ x in B, pfDensity (TauCeti.flowOfLipschitz f hf_lip) t ρ x =
      ∫ x in (TauCeti.flowOfLipschitz f hf_lip) t ⁻¹' B, ρ x :=
  setIntegral_pfDensity_eq (TauCeti.flowOfLipschitz f hf_lip) t ρ hB fun x _ ↦
    TauCeti.differentiable_flowOfLipschitz_apply hf_lip hf_s (-t) x

/-- Full-space mass conservation for the flow of a globally Lipschitz `C¹` vector field. -/
theorem integral_pfDensity_flowOfLipschitz_eq {K : NNReal}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) (hf_s : ContDiff ℝ 1 f) (t : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x, pfDensity (TauCeti.flowOfLipschitz f hf_lip) t ρ x = ∫ x, ρ x :=
  integral_pfDensity_eq (TauCeti.flowOfLipschitz f hf_lip) t ρ
    (TauCeti.differentiable_flowOfLipschitz_apply hf_lip hf_s (-t))

/-- **Liouville differential equation** for the Jacobian determinant of the flow of a globally
Lipschitz `C¹` vector field: $\frac{d}{dt} \det D\Phi_t(x) = (\nabla \cdot f)(\Phi_t(x))
\det D\Phi_t(x)$. -/
theorem hasDerivAt_det_fderiv_flowOfLipschitz {K : NNReal}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) (hf_s : ContDiff ℝ 1 f)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt
      (fun s ↦ LinearMap.det (fderiv ℝ (TauCeti.flowOfLipschitz f hf_lip s) x).toLinearMap)
      (vecDiv f (TauCeti.flowOfLipschitz f hf_lip t x) *
        LinearMap.det (fderiv ℝ (TauCeti.flowOfLipschitz f hf_lip t) x).toLinearMap) t := by
  let Φ := TauCeti.flowOfLipschitz f hf_lip
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let toMat : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      Matrix (Fin n) (Fin n) ℝ :=
    { (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ) with
      cont := ((LinearMap.toMatrix b b).toLinearMap.comp
        (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional }
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ toMat (fderiv ℝ (Φ s) x)
  have hM_deriv : HasDerivAt M (toMat (fderiv ℝ f (Φ t x)) * M t) t := by
    have hcomp := toMat.hasFDerivAt.comp_hasDerivAt t
      (TauCeti.hasDerivAt_fderiv_flowOfLipschitz hf_lip hf_s x t)
    refine hcomp.congr_deriv ?_
    change LinearMap.toMatrix b b
      ((fderiv ℝ f (Φ t x)).comp (fderiv ℝ (Φ t) x)).toLinearMap = _
    rw [show ((fderiv ℝ f (Φ t x)).comp (fderiv ℝ (Φ t) x)).toLinearMap =
        (fderiv ℝ f (Φ t x)).toLinearMap.comp (fderiv ℝ (Φ t) x).toLinearMap from rfl,
      LinearMap.toMatrix_comp b b b]; rfl
  have hdiff := TauCeti.differentiable_flowOfLipschitz_apply hf_lip hf_s
  have hunit_det : IsUnit (M t).det := by
    have hinv := Flow.fderiv_neg_comp (ϕ := Φ) (t := t) (x := x) (hdiff (-t) _) (hdiff t x)
    have hdet_mul : LinearMap.det (fderiv ℝ (Φ (-t)) (Φ t x)).toLinearMap *
        LinearMap.det (fderiv ℝ (Φ t) x).toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      simpa using congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        LinearMap.det L.toLinearMap) hinv
    rw [show (M t).det = LinearMap.det (fderiv ℝ (Φ t) x).toLinearMap from
        LinearMap.det_toMatrix b _, isUnit_iff_ne_zero]
    intro h0; rw [h0, mul_zero] at hdet_mul; exact zero_ne_one hdet_mul
  have hdet_M : HasDerivAt (fun s ↦ (M s).det) _ t :=
    (Matrix.hasFDerivAt_det hunit_det).comp_hasDerivAt t hM_deriv
  have hfun : (fun s ↦ (M s).det) =
      (fun s ↦ LinearMap.det (fderiv ℝ (Φ s) x).toLinearMap) :=
    funext fun s ↦ LinearMap.det_toMatrix b _
  rw [hfun] at hdet_M
  refine hdet_M.congr_deriv ?_
  have htr : Matrix.trace ((M t)⁻¹ * (toMat (fderiv ℝ f (Φ t x)) * M t)) =
      vecDiv f (Φ t x) := by
    rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (M t) hunit_det,
      Matrix.one_mul, show Matrix.trace (toMat (fderiv ℝ f (Φ t x))) =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ f (Φ t x)).toLinearMap from
        (LinearMap.trace_eq_matrix_trace ℝ b _).symm,
      vecDiv_eq_trace_fderiv (hf_s.differentiable one_ne_zero (Φ t x))]
  have hMdet : (M t).det = LinearMap.det (fderiv ℝ (Φ t) x).toLinearMap :=
    LinearMap.det_toMatrix b _
  change (M t).det * Matrix.trace ((M t)⁻¹ * (toMat (fderiv ℝ f (Φ t x)) * M t)) = _
  rw [htr, hMdet]; ring

/-- **Liouville exponential formula**: $\det D\Phi_t(x) = \exp \int_0^t (\nabla \cdot f)
(\Phi_s(x)) \, ds$. -/
theorem det_fderiv_flowOfLipschitz_eq_exp {K : NNReal}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) (hf_s : ContDiff ℝ 1 f)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    LinearMap.det (fderiv ℝ (TauCeti.flowOfLipschitz f hf_lip t) x).toLinearMap =
      Real.exp (∫ τ in (0 : ℝ)..t, vecDiv f (TauCeti.flowOfLipschitz f hf_lip τ x)) := by
  let Φ := TauCeti.flowOfLipschitz f hf_lip
  let divOrb : ℝ → ℝ := fun τ ↦ vecDiv f (Φ τ x)
  have hcont_div : Continuous divOrb :=
    (contDiff_vecDiv (m := 0) (by simpa using hf_s)).continuous.comp
      (Φ.continuous continuous_id continuous_const)
  let I : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, divOrb τ
  let D : ℝ → ℝ := fun s ↦ LinearMap.det (fderiv ℝ (Φ s) x).toLinearMap
  have hI : ∀ s, HasDerivAt I (divOrb s) s := fun s ↦
    (hcont_div.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hE : ∀ s, HasDerivAt (fun u ↦ Real.exp (-I u)) (-divOrb s * Real.exp (-I s)) s :=
    fun s ↦ by simpa [mul_comm] using (hI s).neg.exp
  have hprod : ∀ s, HasDerivAt (fun u ↦ D u * Real.exp (-I u)) 0 s := fun s ↦ by
    have hm := (hasDerivAt_det_fderiv_flowOfLipschitz hf_lip hf_s x s).fun_mul (hE s)
    refine hm.congr_deriv ?_
    change divOrb s * D s * Real.exp (-I s) + D s * (-divOrb s * Real.exp (-I s)) = 0
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hprod s).differentiableAt)
    (fun s ↦ (hprod s).deriv) t 0
  have h0 : D 0 * Real.exp (-I 0) = 1 := by
    have hD0 : D 0 = 1 := by simp [D, Φ, Flow.map_zero, fderiv_id]
    have hI0 : I 0 = 0 := intervalIntegral.integral_same
    rw [hD0, hI0, neg_zero, Real.exp_zero, mul_one]
  rw [h0] at hconst
  calc D t = (D t * Real.exp (-I t)) * Real.exp (I t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = Real.exp (I t) := by rw [hconst, one_mul]

/-- The Jacobian determinant of the flow of a globally Lipschitz `C¹` vector field is positive. -/
theorem det_fderiv_flowOfLipschitz_pos {K : NNReal}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) (hf_s : ContDiff ℝ 1 f)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    0 < LinearMap.det (fderiv ℝ (TauCeti.flowOfLipschitz f hf_lip t) x).toLinearMap := by
  rw [det_fderiv_flowOfLipschitz_eq_exp hf_lip hf_s x t]; exact Real.exp_pos _

/-- A divergence-free globally Lipschitz `C¹` vector field has unit Jacobian determinant. -/
theorem det_fderiv_flowOfLipschitz_eq_one_of_isDivFree {K : NNReal}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) (hf_s : ContDiff ℝ 1 f) (hf_div : IsDivFree f)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    LinearMap.det (fderiv ℝ (TauCeti.flowOfLipschitz f hf_lip t) x).toLinearMap = 1 := by
  rw [det_fderiv_flowOfLipschitz_eq_exp hf_lip hf_s x t]; simp [hf_div.2]

/-- For a divergence-free globally Lipschitz `C¹` vector field, the Perron-Frobenius operator
reduces to pullback along the backward flow: $P^t \rho(x) = \rho(\Phi_{-t}(x))$. -/
theorem pfDensity_eq_self_of_isDivFree {K : NNReal}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) (hf_s : ContDiff ℝ 1 f) (hf_div : IsDivFree f)
    (t : ℝ) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfDensity (TauCeti.flowOfLipschitz f hf_lip) t ρ x =
      ρ (TauCeti.flowOfLipschitz f hf_lip (-t) x) := by
  rw [pfDensity_def, det_fderiv_flowOfLipschitz_eq_one_of_isDivFree hf_lip hf_s hf_div x (-t),
    abs_one, mul_one]

end PerronFrobenius

/-! ### Infinitesimal Generators, Continuity/Koopman PDEs, and Duality -/

section GeneratorsAndDuality

variable {n : ℕ}

/-- Infinitesimal generator of the Perron-Frobenius operator for a vector field `f`:
$\mathcal{A} \rho = -(\nabla \cdot f)\rho - f \cdot \nabla \rho$. -/
def pfGenerator (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(vecDiv f x * ρ x + ∑ i : Fin n, f x i * coordDeriv i ρ x)

/-- Definitional unfolding of `pfGenerator`. -/
lemma pfGenerator_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfGenerator f ρ x = -(vecDiv f x * ρ x + ∑ i : Fin n, f x i * coordDeriv i ρ x) := rfl

/-- Pointwise evaluation of `pfGenerator`. -/
lemma pfGenerator_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfGenerator f ρ x = -(vecDiv f x * ρ x + ∑ i : Fin n, f x i * coordDeriv i ρ x) := rfl

/-- Divergence form of the Perron-Frobenius generator:
$\mathcal{A} \rho = -\sum_i \partial_{x_i} (\rho f_i)$. -/
theorem pfGenerator_eq_neg_sum_coordDeriv
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hρ : DifferentiableAt ℝ ρ x) :
    pfGenerator f ρ x = -∑ i : Fin n, coordDeriv i (fun y ↦ ρ y * f y i) x := by
  rw [pfGenerator_def, vecDiv_def, Finset.sum_mul, add_comm]
  congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordDeriv_mul hρ (differentiableAt_coord hf i) i]; ring

/-- Fréchet-derivative form of the Perron-Frobenius generator. -/
theorem pfGenerator_eq_neg_fderiv
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfGenerator f ρ x = -(vecDiv f x * ρ x + fderiv ℝ ρ x (f x)) := by
  rw [pfGenerator_def, fderiv_apply_eq_sum_coordDeriv ρ x (f x)]; simp only [smul_eq_mul]

/-- Additivity of `pfGenerator` in the density argument. -/
theorem pfGenerator_add (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hρ₁ : DifferentiableAt ℝ ρ₁ x) (hρ₂ : DifferentiableAt ℝ ρ₂ x) :
    pfGenerator f (fun y ↦ ρ₁ y + ρ₂ y) x = pfGenerator f ρ₁ x + pfGenerator f ρ₂ x := by
  simp only [pfGenerator_def]
  have hsum : ∑ i : Fin n, f x i * coordDeriv i (fun y ↦ ρ₁ y + ρ₂ y) x =
      (∑ i : Fin n, f x i * coordDeriv i ρ₁ x) +
      (∑ i : Fin n, f x i * coordDeriv i ρ₂ x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coordDeriv_add hρ₁ hρ₂ i, mul_add]
  rw [hsum]; ring

/-- Scalar homogeneity of `pfGenerator` in the density argument. -/
theorem pfGenerator_smul (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : ℝ) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfGenerator f (fun y ↦ c * ρ y) x = c * pfGenerator f ρ x := by
  simp only [pfGenerator_def]
  have hsum : ∑ i : Fin n, f x i * coordDeriv i (fun y ↦ c * ρ y) x =
      c * ∑ i : Fin n, f x i * coordDeriv i ρ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun y ↦ c * ρ y) = fun y ↦ c • ρ y from rfl, coordDeriv_const_smul]
    simp [smul_eq_mul, mul_left_comm]
  rw [hsum]; ring

/-- Additivity of `pfGenerator` in the vector field argument. -/
theorem pfGenerator_add_field
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    pfGenerator (fun y ↦ f₁ y + f₂ y) ρ x = pfGenerator f₁ ρ x + pfGenerator f₂ ρ x := by
  simp only [pfGenerator_def, vecDiv_add hf₁ hf₂, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- Scalar homogeneity of `pfGenerator` in the vector field argument. -/
theorem pfGenerator_smul_field (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfGenerator (fun y ↦ c • f y) ρ x = c * pfGenerator f ρ x := by
  simp only [pfGenerator_def, vecDiv_smul, PiLp.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
  ring

/-- Infinitesimal generator of the Koopman operator for a vector field `f`:
$\mathcal{C} \theta = \nabla \theta \cdot f = \sum_i (\partial_{x_i} \theta) f_i$. -/
def koopmanGenerator (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, coordDeriv i θ x * f x i

/-- Definitional unfolding of `koopmanGenerator`. -/
lemma koopmanGenerator_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGenerator f θ x = ∑ i : Fin n, coordDeriv i θ x * f x i := rfl

/-- Pointwise evaluation of `koopmanGenerator`. -/
lemma koopmanGenerator_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGenerator f θ x = ∑ i : Fin n, coordDeriv i θ x * f x i := rfl

/-- Fréchet-derivative form of the Koopman generator: $\mathcal{C} \theta(x) = D\theta(x)(f(x))$.
-/
theorem koopmanGenerator_eq_fderiv
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGenerator f θ x = fderiv ℝ θ x (f x) := by
  rw [koopmanGenerator_def, fderiv_apply_eq_sum_coordDeriv θ x (f x)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [smul_eq_mul, mul_comm]

/-- Additivity of `koopmanGenerator` in the observable argument. -/
theorem koopmanGenerator_add (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hθ₁ : DifferentiableAt ℝ θ₁ x) (hθ₂ : DifferentiableAt ℝ θ₂ x) :
    koopmanGenerator f (fun y ↦ θ₁ y + θ₂ y) x =
      koopmanGenerator f θ₁ x + koopmanGenerator f θ₂ x := by
  simp only [koopmanGenerator_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coordDeriv_add hθ₁ hθ₂ i, add_mul]

/-- Scalar homogeneity of `koopmanGenerator` in the observable argument. -/
theorem koopmanGenerator_smul (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : ℝ) (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGenerator f (fun y ↦ c * θ y) x = c * koopmanGenerator f θ x := by
  simp only [koopmanGenerator_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ c * θ y) = fun y ↦ c • θ y from rfl, coordDeriv_const_smul]
  simp [smul_eq_mul, mul_assoc]

/-- Additivity of `koopmanGenerator` in the vector field argument. -/
theorem koopmanGenerator_add_field
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGenerator (fun y ↦ f₁ y + f₂ y) θ x =
      koopmanGenerator f₁ θ x + koopmanGenerator f₂ θ x := by
  simp only [koopmanGenerator_def, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `koopmanGenerator` in the vector field argument. -/
theorem koopmanGenerator_smul_field (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGenerator (fun y ↦ c • f y) θ x = c * koopmanGenerator f θ x := by
  simp only [koopmanGenerator_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Koopman composition operator on `EuclideanSpace ℝ (Fin n)` via `Dynamics.Semigroup.koopmanOp`.
-/
def koopmanDensity (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  Dynamics.Semigroup.koopmanOp Φ t θ

/-- Definitional unfolding of `koopmanDensity`. -/
lemma koopmanDensity_def (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) :
    koopmanDensity Φ t θ = Dynamics.Semigroup.koopmanOp Φ t θ := rfl

/-- Pointwise evaluation of `koopmanDensity`. -/
@[simp, grind =]
lemma koopmanDensity_apply (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanDensity Φ t θ x = θ (Φ t x) := rfl

/-- Regularity preservation: if `f` is `ContDiff ℝ (m + 1)` and globally Lipschitz and `ρ` is
`ContDiff ℝ m`, then `pfDensity Φ t ρ` is `ContDiff ℝ m`. -/
theorem contDiff_pfDensity {K : NNReal} {m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) (hf_s : ContDiff ℝ (m + 1 : ℕ) f)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ m ρ) (t : ℝ) :
    ContDiff ℝ m (pfDensity (TauCeti.flowOfLipschitz f hf_lip) t ρ) := by
  let Φ := TauCeti.flowOfLipschitz f hf_lip
  have hΦ_cd : ContDiff ℝ (m + 1 : ℕ) (Φ (-t)) :=
    TauCeti.contDiff_flowOfLipschitz_apply m f hf_lip (by simpa using hf_s) (-t)
  have hρ_cd : ContDiff ℝ m (fun x ↦ ρ (Φ (-t) x)) :=
    hρ.comp (hΦ_cd.of_le (by exact_mod_cast Nat.le_succ m))
  have hdet_cd : ContDiff ℝ m (fun x ↦ LinearMap.det (fderiv ℝ (Φ (-t)) x).toLinearMap) :=
    (ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).comp
      (hΦ_cd.fderiv_right le_rfl)
  have h_eq : pfDensity Φ t ρ =
      fun x ↦ ρ (Φ (-t) x) * LinearMap.det (fderiv ℝ (Φ (-t)) x).toLinearMap := by
    funext x
    rw [pfDensity_def, abs_of_pos (det_fderiv_flowOfLipschitz_pos hf_lip
      (hf_s.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))) x (-t))]
  rw [h_eq]; exact hρ_cd.mul hdet_cd

/-- Differentiability of `pfDensity Φ t ρ` for a globally Lipschitz `C²` field and `C¹` density.
-/
theorem differentiable_pfDensity {K : NNReal}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) (hf_s : ContDiff ℝ 2 f)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 1 ρ) (t : ℝ) :
    Differentiable ℝ (pfDensity (TauCeti.flowOfLipschitz f hf_lip) t ρ) :=
  (contDiff_pfDensity hf_lip hf_s hρ t).differentiable one_ne_zero

/-- Time derivative at `0` of the Perron-Frobenius evolution of a density equals `pfGenerator`.
-/
theorem hasDerivAt_pfDensity_zero {K : NNReal}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) (hf_s : ContDiff ℝ 1 f)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hρ : DifferentiableAt ℝ ρ x) :
    HasDerivAt (fun s ↦ pfDensity (TauCeti.flowOfLipschitz f hf_lip) s ρ x)
      (pfGenerator f ρ x) 0 := by
  let Φ := TauCeti.flowOfLipschitz f hf_lip
  have h_orbit : HasDerivAt (fun s ↦ Φ (-s) x) (-f x) (0 : ℝ) := by
    have h1 := (TauCeti.hasDerivAt_flowOfLipschitz hf_lip x (-0)).scomp (0 : ℝ)
      (hasDerivAt_neg (0 : ℝ))
    exact h1.congr_deriv (by simp)
  have h_rho : HasDerivAt (fun s ↦ ρ (Φ (-s) x))
      (-∑ i : Fin n, f x i * coordDeriv i ρ x) (0 : ℝ) := by
    refine (hρ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h_orbit (by simp [Φ])).congr_deriv ?_
    rw [map_neg, fderiv_apply_eq_sum_coordDeriv ρ x (f x)]; simp only [smul_eq_mul]
  have h_det : HasDerivAt (fun s ↦ LinearMap.det (fderiv ℝ (Φ (-s)) x).toLinearMap)
      (-vecDiv f x) (0 : ℝ) := by
    refine ((hasDerivAt_det_fderiv_flowOfLipschitz hf_lip hf_s x (-0)).comp (0 : ℝ)
      (hasDerivAt_neg (0 : ℝ))).congr_deriv ?_
    simp [Flow.map_zero, fderiv_id]
  have h_prod := h_rho.fun_mul h_det
  have h_eq : (fun s ↦ pfDensity Φ s ρ x) =
      fun s ↦ ρ (Φ (-s) x) * LinearMap.det (fderiv ℝ (Φ (-s)) x).toLinearMap := funext fun s ↦ by
    rw [pfDensity_def, abs_of_pos (det_fderiv_flowOfLipschitz_pos hf_lip hf_s x (-s))]
  rw [h_eq]
  refine h_prod.congr_deriv ?_
  have hdet0 : LinearMap.det (fderiv ℝ (Φ (-0)) x).toLinearMap = 1 := by
    simp [Φ, Flow.map_zero, fderiv_id]
  rw [hdet0, neg_zero, Φ.map_zero_apply, pfGenerator_def]; ring

/-- **Continuity equation** for the Perron-Frobenius density evolution:
$\frac{\partial}{\partial t} P^t \rho = \mathcal{A} (P^t \rho)$. -/
theorem hasDerivAt_pfDensity {K : NNReal}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) (hf_s : ContDiff ℝ 2 f)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ pfDensity (TauCeti.flowOfLipschitz f hf_lip) s ρ x)
      (pfGenerator f (pfDensity (TauCeti.flowOfLipschitz f hf_lip) t ρ) x) t := by
  let Φ := TauCeti.flowOfLipschitz f hf_lip
  have hdiff1 : ContDiff ℝ 1 f := hf_s.of_le (by norm_num)
  have hΦ_diff : ∀ r, Differentiable ℝ (Φ r) :=
    TauCeti.differentiable_flowOfLipschitz_apply hf_lip hdiff1
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have h0 := (hasDerivAt_pfDensity_zero hf_lip hdiff1
    (differentiable_pfDensity hf_lip hf_s hρ t x)).comp_of_eq t hsub (sub_self t).symm
  have heq : ((fun u ↦ pfDensity Φ u (pfDensity Φ t ρ) x) ∘ fun s ↦ s - t) =
      (fun s ↦ pfDensity Φ s ρ x) := funext fun s ↦ by
    change pfDensity Φ (s - t) (pfDensity Φ t ρ) x = pfDensity Φ s ρ x
    rw [← pfDensity_add Φ ρ x (hΦ_diff (-t) _) (hΦ_diff (-(s - t)) _), sub_add_cancel]
  rw [heq, mul_one] at h0; exact h0

/-- Time derivative at `0` of the Koopman evolution equals `koopmanGenerator`. -/
theorem hasDerivAt_koopmanOp_zero {K : NNReal}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hθ : DifferentiableAt ℝ θ x) :
    HasDerivAt (fun s ↦ Dynamics.Semigroup.koopmanOp
      (TauCeti.flowOfLipschitz f hf_lip) s θ x) (koopmanGenerator f θ x) 0 := by
  let Φ := TauCeti.flowOfLipschitz f hf_lip
  have h := hθ.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (TauCeti.hasDerivAt_flowOfLipschitz hf_lip x 0) (by simp)
  refine h.congr_deriv ?_; rw [Φ.map_zero_apply, koopmanGenerator_eq_fderiv]

/-- Time derivative at arbitrary `t` of the Koopman evolution evaluated along the orbit. -/
theorem hasDerivAt_koopmanOp_eval {K : NNReal}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (t : ℝ)
    (hθ : DifferentiableAt ℝ θ (TauCeti.flowOfLipschitz f hf_lip t x)) :
    HasDerivAt (fun s ↦ Dynamics.Semigroup.koopmanOp
      (TauCeti.flowOfLipschitz f hf_lip) s θ x)
      (koopmanGenerator f θ (TauCeti.flowOfLipschitz f hf_lip t x)) t := by
  have h := hθ.hasFDerivAt.comp_hasDerivAt t (TauCeti.hasDerivAt_flowOfLipschitz hf_lip x t)
  refine h.congr_deriv ?_; rw [koopmanGenerator_eq_fderiv]

/-- Commutativity of the Koopman operator with its generator:
$\mathcal{C}(K^t \theta)(x) = (\mathcal{C}\theta)(\Phi_t(x))$. -/
theorem koopmanGenerator_koopmanOp {K : NNReal}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) (hf_s : ContDiff ℝ 1 f)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (t : ℝ)
    (hθ : DifferentiableAt ℝ θ (TauCeti.flowOfLipschitz f hf_lip t x)) :
    koopmanGenerator f (Dynamics.Semigroup.koopmanOp
      (TauCeti.flowOfLipschitz f hf_lip) t θ) x =
      koopmanGenerator f θ (TauCeti.flowOfLipschitz f hf_lip t x) := by
  let Φ := TauCeti.flowOfLipschitz f hf_lip
  have hΦ_diff : DifferentiableAt ℝ (Φ t) x :=
    TauCeti.differentiable_flowOfLipschitz_apply hf_lip hf_s t x
  have hvel : fderiv ℝ (Φ t) x (f x) = f (Φ t x) := by
    apply Flow.fderiv_apply_of_hasDerivAt (ϕ := Φ) (t := t) (x := x)
    · simpa [Φ] using TauCeti.hasDerivAt_flowOfLipschitz hf_lip x 0
    · simpa [Φ] using TauCeti.hasDerivAt_flowOfLipschitz hf_lip (Φ t x) 0
    · exact hΦ_diff
  rw [koopmanGenerator_eq_fderiv, koopmanGenerator_eq_fderiv]
  change fderiv ℝ (θ ∘ Φ t) x (f x) = _
  rw [fderiv_comp x hθ hΦ_diff, ContinuousLinearMap.comp_apply, hvel]

/-- **Koopman evolution equation**: $\frac{d}{dt} (K^t \theta)(x) = \mathcal{C}(K^t \theta)(x)$.
-/
theorem hasDerivAt_koopmanOp {K : NNReal}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_lip : LipschitzWith K f) (hf_s : ContDiff ℝ 1 f)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (t : ℝ)
    (hθ : DifferentiableAt ℝ θ (TauCeti.flowOfLipschitz f hf_lip t x)) :
    HasDerivAt (fun s ↦ Dynamics.Semigroup.koopmanOp
      (TauCeti.flowOfLipschitz f hf_lip) s θ x)
      (koopmanGenerator f (Dynamics.Semigroup.koopmanOp
        (TauCeti.flowOfLipschitz f hf_lip) t θ) x) t := by
  rw [koopmanGenerator_koopmanOp hf_lip hf_s t hθ]; exact hasDerivAt_koopmanOp_eval hf_lip t hθ

/-- **$L^1$--$L^\infty$ duality** between the Koopman and Perron-Frobenius operators:
$\int (K^t \theta) \rho \, dx = \int \theta (P^t \rho) \, dx$. -/
theorem integral_koopmanOp_mul_eq_integral_mul_pfDensity
    (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (θ ρ : EuclideanSpace ℝ (Fin n) → ℝ) (hΦ : Differentiable ℝ (Φ (-t))) :
    ∫ x, Dynamics.Semigroup.koopmanOp Φ t θ x * ρ x =
      ∫ x, θ x * pfDensity Φ t ρ x := by
  have him : Φ (-t) '' Set.univ = Set.univ := by
    simpa [preimage_univ] using Φ.image_eq_preimage_symm (-t) Set.univ
  have h := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (s := Set.univ) (f := Φ (-t)) (f' := fun x ↦ fderiv ℝ (Φ (-t)) x)
    MeasurableSet.univ (fun x _ ↦ (hΦ x).hasFDerivAt.hasFDerivWithinAt)
    ((Φ.toHomeomorph (-t)).injective.injOn) (fun y ↦ θ (Φ t y) * ρ y)
  rw [him, setIntegral_univ, setIntegral_univ] at h
  rw [show (fun x ↦ Dynamics.Semigroup.koopmanOp Φ t θ x * ρ x) =
      fun y ↦ θ (Φ t y) * ρ y from rfl, h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, Φ.map_apply_map_neg t x, pfDensity_def]; ring

/-- Integrability of both dual pairings when $\rho \in L^1$ and $\theta \in L^\infty$. -/
theorem integrable_koopmanOp_mul_and_mul_pfDensity
    (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    {θ ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : Differentiable ℝ (Φ (-t)))
    (hθ : MemLp θ ⊤ volume) (hρ : Integrable ρ volume) :
    Integrable (fun x ↦ Dynamics.Semigroup.koopmanOp Φ t θ x * ρ x) volume ∧
      Integrable (fun x ↦ θ x * pfDensity Φ t ρ x) volume := by
  have hpf_int : Integrable (pfDensity Φ t ρ) volume := by
    rw [← integrableOn_univ, integrableOn_pfDensity_iff Φ t ρ MeasurableSet.univ
      (fun x _ ↦ hΦ x), preimage_univ, integrableOn_univ]
    exact hρ
  have h_rhs : Integrable (fun x ↦ θ x * pfDensity Φ t ρ x) volume :=
    hpf_int.mul_of_top_right hθ
  have h_lhs : Integrable (fun x ↦ Dynamics.Semigroup.koopmanOp Φ t θ x * ρ x) volume := by
    rw [← integrableOn_univ]
    have h_eq := integrableOn_pfDensity_iff Φ t
      (fun y ↦ Dynamics.Semigroup.koopmanOp Φ t θ y * ρ y) MeasurableSet.univ
      (fun x _ ↦ hΦ x)
    rw [preimage_univ, integrableOn_univ] at h_eq
    have h_id : pfDensity Φ t (fun y ↦ Dynamics.Semigroup.koopmanOp Φ t θ y * ρ y) =
        fun x ↦ θ x * pfDensity Φ t ρ x := funext fun x ↦ by
      simp only [pfDensity_def, Dynamics.Semigroup.koopmanOp_apply, Φ.map_apply_map_neg t x]
      ring
    rw [h_id] at h_eq
    exact h_eq.mp h_rhs
  exact ⟨h_lhs, h_rhs⟩

/-- Dual pairing identity together with integrability for $\rho \in L^1$ and $\theta \in L^\infty$.
-/
theorem integral_koopmanOp_mul_eq_integral_mul_pfDensity_of_memLp
    (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    {θ ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : Differentiable ℝ (Φ (-t)))
    (hθ : MemLp θ ⊤ volume) (hρ : Integrable ρ volume) :
    Integrable (fun x ↦ Dynamics.Semigroup.koopmanOp Φ t θ x * ρ x) volume ∧
      Integrable (fun x ↦ θ x * pfDensity Φ t ρ x) volume ∧
      ∫ x, Dynamics.Semigroup.koopmanOp Φ t θ x * ρ x =
        ∫ x, θ x * pfDensity Φ t ρ x :=
  ⟨(integrable_koopmanOp_mul_and_mul_pfDensity Φ t hΦ hθ hρ).1,
    (integrable_koopmanOp_mul_and_mul_pfDensity Φ t hΦ hθ hρ).2,
    integral_koopmanOp_mul_eq_integral_mul_pfDensity Φ t θ ρ hΦ⟩

/-- The integral of the divergence of a compactly supported `C¹` vector field on
`EuclideanSpace ℝ (Fin n)` vanishes. -/
theorem integral_vecDiv_eq_zero
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hW : ContDiff ℝ 1 W) (hWc : HasCompactSupport W) :
    Integrable (vecDiv W) volume ∧ ∫ x, vecDiv W x = 0 := by
  cases n with
  | zero =>
    have h0 : vecDiv W = 0 := by funext x; simp [vecDiv_def]
    rw [h0]; exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  | succ k =>
    let e := EuclideanSpace.equiv (Fin (k + 1)) ℝ
    let W' : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun y ↦ e (W (WithLp.toLp 2 y))
    have hW' : ContDiff ℝ 1 W' := e.contDiff.comp (hW.comp e.symm.contDiff)
    have hW'c : HasCompactSupport W' :=
      (hWc.comp_homeomorph e.symm.toHomeomorph).comp_left e.map_zero
    have hdiv_eq (y : Fin (k + 1) → ℝ) :
        ∑ i : Fin (k + 1), fderiv ℝ W' y (Pi.single i 1) i =
          vecDiv W (WithLp.toLp 2 y) := by
      have hfd : HasFDerivAt W' ((e : _ →L[ℝ] _).comp
          ((fderiv ℝ W (WithLp.toLp 2 y)).comp (e.symm : _ →L[ℝ] _))) y :=
        e.hasFDerivAt.comp y
          ((hW.differentiable one_ne_zero (WithLp.toLp 2 y)).hasFDerivAt.comp y
            e.symm.hasFDerivAt)
      rw [hfd.fderiv, vecDiv_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hes : e.symm (Pi.single i 1) = EuclideanSpace.single i 1 := by
        ext j; simp [e, EuclideanSpace.equiv, PiLp.single_apply]
      rw [coordDeriv_component (hW.differentiable one_ne_zero (WithLp.toLp 2 y)) i i]
      simp [e, hes]
    have hdiv := MeasureTheory.integral_divergence_eq_zero (n := k) hW' hW'c
    have hint' : Integrable (vecDiv W ∘ MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)) volume := by
      change Integrable (fun y ↦ vecDiv W (WithLp.toLp 2 y)) volume
      simpa only [hdiv_eq] using hdiv.1
    have hmp_int : Integrable (vecDiv W) volume :=
      ((PiLp.volume_preserving_toLp (Fin (k + 1))).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).measurableEmbedding).mp hint'
    have hval : ∫ x, vecDiv W x = 0 := by
      rw [← (PiLp.volume_preserving_toLp (Fin (k + 1))).integral_comp
        (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).measurableEmbedding (vecDiv W)]
      simpa only [MeasurableEquiv.coe_toLp, hdiv_eq] using hdiv.2
    exact ⟨hmp_int, hval⟩

/-- Integration-by-parts duality for the Koopman and Perron-Frobenius infinitesimal generators on
compactly supported `C¹` functions: $\int (\mathcal{C}\theta) \rho \, dx = \int \theta
(\mathcal{A}\rho) \, dx$. -/
theorem integral_koopmanGenerator_mul_eq_integral_mul_pfGenerator
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f)
    {θ ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ 1 θ) (hρ : ContDiff ℝ 1 ρ)
    (hθc : HasCompactSupport θ) (hρc : HasCompactSupport ρ) :
    ∫ x, koopmanGenerator f θ x * ρ x = ∫ x, θ x * pfGenerator f ρ x := by
  let W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ (θ x * ρ x) • f x
  have hdiv_zero := integral_vecDiv_eq_zero ((hθ.mul hρ).smul hf) (hθc.mul_right.smul_right)
  have hW_id (x : EuclideanSpace ℝ (Fin n)) :
      vecDiv W x = koopmanGenerator f θ x * ρ x - θ x * pfGenerator f ρ x := by
    have hfd_θ : DifferentiableAt ℝ θ x := hθ.differentiable one_ne_zero x
    have hfd_ρ : DifferentiableAt ℝ ρ x := hρ.differentiable one_ne_zero x
    have hfd_f : DifferentiableAt ℝ f x := hf.differentiable one_ne_zero x
    rw [show W = fun y ↦ (θ y * ρ y) • f y from rfl,
      vecDiv_const_smul_fun (hfd_θ.fun_mul hfd_ρ) hfd_f, koopmanGenerator_def, pfGenerator_def]
    have hsum : ∑ i : Fin n, coordDeriv i (fun y ↦ θ y * ρ y) x * f x i =
        (∑ i : Fin n, coordDeriv i θ x * f x i) * ρ x +
        θ x * ∑ i : Fin n, f x i * coordDeriv i ρ x := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [coordDeriv_mul hfd_θ hfd_ρ i]; ring
    rw [hsum]; ring
  have h_lhs_cont : Continuous (fun x ↦ koopmanGenerator f θ x * ρ x) :=
    (continuous_finsetSum _ fun i _ ↦
      ((contDiff_coordDeriv (m := 0) (by simpa using hθ) i).continuous).mul
        ((contDiff_coord hf i).continuous)).mul hρ.continuous
  have h_rhs_cont : Continuous (fun x ↦ θ x * pfGenerator f ρ x) :=
    hθ.continuous.mul <| Continuous.neg <|
      ((contDiff_vecDiv (m := 0) (by simpa using hf)).continuous.mul hρ.continuous).add
        (continuous_finsetSum _ fun i _ ↦
          ((contDiff_coord hf i).continuous).mul
            (contDiff_coordDeriv (m := 0) (by simpa using hρ) i).continuous)
  have hdiff_int : ∫ x, (koopmanGenerator f θ x * ρ x - θ x * pfGenerator f ρ x) = 0 := by
    have h0 : ∫ x, vecDiv W x = 0 := hdiv_zero.2
    simpa only [← hW_id] using h0
  rw [integral_sub (h_lhs_cont.integrable_of_hasCompactSupport hρc.mul_left)
    (h_rhs_cont.integrable_of_hasCompactSupport hθc.mul_right), sub_eq_zero] at hdiff_int
  exact hdiff_int

end GeneratorsAndDuality

/-! ### Second Iterates, Source Erratum Counterexample, and Positive Witness -/

section SecondIteratesAndErratum

variable {n : ℕ}

/-- Explicit expansion of the second iterate $\mathcal{C}^2 \theta$ of the Koopman generator. -/
theorem koopmanGenerator_sq_eq
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ 2 θ)
    (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGenerator f (koopmanGenerator f θ) x =
      ∑ i : Fin n, ∑ j : Fin n,
        (coordDeriv i (coordDeriv j θ) x * (f x i * f x j) +
          coordDeriv i θ x * coordDeriv j (fun y ↦ f y i) x * f x j) := by
  have hθ_d1 : ∀ i, ContDiff ℝ 1 (coordDeriv i θ) := fun i ↦ contDiff_coordDeriv (m := 1) hθ i
  have hf_d1 : ∀ i, ContDiff ℝ 1 (fun y ↦ f y i) := fun i ↦ contDiff_coord hf i
  rw [koopmanGenerator_def]
  have hstep : ∑ j : Fin n, coordDeriv j (koopmanGenerator f θ) x * f x j =
      ∑ j : Fin n, (∑ i : Fin n,
        (coordDeriv i (coordDeriv j θ) x * (f x i * f x j) +
          coordDeriv i θ x * coordDeriv j (fun y ↦ f y i) x * f x j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum : coordDeriv j (fun y ↦ ∑ i : Fin n, coordDeriv i θ y * f y i) x =
        ∑ i : Fin n, coordDeriv j (fun y ↦ coordDeriv i θ y * f y i) x :=
      coordDeriv_sum Finset.univ (fun i _ ↦
        ((hθ_d1 i).differentiable one_ne_zero x).mul
          ((hf_d1 i).differentiable one_ne_zero x)) j
    change coordDeriv j (fun y ↦ ∑ i : Fin n, coordDeriv i θ y * f y i) x * f x j = _
    rw [hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordDeriv_mul ((hθ_d1 i).differentiable one_ne_zero x)
      ((hf_d1 i).differentiable one_ne_zero x) j, coordDeriv_comm hθ j i x]; ring
  rw [hstep, Finset.sum_comm]

/-- The second-iterate Perron-Frobenius operator formula as stated in the source without the
$(f \cdot \nabla (\nabla \cdot f)) \rho$ term. -/
def pfGenerator_sq_stated (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (vecDiv f x) ^ 2 * ρ x +
    2 * vecDiv f x * (∑ i : Fin n, f x i * coordDeriv i ρ x) +
    ∑ i : Fin n, ∑ j : Fin n,
      (f x i * f x j * coordDeriv i (coordDeriv j ρ) x +
        f x i * coordDeriv i (fun y ↦ f y j) x * coordDeriv j ρ x)

/-- Definitional unfolding of `pfGenerator_sq_stated`. -/
lemma pfGenerator_sq_stated_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfGenerator_sq_stated f ρ x =
      (vecDiv f x) ^ 2 * ρ x +
        2 * vecDiv f x * (∑ i : Fin n, f x i * coordDeriv i ρ x) +
        ∑ i : Fin n, ∑ j : Fin n,
          (f x i * f x j * coordDeriv i (coordDeriv j ρ) x +
            f x i * coordDeriv i (fun y ↦ f y j) x * coordDeriv j ρ x) := rfl

/-- Repaired exact formula for the second iterate $\mathcal{A}^2 \rho$ of the Perron-Frobenius
generator, adding the missing $(f \cdot \nabla (\nabla \cdot f)) \rho$ term to
`pfGenerator_sq_stated`. -/
theorem pfGenerator_sq_eq
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pfGenerator f (pfGenerator f ρ) x =
      pfGenerator_sq_stated f ρ x +
        (∑ i : Fin n, f x i * coordDeriv i (vecDiv f) x) * ρ x := by
  have hdiv_diff : DifferentiableAt ℝ (vecDiv f) x :=
    (contDiff_vecDiv (m := 1) hf).differentiable one_ne_zero x
  have hρ_d1 : ∀ j, ContDiff ℝ 1 (coordDeriv j ρ) := fun j ↦ contDiff_coordDeriv (m := 1) hρ j
  have hf_d1 : ∀ j, ContDiff ℝ 1 (fun y ↦ f y j) := fun j ↦ contDiff_coord hf.of_succ j
  have hρ_diff : DifferentiableAt ℝ ρ x := (hρ.of_succ).differentiable one_ne_zero x
  rw [pfGenerator_def]
  have hneg : ∀ i : Fin n, coordDeriv i (pfGenerator f ρ) x =
      -(coordDeriv i (vecDiv f) x * ρ x + vecDiv f x * coordDeriv i ρ x +
        ∑ j : Fin n, (coordDeriv i (fun y ↦ f y j) x * coordDeriv j ρ x +
          f x j * coordDeriv i (coordDeriv j ρ) x)) := by
    intro i
    change coordDeriv i (fun y ↦ -(vecDiv f y * ρ y +
      ∑ j : Fin n, f y j * coordDeriv j ρ y)) x = _
    have h_summand : ∀ j ∈ Finset.univ,
        DifferentiableAt ℝ (fun y ↦ f y j * coordDeriv j ρ y) x := fun j _ ↦
      ((hf_d1 j).differentiable one_ne_zero x).fun_mul ((hρ_d1 j).differentiable one_ne_zero x)
    rw [coordDeriv_neg, coordDeriv_add (hdiv_diff.fun_mul hρ_diff)
      (DifferentiableAt.fun_sum h_summand) i,
      coordDeriv_mul hdiv_diff hρ_diff i, coordDeriv_sum Finset.univ h_summand i]
    have h_inner : ∑ j : Fin n, coordDeriv i (fun y ↦ f y j * coordDeriv j ρ y) x =
        ∑ j : Fin n, (coordDeriv i (fun y ↦ f y j) x * coordDeriv j ρ x +
          f x j * coordDeriv i (coordDeriv j ρ) x) :=
      Finset.sum_congr rfl fun j _ ↦
        coordDeriv_mul ((hf_d1 j).differentiable one_ne_zero x)
          ((hρ_d1 j).differentiable one_ne_zero x) i
    rw [h_inner]
  have h_sum_eq : ∑ i : Fin n, f x i * coordDeriv i (pfGenerator f ρ) x =
      -((∑ i : Fin n, f x i * coordDeriv i (vecDiv f) x) * ρ x +
        vecDiv f x * (∑ i : Fin n, f x i * coordDeriv i ρ x) +
        ∑ i : Fin n, ∑ j : Fin n,
          (f x i * coordDeriv i (fun y ↦ f y j) x * coordDeriv j ρ x +
            f x i * f x j * coordDeriv i (coordDeriv j ρ) x)) := by
    simp only [hneg, mul_neg, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul]
    congr 1
    have h1 : ∑ i : Fin n, f x i * coordDeriv i (vecDiv f) x * ρ x =
        ∑ i : Fin n, f x i * (coordDeriv i (vecDiv f) x * ρ x) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ i : Fin n, vecDiv f x * (f x i * coordDeriv i ρ x) =
        ∑ i : Fin n, f x i * (vecDiv f x * coordDeriv i ρ x) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have h3 : ∑ i : Fin n, ∑ j : Fin n, f x i * coordDeriv i (fun y ↦ f y j) x * coordDeriv j ρ x =
        ∑ i : Fin n, ∑ j : Fin n, f x i * (coordDeriv i (fun y ↦ f y j) x * coordDeriv j ρ x) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h4 : ∑ i : Fin n, ∑ j : Fin n, f x i * f x j * coordDeriv i (coordDeriv j ρ) x =
        ∑ i : Fin n, ∑ j : Fin n, f x i * (f x j * coordDeriv i (coordDeriv j ρ) x) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, h3, h4]
  rw [pfGenerator_def, h_sum_eq, pfGenerator_sq_stated_def]
  have h_dbl : ∑ i : Fin n, ∑ j : Fin n,
      (f x i * coordDeriv i (fun y ↦ f y j) x * coordDeriv j ρ x +
        f x i * f x j * coordDeriv i (coordDeriv j ρ) x) =
      ∑ i : Fin n, ∑ j : Fin n,
        (f x i * f x j * coordDeriv i (coordDeriv j ρ) x +
          f x i * coordDeriv i (fun y ↦ f y j) x * coordDeriv j ρ x) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h_dbl]; ring

private lemma coordDeriv_eq_deriv {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} {d : ℝ}
    (hg : DifferentiableAt ℝ g x)
    (hline : HasDerivAt (fun s : ℝ ↦ g (x + s • EuclideanSpace.single i 1)) d 0) :
    coordDeriv i g x = d := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add x
  have h := hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  change HasDerivAt (fun s : ℝ ↦ g (x + s • EuclideanSpace.single i 1))
    (coordDeriv i g x) 0 at h
  exact h.unique hline

private noncomputable def erratumField (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  Real.cos (x 0) • EuclideanSpace.single 0 1

private noncomputable def erratumDensity (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-(x 0) ^ 2)

private lemma erratumField_apply (x : EuclideanSpace ℝ (Fin 1)) :
    erratumField x 0 = Real.cos (x 0) := by
  simp [erratumField]

private lemma erratumField_contDiff : ContDiff ℝ ⊤ erratumField :=
  (Real.contDiff_cos.comp (contDiff_coord contDiff_id 0)).smul contDiff_const

private lemma erratumField_lipschitz : LipschitzWith 1 erratumField := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsub : erratumField x - erratumField y =
      (Real.cos (x 0) - Real.cos (y 0)) • EuclideanSpace.single (0 : Fin 1) 1 := by
    simp [erratumField, sub_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  calc |Real.cos (x 0) - Real.cos (y 0)| = dist (Real.cos (x 0)) (Real.cos (y 0)) :=
        (Real.dist_eq _ _).symm
    _ ≤ dist (x 0) (y 0) := by simpa using Real.lipschitzWith_cos.dist_le_mul (x 0) (y 0)
    _ = ‖(x - y) 0‖ := Real.dist_eq _ _
    _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0

private lemma erratumDensity_contDiff : ContDiff ℝ ⊤ erratumDensity :=
  (((contDiff_coord contDiff_id 0).pow 2).neg).exp

private lemma erratumDensity_integrable : Integrable erratumDensity volume := by
  have h1 : Integrable (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq one_pos
  have h2 : Integrable (fun y : Fin 1 → ℝ ↦ Real.exp (-(y 0) ^ 2)) volume := by
    have hmp := (volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
      (g := fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t ^ 2))
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    have h1' : Integrable ((fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t ^ 2)) ∘
        MeasurableEquiv.funUnique (Fin 1) ℝ) volume := hmp.mpr h1
    simpa [Function.comp_def, one_mul] using h1'
  exact ((PiLp.volume_preserving_ofLp (Fin 1)).integrable_comp_emb
    (g := fun y : Fin 1 → ℝ ↦ Real.exp (-(y 0) ^ 2))
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding).mpr h2

private lemma coordDeriv_erratumField (x : EuclideanSpace ℝ (Fin 1)) :
    coordDeriv 0 (fun y ↦ erratumField y 0) x = -Real.sin (x 0) := by
  refine coordDeriv_eq_deriv
    ((contDiff_coord erratumField_contDiff 0).differentiable (by norm_num) x) ?_
  have h0 : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 := (hasDerivAt_id 0).const_add (x 0)
  have hcos := (Real.hasDerivAt_cos (x 0)).comp_of_eq 0 h0 (add_zero (x 0)).symm
  simpa [Function.comp_def, erratumField_apply, PiLp.single_apply] using hcos

private lemma vecDiv_erratumField :
    vecDiv erratumField = fun x ↦ -Real.sin (x 0) := funext fun x ↦ by
  rw [vecDiv_def, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero]
  exact coordDeriv_erratumField x

private lemma coordDeriv_vecDiv_erratumField_zero :
    coordDeriv 0 (vecDiv erratumField) 0 = -1 := by
  rw [vecDiv_erratumField]
  have h0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff
  refine coordDeriv_eq_deriv ((Real.contDiff_sin.comp h0).neg.differentiable one_ne_zero 0) ?_
  simpa [PiLp.single_apply] using (Real.hasDerivAt_sin (0 : ℝ)).fun_neg

private lemma coordDeriv_erratumDensity (x : EuclideanSpace ℝ (Fin 1)) :
    coordDeriv 0 erratumDensity x = -(2 * x 0) * Real.exp (-(x 0) ^ 2) := by
  refine coordDeriv_eq_deriv (erratumDensity_contDiff.differentiable (by norm_num) x) ?_
  have h0 : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 := (hasDerivAt_id 0).const_add (x 0)
  have hsq : HasDerivAt (fun s : ℝ ↦ -((x 0 + s) ^ 2)) (-(2 * (x 0 + 0) ^ 1 * 1)) 0 :=
    (h0.fun_pow 2).fun_neg
  simpa [erratumDensity, PiLp.single_apply, mul_comm] using hsq.exp

private lemma coordDeriv_coordDeriv_erratumDensity_zero :
    coordDeriv 0 (coordDeriv 0 erratumDensity) 0 = -2 := by
  have hfun : coordDeriv 0 erratumDensity =
      fun x ↦ -(2 * x 0) * Real.exp (-(x 0) ^ 2) := funext coordDeriv_erratumDensity
  rw [hfun]
  have hd : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦
      -(2 * x 0) * Real.exp (-(x 0) ^ 2)) 0 := by
    have h0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff
    exact (((contDiff_const.mul h0).neg).mul (((h0.pow 2).neg).exp)).differentiable
      one_ne_zero 0
  refine coordDeriv_eq_deriv hd ?_
  have h1 : HasDerivAt (fun s : ℝ ↦ -(2 * s)) (-2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).fun_neg
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2))) 0 0 := by
    have hsq : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).fun_pow 2).fun_neg
    simpa using hsq.exp
  simpa [PiLp.single_apply] using h1.fun_mul h2

/-- **Erratum counterexample**: on `EuclideanSpace ℝ (Fin 1)`, the smooth, globally Lipschitz
vector field $f(x) = \cos(x_0)$ and smooth integrable Gaussian density
$\rho(x) = \exp(-x_0^2)$ satisfy $\mathcal{A}^2 \rho(0) = -3$, whereas the stated second-iterate
formula gives $-2$, so the two disagree. -/
theorem erratum_pfGenerator_sq_ne_stated :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ρ : EuclideanSpace ℝ (Fin 1) → ℝ),
      ContDiff ℝ ⊤ f ∧ LipschitzWith 1 f ∧ ContDiff ℝ ⊤ ρ ∧ Integrable ρ volume ∧
        pfGenerator f (pfGenerator f ρ) 0 = -3 ∧
        pfGenerator_sq_stated f ρ 0 = -2 ∧
        pfGenerator f (pfGenerator f ρ) 0 ≠ pfGenerator_sq_stated f ρ 0 := by
  refine ⟨erratumField, erratumDensity, erratumField_contDiff, erratumField_lipschitz,
    erratumDensity_contDiff, erratumDensity_integrable, ?_⟩
  have h_stated : pfGenerator_sq_stated erratumField erratumDensity 0 = -2 := by
    rw [pfGenerator_sq_stated_def, vecDiv_erratumField]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [coordDeriv_erratumDensity, coordDeriv_coordDeriv_erratumDensity_zero,
      coordDeriv_erratumField]
    simp only [erratumField_apply, erratumDensity]
    norm_num
  have h_actual : pfGenerator erratumField (pfGenerator erratumField erratumDensity) 0 = -3 := by
    rw [pfGenerator_sq_eq (erratumField_contDiff.of_le (by norm_num))
      (erratumDensity_contDiff.of_le (by norm_num)) 0, h_stated]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [coordDeriv_vecDiv_erratumField_zero]
    simp only [erratumField_apply, erratumDensity]
    norm_num
  exact ⟨h_actual, h_stated, by rw [h_actual, h_stated]; norm_num⟩

private noncomputable def harmonicField :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ x 1 • EuclideanSpace.single 0 1 + (-x 0) • EuclideanSpace.single 1 1
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp }
  { lin with cont := lin.continuous_of_finiteDimensional }

private lemma harmonicField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicField x 0 = x 1 := by simp [harmonicField]

private lemma harmonicField_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicField x 1 = -(x 0) := by simp [harmonicField]

private lemma harmonicField_lipschitz : LipschitzWith 1 harmonicField := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  have hsq : ‖harmonicField (x - y)‖ ^ 2 = ‖x - y‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      harmonicField_apply_zero, harmonicField_apply_one, neg_sq]; ring
  nlinarith [norm_nonneg (harmonicField (x - y)), norm_nonneg (x - y)]

private lemma harmonicField_isDivFree : IsDivFree harmonicField := by
  refine ⟨harmonicField.differentiable, fun x ↦ ?_⟩
  rw [vecDiv_eq_trace_fderiv (harmonicField.differentiable x), harmonicField.fderiv]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fin.sum_univ_two]
  simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis,
    harmonicField_apply_zero, harmonicField_apply_one]

private noncomputable def harmonicDensity (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 * Real.exp (-((x 0) ^ 2 + (x 1) ^ 2))

private lemma harmonicDensity_contDiff : ContDiff ℝ ⊤ harmonicDensity :=
  (contDiff_coord contDiff_id 0).mul
    ((((contDiff_coord contDiff_id 0).pow 2).add ((contDiff_coord contDiff_id 1).pow 2)).neg).exp

private lemma coordDeriv_harmonicDensity_at_e1 :
    coordDeriv 0 harmonicDensity (EuclideanSpace.single 1 1) = Real.exp (-1) := by
  refine coordDeriv_eq_deriv (harmonicDensity_contDiff.differentiable (by norm_num) _) ?_
  have heq : (fun s : ℝ ↦
      harmonicDensity (EuclideanSpace.single 1 1 + s • EuclideanSpace.single 0 1)) =
      fun s : ℝ ↦ s * Real.exp (-(s ^ 2 + 1)) := funext fun s ↦ by
    simp [harmonicDensity]
  rw [heq]
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 + 1))) 0 0 := by
    have harg : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 + 1)) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).fun_pow 2).add_const 1).fun_neg
    simpa using harg.exp
  simpa using (hasDerivAt_id (0 : ℝ)).fun_mul h2

private lemma coordDeriv_one_harmonicDensity_at_e1 :
    coordDeriv 1 harmonicDensity (EuclideanSpace.single 1 1) = 0 := by
  refine coordDeriv_eq_deriv (harmonicDensity_contDiff.differentiable (by norm_num) _) ?_
  have heq : (fun s : ℝ ↦
      harmonicDensity (EuclideanSpace.single 1 1 + s • EuclideanSpace.single 1 1)) =
      fun _ : ℝ ↦ 0 := funext fun s ↦ by simp [harmonicDensity]
  rw [heq]; exact hasDerivAt_const 0 0

/-- **Positive non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)`, the harmonic-oscillator
vector field $f(x_0, x_1) = (x_1, -x_0)$ is smooth, globally Lipschitz, and divergence-free,
while its flow preserves Jacobian determinant `1`, satisfies the continuity PDE with a nonzero
generator value at $(0, 1)$, and satisfies the dual integral pairing for any observable $\theta$.
-/
theorem harmonic_flow_positive_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (K : NNReal) (hf_lip : LipschitzWith K f)
      (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ⊤ f ∧ IsDivFree f ∧ ContDiff ℝ ⊤ ρ ∧
        pfGenerator f ρ x₀ ≠ 0 ∧
        (∀ t x, pfDensity (TauCeti.flowOfLipschitz f hf_lip) t ρ x =
          ρ (TauCeti.flowOfLipschitz f hf_lip (-t) x)) ∧
        (∀ t x, HasDerivAt (fun s ↦ pfDensity (TauCeti.flowOfLipschitz f hf_lip) s ρ x)
          (pfGenerator f (pfDensity (TauCeti.flowOfLipschitz f hf_lip) t ρ) x) t) ∧
        (∀ t (θ : EuclideanSpace ℝ (Fin 2) → ℝ),
          ∫ x, Dynamics.Semigroup.koopmanOp
            (TauCeti.flowOfLipschitz f hf_lip) t θ x * ρ x =
          ∫ x, θ x * pfDensity (TauCeti.flowOfLipschitz f hf_lip) t ρ x) := by
  let Φ := TauCeti.flowOfLipschitz harmonicField harmonicField_lipschitz
  have hf_s2 : ContDiff ℝ 2 harmonicField := harmonicField.contDiff
  have hf_s1 : ContDiff ℝ 1 harmonicField := harmonicField.contDiff
  have hρ_s1 : ContDiff ℝ 1 harmonicDensity := harmonicDensity_contDiff.of_le (by norm_num)
  refine ⟨harmonicField, 1, harmonicField_lipschitz, harmonicDensity,
    EuclideanSpace.single 1 1, harmonicField.contDiff, harmonicField_isDivFree,
    harmonicDensity_contDiff, ?_, ?_, ?_, ?_⟩
  · have hval : pfGenerator harmonicField harmonicDensity (EuclideanSpace.single 1 1) =
        -Real.exp (-1) := by
      rw [pfGenerator_def, harmonicField_isDivFree.2, zero_mul, zero_add, Fin.sum_univ_two,
        harmonicField_apply_zero, harmonicField_apply_one, coordDeriv_harmonicDensity_at_e1,
        coordDeriv_one_harmonicDensity_at_e1]
      simp
    rw [hval]
    exact neg_ne_zero.mpr (Real.exp_pos (-1)).ne'
  · intro t x
    exact pfDensity_eq_self_of_isDivFree harmonicField_lipschitz hf_s1 harmonicField_isDivFree t
      harmonicDensity x
  · intro t x
    exact hasDerivAt_pfDensity harmonicField_lipschitz hf_s2 hρ_s1 x t
  · intro t θ
    exact integral_koopmanOp_mul_eq_integral_mul_pfDensity Φ t θ harmonicDensity
      (TauCeti.differentiable_flowOfLipschitz_apply harmonicField_lipschitz hf_s1 (-t))

end SecondIteratesAndErratum

end Papers.arxiv_2511_07832

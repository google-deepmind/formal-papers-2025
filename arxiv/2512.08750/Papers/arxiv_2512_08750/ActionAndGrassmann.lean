module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. D. Farias Junior, A. Smirnov, Herondy
   F. Santana Mota, E. R. Bezerra de Mello, "Vacuum Energy and Topological Mass in Interacting
   Elko and Scalar Field Theories", arXiv:2512.08750 (v3), https://arxiv.org/abs/2512.08750.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Superalgebra.Exterior
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension

/-!
# Euclidean Action, Grassmann Superalgebra Calculus, and One-Loop Zeta Identities

This module formalizes the Euclidean actions and background-field formalism, the Grassmann
superalgebra calculus, nilpotent analytic expansions, and spectral zeta-determinant and azimuthal
cancellation identities of Farias Junior, Smirnov, Santana Mota, and Bezerra de Mello
(`arXiv:2512.08750v3`) under standard Lean axioms.

## Main declarations

- `Spacetime4D`, `euclideanBox`, `elkoActionDensity`, `scalarActionDensity`, `intActionDensity`,
  `elkoAction`, `scalarAction`, `intAction`, `totalAction`, `totalAction_eq`,
  `scalarActionDensity_shift`, `intActionDensity_shift`: 4D Euclidean spacetime, Laplacian, action
  densities, integrated actions, and background-shift expansions around `φ = Φ + ρ`.
- `grassmannBarPsi`, `grassmannPsi`, `grassmannBilin`, `derivBarPsi`, `derivPsi`,
  `derivPsiBarPsi`: rank-two Grassmann superalgebra `ExteriorAlgebra ℝ (ℝ × ℝ)` reusing
  `PaperLib.Algebra.Superalgebra.Exterior` and Berezin differentiation via
  `CliffordAlgebra.contractLeft`.
- `treeLevelPotentialReal`, `treeLevelPotentialGrassmann`, `renormCountertermPoly`,
  `renormCountertermPolyReal`, `effMassElkoSq`, `effMassScalarSq`,
  `effMassScalarSqGrassmann`, `erratum_v0_scalar_mass_ne`: tree-level potential, counterterm
  polynomial, effective squared masses, and verification of the scalar-mass `1/2` factor.
- `grassmannSqrt`, `grassmannLog`, `grassmannBesselK2`: nilpotent Grassmann square root,
  logarithm, and Macdonald Bessel expansion.
- `finiteSpectralZeta`, `hasDerivAt_finiteSpectralZeta_zero`, `hasDerivAt_cpow_mul_zeta`,
  `oneLoopRatio_elko_scalar`, `integral_eq_zero_of_add_pi_eq_neg`,
  `integral_trace_eq_zero_of_add_pi_eq_neg`: finite-mode spectral zeta identity, holomorphic
  zeta-regularization derivative, `8 : 1` Elko-to-scalar ratio, and azimuthal trace cancellation.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_08750

open Complex Filter MeasureTheory Set
open scoped Topology ContDiff

/-! ### 1. Euclidean spacetime, Laplacian, and action functionals -/

/-- Four-dimensional Euclidean spacetime `ℝ⁴` (`0` for Euclidean time `τ`, `1..3` for
`(x, y, z)`). -/
abbrev Spacetime4D : Type := EuclideanSpace ℝ (Fin 4)

/-- The four-dimensional Euclidean Laplacian `□ = ∂_τ² + ∇²` on `Spacetime4D`. -/
def euclideanBox (f : Spacetime4D → ℝ) (x : Spacetime4D) : ℝ := Laplacian.laplacian f x

/-- Unapplied unfolding of `euclideanBox`. -/
theorem euclideanBox_def (f : Spacetime4D → ℝ) : euclideanBox f = Laplacian.laplacian f := by
  ext; rfl

/-- Pointwise unfolding of `euclideanBox` to `Laplacian.laplacian`. -/
theorem euclideanBox_apply (f : Spacetime4D → ℝ) (x : Spacetime4D) :
    euclideanBox f x = Laplacian.laplacian f x := by rfl

/-- The Euclidean Laplacian of a constant field vanishes identically. -/
@[simp] theorem euclideanBox_const (c : ℝ) (x : Spacetime4D) :
    euclideanBox (fun _ : Spacetime4D ↦ c) x = 0 := by
  simp [euclideanBox_apply, InnerProductSpace.laplacian_const]

/-- Linearity of `euclideanBox` under addition for `C²` fields. -/
theorem euclideanBox_add {f₁ f₂ : Spacetime4D → ℝ} {x : Spacetime4D}
    (h₁ : ContDiffAt ℝ 2 f₁ x) (h₂ : ContDiffAt ℝ 2 f₂ x) :
    euclideanBox (fun y ↦ f₁ y + f₂ y) x = euclideanBox f₁ x + euclideanBox f₂ x := by
  simpa only [euclideanBox_apply, Pi.add_def] using h₁.laplacian_add h₂

/-- Homogeneity of `euclideanBox` under scalar multiplication for `C²` fields. -/
theorem euclideanBox_smul (c : ℝ) {f : Spacetime4D → ℝ} {x : Spacetime4D}
    (hf : ContDiffAt ℝ 2 f x) :
    euclideanBox (fun y ↦ c * f y) x = c * euclideanBox f x := by
  simpa only [euclideanBox_apply, Pi.smul_def, smul_eq_mul] using
    InnerProductSpace.laplacian_smul c hf

/-- Invariance of `euclideanBox` under adding a constant background `c` to a `C²` field `f`. -/
theorem euclideanBox_const_add (c : ℝ) {f : Spacetime4D → ℝ} {x : Spacetime4D}
    (hf : ContDiffAt ℝ 2 f x) :
    euclideanBox (fun y ↦ c + f y) x = euclideanBox f x := by
  rw [euclideanBox_add contDiffAt_const hf, euclideanBox_const, zero_add]

/-- Coordinate representation of `euclideanBox` as the sum of second directional derivatives along
the standard basis vectors `EuclideanSpace.single i 1` (`i : Fin 4`). -/
theorem euclideanBox_eq_sum_iteratedDeriv {f : Spacetime4D → ℝ} {x : Spacetime4D}
    (hf : ContDiffAt ℝ 2 f x) :
    euclideanBox f x =
      ∑ i : Fin 4, iteratedDeriv 2 (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) 0 := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  rw [euclideanBox_apply, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : b i = EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [b, EuclideanSpace.basisFun_apply]
  rw [← hb]
  set v : Spacetime4D := b i
  let g : ℝ → Spacetime4D := fun t ↦ x + t • v
  have hg_diff : ∀ t : ℝ, HasDerivAt g v t := fun t ↦ by
    simpa [g] using ((hasDerivAt_id t).smul_const v).const_add x
  have hf_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by decide)
  have hg_tendsto : Tendsto g (𝓝 0) (𝓝 x) := by
    have hcont : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    simpa [g] using hcont.tendsto 0
  have hderiv1 : deriv (fun t ↦ f (g t)) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ f (g t) v := by
    filter_upwards [hg_tendsto.eventually hf_nhds] with t (ht : ContDiffAt ℝ 2 f (g t))
    exact ((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hg_diff t)).deriv
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hcomp : HasDerivAt (fun t ↦ fderiv ℝ f (g t)) ((fderiv ℝ (fderiv ℝ f) x) v) 0 := by
    have hfd2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (g 0) := by
      simpa [g] using hfderiv_diff.hasFDerivAt
    exact hfd2.comp_hasDerivAt 0 (hg_diff 0)
  have heval : HasDerivAt (fun t ↦ (fderiv ℝ f (g t)) v) (((fderiv ℝ (fderiv ℝ f) x) v) v) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp
  change (iteratedFDeriv ℝ 2 f x) ![v, v] = iteratedDeriv 2 (fun t ↦ f (g t)) 0
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1.deriv_eq, heval.deriv,
    iteratedFDeriv_two_apply]
  simp

/-- Euclidean action density for the free Elko field: `-( -η̄ □ η + m_E² η̄ η )`. -/
def elkoActionDensity (m_E : ℝ) (ηBar η : Spacetime4D → ℝ) (x : Spacetime4D) : ℝ :=
  -(-ηBar x * euclideanBox η x + m_E ^ 2 * (ηBar x * η x))

/-- Unapplied unfolding of `elkoActionDensity`. -/
theorem elkoActionDensity_def (m_E : ℝ) (ηBar η : Spacetime4D → ℝ) :
    elkoActionDensity m_E ηBar η =
      fun x ↦ -(-ηBar x * euclideanBox η x + m_E ^ 2 * (ηBar x * η x)) := by ext; rfl

/-- Pointwise evaluation of `elkoActionDensity`. -/
@[simp] theorem elkoActionDensity_apply (m_E : ℝ) (ηBar η : Spacetime4D → ℝ) (x : Spacetime4D) :
    elkoActionDensity m_E ηBar η x =
      -(-ηBar x * euclideanBox η x + m_E ^ 2 * (ηBar x * η x)) := by rfl

/-- Euclidean action density for the real scalar field (`4! = 24`):
`-(1/2) * (-φ □ φ + m_R² φ²) - (λ_φ / 24) * φ⁴`. -/
def scalarActionDensity (m_R lam : ℝ) (φ : Spacetime4D → ℝ) (x : Spacetime4D) : ℝ :=
  -(1 / 2 : ℝ) * (-φ x * euclideanBox φ x + m_R ^ 2 * φ x ^ 2) - (lam / 24) * φ x ^ 4

/-- Unapplied unfolding of `scalarActionDensity`. -/
theorem scalarActionDensity_def (m_R lam : ℝ) (φ : Spacetime4D → ℝ) :
    scalarActionDensity m_R lam φ =
      fun x ↦ -(1 / 2 : ℝ) * (-φ x * euclideanBox φ x + m_R ^ 2 * φ x ^ 2) -
        (lam / 24) * φ x ^ 4 := by ext; rfl

/-- Pointwise evaluation of `scalarActionDensity`. -/
@[simp] theorem scalarActionDensity_apply (m_R lam : ℝ) (φ : Spacetime4D → ℝ) (x : Spacetime4D) :
    scalarActionDensity m_R lam φ x =
      -(1 / 2 : ℝ) * (-φ x * euclideanBox φ x + m_R ^ 2 * φ x ^ 2) - (lam / 24) * φ x ^ 4 := by
  rfl

/-- Elko–scalar interaction action density `-g * φ² * b`, where `b` is the Elko bilinear `η̄ η`. -/
def intActionDensity (g : ℝ) (φ b : Spacetime4D → ℝ) (x : Spacetime4D) : ℝ :=
  -g * φ x ^ 2 * b x

/-- Unapplied unfolding of `intActionDensity`. -/
theorem intActionDensity_def (g : ℝ) (φ b : Spacetime4D → ℝ) :
    intActionDensity g φ b = fun x ↦ -g * φ x ^ 2 * b x := by ext; rfl

/-- Pointwise evaluation of `intActionDensity`. -/
@[simp] theorem intActionDensity_apply (g : ℝ) (φ b : Spacetime4D → ℝ) (x : Spacetime4D) :
    intActionDensity g φ b x = -g * φ x ^ 2 * b x := by rfl

/-- Integrated free Elko Euclidean action `S_E` over `U : Set Spacetime4D`. -/
def elkoAction (m_E : ℝ) (ηBar η : Spacetime4D → ℝ) (U : Set Spacetime4D) : ℝ :=
  ∫ x in U, elkoActionDensity m_E ηBar η x

/-- Unapplied unfolding of `elkoAction`. -/
theorem elkoAction_def (m_E : ℝ) (ηBar η : Spacetime4D → ℝ) :
    elkoAction m_E ηBar η = fun U ↦ ∫ x in U, elkoActionDensity m_E ηBar η x := by ext; rfl

/-- Evaluation of `elkoAction` on `U`. -/
@[simp] theorem elkoAction_apply (m_E : ℝ) (ηBar η : Spacetime4D → ℝ) (U : Set Spacetime4D) :
    elkoAction m_E ηBar η U = ∫ x in U, elkoActionDensity m_E ηBar η x := by rfl

/-- Integrated real scalar Euclidean action `S_R` over `U : Set Spacetime4D`. -/
def scalarAction (m_R lam : ℝ) (φ : Spacetime4D → ℝ) (U : Set Spacetime4D) : ℝ :=
  ∫ x in U, scalarActionDensity m_R lam φ x

/-- Unapplied unfolding of `scalarAction`. -/
theorem scalarAction_def (m_R lam : ℝ) (φ : Spacetime4D → ℝ) :
    scalarAction m_R lam φ = fun U ↦ ∫ x in U, scalarActionDensity m_R lam φ x := by ext; rfl

/-- Evaluation of `scalarAction` on `U`. -/
@[simp] theorem scalarAction_apply (m_R lam : ℝ) (φ : Spacetime4D → ℝ) (U : Set Spacetime4D) :
    scalarAction m_R lam φ U = ∫ x in U, scalarActionDensity m_R lam φ x := by rfl

/-- Integrated Elko–scalar interaction action `S_int` over `U : Set Spacetime4D`. -/
def intAction (g : ℝ) (φ b : Spacetime4D → ℝ) (U : Set Spacetime4D) : ℝ :=
  ∫ x in U, intActionDensity g φ b x

/-- Unapplied unfolding of `intAction`. -/
theorem intAction_def (g : ℝ) (φ b : Spacetime4D → ℝ) :
    intAction g φ b = fun U ↦ ∫ x in U, intActionDensity g φ b x := by ext; rfl

/-- Evaluation of `intAction` on `U`. -/
@[simp] theorem intAction_apply (g : ℝ) (φ b : Spacetime4D → ℝ) (U : Set Spacetime4D) :
    intAction g φ b U = ∫ x in U, intActionDensity g φ b x := by rfl

/-- Total Euclidean action `S(η̄, η, φ)` over `U : Set Spacetime4D`. -/
def totalAction (m_E m_R lam g : ℝ) (ηBar η φ : Spacetime4D → ℝ) (U : Set Spacetime4D) : ℝ :=
  ∫ x in U,
    (elkoActionDensity m_E ηBar η x + scalarActionDensity m_R lam φ x +
      intActionDensity g φ (fun y ↦ ηBar y * η y) x)

/-- Unapplied unfolding of `totalAction`. -/
theorem totalAction_def (m_E m_R lam g : ℝ) (ηBar η φ : Spacetime4D → ℝ) :
    totalAction m_E m_R lam g ηBar η φ =
      fun U ↦ ∫ x in U,
        (elkoActionDensity m_E ηBar η x + scalarActionDensity m_R lam φ x +
          intActionDensity g φ (fun y ↦ ηBar y * η y) x) := by ext; rfl

/-- Evaluation of `totalAction` on `U`. -/
@[simp] theorem totalAction_apply (m_E m_R lam g : ℝ) (ηBar η φ : Spacetime4D → ℝ)
    (U : Set Spacetime4D) :
    totalAction m_E m_R lam g ηBar η φ U =
      ∫ x in U,
        (elkoActionDensity m_E ηBar η x + scalarActionDensity m_R lam φ x +
          intActionDensity g φ (fun y ↦ ηBar y * η y) x) := by rfl

/-- Additivity of the total Euclidean action `S = S_E + S_R + S_int`. -/
theorem totalAction_eq {m_E m_R lam g : ℝ} {ηBar η φ : Spacetime4D → ℝ} {U : Set Spacetime4D}
    (hE : IntegrableOn (elkoActionDensity m_E ηBar η) U)
    (hR : IntegrableOn (scalarActionDensity m_R lam φ) U)
    (hI : IntegrableOn (intActionDensity g φ (fun y ↦ ηBar y * η y)) U) :
    totalAction m_E m_R lam g ηBar η φ U =
      elkoAction m_E ηBar η U + scalarAction m_R lam φ U +
        intAction g φ (fun y ↦ ηBar y * η y) U := by
  have hER : Integrable (fun x ↦ elkoActionDensity m_E ηBar η x + scalarActionDensity m_R lam φ x)
      (volume.restrict U) := Integrable.add hE hR
  rw [totalAction_apply, elkoAction_apply, scalarAction_apply, intAction_apply,
    integral_add hER hI, integral_add hE hR]

/-- Background-shift expansion of `scalarActionDensity` around `Φ` (`φ = Φ + ρ`). -/
theorem scalarActionDensity_shift (m_R lam Φ : ℝ) {ρ : Spacetime4D → ℝ} {x : Spacetime4D}
    (hρ : ContDiffAt ℝ 2 ρ x) :
    scalarActionDensity m_R lam (fun y ↦ Φ + ρ y) x =
      -(1 / 2 * m_R ^ 2 * Φ ^ 2 + lam / 24 * Φ ^ 4) +
        (1 / 2 * Φ * euclideanBox ρ x - m_R ^ 2 * Φ * ρ x - lam / 6 * Φ ^ 3 * ρ x) +
        (1 / 2 * ρ x * euclideanBox ρ x - 1 / 2 * (m_R ^ 2 + lam / 2 * Φ ^ 2) * ρ x ^ 2) -
        (lam / 6 * Φ * ρ x ^ 3 + lam / 24 * ρ x ^ 4) := by
  rw [scalarActionDensity_apply, euclideanBox_const_add Φ hρ]; ring

/-- Background-shift expansion of `intActionDensity` for `φ = Φ + ρ` and `b = b₀ + b₁ + b₂`. -/
theorem intActionDensity_shift (g Φ : ℝ) (ρ b₀ b₁ b₂ : Spacetime4D → ℝ) (x : Spacetime4D) :
    intActionDensity g (fun y ↦ Φ + ρ y) (fun y ↦ b₀ y + b₁ y + b₂ y) x =
      -g * Φ ^ 2 * b₀ x - (g * Φ ^ 2 * b₁ x + 2 * g * Φ * ρ x * b₀ x) -
        (g * Φ ^ 2 * b₂ x + 1 / 2 * (2 * g * b₀ x) * ρ x ^ 2 + 2 * g * Φ * ρ x * b₁ x) -
        (g * ρ x ^ 2 * b₁ x + 2 * g * Φ * ρ x * b₂ x + g * ρ x ^ 2 * b₂ x) := by
  rw [intActionDensity_apply]; ring

/-! ### 2. Grassmann exterior superalgebra carrier and Berezin derivatives -/

/-- Background conjugate Grassmann variable `Ψ̄ = θ₀` in `ExteriorAlgebra ℝ (ℝ × ℝ)`. -/
def grassmannBarPsi : ExteriorAlgebra ℝ (ℝ × ℝ) := Superalgebra.grassmannTheta0 ℝ

/-- Definitional equality for `grassmannBarPsi`. -/
theorem grassmannBarPsi_def : grassmannBarPsi = Superalgebra.grassmannTheta0 ℝ := by rfl

/-- Background Grassmann variable `Ψ = θ₁` in `ExteriorAlgebra ℝ (ℝ × ℝ)`. -/
def grassmannPsi : ExteriorAlgebra ℝ (ℝ × ℝ) := Superalgebra.grassmannTheta1 ℝ

/-- Definitional equality for `grassmannPsi`. -/
theorem grassmannPsi_def : grassmannPsi = Superalgebra.grassmannTheta1 ℝ := by rfl

/-- Even Grassmann bilinear `Ψ̄ Ψ = θ₀ θ₁` in `ExteriorAlgebra ℝ (ℝ × ℝ)`. -/
def grassmannBilin : ExteriorAlgebra ℝ (ℝ × ℝ) := Superalgebra.grassmannTheta01 ℝ

/-- Definitional equality for `grassmannBilin`. -/
theorem grassmannBilin_def : grassmannBilin = Superalgebra.grassmannTheta01 ℝ := by rfl

/-- Product expression `grassmannBilin = grassmannBarPsi * grassmannPsi`. -/
theorem grassmannBilin_eq_mul : grassmannBilin = grassmannBarPsi * grassmannPsi := by
  rw [grassmannBilin_def, grassmannBarPsi_def, grassmannPsi_def]
  exact Superalgebra.grassmannTheta01_def ℝ

/-- Nilpotency `(Ψ̄ Ψ)² = 0` of the Grassmann bilinear. -/
@[simp] theorem grassmannBilin_sq : grassmannBilin ^ 2 = 0 := by
  rw [grassmannBilin_def]; exact Superalgebra.grassmannTheta01_sq ℝ

/-- Non-degeneracy: `grassmannBilin ≠ 0`. -/
theorem grassmannBilin_ne_zero : grassmannBilin ≠ 0 := by
  rw [grassmannBilin_def]; exact Superalgebra.grassmannTheta01_ne_zero ℝ

/-- Multiplication rule for nilpotent affine Grassmann elements `a + b (Ψ̄ Ψ)`. -/
theorem grassmannAffine_mul (a₁ b₁ a₂ b₂ : ℝ) :
    (algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) a₁ + b₁ • grassmannBilin) *
        (algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) a₂ + b₂ • grassmannBilin) =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (a₁ * a₂) +
        (a₁ * b₂ + a₂ * b₁) • grassmannBilin := by
  have h1 : (b₁ • grassmannBilin) * algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) a₂ =
      (a₂ * b₁) • grassmannBilin := by
    rw [smul_mul_assoc, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, mul_comm]
  have h2 : algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) a₁ * (b₂ • grassmannBilin) =
      (a₁ * b₂) • grassmannBilin := by rw [← Algebra.smul_def, smul_smul]
  have h3 : (b₁ • grassmannBilin) * (b₂ • grassmannBilin) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← sq, grassmannBilin_sq, smul_zero, smul_zero]
  rw [add_mul, mul_add, mul_add, ← map_mul, h1, h2, h3, add_zero, add_assoc, ← add_smul]

/-- Left Grassmann derivative `∂/∂Ψ̄` via interior contraction along `LinearMap.fst`. -/
def derivBarPsi : ExteriorAlgebra ℝ (ℝ × ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (ℝ × ℝ) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (ℝ × ℝ))) (LinearMap.fst ℝ ℝ ℝ)

/-- Definitional equality for `derivBarPsi`. -/
theorem derivBarPsi_def :
    derivBarPsi =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (ℝ × ℝ))) (LinearMap.fst ℝ ℝ ℝ) := by
  rfl

/-- Pointwise unfolding of `derivBarPsi`. -/
theorem derivBarPsi_apply (x : ExteriorAlgebra ℝ (ℝ × ℝ)) :
    derivBarPsi x =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (ℝ × ℝ)))
        (LinearMap.fst ℝ ℝ ℝ) x := by rfl

/-- Left Grassmann derivative `∂/∂Ψ` via interior contraction along `LinearMap.snd`. -/
def derivPsi : ExteriorAlgebra ℝ (ℝ × ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (ℝ × ℝ) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (ℝ × ℝ))) (LinearMap.snd ℝ ℝ ℝ)

/-- Definitional equality for `derivPsi`. -/
theorem derivPsi_def :
    derivPsi =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (ℝ × ℝ))) (LinearMap.snd ℝ ℝ ℝ) := by
  rfl

/-- Pointwise unfolding of `derivPsi`. -/
theorem derivPsi_apply (x : ExteriorAlgebra ℝ (ℝ × ℝ)) :
    derivPsi x =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (ℝ × ℝ)))
        (LinearMap.snd ℝ ℝ ℝ) x := by rfl

/-- Second-order Berezin derivative `∂²/(∂Ψ ∂Ψ̄)` evaluated at the body via
`exteriorAugmentation`. -/
def derivPsiBarPsi (x : ExteriorAlgebra ℝ (ℝ × ℝ)) : ℝ :=
  Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ) (derivPsi (derivBarPsi x))

/-- Unapplied unfolding of `derivPsiBarPsi`. -/
theorem derivPsiBarPsi_def :
    derivPsiBarPsi =
      fun x ↦ Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ) (derivPsi (derivBarPsi x)) := by
  ext; rfl

/-- Pointwise unfolding of `derivPsiBarPsi`. -/
theorem derivPsiBarPsi_apply (x : ExteriorAlgebra ℝ (ℝ × ℝ)) :
    derivPsiBarPsi x =
      Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ) (derivPsi (derivBarPsi x)) := by rfl

/-- `derivBarPsi` annihilates scalar elements `algebraMap ℝ _ a`. -/
@[simp] theorem derivBarPsi_algebraMap (a : ℝ) :
    derivBarPsi (algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) a) = 0 := by
  rw [derivBarPsi_apply, CliffordAlgebra.contractLeft_algebraMap]

/-- `derivPsi` annihilates scalar elements `algebraMap ℝ _ a`. -/
@[simp] theorem derivPsi_algebraMap (a : ℝ) :
    derivPsi (algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) a) = 0 := by
  rw [derivPsi_apply, CliffordAlgebra.contractLeft_algebraMap]

/-- `derivBarPsi` maps `Ψ̄ Ψ` to `Ψ`. -/
@[simp] theorem derivBarPsi_grassmannBilin : derivBarPsi grassmannBilin = grassmannPsi := by
  rw [derivBarPsi_apply, grassmannBilin_def, grassmannPsi_def]
  exact Superalgebra.contractLeft_fst_grassmannTheta01 ℝ

/-- `derivPsi` maps `Ψ` to `1`. -/
@[simp] theorem derivPsi_grassmannPsi : derivPsi grassmannPsi = 1 := by
  rw [derivPsi_apply, grassmannPsi_def]; exact Superalgebra.contractLeft_snd_grassmannTheta1 ℝ

/-- The Berezin derivative `∂²/(∂Ψ ∂Ψ̄)` vanishes on scalar elements `algebraMap ℝ _ a`. -/
@[simp] theorem derivPsiBarPsi_algebraMap (a : ℝ) :
    derivPsiBarPsi (algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) a) = 0 := by
  rw [derivPsiBarPsi_apply, derivBarPsi_algebraMap, map_zero, map_zero]

/-- The Berezin derivative `∂²/(∂Ψ ∂Ψ̄)` vanishes on `1`. -/
@[simp] theorem derivPsiBarPsi_one : derivPsiBarPsi 1 = 0 := by
  simpa using derivPsiBarPsi_algebraMap 1

/-- The Berezin derivative `∂²/(∂Ψ ∂Ψ̄)` evaluates `Ψ̄ Ψ` to `1`. -/
@[simp] theorem derivPsiBarPsi_bilin : derivPsiBarPsi grassmannBilin = 1 := by
  rw [derivPsiBarPsi_apply, derivBarPsi_grassmannBilin, derivPsi_grassmannPsi, map_one]

/-- Additivity of `derivPsiBarPsi`. -/
theorem derivPsiBarPsi_add (x y : ExteriorAlgebra ℝ (ℝ × ℝ)) :
    derivPsiBarPsi (x + y) = derivPsiBarPsi x + derivPsiBarPsi y := by simp [derivPsiBarPsi_apply]

/-- Homogeneity of `derivPsiBarPsi` under real scalar multiplication. -/
theorem derivPsiBarPsi_smul (c : ℝ) (x : ExteriorAlgebra ℝ (ℝ × ℝ)) :
    derivPsiBarPsi (c • x) = c * derivPsiBarPsi x := by simp [derivPsiBarPsi_apply, smul_eq_mul]

/-- Berezin derivative of an affine Grassmann expression `a + b (Ψ̄ Ψ)`. -/
@[simp] theorem derivPsiBarPsi_affine (a b : ℝ) :
    derivPsiBarPsi (algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) a + b • grassmannBilin) = b := by
  rw [derivPsiBarPsi_add, derivPsiBarPsi_algebraMap, zero_add, derivPsiBarPsi_smul,
    derivPsiBarPsi_bilin, mul_one]

/-! ### 3. Tree-level potential, counterterm polynomial, and effective masses -/

/-- Tree-level potential `V^(0)` in real-bilinear form (with `(1/2) m_R² Φ²` scalar mass term). -/
def treeLevelPotentialReal (m_E m_R lam g Φ b : ℝ) : ℝ :=
  m_E ^ 2 * b + (1 / 2 : ℝ) * m_R ^ 2 * Φ ^ 2 + (lam / 24) * Φ ^ 4 + g * Φ ^ 2 * b

/-- Unapplied unfolding of `treeLevelPotentialReal`. -/
theorem treeLevelPotentialReal_def (m_E m_R lam g : ℝ) :
    treeLevelPotentialReal m_E m_R lam g =
      fun Φ b ↦ m_E ^ 2 * b + (1 / 2 : ℝ) * m_R ^ 2 * Φ ^ 2 + (lam / 24) * Φ ^ 4 +
        g * Φ ^ 2 * b := by ext; rfl

/-- Pointwise evaluation of `treeLevelPotentialReal`. -/
@[simp] theorem treeLevelPotentialReal_apply (m_E m_R lam g Φ b : ℝ) :
    treeLevelPotentialReal m_E m_R lam g Φ b =
      m_E ^ 2 * b + (1 / 2 : ℝ) * m_R ^ 2 * Φ ^ 2 + (lam / 24) * Φ ^ 4 + g * Φ ^ 2 * b := by rfl

/-- Superalgebra-valued tree-level potential `V^(0)(Ψ̄, Ψ, Φ)`. -/
def treeLevelPotentialGrassmann (m_E m_R lam g Φ : ℝ) : ExteriorAlgebra ℝ (ℝ × ℝ) :=
  algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) ((1 / 2 : ℝ) * m_R ^ 2 * Φ ^ 2 + (lam / 24) * Φ ^ 4) +
    (m_E ^ 2 + g * Φ ^ 2) • grassmannBilin

/-- Unapplied unfolding of `treeLevelPotentialGrassmann`. -/
theorem treeLevelPotentialGrassmann_def (m_E m_R lam g : ℝ) :
    treeLevelPotentialGrassmann m_E m_R lam g =
      fun Φ ↦ algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          ((1 / 2 : ℝ) * m_R ^ 2 * Φ ^ 2 + (lam / 24) * Φ ^ 4) +
        (m_E ^ 2 + g * Φ ^ 2) • grassmannBilin := by ext; rfl

/-- Pointwise evaluation of `treeLevelPotentialGrassmann`. -/
@[simp] theorem treeLevelPotentialGrassmann_apply (m_E m_R lam g Φ : ℝ) :
    treeLevelPotentialGrassmann m_E m_R lam g Φ =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          ((1 / 2 : ℝ) * m_R ^ 2 * Φ ^ 2 + (lam / 24) * Φ ^ 4) +
        (m_E ^ 2 + g * Φ ^ 2) • grassmannBilin := by rfl

/-- Second derivative of `treeLevelPotentialReal` with respect to `Φ` at `(0, 0, 0)` equals
`m_R²`. -/
theorem iteratedDeriv_two_treeLevelPotentialReal (m_E m_R lam g : ℝ) :
    iteratedDeriv 2 (fun Φ : ℝ ↦ treeLevelPotentialReal m_E m_R lam g Φ 0) 0 = m_R ^ 2 := by
  let p : Polynomial ℝ :=
    Polynomial.C ((1 / 2 : ℝ) * m_R ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (lam / 24) * Polynomial.X ^ 4
  have hfun : (fun Φ : ℝ ↦ treeLevelPotentialReal m_E m_R lam g Φ 0) = fun Φ ↦ p.eval Φ := by
    ext Φ; simp [p, treeLevelPotentialReal_apply]
  rw [hfun, Polynomial.iteratedDeriv]; simp [p]; ring

/-- Counterexample for the missing `1/2` factor in the scalar mass term of printed `V^(0)`:
for any `m_R ≠ 0`, `m_R² Φ² + (λ_φ/24) Φ⁴` has second `Φ`-derivative `2 m_R² ≠ m_R²` at `0`. -/
theorem erratum_v0_scalar_mass_ne {m_E m_R lam g : ℝ} (hm : m_R ≠ 0) :
    iteratedDeriv 2
      (fun Φ : ℝ ↦ m_E ^ 2 * (0 : ℝ) + m_R ^ 2 * Φ ^ 2 + (lam / 24) * Φ ^ 4 + g * Φ ^ 2 * 0) 0 ≠
      m_R ^ 2 := by
  let p : Polynomial ℝ :=
    Polynomial.C (m_R ^ 2) * Polynomial.X ^ 2 + Polynomial.C (lam / 24) * Polynomial.X ^ 4
  have hfun : (fun Φ : ℝ ↦
      m_E ^ 2 * (0 : ℝ) + m_R ^ 2 * Φ ^ 2 + (lam / 24) * Φ ^ 4 + g * Φ ^ 2 * 0) =
      fun Φ ↦ p.eval Φ := by ext Φ; simp [p]
  have heval : (Polynomial.derivative^[2] p).eval 0 = 2 * m_R ^ 2 := by simp [p]; ring
  rw [hfun, Polynomial.iteratedDeriv]; dsimp only; rw [heval]
  intro h; apply hm; nlinarith

/-- Renormalization counterterm polynomial `ξ(Ψ̄, Ψ, Φ, C_i)` in Grassmann form. -/
def renormCountertermPoly (C₁ C₂ C₃ C₄ C₅ Φ : ℝ) : ExteriorAlgebra ℝ (ℝ × ℝ) :=
  algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) ((C₁ / 24) * Φ ^ 4 + (C₂ / 2) * Φ ^ 2 + C₃) +
    (C₄ + C₅ * Φ ^ 2) • grassmannBilin

/-- Unapplied unfolding of `renormCountertermPoly`. -/
theorem renormCountertermPoly_def (C₁ C₂ C₃ C₄ C₅ : ℝ) :
    renormCountertermPoly C₁ C₂ C₃ C₄ C₅ =
      fun Φ ↦ algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          ((C₁ / 24) * Φ ^ 4 + (C₂ / 2) * Φ ^ 2 + C₃) +
        (C₄ + C₅ * Φ ^ 2) • grassmannBilin := by ext; rfl

/-- Pointwise evaluation of `renormCountertermPoly`. -/
@[simp] theorem renormCountertermPoly_apply (C₁ C₂ C₃ C₄ C₅ Φ : ℝ) :
    renormCountertermPoly C₁ C₂ C₃ C₄ C₅ Φ =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) ((C₁ / 24) * Φ ^ 4 + (C₂ / 2) * Φ ^ 2 + C₃) +
        (C₄ + C₅ * Φ ^ 2) • grassmannBilin := by rfl

/-- Renormalization counterterm polynomial `ξ` in real-bilinear form. -/
def renormCountertermPolyReal (C₁ C₂ C₃ C₄ C₅ Φ b : ℝ) : ℝ :=
  (C₁ / 24) * Φ ^ 4 + (C₂ / 2) * Φ ^ 2 + C₃ + C₄ * b + C₅ * Φ ^ 2 * b

/-- Unapplied unfolding of `renormCountertermPolyReal`. -/
theorem renormCountertermPolyReal_def (C₁ C₂ C₃ C₄ C₅ : ℝ) :
    renormCountertermPolyReal C₁ C₂ C₃ C₄ C₅ =
      fun Φ b ↦ (C₁ / 24) * Φ ^ 4 + (C₂ / 2) * Φ ^ 2 + C₃ + C₄ * b + C₅ * Φ ^ 2 * b := by ext; rfl

/-- Pointwise evaluation of `renormCountertermPolyReal`. -/
@[simp] theorem renormCountertermPolyReal_apply (C₁ C₂ C₃ C₄ C₅ Φ b : ℝ) :
    renormCountertermPolyReal C₁ C₂ C₃ C₄ C₅ Φ b =
      (C₁ / 24) * Φ ^ 4 + (C₂ / 2) * Φ ^ 2 + C₃ + C₄ * b + C₅ * Φ ^ 2 * b := by rfl

/-- Effective squared mass of the Elko field `M_E² = m_E² + g Φ²`. -/
def effMassElkoSq (m_E g Φ : ℝ) : ℝ := m_E ^ 2 + g * Φ ^ 2

/-- Unapplied unfolding of `effMassElkoSq`. -/
theorem effMassElkoSq_def (m_E g : ℝ) : effMassElkoSq m_E g = fun Φ ↦ m_E ^ 2 + g * Φ ^ 2 := by
  ext; rfl

/-- Pointwise evaluation of `effMassElkoSq`. -/
@[simp] theorem effMassElkoSq_apply (m_E g Φ : ℝ) :
    effMassElkoSq m_E g Φ = m_E ^ 2 + g * Φ ^ 2 := by rfl

/-- Effective squared mass of the scalar field `M_g² = m_R² + (λ_φ/2) Φ² + 2 g b`. -/
def effMassScalarSq (m_R lam g Φ b : ℝ) : ℝ := m_R ^ 2 + (lam / 2) * Φ ^ 2 + 2 * g * b

/-- Unapplied unfolding of `effMassScalarSq`. -/
theorem effMassScalarSq_def (m_R lam g : ℝ) :
    effMassScalarSq m_R lam g = fun Φ b ↦ m_R ^ 2 + (lam / 2) * Φ ^ 2 + 2 * g * b := by ext; rfl

/-- Pointwise evaluation of `effMassScalarSq`. -/
@[simp] theorem effMassScalarSq_apply (m_R lam g Φ b : ℝ) :
    effMassScalarSq m_R lam g Φ b = m_R ^ 2 + (lam / 2) * Φ ^ 2 + 2 * g * b := by rfl

/-- Superalgebra-valued effective squared mass `M_g² = m_R² + (λ_φ/2) Φ² + 2 g Ψ̄ Ψ`. -/
def effMassScalarSqGrassmann (m_R lam g Φ : ℝ) : ExteriorAlgebra ℝ (ℝ × ℝ) :=
  algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (m_R ^ 2 + (lam / 2) * Φ ^ 2) +
    (2 * g) • grassmannBilin

/-- Unapplied unfolding of `effMassScalarSqGrassmann`. -/
theorem effMassScalarSqGrassmann_def (m_R lam g : ℝ) :
    effMassScalarSqGrassmann m_R lam g =
      fun Φ ↦ algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (m_R ^ 2 + (lam / 2) * Φ ^ 2) +
        (2 * g) • grassmannBilin := by ext; rfl

/-- Pointwise evaluation of `effMassScalarSqGrassmann`. -/
@[simp] theorem effMassScalarSqGrassmann_apply (m_R lam g Φ : ℝ) :
    effMassScalarSqGrassmann m_R lam g Φ =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (m_R ^ 2 + (lam / 2) * Φ ^ 2) +
        (2 * g) • grassmannBilin := by rfl

/-- Grassmann expansion `M_g⁴ = (m_R² + (λ_φ/2) Φ²)² + 4 (m_R² + (λ_φ/2) Φ²) g Ψ̄ Ψ`. -/
theorem effMassScalarSqGrassmann_sq (m_R lam g Φ : ℝ) :
    effMassScalarSqGrassmann m_R lam g Φ ^ 2 =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) ((m_R ^ 2 + (lam / 2) * Φ ^ 2) ^ 2) +
        (4 * (m_R ^ 2 + (lam / 2) * Φ ^ 2) * g) • grassmannBilin := by
  rw [effMassScalarSqGrassmann_apply, sq, grassmannAffine_mul]
  congr 1; · ring_nf
  · congr 1; ring

/-! ### 4. Nilpotent Grassmann analytic functions (`√`, `log`, `K_2`) -/

/-- Grassmann square root `√(a + b Ψ̄ Ψ) = √a + (b / (2 √a)) Ψ̄ Ψ`. -/
def grassmannSqrt (a b : ℝ) : ExteriorAlgebra ℝ (ℝ × ℝ) :=
  algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (Real.sqrt a) +
    (b / (2 * Real.sqrt a)) • grassmannBilin

/-- Unapplied unfolding of `grassmannSqrt`. -/
theorem grassmannSqrt_def :
    grassmannSqrt =
      fun a b ↦ algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (Real.sqrt a) +
        (b / (2 * Real.sqrt a)) • grassmannBilin := by ext; rfl

/-- Pointwise evaluation of `grassmannSqrt`. -/
@[simp] theorem grassmannSqrt_apply (a b : ℝ) :
    grassmannSqrt a b =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (Real.sqrt a) +
        (b / (2 * Real.sqrt a)) • grassmannBilin := by rfl

/-- Squaring identity `(grassmannSqrt a b)² = a + b Ψ̄ Ψ` for `0 < a`. -/
theorem grassmannSqrt_sq {a : ℝ} (ha : 0 < a) (b : ℝ) :
    grassmannSqrt a b ^ 2 =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) a + b • grassmannBilin := by
  rw [grassmannSqrt_apply, sq, grassmannAffine_mul]
  have hsqrt : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  rw [← sq, Real.sq_sqrt ha.le]; congr 2; field_simp [hsqrt]; ring

/-- Grassmann logarithm `ln((a + b Ψ̄ Ψ) / β²) = ln(a / β²) + (b / a) Ψ̄ Ψ`. -/
def grassmannLog (a b β : ℝ) : ExteriorAlgebra ℝ (ℝ × ℝ) :=
  algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (Real.log (a / β ^ 2)) + (b / a) • grassmannBilin

/-- Unapplied unfolding of `grassmannLog`. -/
theorem grassmannLog_def :
    grassmannLog =
      fun a b β ↦ algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (Real.log (a / β ^ 2)) +
        (b / a) • grassmannBilin := by ext; rfl

/-- Pointwise evaluation of `grassmannLog`. -/
@[simp] theorem grassmannLog_apply (a b β : ℝ) :
    grassmannLog a b β =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (Real.log (a / β ^ 2)) +
        (b / a) • grassmannBilin := by rfl

/-- Additive decomposition `ln((a + b Ψ̄ Ψ) / β²) = ln(a / β²) + ln(1 + (b/a) Ψ̄ Ψ)`. -/
theorem grassmannLog_eq_add (a b β : ℝ) :
    grassmannLog a b β = grassmannLog a 0 β + grassmannLog 1 (b / a) 1 := by
  simp [grassmannLog_apply]

/-- Multiplicative-to-additive law for `grassmannLog` on positive bodies. -/
theorem grassmannLog_mul {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (b₁ b₂ : ℝ)
    {β₁ β₂ : ℝ} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) :
    grassmannLog (a₁ * a₂) (a₁ * b₂ + a₂ * b₁) (β₁ * β₂) =
      grassmannLog a₁ b₁ β₁ + grassmannLog a₂ b₂ β₂ := by
  simp only [grassmannLog_apply]
  have hlog : Real.log ((a₁ * a₂) / (β₁ * β₂) ^ 2) =
      Real.log (a₁ / β₁ ^ 2) + Real.log (a₂ / β₂ ^ 2) := by
    rw [show (a₁ * a₂) / (β₁ * β₂) ^ 2 = (a₁ / β₁ ^ 2) * (a₂ / β₂ ^ 2) by ring]
    exact Real.log_mul (by positivity) (by positivity)
  have hlin : (a₁ * b₂ + a₂ * b₁) / (a₁ * a₂) = b₁ / a₁ + b₂ / a₂ := by
    field_simp [ha₁.ne', ha₂.ne']; ring
  rw [hlog, hlin, map_add, add_smul]; abel

/-- Coordinate basis of `ExteriorAlgebra ℝ (ℝ × ℝ)` indexed by `Finset (Fin 2)`. -/
def exteriorProdBasis : Module.Basis (Finset (Fin 2)) ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) :=
  (Module.Basis.finTwoProd ℝ).ExteriorAlgebra

/-- Coordinate sup-norm on `ExteriorAlgebra ℝ (ℝ × ℝ)` induced by `exteriorProdBasis`. -/
scoped instance instNormExteriorProd : Norm (ExteriorAlgebra ℝ (ℝ × ℝ)) where
  norm x := ‖exteriorProdBasis.equivFun x‖

/-- `NormedSpace.Core` witness for `ExteriorAlgebra ℝ (ℝ × ℝ)`. -/
theorem exteriorProdNormCore : NormedSpace.Core ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) where
  norm_nonneg x := norm_nonneg (exteriorProdBasis.equivFun x)
  norm_smul c x := by
    change ‖exteriorProdBasis.equivFun (c • x)‖ = ‖c‖ * ‖exteriorProdBasis.equivFun x‖
    rw [map_smul, norm_smul]
  norm_triangle x y := by
    change ‖exteriorProdBasis.equivFun (x + y)‖ ≤
      ‖exteriorProdBasis.equivFun x‖ + ‖exteriorProdBasis.equivFun y‖
    rw [map_add]; exact norm_add_le _ _
  norm_eq_zero_iff x := by
    change ‖exteriorProdBasis.equivFun x‖ = 0 ↔ x = 0
    rw [norm_eq_zero]; exact exteriorProdBasis.equivFun.map_eq_zero_iff

/-- Scoped `NormedAddCommGroup` structure on `ExteriorAlgebra ℝ (ℝ × ℝ)` for Bochner integration. -/
scoped instance instNormedAddCommGroupExteriorProd :
    NormedAddCommGroup (ExteriorAlgebra ℝ (ℝ × ℝ)) :=
  NormedAddCommGroup.ofCore exteriorProdNormCore

/-- Scoped `NormedSpace ℝ` structure on `ExteriorAlgebra ℝ (ℝ × ℝ)` for Bochner integration. -/
scoped instance instNormedSpaceExteriorProd : NormedSpace ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) :=
  NormedSpace.ofCore exteriorProdNormCore

/-- Schläfli integral representation of `K_2(2 j M_g L)` via the nilpotent Grassmann expansion of
`exp(-2 j L M_g cosh t)`. -/
def grassmannBesselK2 (MPhi g L : ℝ) (j : ℕ) : ExteriorAlgebra ℝ (ℝ × ℝ) :=
  ∫ t in Set.Ioi (0 : ℝ),
    (Real.cosh (2 * t) * Real.exp (-2 * (j : ℝ) * L * MPhi * Real.cosh t)) •
      (1 - (2 * (j : ℝ) * g * L / MPhi * Real.cosh t) • grassmannBilin)

/-- Unapplied unfolding of `grassmannBesselK2`. -/
theorem grassmannBesselK2_def (MPhi g L : ℝ) :
    grassmannBesselK2 MPhi g L =
      fun j : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ),
        (Real.cosh (2 * t) * Real.exp (-2 * (j : ℝ) * L * MPhi * Real.cosh t)) •
          (1 - (2 * (j : ℝ) * g * L / MPhi * Real.cosh t) • grassmannBilin) := by ext; rfl

/-- Pointwise evaluation of `grassmannBesselK2`. -/
theorem grassmannBesselK2_apply (MPhi g L : ℝ) (j : ℕ) :
    grassmannBesselK2 MPhi g L j =
      ∫ t in Set.Ioi (0 : ℝ),
        (Real.cosh (2 * t) * Real.exp (-2 * (j : ℝ) * L * MPhi * Real.cosh t)) •
          (1 - (2 * (j : ℝ) * g * L / MPhi * Real.cosh t) • grassmannBilin) := by rfl

private lemma integrableOn_exp_neg_mul_cosh_mul_cosh_mul_cosh {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (2 * t))
      (Set.Ioi 0) := by
  have hcongr :
      (fun t : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (2 * t)) =
        fun t ↦ (1 / 2 : ℝ) * (Real.exp (-x * Real.cosh t) * Real.cosh ((2 - 1 : ℝ) * t) +
          Real.exp (-x * Real.cosh t) * Real.cosh ((2 + 1 : ℝ) * t)) := by
    ext t
    rw [show (2 - 1 : ℝ) * t = 2 * t - t by ring, show (2 + 1 : ℝ) * t = 2 * t + t by ring,
      Real.cosh_sub, Real.cosh_add]; ring
  rw [hcongr]
  exact ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh (2 - 1) hx).add
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (2 + 1) hx)).const_mul (1 / 2)

/-- Grassmann expansion of the Macdonald function `K_2(2 j M_g L)`:
`K_2(2 j M_Phi L) + (2 j g L / M_Phi) K_2'(2 j M_Phi L) (Ψ̄ Ψ)`. -/
theorem grassmannBesselK2_eq {MPhi : ℝ} (g : ℝ) {L : ℝ} {j : ℕ}
    (hj : 0 < j) (hM : 0 < MPhi) (hL : 0 < L) :
    grassmannBesselK2 MPhi g L j =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (Real.besselK 2 (2 * (j : ℝ) * MPhi * L)) +
        (2 * (j : ℝ) * g * L / MPhi *
          deriv (Real.besselK 2) (2 * (j : ℝ) * MPhi * L)) • grassmannBilin := by
  set x : ℝ := 2 * (j : ℝ) * MPhi * L
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hx : 0 < x := by positivity
  set c : ℝ := 2 * (j : ℝ) * g * L / MPhi
  let f₁ : ℝ → ℝ := fun t ↦ Real.exp (-x * Real.cosh t) * Real.cosh (2 * t)
  let f₂ : ℝ → ℝ := fun t ↦ c * (Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (2 * t))
  have hf₁_vec :
      Integrable (fun t ↦ f₁ t • (1 : ExteriorAlgebra ℝ (ℝ × ℝ))) (volume.restrict (Set.Ioi 0)) :=
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 2 hx).smul_const 1
  have hf₂_vec :
      Integrable (fun t ↦ f₂ t • grassmannBilin) (volume.restrict (Set.Ioi 0)) :=
    ((integrableOn_exp_neg_mul_cosh_mul_cosh_mul_cosh hx).const_mul c).smul_const grassmannBilin
  have hrewrite :
      (fun t : ℝ ↦ (Real.cosh (2 * t) * Real.exp (-2 * (j : ℝ) * L * MPhi * Real.cosh t)) •
        (1 - (2 * (j : ℝ) * g * L / MPhi * Real.cosh t) • grassmannBilin)) =
      fun t ↦ f₁ t • (1 : ExteriorAlgebra ℝ (ℝ × ℝ)) - f₂ t • grassmannBilin := by
    ext t; rw [smul_sub, smul_smul]; congr 1
    · congr 1; simp only [f₁, x]; ring
    · congr 1; simp only [f₂, x, c]; ring
  rw [grassmannBesselK2_apply, hrewrite, integral_sub hf₁_vec hf₂_vec,
    integral_smul_const, integral_smul_const]
  have hi₁ : ∫ t in Set.Ioi (0 : ℝ), f₁ t = Real.besselK 2 x := by rw [Real.besselK_def]
  have hi₂ : ∫ t in Set.Ioi (0 : ℝ), f₂ t = -c * deriv (Real.besselK 2) x := by
    have hcongr : (fun t : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (2 * t)) =
        fun t ↦ (1 / 2 : ℝ) * (Real.exp (-x * Real.cosh t) * Real.cosh ((2 - 1 : ℝ) * t) +
          Real.exp (-x * Real.cosh t) * Real.cosh ((2 + 1 : ℝ) * t)) := by
      ext t
      rw [show (2 - 1 : ℝ) * t = 2 * t - t by ring, show (2 + 1 : ℝ) * t = 2 * t + t by ring,
        Real.cosh_sub, Real.cosh_add]; ring
    simp only [f₂, integral_const_mul, hcongr,
      integral_add (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (2 - 1) hx)
        (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (2 + 1) hx),
      ← Real.besselK_def, Real.deriv_besselK_eq_neg_add_div 2 hx]; ring
  rw [hi₁, hi₂, Algebra.smul_def, mul_one, neg_mul, neg_smul, sub_neg_eq_add]

/-! ### 5. Spectral zeta-determinant identities, `8 : 1` ratio, and `G(φ)` vanishing -/

/-- Finite-mode spectral zeta function `ζ(s) = ∑ i, Λ_i^{-s}`. -/
def finiteSpectralZeta {ι : Type*} [Fintype ι] (Λ : ι → ℝ) (s : ℂ) : ℂ :=
  ∑ i : ι, (Λ i : ℂ) ^ (-s)

/-- Unapplied unfolding of `finiteSpectralZeta`. -/
theorem finiteSpectralZeta_def {ι : Type*} [Fintype ι] (Λ : ι → ℝ) :
    finiteSpectralZeta Λ = fun s : ℂ ↦ ∑ i : ι, (Λ i : ℂ) ^ (-s) := by ext; rfl

/-- Pointwise evaluation of `finiteSpectralZeta`. -/
theorem finiteSpectralZeta_apply {ι : Type*} [Fintype ι] (Λ : ι → ℝ) (s : ℂ) :
    finiteSpectralZeta Λ s = ∑ i : ι, (Λ i : ℂ) ^ (-s) := by rfl

/-- Evaluation of `finiteSpectralZeta` at `s = 0`. -/
@[simp] theorem finiteSpectralZeta_zero {ι : Type*} [Fintype ι] (Λ : ι → ℝ) :
    finiteSpectralZeta Λ 0 = (Fintype.card ι : ℂ) := by simp [finiteSpectralZeta_apply]

/-- Derivative of `finiteSpectralZeta` at `s = 0` for a positive finite spectrum `Λ`. -/
theorem hasDerivAt_finiteSpectralZeta_zero {ι : Type*} [Fintype ι] {Λ : ι → ℝ}
    (hΛ : ∀ i, 0 < Λ i) :
    HasDerivAt (finiteSpectralZeta Λ) (-∑ i : ι, (Real.log (Λ i) : ℂ)) 0 := by
  have hterm : ∀ i : ι,
      HasDerivAt (fun s : ℂ ↦ (Λ i : ℂ) ^ (-s)) (-(Real.log (Λ i) : ℂ)) 0 := fun i ↦ by
    have hne : (Λ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΛ i).ne'
    simpa [Complex.ofReal_log (hΛ i).le] using
      (hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl hne)
  rw [finiteSpectralZeta_def, ← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i

/-- Finite-mode zeta-determinant log identity `-∑ i, ln (Λ_i / α²) = ζ'(0) + ζ(0) ln (α²)`. -/
theorem neg_sum_log_div_eq_finiteSpectralZeta {ι : Type*} [Fintype ι] {Λ : ι → ℝ}
    (hΛ : ∀ i, 0 < Λ i) {α : ℝ} (hα : α ≠ 0) :
    -∑ i : ι, Real.log (Λ i / α ^ 2) =
      (deriv (finiteSpectralZeta Λ) 0).re + (finiteSpectralZeta Λ 0).re * Real.log (α ^ 2) := by
  have hderiv : deriv (finiteSpectralZeta Λ) 0 = -∑ i : ι, (Real.log (Λ i) : ℂ) :=
    (hasDerivAt_finiteSpectralZeta_zero hΛ).deriv
  have hre : (deriv (finiteSpectralZeta Λ) 0).re = -∑ i : ι, Real.log (Λ i) := by
    rw [hderiv, Complex.neg_re, Complex.re_sum]; simp
  have hz0 : (finiteSpectralZeta Λ 0).re = Fintype.card ι := by simp
  rw [hre, hz0]
  have hαsq : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have hlog : ∑ i : ι, Real.log (Λ i / α ^ 2) = ∑ i : ι, (Real.log (Λ i) - Real.log (α ^ 2)) :=
    Finset.sum_congr rfl fun i _ ↦ Real.log_div (hΛ i).ne' hαsq
  rw [hlog, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- General holomorphic zeta-regularization derivative identity:
`d/ds|_{s=0} [α^{2s} ζ(s)] = ζ'(0) + ζ(0) * (2 ln α)` for `0 < α`. -/
theorem hasDerivAt_cpow_mul_zeta {ζ : ℂ → ℂ} {d : ℂ} (hζ : HasDerivAt ζ d 0)
    {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun s : ℂ ↦ (α : ℂ) ^ (2 * s) * ζ s) (d + ζ 0 * (2 * Real.log α : ℂ)) 0 := by
  have hne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have h2s : HasDerivAt (fun s : ℂ ↦ (2 : ℂ) * s) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
  have hcp' : HasDerivAt (fun s : ℂ ↦ (α : ℂ) ^ (2 * s)) (2 * (Real.log α : ℂ)) 0 := by
    simpa [Complex.ofReal_log hα.le, mul_comm] using h2s.const_cpow (Or.inl hne)
  refine (HasDerivAt.mul hcp' hζ).congr_deriv ?_
  simp only [mul_zero, Complex.cpow_zero, one_mul]; ring

/-- One-loop effective potential contribution of the Elko field. -/
def oneLoopElko (ζ0 dζ α Ω4 : ℝ) : ℝ := 4 / Ω4 * (dζ + ζ0 * Real.log (α ^ 2))

/-- Unapplied unfolding of `oneLoopElko`. -/
theorem oneLoopElko_def :
    oneLoopElko = fun ζ0 dζ α Ω4 ↦ 4 / Ω4 * (dζ + ζ0 * Real.log (α ^ 2)) := by ext; rfl

/-- Pointwise evaluation of `oneLoopElko`. -/
@[simp] theorem oneLoopElko_apply (ζ0 dζ α Ω4 : ℝ) :
    oneLoopElko ζ0 dζ α Ω4 = 4 / Ω4 * (dζ + ζ0 * Real.log (α ^ 2)) := by rfl

/-- One-loop effective potential contribution of the real scalar field. -/
def oneLoopScalar (ζ0 dζ β Ω4 : ℝ) : ℝ := -(1 / (2 * Ω4)) * (dζ + ζ0 * Real.log (β ^ 2))

/-- Unapplied unfolding of `oneLoopScalar`. -/
theorem oneLoopScalar_def :
    oneLoopScalar = fun ζ0 dζ β Ω4 ↦ -(1 / (2 * Ω4)) * (dζ + ζ0 * Real.log (β ^ 2)) := by
  ext; rfl

/-- Pointwise evaluation of `oneLoopScalar`. -/
@[simp] theorem oneLoopScalar_apply (ζ0 dζ β Ω4 : ℝ) :
    oneLoopScalar ζ0 dζ β Ω4 = -(1 / (2 * Ω4)) * (dζ + ζ0 * Real.log (β ^ 2)) := by rfl

/-- The `8 : 1` ratio (with opposite sign) between the one-loop Elko contribution and the real
scalar contribution for identical spectral invariants, together with `-8 = 2 * (-4)` relative to
a Dirac fermion. -/
theorem oneLoopRatio_elko_scalar (ζ0 dζ α Ω4 : ℝ) (hΩ : Ω4 ≠ 0) :
    oneLoopElko ζ0 dζ α Ω4 = -8 * oneLoopScalar ζ0 dζ α Ω4 ∧ (-8 : ℝ) = 2 * (-4) := by
  refine ⟨?_, by norm_num⟩
  rw [oneLoopElko_apply, oneLoopScalar_apply]; field_simp [hΩ]; ring

/-- Azimuthal cancellation lemma: if `G : ℝ → E` is interval-integrable on `[0, 2π]` and satisfies
`G (φ + π) = -G φ` for all `φ`, then `∫ φ in 0..(2π), G φ = 0`. -/
theorem integral_eq_zero_of_add_pi_eq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E} (hG : IntervalIntegrable G volume 0 (2 * Real.pi))
    (hanti : ∀ φ : ℝ, G (φ + Real.pi) = -G φ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), G φ = 0 := by
  have hpi_nonneg : 0 ≤ Real.pi := Real.pi_pos.le
  have h2pi : Real.pi ≤ 2 * Real.pi := by linarith
  have h01 : IntervalIntegrable G volume 0 Real.pi :=
    hG.mono_set (Set.uIcc_subset_uIcc_left (by simp [hpi_nonneg, h2pi]))
  have h12 : IntervalIntegrable G volume Real.pi (2 * Real.pi) :=
    hG.mono_set (Set.uIcc_subset_uIcc_right (by simp [hpi_nonneg, h2pi]))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h01 h12
  have hshift : ∫ φ in Real.pi..(2 * Real.pi), G φ = -∫ φ in (0 : ℝ)..Real.pi, G φ := by
    have hcomp :=
      intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := Real.pi) G Real.pi
    simp only [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
    rw [← hcomp]; simp_rw [hanti]; rw [intervalIntegral.integral_neg]
  rw [← hsplit, hshift, add_neg_cancel]

/-- Azimuthal trace cancellation for the `4 × 4` spin-sum matrix `G(φ)`:
if `G : ℝ → Matrix (Fin 4) (Fin 4) ℂ` has interval-integrable entries on `[0, 2π]` and satisfies
`G (φ + π) = -G φ`, then `∫ φ in 0..(2π), trace (G φ) = 0`. -/
theorem integral_trace_eq_zero_of_add_pi_eq_neg {G : ℝ → Matrix (Fin 4) (Fin 4) ℂ}
    (hG : ∀ i j : Fin 4, IntervalIntegrable (fun φ ↦ G φ i j) volume 0 (2 * Real.pi))
    (hanti : ∀ φ : ℝ, G (φ + Real.pi) = -G φ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), (G φ).trace = 0 := by
  have htr_int : IntervalIntegrable (fun φ ↦ (G φ).trace) volume 0 (2 * Real.pi) := by
    simp_rw [Matrix.trace, Matrix.diag_apply]
    exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hG i i
  have htr_anti : ∀ φ : ℝ, (G (φ + Real.pi)).trace = -(G φ).trace := fun φ ↦ by simp [hanti φ]
  exact integral_eq_zero_of_add_pi_eq_neg htr_int htr_anti

end Papers.arxiv_2512_08750

end

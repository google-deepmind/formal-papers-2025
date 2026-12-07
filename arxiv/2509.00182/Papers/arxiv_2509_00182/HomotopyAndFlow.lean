module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe D. Hanebeck, "Newton-Flow Particle
   Filters based on Generalized Cramér Distance", arXiv:2509.00182 (v2),
   https://arxiv.org/abs/2509.00182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2509_00182.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Measure-Theoretic Bayesian Update, Homotopy Continuation, and Abstract Newton Flow

Formalization of Sections 2, 3, and 4 of Uwe D. Hanebeck, *Newton-Flow Particle Filters based on
Generalized Cramér Distance* (`arXiv:2509.00182v2`):

- **Section 2 (`ProbForm.tex`)**: Measure-theoretic characterization `bayesPosteriorDM_toMeasure_eq`
  of the one-shot Bayesian update for Dirac Mixture Densities (`Eq_OneShotPosteriorDM`,
  `Eq_ExactPosteriorDM`).
- **Section 3 (`Homotopy.tex`)**: Progressiveness and artificial-time derivatives of the linear
  power schedule `(f_L(x))^γ`, nonlinear power schedule `(f_L(x))^{g(γ)}`, and additive
  zero-mean Gaussian progressive likelihood (Eqs. (22), (53), (64), (70)–(79), (91)), together with
  the boundary identities at `γ = 0` and `γ = 1` for the parametrized continuous and Dirac-mixture
  posteriors (`Eq_ParametrizedPosterior`).
- **Section 4 (`NewtonFlow.tex`)**: Implicit and explicit Newton flow ODEs
  (`implicit_newton_flow_of_fderiv`, `implicit_newton_flow_matrix`, `explicitNewtonFlowRHS`,
  `implicit_newton_flow_iff_explicit`, Eqs. `Eq_ImplicitODE`, `Eq_ExplicitODE`) and the recursive
  effective likelihood `f_L^{eff}(x, γ) = f_L(x, γ) / f_L(x, γ_*)` (`SubSec_generalRecFlow`,
  Eq. (219)).
-/

namespace Papers.arxiv_2509_00182

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory

public section

/-! ### Section 2: Measure-Theoretic One-Shot Bayesian Update for Dirac Mixtures -/

/-- The finite measure induced by the one-shot Bayesian posterior Dirac mixture equals the
normalized weighted sum of prior Dirac masses (`ProbForm.tex`, Eqs. `Eq_OneShotPosteriorDM`,
`Eq_ExactPosteriorDM`). -/
theorem bayesPosteriorDM_toMeasure_eq {N L : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))] [Nonempty (Fin L)]
    (f_p : DiracMixture N L) {f_L : EuclideanSpace ℝ (Fin N) → ℝ}
    (hL : ∀ i, 0 < f_L (f_p.locations i)) :
    (bayesPosteriorDM f_p hL).toMeasure =
      ENNReal.ofReal ((∑ j : Fin L, unnormPosteriorWeight f_p f_L j)⁻¹) •
        ∑ i : Fin L,
          ENNReal.ofReal (unnormPosteriorWeight f_p f_L i) • Measure.dirac (f_p.locations i) := by
  have hsum_pos : 0 < ∑ j : Fin L, unnormPosteriorWeight f_p f_L j :=
    sum_unnormPosteriorWeight_pos f_p hL
  rw [DiracMixture.toMeasure_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bayesPosteriorDM_weights, bayesPosteriorDM_locations, normPosteriorWeight_apply,
    div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hsum_pos)), mul_smul]

/-! ### Section 3: Homotopy Continuation Schedules and Parametrized Posteriors -/

/-- The simple power schedule `f_L(x, γ) = (f_L(x))^γ` is a progressive likelihood interpolating
between `1` at `γ = 0` and `f_L(x)` at `γ = 1` (`Homotopy.tex`, Eq. (53)). -/
theorem powerProgressiveLikelihood_isProgressive {N : ℕ}
    (f_L : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsProgressiveLikelihood f_L (powerProgressiveLikelihood f_L) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · simp [powerProgressiveLikelihood_apply, Real.rpow_zero]
  · simp [powerProgressiveLikelihood_apply, Real.rpow_one]

/-- When `g(0) = 0` and `g(1) = 1`, the nonlinear power schedule `f_L(x, γ) = (f_L(x))^{g(γ)}` is
a progressive likelihood (`Homotopy.tex`, Eq. (64)). -/
theorem generalizedPowerLikelihood_isProgressive {N : ℕ}
    (f_L : EuclideanSpace ℝ (Fin N) → ℝ) {g : ℝ → ℝ}
    (hg0 : g 0 = 0) (hg1 : g 1 = 1) :
    IsProgressiveLikelihood f_L (generalizedPowerLikelihood f_L g) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · simp [generalizedPowerLikelihood_apply, hg0, Real.rpow_zero]
  · simp [generalizedPowerLikelihood_apply, hg1, Real.rpow_one]

/-- Artificial-time derivative `∂/∂γ (f_L(x))^{g(γ)} = log(f_L(x)) g'(γ) f_L(x, γ)` for
strictly positive `f_L(x)` (`Homotopy.tex`, Eqs. (70)–(79)). -/
theorem hasDerivAt_generalizedPowerLikelihood {N : ℕ}
    {f_L : EuclideanSpace ℝ (Fin N) → ℝ} {g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hfL : 0 < f_L x)
    {g' γ : ℝ} (hg : HasDerivAt g g' γ) :
    HasDerivAt (generalizedPowerLikelihood f_L g x)
      (Real.log (f_L x) * g' * generalizedPowerLikelihood f_L g x γ) γ := by
  have hfun : (fun t => Real.exp (g t * Real.log (f_L x))) =
      generalizedPowerLikelihood f_L g x := by
    ext t
    rw [generalizedPowerLikelihood_apply, Real.rpow_def_of_pos hfL, mul_comm]
  have hderiv : HasDerivAt (fun t => Real.exp (g t * Real.log (f_L x)))
      (Real.exp (g γ * Real.log (f_L x)) * (g' * Real.log (f_L x))) γ :=
    (hg.mul_const (Real.log (f_L x))).exp
  rw [hfun] at hderiv
  convert hderiv using 1
  rw [generalizedPowerLikelihood_apply, Real.rpow_def_of_pos hfL]
  ring

/-- Artificial-time derivative `∂/∂γ (f_L(x))^γ = log(f_L(x)) (f_L(x))^γ` for `f_L(x) > 0`
(`Homotopy.tex`, Eq. (53)). -/
theorem hasDerivAt_powerProgressiveLikelihood {N : ℕ}
    {f_L : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hfL : 0 < f_L x) (γ : ℝ) :
    HasDerivAt (powerProgressiveLikelihood f_L x)
      (Real.log (f_L x) * powerProgressiveLikelihood f_L x γ) γ := by
  have hgen := hasDerivAt_generalizedPowerLikelihood hfL (hasDerivAt_id γ)
  have hfun : generalizedPowerLikelihood f_L id x = powerProgressiveLikelihood f_L x := rfl
  rw [hfun, mul_one] at hgen
  exact hgen

/-- The Gaussian progressive likelihood under linear schedule `g(γ) = γ` equals the power
progression of its `γ = 1` likelihood (`Homotopy.tex`, Eq. (91)). -/
theorem gaussianProgressiveLikelihood_eq_power {N M : ℕ}
    (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (C_inv : Matrix (Fin M) (Fin M) ℝ)
    (y : EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) (γ : ℝ) :
    gaussianProgressiveLikelihood h C_inv y x γ =
      powerProgressiveLikelihood (fun z => gaussianProgressiveLikelihood h C_inv y z 1) x γ := by
  simp only [gaussianProgressiveLikelihood_apply, powerProgressiveLikelihood_apply, ← Real.exp_mul]
  congr 1
  ring

/-- The additive zero-mean Gaussian progressive likelihood is a progressive likelihood for its
`γ = 1` evaluation (`Homotopy.tex`, Eq. (91)). -/
theorem gaussianProgressiveLikelihood_isProgressive {N M : ℕ}
    (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (C_inv : Matrix (Fin M) (Fin M) ℝ)
    (y : EuclideanSpace ℝ (Fin M)) :
    IsProgressiveLikelihood (fun x => gaussianProgressiveLikelihood h C_inv y x 1)
      (gaussianProgressiveLikelihood h C_inv y) := by
  refine ⟨fun x => ?_, fun _ => rfl⟩
  simp [gaussianProgressiveLikelihood_apply]

/-- Strict positivity of the Gaussian progressive likelihood (`Homotopy.tex`, Eq. (91)). -/
theorem gaussianProgressiveLikelihood_pos {N M : ℕ}
    (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (C_inv : Matrix (Fin M) (Fin M) ℝ)
    (y : EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) (γ : ℝ) :
    0 < gaussianProgressiveLikelihood h C_inv y x γ := by
  simp only [gaussianProgressiveLikelihood_apply]
  exact Real.exp_pos _

/-- Artificial-time derivative of the additive zero-mean Gaussian progressive likelihood
(`Homotopy.tex`, Eq. (91)). -/
theorem hasDerivAt_gaussianProgressiveLikelihood {N M : ℕ}
    (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (C_inv : Matrix (Fin M) (Fin M) ℝ)
    (y : EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) (γ : ℝ) :
    HasDerivAt (gaussianProgressiveLikelihood h C_inv y x)
      (-(1 / 2) * inner ℝ (y - h x) (Matrix.toEuclideanLin C_inv (y - h x)) *
        gaussianProgressiveLikelihood h C_inv y x γ) γ := by
  set c : ℝ := -(1 / 2) * inner ℝ (y - h x) (Matrix.toEuclideanLin C_inv (y - h x))
  have hfun : (fun t => Real.exp (t * c)) = gaussianProgressiveLikelihood h C_inv y x := by
    ext t
    simp only [gaussianProgressiveLikelihood_apply, c]
    congr 1
    ring
  have hderiv : HasDerivAt (fun t => Real.exp (t * c)) (Real.exp (γ * c) * (1 * c)) γ :=
    ((hasDerivAt_id γ).mul_const c).exp
  rw [hfun] at hderiv
  convert hderiv using 1
  simp only [gaussianProgressiveLikelihood_apply, c]
  ring

/-- At `γ = 0`, the continuous normalization constant reduces to the prior integral
`∫ f_p(x) dμ(x)` (`Homotopy.tex`, Eq. `Eq_ParametrizedPosterior`). -/
theorem normConst_progressive_zero {N : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (f_p f_L : EuclideanSpace ℝ (Fin N) → ℝ)
    {f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hprog : IsProgressiveLikelihood f_L f_L_prog) :
    normConst μ f_p (fun x => f_L_prog x 0) = ∫ x, f_p x ∂μ := by
  simp only [normConst_def, hprog.1, mul_one]

/-- At `γ = 0`, when the prior density integrates to `1`, the continuous parametrized posterior
density equals the prior density `f_p(x)` (`Homotopy.tex`, Eq. `Eq_ParametrizedPosterior`). -/
theorem posteriorDensity_progressive_zero {N : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    {f_p f_L : EuclideanSpace ℝ (Fin N) → ℝ}
    {f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hprog : IsProgressiveLikelihood f_L f_L_prog)
    (hp : ∫ x, f_p x ∂μ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    posteriorDensity μ f_p (fun z => f_L_prog z 0) x = f_p x := by
  rw [posteriorDensity_apply, normConst_progressive_zero μ f_p f_L hprog, hp, inv_one,
    hprog.1, mul_one, one_mul]

/-- At `γ = 1`, the continuous parametrized posterior density recovers the full posterior density
`posteriorDensity μ f_p f_L x` (`Homotopy.tex`, Eq. `Eq_ParametrizedPosterior`). -/
theorem posteriorDensity_progressive_one {N : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (f_p f_L : EuclideanSpace ℝ (Fin N) → ℝ)
    {f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hprog : IsProgressiveLikelihood f_L f_L_prog)
    (x : EuclideanSpace ℝ (Fin N)) :
    posteriorDensity μ f_p (fun z => f_L_prog z 1) x = posteriorDensity μ f_p f_L x := by
  have h1 : (fun z => f_L_prog z 1) = f_L := funext hprog.2
  rw [h1]

/-- At `γ = 0`, the parametrized Dirac-mixture posterior coincides with the prior Dirac mixture
`f_p`, preserving all weights and locations (`Homotopy.tex`, Eq. `Eq_ParametrizedPosterior`). -/
theorem bayesPosteriorDM_progressive_zero {N L : ℕ} [Nonempty (Fin L)]
    (f_p : DiracMixture N L) {f_L : EuclideanSpace ℝ (Fin N) → ℝ}
    {f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hprog : IsProgressiveLikelihood f_L f_L_prog) :
    bayesPosteriorDM (f_L := fun x => f_L_prog x 0) f_p
      (fun i => by simp [hprog.1]) = f_p := by
  have hw : (bayesPosteriorDM (f_L := fun x => f_L_prog x 0) f_p
      (fun i => by simp [hprog.1])).weights = f_p.weights := by
    ext i
    simp [bayesPosteriorDM_weights, normPosteriorWeight_apply, unnormPosteriorWeight_apply,
      hprog.1, f_p.weights_sum]
  have hl : (bayesPosteriorDM (f_L := fun x => f_L_prog x 0) f_p
      (fun i => by simp [hprog.1])).locations = f_p.locations :=
    bayesPosteriorDM_locations _ _
  cases hdm : bayesPosteriorDM (f_L := fun x => f_L_prog x 0) f_p
    (fun i => by simp [hprog.1])
  cases f_p
  simp only [hdm] at hw hl
  subst hw hl
  rfl

/-- When the prior Dirac mixture is uniformly weighted (`w_{p,i} = 1 / L`), the parametrized
posterior at `γ = 0` retains uniform weights `1 / L` (`Homotopy.tex`, Eq.
`Eq_ParametrizedPosterior`). -/
theorem bayesPosteriorDM_progressive_zero_uniform {N L : ℕ} [Nonempty (Fin L)]
    (f_p : DiracMixture N L) {f_L : EuclideanSpace ℝ (Fin N) → ℝ}
    {f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hprog : IsProgressiveLikelihood f_L f_L_prog)
    (hunif : ∀ i, f_p.weights i = 1 / (L : ℝ)) (i : Fin L) :
    (bayesPosteriorDM (f_L := fun x => f_L_prog x 0) f_p
      (fun j => by simp [hprog.1])).weights i = 1 / (L : ℝ) := by
  rw [bayesPosteriorDM_progressive_zero f_p hprog, hunif]

/-- At `γ = 1`, the parametrized Dirac-mixture posterior weights equal the exact normalized
posterior weights `normPosteriorWeight f_p f_L` (`Homotopy.tex`, Eq.
`Eq_ParametrizedPosterior`). -/
theorem bayesPosteriorDM_progressive_one {N L : ℕ} [Nonempty (Fin L)]
    (f_p : DiracMixture N L) {f_L : EuclideanSpace ℝ (Fin N) → ℝ}
    {f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hprog : IsProgressiveLikelihood f_L f_L_prog)
    (hL : ∀ i, 0 < f_L (f_p.locations i)) :
    (bayesPosteriorDM (f_L := fun x => f_L_prog x 1) f_p
      (fun i => by rw [hprog.2]; exact hL i)).weights =
      normPosteriorWeight f_p f_L := by
  ext i
  simp [bayesPosteriorDM_weights, normPosteriorWeight_apply, unnormPosteriorWeight_apply, hprog.2]

/-! ### Section 4: Abstract Newton Flow ODEs and Recursive Effective Likelihood -/

/-- Implicit Newton flow equation `H η' + J = 0` on an arbitrary real normed space, obtained by
differentiating the stationarity condition `G(η(t), t) = 0` along `t = γ` (`NewtonFlow.tex`,
Eqs. (80)–(100), `Eq_ImplicitODE`). -/
theorem implicit_newton_flow_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : ℝ → E} {η' : E} {γ : ℝ} (hη : HasDerivAt η η' γ)
    {G : E × ℝ → E} {DG : E × ℝ →L[ℝ] E} (hG : HasFDerivAt G DG (η γ, γ))
    {H : E →L[ℝ] E} {J : E} (hDG : ∀ v t, DG (v, t) = H v + t • J)
    (hzero : ∀ᶠ t in nhds γ, G (η t, t) = 0) :
    H η' + J = 0 := by
  have hcomp : HasDerivAt (fun t => G (η t, t)) (DG (η', (1 : ℝ))) γ :=
    hG.comp_hasDerivAt (f := fun t => (η t, t)) γ (hη.prodMk (hasDerivAt_id γ))
  have hconst : HasDerivAt (fun t => G (η t, t)) 0 γ :=
    (hasDerivAt_const γ (0 : E)).congr_of_eventuallyEq hzero
  have huniq : DG (η', (1 : ℝ)) = 0 := hcomp.unique hconst
  rw [hDG η' 1, one_smul] at huniq
  exact huniq

/-- Finite-dimensional specialization of the implicit Newton flow ODE `H η' + J = 0` on
`EuclideanSpace ℝ (Fin D)` (`NewtonFlow.tex`, Eq. `Eq_ImplicitODE`). -/
theorem implicit_newton_flow_matrix {D : ℕ}
    {η : ℝ → EuclideanSpace ℝ (Fin D)} {η' : EuclideanSpace ℝ (Fin D)} {γ : ℝ}
    (hη : HasDerivAt η η' γ)
    {G : EuclideanSpace ℝ (Fin D) × ℝ → EuclideanSpace ℝ (Fin D)}
    {DG : EuclideanSpace ℝ (Fin D) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin D)}
    (hG : HasFDerivAt G DG (η γ, γ))
    {H : Matrix (Fin D) (Fin D) ℝ} {J : EuclideanSpace ℝ (Fin D)}
    (hDG : ∀ v t, DG (v, t) = Matrix.toEuclideanLin H v + t • J)
    (hzero : ∀ᶠ t in nhds γ, G (η t, t) = 0) :
    Matrix.toEuclideanLin H η' + J = 0 :=
  implicit_newton_flow_of_fderiv hη hG
    (H := (Matrix.toEuclideanLin H).toContinuousLinearMap) hDG hzero

/-- Explicit Newton flow right-hand side `R(η, γ) = -H⁻¹ J` (`NewtonFlow.tex`,
Eq. `Eq_ExplicitODE`). -/
@[expose] noncomputable def explicitNewtonFlowRHS {D : ℕ}
    (H : Matrix (Fin D) (Fin D) ℝ)
    (J : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  -(Matrix.toEuclideanLin H⁻¹ J)

@[simp]
theorem explicitNewtonFlowRHS_apply {D : ℕ}
    (H : Matrix (Fin D) (Fin D) ℝ)
    (J : EuclideanSpace ℝ (Fin D)) :
    explicitNewtonFlowRHS H J = -(Matrix.toEuclideanLin H⁻¹ J) := rfl

private theorem toEuclideanLin_mul_apply {D : ℕ}
    (A B : Matrix (Fin D) (Fin D) ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) = Matrix.toEuclideanLin (A * B) v := by
  let b := (EuclideanSpace.basisFun (Fin D) ℝ).toBasis
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact (Matrix.toLin_mul_apply (v₁ := b) (v₂ := b) (v₃ := b) A B v).symm

private theorem toEuclideanLin_one_apply {D : ℕ}
    (v : EuclideanSpace ℝ (Fin D)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin D) (Fin D) ℝ) v = v := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply]

/-- When the Hessian matrix `H` is nonsingular (`IsUnit H.det`), the implicit Newton flow equation
`H η' + J = 0` is equivalent to the explicit ODE `η' = -H⁻¹ J` (`NewtonFlow.tex`,
Eqs. `Eq_ImplicitODE`, `Eq_ExplicitODE`). -/
theorem implicit_newton_flow_iff_explicit {D : ℕ}
    {H : Matrix (Fin D) (Fin D) ℝ} (hH : IsUnit H.det)
    (η' J : EuclideanSpace ℝ (Fin D)) :
    Matrix.toEuclideanLin H η' + J = 0 ↔ η' = explicitNewtonFlowRHS H J := by
  constructor
  · intro h
    have h1 : Matrix.toEuclideanLin H η' = -J := eq_neg_of_add_eq_zero_left h
    have h2 : Matrix.toEuclideanLin H⁻¹ (Matrix.toEuclideanLin H η') =
        Matrix.toEuclideanLin H⁻¹ (-J) := congrArg (Matrix.toEuclideanLin H⁻¹) h1
    rw [toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul H hH, toEuclideanLin_one_apply,
      map_neg] at h2
    exact h2
  · intro h
    rw [h, explicitNewtonFlowRHS_apply, map_neg, toEuclideanLin_mul_apply,
      Matrix.mul_nonsing_inv H hH, toEuclideanLin_one_apply, neg_add_cancel]

/-- Effective likelihood `f_L^{eff}(x, γ) = f_L(x, γ) / f_L(x, γ_*)` after resetting the reference
posterior at artificial time `γ_*` (`NewtonFlow.tex`, `SubSec_generalRecFlow`, Eq. (219)). -/
@[expose] noncomputable def effectiveLikelihood {N : ℕ}
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (γ_star : ℝ) (x : EuclideanSpace ℝ (Fin N)) (γ : ℝ) : ℝ :=
  f_L_prog x γ / f_L_prog x γ_star

@[simp]
theorem effectiveLikelihood_apply {N : ℕ}
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (γ_star : ℝ) (x : EuclideanSpace ℝ (Fin N)) (γ : ℝ) :
    effectiveLikelihood f_L_prog γ_star x γ = f_L_prog x γ / f_L_prog x γ_star := rfl

/-- At the reset time `γ = γ_*`, the effective likelihood equals `1` (`NewtonFlow.tex`,
`SubSec_generalRecFlow`, Eq. (219)). -/
theorem effectiveLikelihood_self {N : ℕ}
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (γ_star : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (h : f_L_prog x γ_star ≠ 0) :
    effectiveLikelihood f_L_prog γ_star x γ_star = 1 := by
  simp only [effectiveLikelihood_apply]
  exact div_self h

/-- Multiplicative factorization `f_L(x, γ_*) * f_L^{eff}(x, γ) = f_L(x, γ)` (`NewtonFlow.tex`,
`SubSec_generalRecFlow`, Eq. (219)). -/
theorem mul_effectiveLikelihood {N : ℕ}
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (γ_star : ℝ) (x : EuclideanSpace ℝ (Fin N)) (γ : ℝ)
    (h : f_L_prog x γ_star ≠ 0) :
    f_L_prog x γ_star * effectiveLikelihood f_L_prog γ_star x γ = f_L_prog x γ := by
  simp only [effectiveLikelihood_apply]
  exact mul_div_cancel₀ _ h

/-- For a generalized power schedule `f_L(x, γ) = (f_L(x))^{g(γ)}`, the effective likelihood
simplifies to `(f_L(x))^{g(γ) - g(γ_*)}` (`NewtonFlow.tex`, `SubSec_generalRecFlow`). -/
theorem effectiveLikelihood_generalizedPower {N : ℕ}
    {f_L : EuclideanSpace ℝ (Fin N) → ℝ} (g : ℝ → ℝ)
    (γ_star : ℝ) {x : EuclideanSpace ℝ (Fin N)} (hfL : 0 < f_L x) (γ : ℝ) :
    effectiveLikelihood (generalizedPowerLikelihood f_L g) γ_star x γ =
      (f_L x) ^ (g γ - g γ_star) := by
  simp only [effectiveLikelihood_apply, generalizedPowerLikelihood_apply]
  exact (Real.rpow_sub hfL (g γ) (g γ_star)).symm

/-- Artificial-time derivative of the effective likelihood (`NewtonFlow.tex`,
`SubSec_generalRecFlow`, Eq. (219)). -/
theorem hasDerivAt_effectiveLikelihood {N : ℕ}
    {f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (γ_star : ℝ) {x : EuclideanSpace ℝ (Fin N)}
    {f' γ : ℝ} (hf : HasDerivAt (f_L_prog x) f' γ) :
    HasDerivAt (effectiveLikelihood f_L_prog γ_star x) (f' / f_L_prog x γ_star) γ :=
  hf.div_const (f_L_prog x γ_star)

/-- Artificial-time derivative of the effective likelihood evaluated at the reset point
`γ = γ_*` (`NewtonFlow.tex`, `SubSec_generalRecFlow`). -/
theorem hasDerivAt_effectiveLikelihood_self {N : ℕ}
    {f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {γ_star : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    {f' : ℝ} (hf : HasDerivAt (f_L_prog x) f' γ_star) :
    HasDerivAt (effectiveLikelihood f_L_prog γ_star x) (f' / f_L_prog x γ_star) γ_star :=
  hasDerivAt_effectiveLikelihood γ_star hf

/-- Logarithmic derivative invariance of the effective likelihood:
`∂_γ f_L^{eff}(x, γ) / f_L^{eff}(x, γ) = ∂_γ f_L(x, γ) / f_L(x, γ)` (`NewtonFlow.tex`,
`SubSec_generalRecFlow`). -/
theorem logDeriv_effectiveLikelihood {N : ℕ}
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (γ_star : ℝ) (x : EuclideanSpace ℝ (Fin N)) (γ f' : ℝ)
    (hγ_star : f_L_prog x γ_star ≠ 0) :
    (f' / f_L_prog x γ_star) / effectiveLikelihood f_L_prog γ_star x γ =
      f' / f_L_prog x γ := by
  simp only [effectiveLikelihood_apply]
  exact div_div_div_cancel_right₀ hγ_star f' (f_L_prog x γ)

end

end Papers.arxiv_2509_00182

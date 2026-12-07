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
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2509_00182.Defs
public import Papers.arxiv_2509_00182.HomotopyAndFlow
public import Papers.arxiv_2509_00182.CramerCalculus
public import Papers.arxiv_2509_00182.ParticleFlowODE
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# End-to-End Particle Flow Synthesis

Unifies Sections 2, 3, 4, 5, and Appendix A of Uwe D. Hanebeck, *Newton-Flow Particle Filters
based on Generalized Cramér Distance* (`arXiv:2509.00182v2`):

- **Section 2 (`ProbForm.tex`)**: Integration against `DiracMixture.toMeasure`, Radon–Nikodym
  density multiplication (`Measure.withDensity`) justifying `Eq_OneShotPosteriorDM`, and the
  additive-noise likelihood bridge to `gaussianProgressiveLikelihood`.
- **Section 4 (`NewtonFlow.tex`)**: Derivation of the implicit Newton flow ODE from local
  minimizers (`implicit_newton_flow_of_isLocalMin`) and two-stage Bayesian composition for
  `effectiveLikelihood` (`SubSec_generalRecFlow`, Eq. (219)).
- **Sections 4–5 & Appendix A**: Full packed-state Fréchet gradient of `generalizedCramerDist`,
  joint `(η, γ)` Fréchet derivative of `cramerGradBlock`, and end-to-end derivation of
  `IsIterativeParticleFlowODE` along stationary/minimizing particle paths.
-/

namespace Papers.arxiv_2509_00182

open scoped BigOperators InnerProductSpace ENNReal Matrix
open MeasureTheory InnerProductSpace Matrix

public section

/-! ### Section 2: Dirac Mixture Integration, `withDensity`, and Additive Noise -/

private lemma integrable_finset_dirac {N ι : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    [MeasurableSingletonClass (EuclideanSpace ℝ (Fin N))]
    (s : Finset (Fin ι)) (wt : Fin ι → ℝ) (loc : Fin ι → EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    Integrable φ (∑ i ∈ s, ENNReal.ofReal (wt i) • Measure.dirac (loc i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
      rw [Finset.sum_insert hat]
      exact ((integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

private lemma integral_finset_dirac {N ι : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    [MeasurableSingletonClass (EuclideanSpace ℝ (Fin N))]
    (s : Finset (Fin ι)) (wt : Fin ι → ℝ) (loc : Fin ι → EuclideanSpace ℝ (Fin N))
    (hwt : ∀ i ∈ s, 0 ≤ wt i) (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    ∫ x, φ x ∂(∑ i ∈ s, ENNReal.ofReal (wt i) • Measure.dirac (loc i)) =
      ∑ i ∈ s, wt i * φ (loc i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
      have ha : 0 ≤ wt a := hwt a (Finset.mem_insert_self a t)
      have ht : ∀ i ∈ t, 0 ≤ wt i := fun i hi => hwt i (Finset.mem_insert_of_mem hi)
      have hint_a : Integrable φ (ENNReal.ofReal (wt a) • Measure.dirac (loc a)) :=
        (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
      have hint_t : Integrable φ (∑ i ∈ t, ENNReal.ofReal (wt i) • Measure.dirac (loc i)) :=
        integrable_finset_dirac t wt loc φ
      rw [Finset.sum_insert hat, integral_add_measure hint_a hint_t, integral_smul_measure,
        integral_dirac, ENNReal.toReal_ofReal ha, smul_eq_mul, ih ht, Finset.sum_insert hat]

/-- Expectation of any function `φ` against a `DiracMixture` measure reduces to the finite
weighted sum `∑ i, w_i * φ(x_i)` (`ProbForm.tex`, Eq. `Eq_PriorDM`). -/
theorem DiracMixture.integral_eq_sum {N L : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    [MeasurableSingletonClass (EuclideanSpace ℝ (Fin N))]
    (dm : DiracMixture N L) (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    ∫ x, φ x ∂dm.toMeasure = ∑ i : Fin L, dm.weights i * φ (dm.locations i) := by
  rw [DiracMixture.toMeasure_def]
  exact integral_finset_dirac Finset.univ dm.weights dm.locations
    (fun i _ => le_of_lt (dm.weights_pos i)) φ

private lemma withDensity_dirac {α : Type*} [MeasurableSpace α]
    (a : α) {g : α → ℝ≥0∞} (hg : Measurable g) :
    (Measure.dirac a).withDensity g = g a • Measure.dirac a := by
  classical
  ext s hs
  rw [withDensity_apply g hs, setLIntegral_dirac' hg hs, smul_apply,
    Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases ha : a ∈ s <;> simp [ha]

/-- Multiplying a prior `DiracMixture` measure by a measurable likelihood `f_L` via
`Measure.withDensity` produces the unnormalized posterior Dirac mixture
`∑ i, w_{p,i} f_L(x_{p,i}) δ(x - x_{p,i})` (`ProbForm.tex`, Eq. `Eq_OneShotPosteriorDM`). -/
theorem withDensity_diracMixture_toMeasure {N L : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    (f_p : DiracMixture N L) {f_L : EuclideanSpace ℝ (Fin N) → ℝ}
    (hfL_meas : Measurable f_L) :
    f_p.toMeasure.withDensity (fun x => ENNReal.ofReal (f_L x)) =
      ∑ i : Fin L, ENNReal.ofReal (unnormPosteriorWeight f_p f_L i) •
        Measure.dirac (f_p.locations i) := by
  classical
  have hg_meas : Measurable (fun x => ENNReal.ofReal (f_L x)) :=
    ENNReal.measurable_ofReal.comp hfL_meas
  rw [DiracMixture.toMeasure_def]
  have hsum : ∀ s : Finset (Fin L),
      (∑ i ∈ s, ENNReal.ofReal (f_p.weights i) • Measure.dirac (f_p.locations i)).withDensity
          (fun x => ENNReal.ofReal (f_L x)) =
        ∑ i ∈ s, ENNReal.ofReal (unnormPosteriorWeight f_p f_L i) •
          Measure.dirac (f_p.locations i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s has ih =>
        rw [Finset.sum_insert has, withDensity_add_measure, ih, Finset.sum_insert has,
          withDensity_smul_measure, withDensity_dirac (f_p.locations a) hg_meas, smul_smul,
          unnormPosteriorWeight_apply, ENNReal.ofReal_mul (le_of_lt (f_p.weights_pos a))]
  exact hsum Finset.univ

/-- The normalized Bayesian posterior Dirac mixture equals the Radon–Nikodym `withDensity`
update normalized by its total mass (`ProbForm.tex`, Eqs. `Eq_OneShotPosteriorDM`,
`Eq_ExactPosteriorDM`). -/
theorem bayesPosteriorDM_toMeasure_eq_withDensity {N L : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    [Nonempty (Fin L)]
    (f_p : DiracMixture N L) {f_L : EuclideanSpace ℝ (Fin N) → ℝ}
    (hfL_meas : Measurable f_L)
    (hL : ∀ i, 0 < f_L (f_p.locations i)) :
    (bayesPosteriorDM f_p hL).toMeasure =
      ENNReal.ofReal ((∑ j : Fin L, unnormPosteriorWeight f_p f_L j)⁻¹) •
        f_p.toMeasure.withDensity (fun x => ENNReal.ofReal (f_L x)) := by
  rw [withDensity_diracMixture_toMeasure f_p hfL_meas,
    bayesPosteriorDM_toMeasure_eq f_p hL]

/-- Likelihood induced by an additive measurement model `y = h(x) + v` with noise density `f_v`:
`f_L(x) = f_v(y - h(x))` (`ProbForm.tex`, Eqs. `Eq_Measurement_Equation`, `Eq_Likelihood`). -/
@[expose] def additiveNoiseLikelihood {N M : ℕ}
    (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (f_v : EuclideanSpace ℝ (Fin M) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  f_v (y - h x)

@[simp]
theorem additiveNoiseLikelihood_apply {N M : ℕ}
    (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (f_v : EuclideanSpace ℝ (Fin M) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    additiveNoiseLikelihood h f_v y x = f_v (y - h x) := rfl

/-- When the additive noise density is the unnormalized zero-mean Gaussian exponential
`v ↦ exp(-(1/2) vᵀ C_inv v)`, the power progression of `additiveNoiseLikelihood` equals
`gaussianProgressiveLikelihood` (`Homotopy.tex`, Eq. (91)). -/
theorem power_additiveNoiseLikelihood_eq_gaussian {N M : ℕ}
    (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (C_inv : Matrix (Fin M) (Fin M) ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) (γ : ℝ) :
    powerProgressiveLikelihood
        (additiveNoiseLikelihood h
          (fun v => Real.exp (-(1 / 2) * inner ℝ v (Matrix.toEuclideanLin C_inv v))) y)
        x γ =
      gaussianProgressiveLikelihood h C_inv y x γ := by
  simp only [powerProgressiveLikelihood_apply, additiveNoiseLikelihood_apply,
    gaussianProgressiveLikelihood_apply, ← Real.exp_mul]
  congr 1
  ring

/-- When `C_inv` is positive semidefinite and `0 ≤ γ`, the Gaussian progressive likelihood is
bounded above by `1` (`Homotopy.tex`, Eq. (91)). -/
theorem gaussianProgressiveLikelihood_le_one_of_posSemidef {N M : ℕ}
    (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    {C_inv : Matrix (Fin M) (Fin M) ℝ} (hC : C_inv.PosSemidef)
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    gaussianProgressiveLikelihood h C_inv y x γ ≤ 1 := by
  rw [gaussianProgressiveLikelihood_apply, Real.exp_le_one_iff]
  have hquad : 0 ≤ inner ℝ (y - h x) (Matrix.toEuclideanLin C_inv (y - h x)) := by
    let u : Fin M →₀ ℝ := Finsupp.equivFunOnFinite.symm (y - h x).ofLp
    have hu : ∀ i, u i = (y - h x).ofLp i := fun i =>
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (y - h x).ofLp) i
    have hdot : inner ℝ (y - h x) (Matrix.toEuclideanLin C_inv (y - h x)) =
        u.sum fun i ui => u.sum fun j uj => star ui * C_inv i j * uj := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hu i, hu j]
      ring
    rw [hdot]
    exact hC.2 u
  nlinarith

/-! ### Section 4: Local-Minima Derivation & Effective-Likelihood Composition -/

/-- Differentiating the local-minimum stationarity condition along a smooth curve `γ ↦ η(γ)`
yields the implicit Newton flow ODE `H η'(γ) + J = 0` (`NewtonFlow.tex`, Eqs. (80)–(132)). -/
theorem implicit_newton_flow_of_isLocalMin {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Dist : E × ℝ → ℝ} {η : ℝ → E} {η' : E} {γ : ℝ}
    (hη : HasDerivAt η η' γ)
    {G : E × ℝ → E} {DG : E × ℝ →L[ℝ] E}
    (hDist : ∀ᶠ t in nhds γ, HasGradientAt (fun u => Dist (u, t)) (G (η t, t)) (η t))
    (hmin : ∀ᶠ t in nhds γ, IsLocalMin (fun u => Dist (u, t)) (η t))
    (hG : HasFDerivAt G DG (η γ, γ))
    {H : E →L[ℝ] E} {J : E} (hDG : ∀ v t, DG (v, t) = H v + t • J) :
    H η' + J = 0 := by
  have hzero : ∀ᶠ t in nhds γ, G (η t, t) = 0 := by
    filter_upwards [hDist, hmin] with t ht_grad ht_min
    have hf0 : (toDual ℝ E) (G (η t, t)) = 0 :=
      ht_min.hasFDerivAt_eq_zero (hasGradientAt_iff_hasFDerivAt.mp ht_grad)
    exact (toDual ℝ E).injective (by simp [hf0])
  exact implicit_newton_flow_of_fderiv hη hG hDG hzero

/-- Two-stage continuous Bayesian update composition using `effectiveLikelihood`: updating the
prior `f_p` by `f_L(·, γ_*)` and then updating by `f_L^{eff}(·, γ) = f_L(·, γ) / f_L(·, γ_*)`
recovers the direct update by `f_L(·, γ)` (`NewtonFlow.tex`, `SubSec_generalRecFlow`,
Eq. (219)). -/
theorem posteriorDensity_effectiveLikelihood_comp {N : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (f_p : EuclideanSpace ℝ (Fin N) → ℝ)
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (γ_star γ : ℝ)
    (hc_star : normConst μ f_p (fun z => f_L_prog z γ_star) ≠ 0)
    (hf_star : ∀ z, f_L_prog z γ_star ≠ 0)
    (x : EuclideanSpace ℝ (Fin N)) :
    posteriorDensity μ
        (posteriorDensity μ f_p (fun z => f_L_prog z γ_star))
        (fun z => effectiveLikelihood f_L_prog γ_star z γ) x =
      posteriorDensity μ f_p (fun z => f_L_prog z γ) x := by
  have hprod : ∀ z,
      posteriorDensity μ f_p (fun u => f_L_prog u γ_star) z *
          effectiveLikelihood f_L_prog γ_star z γ =
        (normConst μ f_p (fun u => f_L_prog u γ_star))⁻¹ * (f_p z * f_L_prog z γ) := by
    intro z
    rw [posteriorDensity_apply, effectiveLikelihood_apply]
    have hdiv : f_L_prog z γ_star * (f_L_prog z γ / f_L_prog z γ_star) = f_L_prog z γ :=
      mul_div_cancel₀ _ (hf_star z)
    calc (normConst μ f_p (fun u => f_L_prog u γ_star))⁻¹ * (f_p z * f_L_prog z γ_star) *
          (f_L_prog z γ / f_L_prog z γ_star)
        = (normConst μ f_p (fun u => f_L_prog u γ_star))⁻¹ *
            (f_p z * (f_L_prog z γ_star * (f_L_prog z γ / f_L_prog z γ_star))) := by ring
      _ = (normConst μ f_p (fun u => f_L_prog u γ_star))⁻¹ * (f_p z * f_L_prog z γ) := by
          rw [hdiv]
  have hnorm :
      normConst μ
          (posteriorDensity μ f_p (fun u => f_L_prog u γ_star))
          (fun u => effectiveLikelihood f_L_prog γ_star u γ) =
        (normConst μ f_p (fun u => f_L_prog u γ_star))⁻¹ *
          normConst μ f_p (fun u => f_L_prog u γ) := by
    rw [normConst_def, normConst_def]
    simp_rw [hprod]
    exact integral_const_mul _ _
  rw [posteriorDensity_apply, hnorm, hprod x, posteriorDensity_apply, mul_inv, inv_inv]
  have hcancel : (normConst μ f_p fun z => f_L_prog z γ_star) *
      (normConst μ f_p fun z => f_L_prog z γ_star)⁻¹ = 1 := mul_inv_cancel₀ hc_star
  calc (normConst μ f_p fun u => f_L_prog u γ_star) *
        (normConst μ f_p fun u => f_L_prog u γ)⁻¹ *
        ((normConst μ f_p fun u => f_L_prog u γ_star)⁻¹ * (f_p x * f_L_prog x γ))
      = (normConst μ f_p fun u => f_L_prog u γ)⁻¹ *
          ((normConst μ f_p fun u => f_L_prog u γ_star) *
            (normConst μ f_p fun u => f_L_prog u γ_star)⁻¹) * (f_p x * f_L_prog x γ) := by ring
    _ = (normConst μ f_p fun z => f_L_prog z γ)⁻¹ * (f_p x * f_L_prog x γ) := by
        rw [hcancel, mul_one]

/-- Two-stage Dirac-mixture Bayesian update composition using `effectiveLikelihood`: updating the
reset posterior `bayesPosteriorDM f_p (f_L(·, γ_*))` by `f_L^{eff}(·, γ)` yields the exact
one-shot posterior `bayesPosteriorDM f_p (f_L(·, γ))` (`NewtonFlow.tex`, Eq. (219)). -/
theorem bayesPosteriorDM_effectiveLikelihood_comp {N L : ℕ} [Nonempty (Fin L)]
    (f_p : DiracMixture N L)
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (γ_star γ : ℝ)
    (h1 : ∀ i, 0 < f_L_prog (f_p.locations i) γ_star)
    (h2 : ∀ i, 0 < effectiveLikelihood f_L_prog γ_star (f_p.locations i) γ)
    (h12 : ∀ i, 0 < f_L_prog (f_p.locations i) γ) :
    bayesPosteriorDM (f_L := fun z => effectiveLikelihood f_L_prog γ_star z γ)
        (bayesPosteriorDM (f_L := fun z => f_L_prog z γ_star) f_p h1) h2 =
      bayesPosteriorDM (f_L := fun z => f_L_prog z γ) f_p h12 := by
  ext i
  · change normPosteriorWeight
        (bayesPosteriorDM (f_L := fun z => f_L_prog z γ_star) f_p h1)
        (fun z => effectiveLikelihood f_L_prog γ_star z γ) i =
      normPosteriorWeight f_p (fun z => f_L_prog z γ) i
    simp only [normPosteriorWeight_apply, unnormPosteriorWeight_apply,
      bayesPosteriorDM_weights, bayesPosteriorDM_locations]
    let S₁ : ℝ := ∑ j : Fin L, f_p.weights j * f_L_prog (f_p.locations j) γ_star
    have hS₁ : 0 < S₁ := by
      simpa only [S₁, unnormPosteriorWeight_apply] using
        sum_unnormPosteriorWeight_pos (f_L := fun z => f_L_prog z γ_star) f_p h1
    have hterm : ∀ j : Fin L,
        (f_p.weights j * f_L_prog (f_p.locations j) γ_star / S₁) *
            effectiveLikelihood f_L_prog γ_star (f_p.locations j) γ =
          (f_p.weights j * f_L_prog (f_p.locations j) γ) / S₁ := by
      intro j
      rw [effectiveLikelihood_apply]
      have hne : f_L_prog (f_p.locations j) γ_star ≠ 0 := ne_of_gt (h1 j)
      field_simp [hne]
    change ((f_p.weights i * f_L_prog (f_p.locations i) γ_star / S₁) *
        effectiveLikelihood f_L_prog γ_star (f_p.locations i) γ) /
      ∑ j : Fin L, ((f_p.weights j * f_L_prog (f_p.locations j) γ_star / S₁) *
        effectiveLikelihood f_L_prog γ_star (f_p.locations j) γ) =
      (f_p.weights i * f_L_prog (f_p.locations i) γ) /
        ∑ j : Fin L, (f_p.weights j * f_L_prog (f_p.locations j) γ)
    simp_rw [hterm]
    rw [← Finset.sum_div]
    exact div_div_div_cancel_right₀ (ne_of_gt hS₁) _ _
  · rfl

/-! ### Sections 4–5 & Appendix A: Full Packed Gradient and Iterative ODE Derivation -/

private noncomputable def unpackParticlesL {N L : ℕ} (k : Fin L) :
    EuclideanSpace ℝ (Fin L × Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun η => unpackParticles η k
      map_add' := fun η₁ η₂ => by ext n; rfl
      map_smul' := fun c η => by ext n; rfl }
    1
    (fun η => by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, LinearMap.coe_mk, AddHom.coe_mk,
        unpackParticles_apply, Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun i => ∑ n : Fin N, η (i, n) ^ 2)
        (fun i _ => Finset.sum_nonneg fun n _ => sq_nonneg _) (Finset.mem_univ k))

private noncomputable def singleParticleL {N L : ℕ} (k : Fin L) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin L × Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        WithLp.toLp 2 fun p : Fin L × Fin N => if p.1 = k then u p.2 else 0
      map_add' := fun u v => by
        ext ⟨i, n⟩
        by_cases hi : i = k <;> simp [hi]
      map_smul' := fun c u => by
        ext ⟨i, n⟩
        by_cases hi : i = k <;> simp [hi] }
    1
    (fun u => by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type,
        LinearMap.coe_mk, AddHom.coe_mk]
      have hsum : (∑ i : Fin L, ∑ n : Fin N, (if i = k then u n else 0) ^ 2) =
          ∑ n : Fin N, u n ^ 2 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [hik]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [hsum])

private lemma unpackParticlesL_apply {N L : ℕ} (k : Fin L)
    (η : EuclideanSpace ℝ (Fin L × Fin N)) :
    unpackParticlesL k η = unpackParticles η k := rfl

private lemma packParticles_eq_sum_singleParticleL {N L : ℕ}
    (f : Fin L → EuclideanSpace ℝ (Fin N)) :
    packParticles f = ∑ k : Fin L, singleParticleL k (f k) := by
  ext ⟨i, n⟩
  simp only [packParticles_apply, WithLp.ofLp_sum, Finset.sum_apply, singleParticleL,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [hki.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma inner_packParticles {N L : ℕ}
    (u : Fin L → EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin L × Fin N)) :
    inner ℝ (packParticles u) v = ∑ k : Fin L, inner ℝ (u k) (unpackParticles v k) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    packParticles_apply, unpackParticles_apply]

/-- Full packed-state gradient of the generalized Cramér-von Mises squared distance:
`∇_η D(f̃, f(η)) = G(η)` on `EuclideanSpace ℝ (Fin L × Fin N)`
(`Appendix.tex`, Eq. `Eq_Gradient`). -/
theorem hasGradientAt_generalizedCramerDist_packed {N L M : ℕ} {K d_min : ℝ} (hd : d_min ≠ 0)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (η : EuclideanSpace ℝ (Fin L × Fin N)) :
    HasGradientAt
      (fun ζ => generalizedCramerDist K d_min w_ref x_ref w (unpackParticles ζ))
      (packParticles (cramerGradBlock K d_min w_ref x_ref w (unpackParticles η)))
      η := by
  let x : Fin L → EuclideanSpace ℝ (Fin N) := unpackParticles η
  have hconst : HasFDerivAt
      (fun _ : EuclideanSpace ℝ (Fin L × Fin N) => cramerDistCross d_min w_ref x_ref w_ref x_ref)
      (0 : EuclideanSpace ℝ (Fin L × Fin N) →L[ℝ] ℝ) η :=
    hasFDerivAt_const _ _
  have hcross : HasFDerivAt
      (fun ζ => cramerDistCross d_min w (unpackParticles ζ) w_ref x_ref)
      (∑ i : Fin L, ∑ j : Fin M, (w i * w_ref j) •
        ((toDual ℝ (EuclideanSpace ℝ (Fin N))
            (2 • cramerKernelGrad d_min (x i - x_ref j))).comp
          (unpackParticlesL i)))
      η := by
    have hs : HasFDerivAt
        (fun ζ => ∑ i : Fin L, ∑ j : Fin M,
          w i * w_ref j * cramerKernel d_min (unpackParticles ζ i - x_ref j))
        (∑ i : Fin L, ∑ j : Fin M, (w i * w_ref j) •
          ((toDual ℝ (EuclideanSpace ℝ (Fin N))
              (2 • cramerKernelGrad d_min (x i - x_ref j))).comp
            (unpackParticlesL i)))
        η := by
      refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
      have hkern := (hasGradientAt_cramerKernel hd (x i - x_ref j)).hasFDerivAt
      have hsub : HasFDerivAt (fun ζ => unpackParticles ζ i - x_ref j)
          (unpackParticlesL i) η :=
        (unpackParticlesL i).hasFDerivAt.sub_const (x_ref j)
      exact (hkern.comp η hsub).const_mul (w i * w_ref j)
    exact hs.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ζ => by simp [cramerDistCross_def])
  have hself : HasFDerivAt
      (fun ζ => cramerDistCross d_min w (unpackParticles ζ) w (unpackParticles ζ))
      (∑ i : Fin L, ∑ j : Fin L, (w i * w j) •
        ((toDual ℝ (EuclideanSpace ℝ (Fin N))
            (2 • cramerKernelGrad d_min (x i - x j))).comp
          (unpackParticlesL i - unpackParticlesL j)))
      η := by
    have hs : HasFDerivAt
        (fun ζ => ∑ i : Fin L, ∑ j : Fin L,
          w i * w j * cramerKernel d_min (unpackParticles ζ i - unpackParticles ζ j))
        (∑ i : Fin L, ∑ j : Fin L, (w i * w j) •
          ((toDual ℝ (EuclideanSpace ℝ (Fin N))
              (2 • cramerKernelGrad d_min (x i - x j))).comp
            (unpackParticlesL i - unpackParticlesL j)))
        η := by
      refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
      have hkern := (hasGradientAt_cramerKernel hd (x i - x j)).hasFDerivAt
      have hsub : HasFDerivAt (fun ζ => unpackParticles ζ i - unpackParticles ζ j)
          (unpackParticlesL i - unpackParticlesL j) η :=
        (unpackParticlesL i).hasFDerivAt.sub (unpackParticlesL j).hasFDerivAt
      exact (hkern.comp η hsub).const_mul (w i * w j)
    exact hs.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ζ => by simp [cramerDistCross_def])
  have hmean_lin : HasFDerivAt
      (fun ζ => (∑ i : Fin L, w i • unpackParticles ζ i) - ∑ j : Fin M, w_ref j • x_ref j)
      (∑ i : Fin L, w i • unpackParticlesL i) η :=
    (HasFDerivAt.fun_sum fun i _ =>
      (unpackParticlesL i).hasFDerivAt.const_smul (w i)).sub_const _
  have hpen : HasFDerivAt
      (fun ζ => cramerMeanPenalty w (unpackParticles ζ) w_ref x_ref)
      ((2 • innerSL ℝ ((∑ i : Fin L, w i • x i) - ∑ j : Fin M, w_ref j • x_ref j)).comp
        (∑ i : Fin L, w i • unpackParticlesL i))
      η :=
    hmean_lin.norm_sq.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ζ => by simp [cramerMeanPenalty_def])
  have hall := ((hconst.sub (hcross.const_mul 2)).add hself).add (hpen.const_mul K)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hall.congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, inner_packParticles, cramerGradBlock_def,
    add_apply, sub_apply, smul_apply, sum_apply, zero_apply, ContinuousLinearMap.comp_apply,
    coe_innerSL_apply, smul_eq_mul, unpackParticlesL_apply, inner_add_left, inner_sub_left,
    inner_sub_right, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, two_smul]
  have h_self_symm :
      (∑ k : Fin L, ∑ i : Fin L, w k * w i *
          (inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v k) +
            inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v k) -
            (inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v i) +
              inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v i)))) =
      ∑ k : Fin L, 4 * w k *
        ∑ i ∈ Finset.univ.erase k, w i *
          inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v k) := by
    have hsplit :
        (∑ k : Fin L, ∑ i : Fin L, w k * w i *
            (inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v k) +
              inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v k) -
              (inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v i) +
                inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v i)))) =
          (∑ k : Fin L, ∑ i : Fin L, 2 * w k * w i *
              inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v k)) -
            (∑ k : Fin L, ∑ i : Fin L, 2 * w k * w i *
              inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v i)) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    have hswap :
        (∑ k : Fin L, ∑ i : Fin L, 2 * w k * w i *
            inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v i)) =
          -(∑ k : Fin L, ∑ i : Fin L, 2 * w k * w i *
            inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v k)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hneg : x i - x k = -(x k - x i) := (neg_sub (x k) (x i)).symm
      rw [hneg, cramerKernelGrad_neg, inner_neg_left]
      ring
    rw [hsplit, hswap, sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiag : (2 * w k * w k *
          inner ℝ (cramerKernelGrad d_min (x k - x k)) (unpackParticles v k) +
        2 * w k * w k *
          inner ℝ (cramerKernelGrad d_min (x k - x k)) (unpackParticles v k)) = 0 := by
      simp
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      hdiag, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h_cross_eq :
      (∑ k : Fin L, ∑ j : Fin M, w k * w_ref j *
          (inner ℝ (cramerKernelGrad d_min (x k - x_ref j)) (unpackParticles v k) +
            inner ℝ (cramerKernelGrad d_min (x k - x_ref j)) (unpackParticles v k))) =
        2 * ∑ k : Fin L, w k * ∑ j : Fin M, w_ref j *
          inner ℝ (cramerKernelGrad d_min (x k - x_ref j)) (unpackParticles v k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h_mean_eq :
      (∑ i : Fin L, w i *
          (inner ℝ ((∑ a : Fin L, w a • x a) - ∑ j : Fin M, w_ref j • x_ref j)
              (unpackParticles v i) +
            inner ℝ ((∑ a : Fin L, w a • x a) - ∑ j : Fin M, w_ref j • x_ref j)
              (unpackParticles v i))) =
        ∑ k : Fin L, 2 * w k *
          inner ℝ ((∑ a : Fin L, w a • x a) - ∑ j : Fin M, w_ref j • x_ref j)
            (unpackParticles v k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h_lhs_simp :
      (0 : ℝ) - (∑ k : Fin L, ∑ j : Fin M, w k * w_ref j *
          (inner ℝ (cramerKernelGrad d_min (x k - x_ref j)) (unpackParticles v k) +
            inner ℝ (cramerKernelGrad d_min (x k - x_ref j)) (unpackParticles v k)) +
        ∑ k : Fin L, ∑ j : Fin M, w k * w_ref j *
          (inner ℝ (cramerKernelGrad d_min (x k - x_ref j)) (unpackParticles v k) +
            inner ℝ (cramerKernelGrad d_min (x k - x_ref j)) (unpackParticles v k))) +
        (∑ k : Fin L, ∑ i : Fin L, w k * w i *
            (inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v k) +
              inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v k) -
              (inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v i) +
                inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v i)))) +
        K * (∑ i : Fin L, w i *
            inner ℝ ((∑ a : Fin L, w a • x a) - ∑ j : Fin M, w_ref j • x_ref j)
              (unpackParticles v i) +
          ∑ i : Fin L, w i *
            inner ℝ ((∑ a : Fin L, w a • x a) - ∑ j : Fin M, w_ref j • x_ref j)
              (unpackParticles v i)) =
      ∑ k : Fin L,
        ((4 * w k) *
            ((∑ i ∈ Finset.univ.erase k, w i *
                inner ℝ (cramerKernelGrad d_min (x k - x i)) (unpackParticles v k)) -
              ∑ j : Fin M, w_ref j *
                inner ℝ (cramerKernelGrad d_min (x k - x_ref j)) (unpackParticles v k)) +
          (2 * K * w k) *
            inner ℝ ((∑ i : Fin L, w i • x i) - ∑ j : Fin M, w_ref j • x_ref j)
              (unpackParticles v k)) := by
    rw [zero_sub, h_cross_eq, h_self_symm]
    have hmean2 : (∑ i : Fin L, w i *
            inner ℝ ((∑ a : Fin L, w a • x a) - ∑ j : Fin M, w_ref j • x_ref j)
              (unpackParticles v i) +
          ∑ i : Fin L, w i *
            inner ℝ ((∑ a : Fin L, w a • x a) - ∑ j : Fin M, w_ref j • x_ref j)
              (unpackParticles v i)) =
        ∑ k : Fin L, 2 * w k *
          inner ℝ ((∑ a : Fin L, w a • x a) - ∑ j : Fin M, w_ref j • x_ref j)
            (unpackParticles v k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hK_mean :
        K * (∑ i : Fin L, w i *
              inner ℝ ((∑ a : Fin L, w a • x a) - ∑ j : Fin M, w_ref j • x_ref j)
                (unpackParticles v i) +
            ∑ i : Fin L, w i *
              inner ℝ ((∑ a : Fin L, w a • x a) - ∑ j : Fin M, w_ref j • x_ref j)
                (unpackParticles v i)) =
          ∑ k : Fin L, 2 * K * w k *
            inner ℝ ((∑ a : Fin L, w a • x a) - ∑ j : Fin M, w_ref j • x_ref j)
              (unpackParticles v k) := by
      rw [hmean2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hneg_cross : -(2 * ∑ k : Fin L, w k * ∑ j : Fin M, w_ref j *
            inner ℝ (cramerKernelGrad d_min (x k - x_ref j)) (unpackParticles v k) +
          2 * ∑ k : Fin L, w k * ∑ j : Fin M, w_ref j *
            inner ℝ (cramerKernelGrad d_min (x k - x_ref j)) (unpackParticles v k)) =
        -(∑ k : Fin L, 4 * w k * ∑ j : Fin M, w_ref j *
          inner ℝ (cramerKernelGrad d_min (x k - x_ref j)) (unpackParticles v k)) := by
      rw [← two_mul, ← mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hK_mean, hneg_cross, neg_add_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  dsimp only [x] at h_lhs_simp ⊢
  simp only [inner_sub_left, sum_inner, real_inner_smul_left] at h_lhs_simp
  have h_mean_term :
      (∑ i : Fin L,
          (∑ j : Fin L, w i * (w j * inner ℝ (unpackParticles η j) (unpackParticles v i)) -
            ∑ j : Fin M, w i * (w_ref j * inner ℝ (x_ref j) (unpackParticles v i)))) =
        ∑ i : Fin L,
          w i * (∑ j : Fin L, w j * inner ℝ (unpackParticles η j) (unpackParticles v i) -
            ∑ j : Fin M, w_ref j * inner ℝ (x_ref j) (unpackParticles v i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  rw [h_mean_term]
  exact h_lhs_simp

private lemma hasFDerivAt_cramerGradBlock_prod {N L : ℕ} {K d_min : ℝ} (hd : d_min ≠ 0)
    (x_tilde : Fin L → EuclideanSpace ℝ (Fin N)) (w : Fin L → ℝ)
    {tildeW : ℝ → Fin L → ℝ} {tildeW' : Fin L → ℝ} {γ : ℝ}
    (htildeW : ∀ i, HasDerivAt (fun t => tildeW t i) (tildeW' i) γ)
    (η : EuclideanSpace ℝ (Fin L × Fin N)) (k : Fin L) :
    let x := unpackParticles η
    let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin L × Fin N)) ℝ
    let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin L × Fin N)) ℝ
    let Hk : (EuclideanSpace ℝ (Fin L × Fin N) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      ((4 * w k) •
        ((∑ i ∈ Finset.univ.erase k, w i •
            (LinearMap.toContinuousLinearMap
                (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x i)))).comp
              ((unpackParticlesL k - unpackParticlesL i).comp fstL)) -
          (∑ j : Fin L, tildeW γ j •
            (LinearMap.toContinuousLinearMap
                (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x_tilde j)))).comp
              ((unpackParticlesL k).comp fstL))) +
        (2 * K * w k) • (∑ i : Fin L, w i • ((unpackParticlesL i).comp fstL))) -
      ((4 * w k) • ∑ j : Fin L,
          ((tildeW' j • sndL).smulRight (cramerKernelGrad d_min (x k - x_tilde j))) +
        (2 * K * w k) • ∑ j : Fin L, ((tildeW' j • sndL).smulRight (x_tilde j)))
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin L × Fin N) × ℝ =>
        cramerGradBlock K d_min (tildeW p.2) x_tilde w (unpackParticles p.1) k)
      Hk (η, γ) := by
  intro x fstL sndL Hk
  have h1 : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin L × Fin N) × ℝ =>
        ∑ i ∈ Finset.univ.erase k,
          w i • cramerKernelGrad d_min (unpackParticles p.1 k - unpackParticles p.1 i))
      (∑ i ∈ Finset.univ.erase k, w i •
        (LinearMap.toContinuousLinearMap
            (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x i)))).comp
          ((unpackParticlesL k - unpackParticlesL i).comp fstL))
      (η, γ) := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have hk := hasFDerivAt_cramerKernelGrad hd (x k - x i)
    have hsub : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin L × Fin N) × ℝ =>
          unpackParticles p.1 k - unpackParticles p.1 i)
        ((unpackParticlesL k - unpackParticlesL i).comp fstL) (η, γ) :=
      ((unpackParticlesL k).comp fstL).hasFDerivAt.sub
        ((unpackParticlesL i).comp fstL).hasFDerivAt
    exact (hk.comp (η, γ) hsub).const_smul (w i)
  have h2 : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin L × Fin N) × ℝ =>
        ∑ j : Fin L, tildeW p.2 j • cramerKernelGrad d_min (unpackParticles p.1 k - x_tilde j))
      ((∑ j : Fin L, tildeW γ j •
          (LinearMap.toContinuousLinearMap
              (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x_tilde j)))).comp
            ((unpackParticlesL k).comp fstL)) +
        ∑ j : Fin L, ((tildeW' j • sndL).smulRight (cramerKernelGrad d_min (x k - x_tilde j))))
      (η, γ) := by
    have hs : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin L × Fin N) × ℝ =>
          ∑ j : Fin L, tildeW p.2 j • cramerKernelGrad d_min (unpackParticles p.1 k - x_tilde j))
        (∑ j : Fin L,
          ((tildeW γ j •
              (LinearMap.toContinuousLinearMap
                  (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x_tilde j)))).comp
                ((unpackParticlesL k).comp fstL)) +
            (tildeW' j • sndL).smulRight (cramerKernelGrad d_min (x k - x_tilde j))))
        (η, γ) := by
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have hwj : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin L × Fin N) × ℝ => tildeW p.2 j)
          (tildeW' j • sndL) (η, γ) := by
        have hcomp := (htildeW j).hasFDerivAt.comp (η, γ) sndL.hasFDerivAt
        refine hcomp.congr_fderiv ?_
        refine ContinuousLinearMap.ext fun ⟨v, s⟩ => ?_
        simp [sndL]
        ring
      have hsub : HasFDerivAt
          (fun p : EuclideanSpace ℝ (Fin L × Fin N) × ℝ => unpackParticles p.1 k - x_tilde j)
          ((unpackParticlesL k).comp fstL) (η, γ) :=
        ((unpackParticlesL k).comp fstL).hasFDerivAt.sub_const (x_tilde j)
      have hgj_raw := (hasFDerivAt_cramerKernelGrad hd (x k - x_tilde j)).comp (η, γ) hsub
      exact (hwj.smul hgj_raw).congr_fderiv rfl
    rwa [Finset.sum_add_distrib] at hs
  have hmean1 : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin L × Fin N) × ℝ => ∑ i : Fin L, w i • unpackParticles p.1 i)
      (∑ i : Fin L, w i • ((unpackParticlesL i).comp fstL)) (η, γ) :=
    HasFDerivAt.fun_sum fun i _ => ((unpackParticlesL i).comp fstL).hasFDerivAt.const_smul (w i)
  have hmean2 : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin L × Fin N) × ℝ => ∑ j : Fin L, tildeW p.2 j • x_tilde j)
      (∑ j : Fin L, ((tildeW' j • sndL).smulRight (x_tilde j))) (η, γ) := by
    refine HasFDerivAt.fun_sum fun j _ => ?_
    have hwj : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin L × Fin N) × ℝ => tildeW p.2 j)
        (tildeW' j • sndL) (η, γ) := by
      have hcomp := (htildeW j).hasFDerivAt.comp (η, γ) sndL.hasFDerivAt
      refine hcomp.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨v, s⟩ => ?_
      simp [sndL]
      ring
    exact hwj.smul_const (x_tilde j)
  have hall :=
    ((h1.sub h2).const_smul (4 * w k)).add ((hmean1.sub hmean2).const_smul (2 * K * w k))
  refine (hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by
    simp only [cramerGradBlock_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply])).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨v, s⟩ => ?_
  ext a
  simp only [Hk, sub_apply, add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap', fstL, sndL,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  ring

private lemma hessRow_coord_eq {N L : ℕ} (K d_min : ℝ)
    (w_ref : Fin L → ℝ) (x_tilde : Fin L → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x v : Fin L → EuclideanSpace ℝ (Fin N))
    (k : Fin L) (a : Fin N) :
    (∑ l : Fin L,
        (Matrix.toEuclideanLin (cramerHessBlock K d_min w_ref x_tilde w x k l) (v l)).ofLp a) =
      (4 * w k) * ((∑ i ∈ Finset.univ.erase k, w i *
          (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x i)) (v k - v i)).ofLp a) -
        ∑ j : Fin L, w_ref j *
          (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x_tilde j)) (v k)).ofLp a) +
      (2 * K * w k) * ∑ i : Fin L, w i * (v i).ofLp a := by
  have hone : ∀ u : EuclideanSpace ℝ (Fin N),
      (Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℝ) u).ofLp a = u.ofLp a := by
    intro u; simp [Matrix.toEuclideanLin]
  have hoff : (∑ l ∈ Finset.univ.erase k,
        (Matrix.toEuclideanLin (cramerHessBlock K d_min w_ref x_tilde w x k l) (v l)).ofLp a) =
      ∑ l ∈ Finset.univ.erase k,
        (2 * K * w k * w l * (v l).ofLp a -
          4 * w k * w l *
            (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x l)) (v l)).ofLp a) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hkl : k ≠ l := (Finset.ne_of_mem_erase hl).symm
    rw [cramerHessBlock_of_ne K d_min w_ref x_tilde w x hkl, cramerHessOffDiagBlock_def]
    simp only [map_sub, map_smul, two_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, hone, smul_eq_mul]
    ring
  have hlin_sub : (∑ i ∈ Finset.univ.erase k, w i *
        (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x i)) (v k - v i)).ofLp a) =
      (∑ i ∈ Finset.univ.erase k, w i *
        (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x i)) (v k)).ofLp a) -
      ∑ i ∈ Finset.univ.erase k, w i *
        (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x i)) (v i)).ofLp a := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, PiLp.sub_apply]
    ring
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), cramerHessBlock_self,
    cramerHessDiagBlock_def, hoff, hlin_sub]
  simp only [map_add, map_sub, map_smul, map_sum, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply, hone, smul_eq_mul]
  rw [← Finset.add_sum_erase Finset.univ (fun i => w i * (v i).ofLp a) (Finset.mem_univ k)]
  simp only [mul_add, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  ring

/-- Joint `(η, γ)` Fréchet derivative of the stacked Cramér gradient `G(η, γ)` along evolving
reference weights `tildeW`: `DG(v, s) = H(η, γ) v + s • J(η, γ)` (`NewtonFlow.tex`,
Eqs. (88)–(120); `DistanceMeasure.tex`, §5.2). -/
theorem hasFDerivAt_cramerGrad_packed_prod {N L : ℕ} {K d_min : ℝ} (hd : d_min ≠ 0)
    (x_tilde : Fin L → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ)
    {tildeW : ℝ → Fin L → ℝ} {tildeW' : Fin L → ℝ} {γ : ℝ}
    (htildeW : ∀ i, HasDerivAt (fun t => tildeW t i) (tildeW' i) γ)
    (η : EuclideanSpace ℝ (Fin L × Fin N)) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin L × Fin N) × ℝ =>
        packParticles (cramerGradBlock K d_min (tildeW p.2) x_tilde w (unpackParticles p.1)))
      ((Matrix.toEuclideanLin (cramerHessMatrix K d_min (tildeW γ) x_tilde w
          (unpackParticles η))).toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin L × Fin N)) ℝ) +
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin L × Fin N)) ℝ).smulRight
          (packParticles (iterFlowJBlock K d_min x_tilde w (unpackParticles η) tildeW')))
      (η, γ) := by
  let x : Fin L → EuclideanSpace ℝ (Fin N) := unpackParticles η
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin L × Fin N)) ℝ
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin L × Fin N)) ℝ
  let Hspace : Fin L → (EuclideanSpace ℝ (Fin L × Fin N) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    fun k =>
      ((4 * w k) •
        ((∑ i ∈ Finset.univ.erase k, w i •
            (LinearMap.toContinuousLinearMap
                (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x i)))).comp
              ((unpackParticlesL k - unpackParticlesL i).comp fstL)) -
          (∑ j : Fin L, tildeW γ j •
            (LinearMap.toContinuousLinearMap
                (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x_tilde j)))).comp
              ((unpackParticlesL k).comp fstL))) +
        (2 * K * w k) • (∑ i : Fin L, w i • ((unpackParticlesL i).comp fstL))) -
      ((4 * w k) • ∑ j : Fin L,
          ((tildeW' j • sndL).smulRight (cramerKernelGrad d_min (x k - x_tilde j))) +
        (2 * K * w k) • ∑ j : Fin L, ((tildeW' j • sndL).smulRight (x_tilde j)))
  have hpacked : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin L × Fin N) × ℝ =>
        packParticles (cramerGradBlock K d_min (tildeW p.2) x_tilde w (unpackParticles p.1)))
      (∑ k : Fin L, (singleParticleL k).comp (Hspace k)) (η, γ) := by
    have hs : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin L × Fin N) × ℝ =>
          ∑ k : Fin L, singleParticleL k
            (cramerGradBlock K d_min (tildeW p.2) x_tilde w (unpackParticles p.1) k))
        (∑ k : Fin L, (singleParticleL k).comp (Hspace k)) (η, γ) :=
      HasFDerivAt.fun_sum fun k _ =>
        (singleParticleL k).hasFDerivAt.comp (η, γ)
          (hasFDerivAt_cramerGradBlock_prod hd x_tilde w htildeW η k)
    exact hs.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => packParticles_eq_sum_singleParticleL _)
  refine hpacked.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨v, s⟩ => ?_
  ext ⟨k, a⟩
  have hmat := congrArg (fun z : EuclideanSpace ℝ (Fin L × Fin N) => z (k, a))
    (toEuclideanLin_cramerHessMatrix_packParticles K d_min (tildeW γ) x_tilde w (unpackParticles η)
      (unpackParticles v))
  simp only [packParticles_apply, packParticles_unpackParticles] at hmat
  simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', singleParticleL,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply,
    PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · dsimp only [Hspace, fstL, sndL, x]
    rw [hmat, packParticles_apply, iterFlowJBlock_def]
    simp only [↓reduceIte, sub_apply, add_apply, smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', unpackParticlesL_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    rw [hessRow_coord_eq K d_min (tildeW γ) x_tilde w (unpackParticles η) (unpackParticles v) k a]
    have hs_sum :
        (4 * w k) * ∑ j : Fin L,
            tildeW' j * s * (cramerKernelGrad d_min (unpackParticles η k - x_tilde j)).ofLp a +
          (2 * K * w k) * ∑ j : Fin L, tildeW' j * s * (x_tilde j).ofLp a =
        s * (w k * ∑ j : Fin L,
          (4 * tildeW' j * (cramerKernelGrad d_min (unpackParticles η k - x_tilde j)).ofLp a +
            2 * K * tildeW' j * (x_tilde j).ofLp a)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hs_rhs :
        (w k * K * ∑ j : Fin L, s * tildeW' j * (x_tilde j).ofLp a) * 2 +
          (w k * ∑ j : Fin L,
            tildeW' j * s * (cramerKernelGrad d_min (unpackParticles η k - x_tilde j)).ofLp a) * 4 =
        s * (w k * ∑ j : Fin L,
          (4 * tildeW' j * (cramerKernelGrad d_min (unpackParticles η k - x_tilde j)).ofLp a +
            2 * K * tildeW' j * (x_tilde j).ofLp a)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hs_lhs :
        s * (w k * ∑ j : Fin L,
            (4 * tildeW' j * (cramerKernelGrad d_min (unpackParticles η k - x_tilde j)).ofLp a +
              2 * K * tildeW' j * (x_tilde j).ofLp a)) =
          w k * s * ∑ j : Fin L,
            (K * tildeW' j * (x_tilde j).ofLp a * 2 +
              tildeW' j *
                (cramerKernelGrad d_min (unpackParticles η k - x_tilde j)).ofLp a * 4) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith [hs_sum, hs_rhs, hs_lhs]
  · intro l _ hlk; simp [hlk.symm]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- End-to-end derivation of the iterative particle flow ODE (`IsIterativeParticleFlowODE`) from
local minimization of the generalized Cramér-von Mises distance `generalizedCramerDist` along a
differentiable particle path `x(t)` (`NewtonFlow.tex`, §4.2; `DistanceMeasure.tex`, §5.2;
`Appendix.tex`, A.2–A.3). -/
theorem iterativeParticleFlowODE_of_isLocalMin {N L : ℕ} {K d_min : ℝ} (hd : d_min ≠ 0)
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x_tilde : Fin L → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ)
    {x x' : ℝ → Fin L → EuclideanSpace ℝ (Fin N)}
    {f_L_prog' : Fin L → ℝ} {γ : ℝ}
    (hx : ∀ k, HasDerivAt (fun t => x t k) (x' γ k) γ)
    (hf : ∀ i, HasDerivAt (f_L_prog (x_tilde i)) (f_L_prog' i) γ)
    (hF : totalLikelihood f_L_prog x_tilde γ ≠ 0)
    (hmin : ∀ᶠ t in nhds γ,
      IsLocalMin (fun y => generalizedCramerDist K d_min (flowRefWeight f_L_prog x_tilde t)
        x_tilde w (unpackParticles y)) (packParticles (x t))) :
    IsIterativeParticleFlowODE K d_min f_L_prog x_tilde w x x'
      (fun i =>
        (f_L_prog' i * totalLikelihood f_L_prog x_tilde γ -
            f_L_prog (x_tilde i) γ * ∑ j : Fin L, f_L_prog' j) /
          totalLikelihood f_L_prog x_tilde γ ^ 2)
      γ := by
  let η : ℝ → EuclideanSpace ℝ (Fin L × Fin N) := fun t => packParticles (x t)
  let η' : EuclideanSpace ℝ (Fin L × Fin N) := packParticles (x' γ)
  have hη : HasDerivAt η η' γ := by
    have hs : HasDerivAt (fun t => ∑ k : Fin L, singleParticleL k (x t k))
        (∑ k : Fin L, singleParticleL k (x' γ k)) γ :=
      HasDerivAt.fun_sum fun k _ => (singleParticleL k).hasFDerivAt.comp_hasDerivAt γ (hx k)
    refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
      packParticles_eq_sum_singleParticleL (x t))).congr_deriv ?_
    exact (packParticles_eq_sum_singleParticleL (x' γ)).symm
  let tildeW' : Fin L → ℝ := fun i =>
    (f_L_prog' i * totalLikelihood f_L_prog x_tilde γ -
        f_L_prog (x_tilde i) γ * ∑ j : Fin L, f_L_prog' j) /
      totalLikelihood f_L_prog x_tilde γ ^ 2
  have htildeW : ∀ i, HasDerivAt (fun t => flowRefWeight f_L_prog x_tilde t i) (tildeW' i) γ :=
    hasDerivAt_flowRefWeight hf hF
  have hDist : ∀ᶠ t in nhds γ,
      HasGradientAt
        (fun y => generalizedCramerDist K d_min (flowRefWeight f_L_prog x_tilde t) x_tilde w
          (unpackParticles y))
        (packParticles (cramerGradBlock K d_min (flowRefWeight f_L_prog x_tilde t) x_tilde w
          (unpackParticles (η t))))
        (η t) :=
    Filter.Eventually.of_forall fun t =>
      hasGradientAt_generalizedCramerDist_packed hd (flowRefWeight f_L_prog x_tilde t)
        x_tilde w (η t)
  have hG := hasFDerivAt_cramerGrad_packed_prod (K := K) hd x_tilde w htildeW (η γ)
  have hode := implicit_newton_flow_of_isLocalMin
    (Dist := fun p => generalizedCramerDist K d_min (flowRefWeight f_L_prog x_tilde p.2)
      x_tilde w (unpackParticles p.1))
    (G := fun p => packParticles (cramerGradBlock K d_min (flowRefWeight f_L_prog x_tilde p.2)
      x_tilde w (unpackParticles p.1)))
    hη hDist hmin hG
    (H := (Matrix.toEuclideanLin
      (cramerHessMatrix K d_min (flowRefWeight f_L_prog x_tilde γ) x_tilde w
        (unpackParticles (η γ)))).toContinuousLinearMap)
    (J := packParticles (iterFlowJBlock K d_min x_tilde w (unpackParticles (η γ)) tildeW'))
    (fun v s => by
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd'])
  dsimp only [η, η'] at hode
  have hx_eq : unpackParticles (packParticles (x γ)) = x γ := by
    funext k
    exact unpackParticles_packParticles (x γ) k
  rw [hx_eq] at hode
  exact (isIterativeParticleFlowODE_iff_matrix K d_min f_L_prog x_tilde w x x' tildeW' γ).mpr hode

end

end Papers.arxiv_2509_00182

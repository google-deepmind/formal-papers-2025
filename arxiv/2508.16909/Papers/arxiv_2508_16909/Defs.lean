module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifan Kang, Bingsong Long, Hairong Yuan,
   "Hypersonic similarity law for steady compressible Euler flows past slender bodies within the
   framework of Radon measure solutions", arXiv:2508.16909, https://arxiv.org/abs/2508.16909.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2508_16909.CurveMeasures

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Test-Function Partial Derivatives and Weak Radon-Measure-Solution Predicates

Planar and meridional partial derivatives of compactly supported $C^1$ test functions together with
the linear-relaxation, Radon–Nikodym nonlinear-constraint, equation-of-state, and weak polytropic
entropy predicates defining Radon measure solutions for two-dimensional curved wedges and
three-dimensional axisymmetric cones under standard Lean axioms.

## Main declarations

* Test-function derivatives: `partialX`, `partialY`, `partialR`, `continuous_partialX`,
  `continuous_partialY`, `hasCompactSupport_partialX`, `hasCompactSupport_partialY`.
* Wedge solution predicates: `FluxMeasuresOn`, `EulerFluxConstraints`, `HSDFluxConstraints`,
  `IsWedgeEulerRadonSolutionWith`, `IsWedgeEulerRadonSolution`, `IsWedgeHSDRadonSolutionWith`,
  `IsWedgeHSDRadonSolution`.
* Axisymmetric cone solution predicates: `IsConeEulerAxisymRadonCore`,
  `IsConeEulerAxisymRadonSolutionWith`, `IsConeEulerAxisymRadonSolution`,
  `IsConeEulerAxisymRadonSolutionPrintedWith`, `IsConeHSDAxisymRadonCore`,
  `IsConeHSDAxisymRadonSolutionWith`, `IsConeHSDAxisymRadonSolution`,
  `IsConeHSDAxisymRadonSolutionPrintedWith`.

## Source correspondence

Corresponds to `arXiv:2508.16909v2` (`Main-v6.tex`):
- Sections 3.1–3.2 (`Main-v6.tex:440–497, 688–734`): `\label{df:2.2}`, `\label{df:2.4}`.
- Sections 4.3–4.4 (`Main-v6.tex:1175–1217, 1433–1465`): axisymmetric cylindrical solution
  definitions (`\label{3.25}`–`\label{3.28}`, `\label{3.46}`–`\label{3.49}`).

## Formalization Notes

- **Hoop-stress reference measure in Sections 4.3–4.4 (`arXiv:2508.16909v2`,
  `Main-v6.tex:1214, 1462`)**: The axisymmetric radial momentum equations pair $\wp'$ against
  $\phi$ without a radial factor $r$, requiring $\mathrm{d}\wp' / \mathrm{d}\mathcal{L}^2
  = p = \mathrm{d}\wp / \mathrm{d}\mathcal{L}_{as}^2$ rather than $\mathrm{d}\wp' /
  \mathrm{d}\mathcal{L}_{as}^2 = p$. Both the repaired predicates (`...SolutionWith`) and
  the printed predicates (`...SolutionPrintedWith`) are exported.
- **Boundary influx typo in `\label{3.46}` (`arXiv:2508.16909v2`, `Main-v6.tex:1440`)**: The
  oncoming pressure coefficient in the scaled axisymmetric momentum equation is printed as
  $\bar{p}_0$ in place of $\bar{p}_\infty = 1 / (\gamma K^2)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_16909

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 4. Partial derivatives and weak Radon-measure-solution predicates -/

/-- First partial derivative $\partial_x \varphi(x, y)$ of a planar test function. -/
def partialX (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x ↦ φ (x, p.2)) p.1
/-- Second partial derivative $\partial_y \varphi(x, y)$ of a planar test function. -/
def partialY (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun y ↦ φ (p.1, y)) p.2
/-- One-sided radial partial derivative $\partial_r \varphi(x, r)$ on $\mathbb{R}^2_+$. -/
def partialR (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := derivWithin (fun r ↦ φ (p.1, r)) (Ici 0) p.2

section PartialDerivAPI
theorem partialX_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX φ p = deriv (fun x ↦ φ (x, p.2)) p.1 := rfl
theorem partialY_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY φ p = deriv (fun y ↦ φ (p.1, y)) p.2 := rfl
theorem partialR_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialR φ p = derivWithin (fun r ↦ φ (p.1, r)) (Ici 0) p.2 := rfl
/-- On a $C^1(\mathbb{R}^2)$ test function, `partialX φ p = fderiv ℝ φ p (1, 0)`. -/
theorem partialX_eq_fderiv {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    partialX φ p = fderiv ℝ φ p (1, 0) :=
  HasDerivAt.deriv <| (hφ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
    (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))
/-- On a $C^1(\mathbb{R}^2)$ test function, `partialY φ p = fderiv ℝ φ p (0, 1)`. -/
theorem partialY_eq_fderiv {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    partialY φ p = fderiv ℝ φ p (0, 1) :=
  HasDerivAt.deriv <| (hφ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
/-- On $C^1(\mathbb{R}^2)$ test functions, `partialX φ` is continuous. -/
theorem continuous_partialX {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (partialX φ) := by
  rw [show partialX φ = fun p ↦ fderiv ℝ φ p (1, 0) from funext (partialX_eq_fderiv hφ)]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
/-- On $C^1(\mathbb{R}^2)$ test functions, `partialY φ` is continuous. -/
theorem continuous_partialY {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (partialY φ) := by
  rw [show partialY φ = fun p ↦ fderiv ℝ φ p (0, 1) from funext (partialY_eq_fderiv hφ)]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
/-- `partialX φ` has compact support whenever `φ` is $C^1(\mathbb{R}^2)$ with compact support. -/
theorem hasCompactSupport_partialX {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) : HasCompactSupport (partialX φ) := by
  rw [show partialX φ = fun p ↦ fderiv ℝ φ p (1, 0) from funext (partialX_eq_fderiv hφ)]
  exact hφc.fderiv_apply ℝ (1, 0)
/-- `partialY φ` has compact support whenever `φ` is $C^1(\mathbb{R}^2)$ with compact support. -/
theorem hasCompactSupport_partialY {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) : HasCompactSupport (partialY φ) := by
  rw [show partialY φ = fun p ↦ fderiv ℝ φ p (0, 1) from funext (partialY_eq_fderiv hφ)]
  exact hφc.fderiv_apply ℝ (0, 1)
/-- At any interior point $r > 0$, `partialR φ (x, r) = partialY φ (x, r)`. -/
theorem partialR_eq_partialY_of_pos (φ : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    partialR φ p = partialY φ p := derivWithin_of_mem_nhds (Ici_mem_nhds hp)
/-- On a globally $C^1(\mathbb{R}^2)$ test function, `partialR φ p = partialY φ p` on
$\mathbb{R}^2_+$. -/
theorem partialR_eq_partialY_of_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {p : ℝ × ℝ}
    (hp : 0 ≤ p.2) : partialR φ p = partialY φ p :=
  (((hφ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).differentiableAt
      |>.hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici (0 : ℝ) p.2 hp)
end PartialDerivAPI

/-- Support and absolute-continuity package shared by all 8 flux signed measures `(m0..3, n0..3)`
on a closed domain `S` with respect to mass measure `varrho`. -/
def FluxMeasuresOn (S : Set (ℝ × ℝ)) (varrho : Measure (ℝ × ℝ))
    (m0 m1 m2 m3 n0 n1 n2 n3 : LocallyFiniteSignedMeasure (ℝ × ℝ)) : Prop :=
  m0.totalVariation Sᶜ = 0 ∧ m1.totalVariation Sᶜ = 0 ∧
  m2.totalVariation Sᶜ = 0 ∧ m3.totalVariation Sᶜ = 0 ∧
  n0.totalVariation Sᶜ = 0 ∧ n1.totalVariation Sᶜ = 0 ∧
  n2.totalVariation Sᶜ = 0 ∧ n3.totalVariation Sᶜ = 0 ∧
  m0.AbsolutelyContinuous varrho ∧ m1.AbsolutelyContinuous varrho ∧
  m2.AbsolutelyContinuous varrho ∧ m3.AbsolutelyContinuous varrho ∧
  n0.AbsolutelyContinuous varrho ∧ n1.AbsolutelyContinuous varrho ∧
  n2.AbsolutelyContinuous varrho ∧ n3.AbsolutelyContinuous varrho

/-- Shared Radon–Nikodym nonlinear flux constraints for 2D/axisymmetric Euler systems. -/
def EulerFluxConstraints (varrho : Measure (ℝ × ℝ))
    (m0 m1 m2 m3 n0 n1 n2 n3 : LocallyFiniteSignedMeasure (ℝ × ℝ)) (u v E : ℝ × ℝ → ℝ) : Prop :=
  u =ᵐ[varrho] m0.rnDeriv varrho ∧ v =ᵐ[varrho] n0.rnDeriv varrho ∧
  (fun p ↦ u p * u p) =ᵐ[varrho] m1.rnDeriv varrho ∧
  (fun p ↦ u p * v p) =ᵐ[varrho] n1.rnDeriv varrho ∧
  (fun p ↦ u p * v p) =ᵐ[varrho] m2.rnDeriv varrho ∧
  (fun p ↦ v p * v p) =ᵐ[varrho] n2.rnDeriv varrho ∧
  (fun p ↦ E p * u p) =ᵐ[varrho] m3.rnDeriv varrho ∧
  (fun p ↦ E p * v p) =ᵐ[varrho] n3.rnDeriv varrho

/-- Shared Radon–Nikodym nonlinear flux constraints for 2D/axisymmetric HSD systems. -/
def HSDFluxConstraints (varrho : Measure (ℝ × ℝ))
    (m1 m2 m3 n0 n1 n2 n3 : LocallyFiniteSignedMeasure (ℝ × ℝ)) (u v E : ℝ × ℝ → ℝ) : Prop :=
  u =ᵐ[varrho] m1.rnDeriv varrho ∧ v =ᵐ[varrho] n0.rnDeriv varrho ∧
  v =ᵐ[varrho] m2.rnDeriv varrho ∧ (fun p ↦ u p * v p) =ᵐ[varrho] n1.rnDeriv varrho ∧
  (fun p ↦ v p * v p) =ᵐ[varrho] n2.rnDeriv varrho ∧ E =ᵐ[varrho] m3.rnDeriv varrho ∧
  (fun p ↦ E p * v p) =ᵐ[varrho] n3.rnDeriv varrho

/-- Weak Radon-measure-solution predicate for the 2D steady compressible Euler wedge problem,
exposing the pressure measure, flux measures, and wall-pressure weight. -/
def IsWedgeEulerRadonSolutionWith (γ K τ ρ_inf u_inf : ℝ) (b : ℝ → ℝ)
    (hb : ContDiffOn ℝ 1 b (Ici 0)) (varrho wp_meas : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts wp_meas]
    (m0 m1 m2 m3 n0 n1 n2 n3 : LocallyFiniteSignedMeasure (ℝ × ℝ))
    (w_p : ℝ → ℝ) (hw_p : LocallyIntegrableOn w_p (Ici 0) volume)
    (u v E : ℝ × ℝ → ℝ) : Prop :=
  IsFiniteMeasureOnCompacts varrho ∧
  varrho (closure (wedgeDomain τ b))ᶜ = 0 ∧ wp_meas (closure (wedgeDomain τ b))ᶜ = 0 ∧
  FluxMeasuresOn (closure (wedgeDomain τ b)) varrho m0 m1 m2 m3 n0 n1 n2 n3 ∧
  (∀ x ≥ 0, 0 ≤ w_p x) ∧
  (∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
    m0.integral (partialX φ) + n0.integral (partialY φ) +
      ∫ y in Ici (0 : ℝ), ρ_inf * u_inf * φ (0, y) = 0 ∧
    (m1 + LocallyFiniteSignedMeasure.ofMeasure wp_meas).integral (partialX φ) +
      n1.integral (partialY φ) +
      (weightedGraphDirac (fun x ↦ τ * b x) (fun x ↦ w_p x * (wedgeNormal τ b x).1)
        (contDiffOn_const_mul_Ici hb τ)
        (locallyIntegrableOn_mul_continuousOn_Ici hw_p
          (continuousOn_wedgeNormal_fst hb τ))).integral φ +
      ∫ y in Ici (0 : ℝ),
        (ρ_inf * u_inf ^ 2 + oncomingPressure γ K τ ρ_inf u_inf) * φ (0, y) = 0 ∧
    m2.integral (partialX φ) +
      (n2 + LocallyFiniteSignedMeasure.ofMeasure wp_meas).integral (partialY φ) +
      (weightedGraphDirac (fun x ↦ τ * b x) (fun x ↦ w_p x * (wedgeNormal τ b x).2)
        (contDiffOn_const_mul_Ici hb τ)
        (locallyIntegrableOn_mul_continuousOn_Ici hw_p
          (continuousOn_wedgeNormal_snd hb τ))).integral φ = 0 ∧
    m3.integral (partialX φ) + n3.integral (partialY φ) +
      ∫ y in Ici (0 : ℝ),
        ρ_inf * u_inf * oncomingEnthalpy γ K τ u_inf * φ (0, y) = 0) ∧
  wp_meas ≪ varrho ∧ EulerFluxConstraints varrho m0 m1 m2 m3 n0 n1 n2 n3 u v E ∧
  (∀ p ∉ closure (wedgeDomain τ b), u p = 0 ∧ v p = 0 ∧ E p = 0) ∧
  (∀ (A : Set (ℝ × ℝ)), MeasurableSet A →
    varrho.restrict A ≪ volume.restrict A → wp_meas.restrict A ≪ volume.restrict A →
    (∀ᵐ p ∂(volume.restrict A),
      (wp_meas.rnDeriv volume p).toReal =
        eulerPressure2D γ (varrho.rnDeriv volume p).toReal (u p) (v p) (E p)) ∧
    (∀ (U : Set (ℝ × ℝ)), IsOpen U → U ⊆ A →
      (∀ᵐ p ∂(volume.restrict U),
        0 < (varrho.rnDeriv volume p).toReal ∧ 0 < (wp_meas.rnDeriv volume p).toReal) →
      ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ p, 0 ≤ φ p) →
        tsupport φ ⊆ U →
        ∫ p in U, (varrho.rnDeriv volume p).toReal *
          Real.log ((wp_meas.rnDeriv volume p).toReal / (varrho.rnDeriv volume p).toReal ^ γ) *
          (u p * partialX φ p + v p * partialY φ p) ≤ 0))

/-- Existential weak Radon-measure-solution predicate for the 2D steady Euler wedge problem. -/
def IsWedgeEulerRadonSolution (γ K τ ρ_inf u_inf : ℝ) (b : ℝ → ℝ)
    (hb : ContDiffOn ℝ 1 b (Ici 0)) (varrho : Measure (ℝ × ℝ)) (u v E : ℝ × ℝ → ℝ) : Prop :=
  ∃ (wp_meas : Measure (ℝ × ℝ)) (_ : IsFiniteMeasureOnCompacts wp_meas)
    (m0 m1 m2 m3 n0 n1 n2 n3 : LocallyFiniteSignedMeasure (ℝ × ℝ))
    (w_p : ℝ → ℝ) (hw_p : LocallyIntegrableOn w_p (Ici 0) volume),
    IsWedgeEulerRadonSolutionWith γ K τ ρ_inf u_inf b hb varrho wp_meas
      m0 m1 m2 m3 n0 n1 n2 n3 w_p hw_p u v E

/-- Weak Radon-measure-solution predicate for the 2D HSD wedge problem, exposing the pressure
measure, flux measures, and wall-pressure weight. -/
def IsWedgeHSDRadonSolutionWith (γ K : ℝ) (b : ℝ → ℝ)
    (hb : ContDiffOn ℝ 1 b (Ici 0)) (varrho wp_meas : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts varrho] [IsFiniteMeasureOnCompacts wp_meas]
    (m0 m1 m2 m3 n0 n1 n2 n3 : LocallyFiniteSignedMeasure (ℝ × ℝ))
    (w_p : ℝ → ℝ) (hw_p : LocallyIntegrableOn w_p (Ici 0) volume)
    (u v E : ℝ × ℝ → ℝ) : Prop :=
  varrho (closure (wedgeScaledDomain b))ᶜ = 0 ∧ wp_meas (closure (wedgeScaledDomain b))ᶜ = 0 ∧
  FluxMeasuresOn (closure (wedgeScaledDomain b)) varrho m0 m1 m2 m3 n0 n1 n2 n3 ∧
  m0 = LocallyFiniteSignedMeasure.ofMeasure varrho ∧ n0 = m2 ∧ (∀ x ≥ 0, 0 ≤ w_p x) ∧
  (∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
    m0.integral (partialX φ) + n0.integral (partialY φ) +
      ∫ y in Ici (0 : ℝ), φ (0, y) = 0 ∧
    (m1 + LocallyFiniteSignedMeasure.ofMeasure wp_meas).integral (partialX φ) +
      n1.integral (partialY φ) +
      (weightedGraphDirac b (fun x ↦ w_p x * (wedgeScaledNormal b x).1) hb
        (locallyIntegrableOn_mul_continuousOn_Ici hw_p
          (continuousOn_wedgeScaledNormal_fst hb))).integral φ +
      ∫ y in Ici (0 : ℝ), scaledOncomingPressure γ K * φ (0, y) = 0 ∧
    m2.integral (partialX φ) +
      (n2 + LocallyFiniteSignedMeasure.ofMeasure wp_meas).integral (partialY φ) +
      (weightedGraphDirac b (fun x ↦ w_p x * (wedgeScaledNormal b x).2) hb
        (locallyIntegrableOn_mul_continuousOn_Ici hw_p
          (continuousOn_wedgeScaledNormal_snd hb))).integral φ = 0 ∧
    m3.integral (partialX φ) + n3.integral (partialY φ) +
      ∫ y in Ici (0 : ℝ), scaledOncomingEnthalpy γ K * φ (0, y) = 0) ∧
  wp_meas ≪ varrho ∧ HSDFluxConstraints varrho m1 m2 m3 n0 n1 n2 n3 u v E ∧
  (∀ p ∉ closure (wedgeScaledDomain b), u p = 0 ∧ v p = 0 ∧ E p = 0) ∧
  (∀ (A : Set (ℝ × ℝ)), MeasurableSet A →
    varrho.restrict A ≪ volume.restrict A → wp_meas.restrict A ≪ volume.restrict A →
    (∀ᵐ p ∂(volume.restrict A),
      (wp_meas.rnDeriv volume p).toReal =
        hsdPressure2D γ (varrho.rnDeriv volume p).toReal (u p) (v p) (E p)) ∧
    (∀ (U : Set (ℝ × ℝ)), IsOpen U → U ⊆ A →
      (∀ᵐ p ∂(volume.restrict U),
        0 < (varrho.rnDeriv volume p).toReal ∧ 0 < (wp_meas.rnDeriv volume p).toReal) →
      ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ p, 0 ≤ φ p) →
        tsupport φ ⊆ U →
        ∫ p in U, (varrho.rnDeriv volume p).toReal *
          Real.log ((wp_meas.rnDeriv volume p).toReal / (varrho.rnDeriv volume p).toReal ^ γ) *
          (partialX φ p + v p * partialY φ p) ≤ 0))

/-- Existential weak Radon-measure-solution predicate for the 2D HSD wedge problem. -/
def IsWedgeHSDRadonSolution (γ K : ℝ) (b : ℝ → ℝ)
    (hb : ContDiffOn ℝ 1 b (Ici 0)) (varrho : Measure (ℝ × ℝ)) (u v E : ℝ × ℝ → ℝ) : Prop :=
  ∃ (_ : IsFiniteMeasureOnCompacts varrho)
    (wp_meas : Measure (ℝ × ℝ)) (_ : IsFiniteMeasureOnCompacts wp_meas)
    (m0 m1 m2 m3 n0 n1 n2 n3 : LocallyFiniteSignedMeasure (ℝ × ℝ))
    (w_p : ℝ → ℝ) (hw_p : LocallyIntegrableOn w_p (Ici 0) volume),
    IsWedgeHSDRadonSolutionWith γ K b hb varrho wp_meas
      m0 m1 m2 m3 n0 n1 n2 n3 w_p hw_p u v E

/-- Shared core conditions `(i)–(ii)` and support requirements for cylindrical axisymmetric Euler
Radon measure solutions past a slender cone. -/
def IsConeEulerAxisymRadonCore (γ K τ ρ_inf u_inf : ℝ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (varrho wp_meas wp_prime : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts wp_meas] [IsFiniteMeasureOnCompacts wp_prime]
    (ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 : LocallyFiniteSignedMeasure (ℝ × ℝ))
    (w_p : ℝ → ℝ) (hw_p : LocallyIntegrableOn w_p (Ici 0) volume)
    (u v E : ℝ × ℝ → ℝ) : Prop :=
  IsFiniteMeasureOnCompacts varrho ∧
  varrho (closure (coneDomainCyl τ f))ᶜ = 0 ∧ wp_meas (closure (coneDomainCyl τ f))ᶜ = 0 ∧
  wp_prime (closure (coneDomainCyl τ f))ᶜ = 0 ∧
  FluxMeasuresOn (closure (coneDomainCyl τ f)) varrho ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 ∧
  (∀ x ≥ 0, 0 ≤ w_p x) ∧
  (∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
    ma0.integral (partialX φ) + mb0.integral (partialR φ) +
      ∫ r in Ici (0 : ℝ), r * ρ_inf * u_inf * φ (0, r) = 0 ∧
    (ma1 + LocallyFiniteSignedMeasure.ofMeasure wp_meas).integral (partialX φ) +
      mb1.integral (partialR φ) +
      (weightedCircularGraphDirac (fun x ↦ τ * f x) (fun x ↦ w_p x * (wedgeNormal τ f x).1)
        (contDiffOn_const_mul_Ici hf τ)
        (locallyIntegrableOn_mul_continuousOn_Ici hw_p
          (continuousOn_wedgeNormal_fst hf τ))).integral φ +
      ∫ r in Ici (0 : ℝ),
        r * (ρ_inf * u_inf ^ 2 + oncomingPressure γ K τ ρ_inf u_inf) * φ (0, r) = 0 ∧
    ma2.integral (partialX φ) +
      (mb2 + LocallyFiniteSignedMeasure.ofMeasure wp_meas).integral (partialR φ) +
      (LocallyFiniteSignedMeasure.ofMeasure wp_prime).integral φ +
      (weightedCircularGraphDirac (fun x ↦ τ * f x) (fun x ↦ w_p x * (wedgeNormal τ f x).2)
        (contDiffOn_const_mul_Ici hf τ)
        (locallyIntegrableOn_mul_continuousOn_Ici hw_p
          (continuousOn_wedgeNormal_snd hf τ))).integral φ = 0 ∧
    ma3.integral (partialX φ) + mb3.integral (partialR φ) +
      ∫ r in Ici (0 : ℝ),
        r * ρ_inf * u_inf * oncomingEnthalpy γ K τ u_inf * φ (0, r) = 0) ∧
  wp_meas ≪ varrho ∧ wp_prime ≪ varrho ∧
  EulerFluxConstraints varrho ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 u v E

/-- Weak axisymmetric Radon-measure-solution predicate for the 3D Euler cone problem using the
consistent hoop-stress law $\mathrm{d}\wp' / \mathrm{d}\mathcal{L}^2 = \mathrm{d}\wp /
\mathrm{d}\mathcal{L}_{as}^2$. -/
def IsConeEulerAxisymRadonSolutionWith (γ K τ ρ_inf u_inf : ℝ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (varrho wp_meas wp_prime : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts wp_meas] [IsFiniteMeasureOnCompacts wp_prime]
    (ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 : LocallyFiniteSignedMeasure (ℝ × ℝ))
    (w_p : ℝ → ℝ) (hw_p : LocallyIntegrableOn w_p (Ici 0) volume)
    (u v E : ℝ × ℝ → ℝ) : Prop :=
  IsConeEulerAxisymRadonCore γ K τ ρ_inf u_inf f hf varrho wp_meas wp_prime
    ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 w_p hw_p u v E ∧
  (∀ (A : Set (ℝ × ℝ)), MeasurableSet A → A ⊆ coneDomainCyl τ f →
    varrho.restrict A ≪ circularLebesgue.restrict A →
    wp_meas.restrict A ≪ circularLebesgue.restrict A →
    wp_prime.restrict A ≪ volume.restrict A →
    (∀ᵐ p ∂(circularLebesgue.restrict A),
      (wp_meas.rnDeriv circularLebesgue p).toReal =
        eulerPressure2D γ (varrho.rnDeriv circularLebesgue p).toReal (u p) (v p) (E p) ∧
      (wp_prime.rnDeriv volume p).toReal = (wp_meas.rnDeriv circularLebesgue p).toReal) ∧
    (∀ (U : Set (ℝ × ℝ)), IsOpen U → U ⊆ A →
      (∀ᵐ p ∂(circularLebesgue.restrict U),
        0 < (varrho.rnDeriv circularLebesgue p).toReal ∧
        0 < (wp_meas.rnDeriv circularLebesgue p).toReal) →
      ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ p, 0 ≤ φ p) →
        tsupport φ ⊆ U →
        ∫ p in U, (varrho.rnDeriv circularLebesgue p).toReal *
          Real.log ((wp_meas.rnDeriv circularLebesgue p).toReal /
            (varrho.rnDeriv circularLebesgue p).toReal ^ γ) *
          (u p * partialX φ p + v p * partialR φ p) ∂circularLebesgue ≤ 0))

/-- Existential weak axisymmetric Radon-measure-solution predicate for the 3D Euler cone problem. -/
def IsConeEulerAxisymRadonSolution (γ K τ ρ_inf u_inf : ℝ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (varrho : Measure (ℝ × ℝ)) (u v E : ℝ × ℝ → ℝ) : Prop :=
  ∃ (wp_meas wp_prime : Measure (ℝ × ℝ))
    (_ : IsFiniteMeasureOnCompacts wp_meas) (_ : IsFiniteMeasureOnCompacts wp_prime)
    (ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 : LocallyFiniteSignedMeasure (ℝ × ℝ))
    (w_p : ℝ → ℝ) (hw_p : LocallyIntegrableOn w_p (Ici 0) volume),
    IsConeEulerAxisymRadonSolutionWith γ K τ ρ_inf u_inf f hf varrho wp_meas wp_prime
      ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 w_p hw_p u v E

/-- Variant of `IsConeEulerAxisymRadonSolutionWith` recording the printed hoop-stress density
relation $\mathrm{d}\wp' / \mathrm{d}\mathcal{L}_{as}^2 = \mathrm{d}\wp /
\mathrm{d}\mathcal{L}_{as}^2$. -/
def IsConeEulerAxisymRadonSolutionPrintedWith (γ K τ ρ_inf u_inf : ℝ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (varrho wp_meas wp_prime : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts wp_meas] [IsFiniteMeasureOnCompacts wp_prime]
    (ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 : LocallyFiniteSignedMeasure (ℝ × ℝ))
    (w_p : ℝ → ℝ) (hw_p : LocallyIntegrableOn w_p (Ici 0) volume)
    (u v E : ℝ × ℝ → ℝ) : Prop :=
  IsConeEulerAxisymRadonCore γ K τ ρ_inf u_inf f hf varrho wp_meas wp_prime
    ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 w_p hw_p u v E ∧
  (∀ (A : Set (ℝ × ℝ)), MeasurableSet A → A ⊆ coneDomainCyl τ f →
    varrho.restrict A ≪ circularLebesgue.restrict A →
    wp_meas.restrict A ≪ circularLebesgue.restrict A →
    wp_prime.restrict A ≪ circularLebesgue.restrict A →
    (∀ᵐ p ∂(circularLebesgue.restrict A),
      (wp_meas.rnDeriv circularLebesgue p).toReal =
        eulerPressure2D γ (varrho.rnDeriv circularLebesgue p).toReal (u p) (v p) (E p) ∧
      (wp_prime.rnDeriv circularLebesgue p).toReal = (wp_meas.rnDeriv circularLebesgue p).toReal) ∧
    (∀ (U : Set (ℝ × ℝ)), IsOpen U → U ⊆ A →
      (∀ᵐ p ∂(circularLebesgue.restrict U),
        0 < (varrho.rnDeriv circularLebesgue p).toReal ∧
        0 < (wp_meas.rnDeriv circularLebesgue p).toReal) →
      ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ p, 0 ≤ φ p) →
        tsupport φ ⊆ U →
        ∫ p in U, (varrho.rnDeriv circularLebesgue p).toReal *
          Real.log ((wp_meas.rnDeriv circularLebesgue p).toReal /
            (varrho.rnDeriv circularLebesgue p).toReal ^ γ) *
          (u p * partialX φ p + v p * partialR φ p) ∂circularLebesgue ≤ 0))

/-- Shared core conditions `(i)–(ii)` and support requirements for cylindrical axisymmetric HSD
Radon measure solutions past a slender cone. -/
def IsConeHSDAxisymRadonCore (γ K : ℝ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (varrho wp_meas wp_prime : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts varrho] [IsFiniteMeasureOnCompacts wp_meas]
    [IsFiniteMeasureOnCompacts wp_prime]
    (ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 : LocallyFiniteSignedMeasure (ℝ × ℝ))
    (w_p : ℝ → ℝ) (hw_p : LocallyIntegrableOn w_p (Ici 0) volume)
    (u v E : ℝ × ℝ → ℝ) : Prop :=
  varrho (closure (coneScaledDomainCyl f))ᶜ = 0 ∧ wp_meas (closure (coneScaledDomainCyl f))ᶜ = 0 ∧
  wp_prime (closure (coneScaledDomainCyl f))ᶜ = 0 ∧
  FluxMeasuresOn (closure (coneScaledDomainCyl f)) varrho ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 ∧
  ma0 = LocallyFiniteSignedMeasure.ofMeasure varrho ∧ (∀ x ≥ 0, 0 ≤ w_p x) ∧
  (∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
    ma0.integral (partialX φ) + mb0.integral (partialR φ) +
      ∫ r in Ici (0 : ℝ), r * φ (0, r) = 0 ∧
    (ma1 + LocallyFiniteSignedMeasure.ofMeasure wp_meas).integral (partialX φ) +
      mb1.integral (partialR φ) +
      (weightedCircularGraphDirac f (fun x ↦ w_p x * (wedgeScaledNormal f x).1) hf
        (locallyIntegrableOn_mul_continuousOn_Ici hw_p
          (continuousOn_wedgeScaledNormal_fst hf))).integral φ +
      ∫ r in Ici (0 : ℝ), r * scaledOncomingPressure γ K * φ (0, r) = 0 ∧
    ma2.integral (partialX φ) +
      (mb2 + LocallyFiniteSignedMeasure.ofMeasure wp_meas).integral (partialR φ) +
      (LocallyFiniteSignedMeasure.ofMeasure wp_prime).integral φ +
      (weightedCircularGraphDirac f (fun x ↦ w_p x * (wedgeScaledNormal f x).2) hf
        (locallyIntegrableOn_mul_continuousOn_Ici hw_p
          (continuousOn_wedgeScaledNormal_snd hf))).integral φ = 0 ∧
    ma3.integral (partialX φ) + mb3.integral (partialR φ) +
      ∫ r in Ici (0 : ℝ), r * scaledOncomingEnthalpy γ K * φ (0, r) = 0) ∧
  wp_meas ≪ varrho ∧ wp_prime ≪ varrho ∧
  HSDFluxConstraints varrho ma1 ma2 ma3 mb0 mb1 mb2 mb3 u v E

/-- Weak axisymmetric Radon-measure-solution predicate for the 3D HSD cone problem using the
consistent hoop-stress law $\mathrm{d}\bar{\wp}' / \mathrm{d}\mathcal{L}^2 =
\mathrm{d}\bar{\wp} / \mathrm{d}\bar{\mathcal{L}}_{as}^2$. -/
def IsConeHSDAxisymRadonSolutionWith (γ K : ℝ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (varrho wp_meas wp_prime : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts varrho] [IsFiniteMeasureOnCompacts wp_meas]
    [IsFiniteMeasureOnCompacts wp_prime]
    (ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 : LocallyFiniteSignedMeasure (ℝ × ℝ))
    (w_p : ℝ → ℝ) (hw_p : LocallyIntegrableOn w_p (Ici 0) volume)
    (u v E : ℝ × ℝ → ℝ) : Prop :=
  IsConeHSDAxisymRadonCore γ K f hf varrho wp_meas wp_prime
    ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 w_p hw_p u v E ∧
  (∀ (A : Set (ℝ × ℝ)), MeasurableSet A → A ⊆ coneScaledDomainCyl f →
    varrho.restrict A ≪ circularLebesgue.restrict A →
    wp_meas.restrict A ≪ circularLebesgue.restrict A →
    wp_prime.restrict A ≪ volume.restrict A →
    (∀ᵐ p ∂(circularLebesgue.restrict A),
      (wp_meas.rnDeriv circularLebesgue p).toReal =
        hsdPressure2D γ (varrho.rnDeriv circularLebesgue p).toReal (u p) (v p) (E p) ∧
      (wp_prime.rnDeriv volume p).toReal = (wp_meas.rnDeriv circularLebesgue p).toReal) ∧
    (∀ (U : Set (ℝ × ℝ)), IsOpen U → U ⊆ A →
      (∀ᵐ p ∂(circularLebesgue.restrict U),
        0 < (varrho.rnDeriv circularLebesgue p).toReal ∧
        0 < (wp_meas.rnDeriv circularLebesgue p).toReal) →
      ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ p, 0 ≤ φ p) →
        tsupport φ ⊆ U →
        ∫ p in U, (varrho.rnDeriv circularLebesgue p).toReal *
          Real.log ((wp_meas.rnDeriv circularLebesgue p).toReal /
            (varrho.rnDeriv circularLebesgue p).toReal ^ γ) *
          (partialX φ p + v p * partialR φ p) ∂circularLebesgue ≤ 0))

/-- Existential weak axisymmetric Radon-measure-solution predicate for the 3D HSD cone problem. -/
def IsConeHSDAxisymRadonSolution (γ K : ℝ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (varrho : Measure (ℝ × ℝ)) (u v E : ℝ × ℝ → ℝ) : Prop :=
  ∃ (_ : IsFiniteMeasureOnCompacts varrho) (wp_meas wp_prime : Measure (ℝ × ℝ))
    (_ : IsFiniteMeasureOnCompacts wp_meas) (_ : IsFiniteMeasureOnCompacts wp_prime)
    (ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 : LocallyFiniteSignedMeasure (ℝ × ℝ))
    (w_p : ℝ → ℝ) (hw_p : LocallyIntegrableOn w_p (Ici 0) volume),
    IsConeHSDAxisymRadonSolutionWith γ K f hf varrho wp_meas wp_prime
      ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 w_p hw_p u v E

/-- Variant of `IsConeHSDAxisymRadonSolutionWith` recording the printed hoop-stress density
relation $\mathrm{d}\bar{\wp}' / \mathrm{d}\bar{\mathcal{L}}_{as}^2 = \mathrm{d}\bar{\wp} /
\mathrm{d}\bar{\mathcal{L}}_{as}^2$. -/
def IsConeHSDAxisymRadonSolutionPrintedWith (γ K : ℝ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (varrho wp_meas wp_prime : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts varrho] [IsFiniteMeasureOnCompacts wp_meas]
    [IsFiniteMeasureOnCompacts wp_prime]
    (ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 : LocallyFiniteSignedMeasure (ℝ × ℝ))
    (w_p : ℝ → ℝ) (hw_p : LocallyIntegrableOn w_p (Ici 0) volume)
    (u v E : ℝ × ℝ → ℝ) : Prop :=
  IsConeHSDAxisymRadonCore γ K f hf varrho wp_meas wp_prime
    ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 w_p hw_p u v E ∧
  (∀ (A : Set (ℝ × ℝ)), MeasurableSet A → A ⊆ coneScaledDomainCyl f →
    varrho.restrict A ≪ circularLebesgue.restrict A →
    wp_meas.restrict A ≪ circularLebesgue.restrict A →
    wp_prime.restrict A ≪ circularLebesgue.restrict A →
    (∀ᵐ p ∂(circularLebesgue.restrict A),
      (wp_meas.rnDeriv circularLebesgue p).toReal =
        hsdPressure2D γ (varrho.rnDeriv circularLebesgue p).toReal (u p) (v p) (E p) ∧
      (wp_prime.rnDeriv circularLebesgue p).toReal = (wp_meas.rnDeriv circularLebesgue p).toReal) ∧
    (∀ (U : Set (ℝ × ℝ)), IsOpen U → U ⊆ A →
      (∀ᵐ p ∂(circularLebesgue.restrict U),
        0 < (varrho.rnDeriv circularLebesgue p).toReal ∧
        0 < (wp_meas.rnDeriv circularLebesgue p).toReal) →
      ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ p, 0 ≤ φ p) →
        tsupport φ ⊆ U →
        ∫ p in U, (varrho.rnDeriv circularLebesgue p).toReal *
          Real.log ((wp_meas.rnDeriv circularLebesgue p).toReal /
            (varrho.rnDeriv circularLebesgue p).toReal ^ γ) *
          (partialX φ p + v p * partialR φ p) ∂circularLebesgue ≤ 0))

end Papers.arxiv_2508_16909

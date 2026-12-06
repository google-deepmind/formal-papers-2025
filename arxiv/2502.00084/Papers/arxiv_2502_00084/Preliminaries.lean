module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo López-Rivera, "A uniform rate of
   convergence for the entropic potentials in the quadratic Euclidean setting",
   arXiv:2502.00084, https://arxiv.org/abs/2502.00084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
public import PaperLib.Probability.LogSobolev.BakryEmery
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Basic
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Concentration.Poincare.LogSobolev

import PaperLib.Probability.Concentration.PoincareExponential
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Tilted
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Section 2 Preliminaries, Potentials, and Log-Concave Moment/Entropy Bounds

This module formalizes Section 2 definitions, Proposition 2.1, standing assumptions (A1)–(A3)
on canonical Lebesgue/Haar `volume`, and Remarks 2.1–2.3 of Pablo López-Rivera,
*"A uniform rate of convergence for the entropic potentials in the quadratic Euclidean setting"*
(`arXiv:2502.00084`).

## Main declarations

* `Papers.arxiv_2502_00084.quadraticCost`,
  `Papers.arxiv_2502_00084.entropicPotentialOfDual`,
  `Papers.arxiv_2502_00084.dualPotentialOfEntropic`,
  `Papers.arxiv_2502_00084.schroedingerPotentialOfConjugate`: quadratic cost
  $c(x,y) = \frac{1}{2}\|x-y\|^2$, dual/entropic bijection, and Schrödinger conjugate.
* `Papers.arxiv_2502_00084.entropicGibbsDensity`,
  `Papers.arxiv_2502_00084.IsEntropicPotentialPair`,
  `Papers.arxiv_2502_00084.IsSchroedingerPotentialSystem`,
  `Papers.arxiv_2502_00084.gibbsExponent_eq_dual_sub_quadraticCost`,
  `Papers.arxiv_2502_00084.isOptimalCoupling_of_isEntropicPotentialPair`: Gibbs density,
  Schrödinger system, and entropic optimality via relative entropy.
* `Papers.arxiv_2502_00084.convexOn_schroedingerPotentialOfConjugate`: global convexity of
  Schrödinger potentials via Hölder's inequality (Proposition 2.1).
* `Papers.arxiv_2502_00084.IsGibbsDensityMeasure`,
  `Papers.arxiv_2502_00084.SatisfiesAssumptionA1`,
  `Papers.arxiv_2502_00084.SatisfiesAssumptionA2`,
  `Papers.arxiv_2502_00084.SatisfiesAssumptionA3`: standing assumptions (A1)–(A3) on canonical
  Lebesgue/Haar measure `volume`.
* `Papers.arxiv_2502_00084.hasFiniteMoment_of_satisfiesAssumptionA2`,
  `Papers.arxiv_2502_00084.strongConvexOn_of_hessian_lower_bound`,
  `Papers.arxiv_2502_00084.satisfiesAssumptionA3_of_convexOn_hasFiniteMoment`,
  `Papers.arxiv_2502_00084.satisfiesAssumptionA2_of_strongConvex`,
  `Papers.arxiv_2502_00084.hasFiniteMoment_and_finiteEntropy_of_strongConvex`: finite moments
  and finite differential entropy under Poincaré, convexity, and strong convexity (Remarks 2.1–2.3).

## Source correspondence

* `main.tex`, Section 2:
  * Eqs. (1), (3), (7)–(9): `quadraticCost`, `entropicPotentialOfDual`,
    `dualPotentialOfEntropic`, `schroedingerPotentialOfConjugate`, `entropicGibbsDensity`,
    `IsEntropicPotentialPair`, `IsSchroedingerPotentialSystem`,
    `gibbsExponent_eq_dual_sub_quadraticCost`, `isOptimalCoupling_of_isEntropicPotentialPair`.
  * Proposition 2.1: `convexOn_schroedingerPotentialOfConjugate`.
  * Assumptions (A1)–(A3): `IsGibbsDensityMeasure`, `SatisfiesAssumptionA1`,
    `SatisfiesAssumptionA2`, `SatisfiesAssumptionA3`.
  * Remarks 2.1, 2.2 & 2.3: `hasFiniteMoment_of_satisfiesAssumptionA2`,
    `strongConvexOn_of_hessian_lower_bound`,
    `satisfiesAssumptionA3_of_convexOn_hasFiniteMoment`, `satisfiesAssumptionA2_of_strongConvex`,
    `hasFiniteMoment_and_finiteEntropy_of_strongConvex`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2502_00084

/-! ### 1. Quadratic cost and dual/entropic potentials -/

/-- The extended-nonnegative quadratic transport cost $c(x, y) = \frac{1}{2}\|x - y\|^2$. -/
def quadraticCost (E : Type*) [NormedAddCommGroup E] : E × E → ℝ≥0∞ :=
  fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)

/-- Defining formula for `quadraticCost`. -/
theorem quadraticCost_def (E : Type*) [NormedAddCommGroup E] :
    quadraticCost E = fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := (rfl)

/-- Pointwise evaluation of `quadraticCost`. -/
@[simp] theorem quadraticCost_apply (E : Type*) [NormedAddCommGroup E] (z : E × E) :
    quadraticCost E z = ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := (rfl)

/-- The quadratic cost is everywhere finite. -/
theorem quadraticCost_ne_top (E : Type*) [NormedAddCommGroup E] (z : E × E) :
    quadraticCost E z ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The real value of `quadraticCost` is $\frac{1}{2}\|z_1 - z_2\|^2$. -/
theorem toReal_quadraticCost (E : Type*) [NormedAddCommGroup E] (z : E × E) :
    (quadraticCost E z).toReal = ‖z.1 - z.2‖ ^ 2 / 2 := ENNReal.toReal_ofReal (by positivity)

/-- The quadratic cost is Borel measurable. -/
theorem measurable_quadraticCost (E : Type*) [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] :
    Measurable (quadraticCost E) :=
  ENNReal.measurable_ofReal.comp
    (((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2).measurable

/-- The entropic potential $\varphi_\varepsilon(x) = \frac{1}{2}\|x\|^2 - f_\varepsilon(x)$
associated with a dual Kantorovich/Schrödinger potential $f_\varepsilon : E \to \mathbb{R}$. -/
def entropicPotentialOfDual (E : Type*) [NormedAddCommGroup E] (f : E → ℝ) (x : E) : ℝ :=
  ‖x‖ ^ 2 / 2 - f x

/-- Defining formula for `entropicPotentialOfDual`. -/
theorem entropicPotentialOfDual_def (E : Type*) [NormedAddCommGroup E] (f : E → ℝ) :
    entropicPotentialOfDual E f = fun x ↦ ‖x‖ ^ 2 / 2 - f x := (rfl)

/-- Pointwise evaluation of `entropicPotentialOfDual`. -/
@[simp] theorem entropicPotentialOfDual_apply (E : Type*) [NormedAddCommGroup E]
    (f : E → ℝ) (x : E) : entropicPotentialOfDual E f x = ‖x‖ ^ 2 / 2 - f x := (rfl)

/-- The dual Kantorovich/Schrödinger potential $f_\varepsilon(x) = \frac{1}{2}\|x\|^2 -
\varphi_\varepsilon(x)$ associated with an entropic potential $\varphi_\varepsilon$. -/
def dualPotentialOfEntropic (E : Type*) [NormedAddCommGroup E] (φ : E → ℝ) (x : E) : ℝ :=
  ‖x‖ ^ 2 / 2 - φ x

/-- Defining formula for `dualPotentialOfEntropic`. -/
theorem dualPotentialOfEntropic_def (E : Type*) [NormedAddCommGroup E] (φ : E → ℝ) :
    dualPotentialOfEntropic E φ = fun x ↦ ‖x‖ ^ 2 / 2 - φ x := (rfl)

/-- Pointwise evaluation of `dualPotentialOfEntropic`. -/
@[simp] theorem dualPotentialOfEntropic_apply (E : Type*) [NormedAddCommGroup E]
    (φ : E → ℝ) (x : E) : dualPotentialOfEntropic E φ x = ‖x‖ ^ 2 / 2 - φ x := (rfl)

/-- Converting an entropic potential to a dual potential and back recovers the original map. -/
theorem entropicPotentialOfDual_dualPotentialOfEntropic (E : Type*) [NormedAddCommGroup E]
    (φ : E → ℝ) : entropicPotentialOfDual E (dualPotentialOfEntropic E φ) = φ := by ext x; simp

/-- Converting a dual potential to an entropic potential and back recovers the original map. -/
theorem dualPotentialOfEntropic_entropicPotentialOfDual (E : Type*) [NormedAddCommGroup E]
    (f : E → ℝ) : dualPotentialOfEntropic E (entropicPotentialOfDual E f) = f := by ext x; simp

/-- Algebraic equivalence between the inner-product Gibbs exponent
$(\langle x, y \rangle - \varphi(x) - \psi(y)) / \varepsilon$ and the quadratic-cost dual
exponent $(f(x) + g(y) - \frac{1}{2}\|x - y\|^2) / \varepsilon$ where
$f = \frac{1}{2}\|\cdot\|^2 - \varphi$ and $g = \frac{1}{2}\|\cdot\|^2 - \psi$. -/
theorem gibbsExponent_eq_dual_sub_quadraticCost {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ε : ℝ) (φ ψ : E → ℝ) (x y : E) :
    (⟪x, y⟫ - φ x - ψ y) / ε = (dualPotentialOfEntropic E φ x + dualPotentialOfEntropic E ψ y -
      (quadraticCost E (x, y)).toReal) / ε := by
  rw [dualPotentialOfEntropic_apply, dualPotentialOfEntropic_apply, toReal_quadraticCost,
    norm_sub_sq_real]; congr 1; ring

/-! ### 2. Schrödinger potentials, Gibbs densities, and Proposition 2.1 -/

/-- The Schrödinger potential
$\varphi(x) = \varepsilon \log \int_E \exp((\langle x, y \rangle - \psi(y)) / \varepsilon)\,d\nu(y)$
conjugate to $\psi : E \to \mathbb{R}$ at temperature $\varepsilon > 0$. -/
def schroedingerPotentialOfConjugate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (ε : ℝ) (ψ : E → ℝ) (x : E) : ℝ :=
  ε * Real.log (∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν)

/-- Defining formula for `schroedingerPotentialOfConjugate`. -/
theorem schroedingerPotentialOfConjugate_def (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (ν : Measure E) (ε : ℝ) (ψ : E → ℝ) :
    schroedingerPotentialOfConjugate E ν ε ψ =
      fun x ↦ ε * Real.log (∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν) := (rfl)

/-- Pointwise evaluation of `schroedingerPotentialOfConjugate`. -/
@[simp] theorem schroedingerPotentialOfConjugate_apply (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (ν : Measure E) (ε : ℝ) (ψ : E → ℝ) (x : E) :
    schroedingerPotentialOfConjugate E ν ε ψ x =
      ε * Real.log (∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν) := (rfl)

/-- The Gibbs density $\exp((\langle x, y \rangle - \varphi(x) - \psi(y)) / \varepsilon)$ of an
entropic potential pair $(\varphi, \psi)$ at temperature $\varepsilon > 0$. -/
@[expose] def entropicGibbsDensity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε : ℝ) (φ ψ : E → ℝ) (z : E × E) : ℝ :=
  Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε)

/-- Defining formula for `entropicGibbsDensity`. -/
theorem entropicGibbsDensity_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε : ℝ) (φ ψ : E → ℝ) :
    entropicGibbsDensity ε φ ψ = fun z ↦ Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε) := rfl

/-- Pointwise evaluation of `entropicGibbsDensity`. -/
@[simp] theorem entropicGibbsDensity_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ε : ℝ) (φ ψ : E → ℝ) (z : E × E) :
    entropicGibbsDensity ε φ ψ z = Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε) := rfl

/-- The Gibbs density `entropicGibbsDensity ε φ ψ z` is strictly positive everywhere. -/
theorem entropicGibbsDensity_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε : ℝ) (φ ψ : E → ℝ) (z : E × E) : 0 < entropicGibbsDensity ε φ ψ z :=
  Real.exp_pos _

/-- Measurability of `entropicGibbsDensity ε φ ψ` for measurable potentials `φ, ψ`. -/
theorem measurable_entropicGibbsDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (ε : ℝ) {φ ψ : E → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    Measurable (entropicGibbsDensity ε φ ψ) := by
  have hinner : Measurable fun z : E × E ↦ ⟪z.1, z.2⟫ :=
    (continuous_fst.inner continuous_snd).measurable
  exact Real.measurable_exp.comp
    (((hinner.sub (hφ.comp measurable_fst)).sub (hψ.comp measurable_snd)).div_const ε)

/-- A pair $(\varphi, \psi)$ is an entropic potential pair at temperature $\varepsilon > 0$ for
probability measures $\mu, \nu$ if $\varphi \in L^1(\mu)$ and $\psi \in L^1(\nu)$ are measurable
and the tilted product measure $\exp((\langle x, y \rangle - \varphi(x) - \psi(y))/\varepsilon)
(\mu \otimes \nu)$ is a coupling of $\mu$ and $\nu$. -/
def IsEntropicPotentialPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ε : ℝ) (μ ν : Measure E) (φ ψ : E → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ 0 < ε ∧
    Measurable φ ∧ Measurable ψ ∧ Integrable φ μ ∧ Integrable ψ ν ∧
    TauCeti.IsCoupling ((μ.prod ν).withDensity fun z ↦
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε))) μ ν

/-- Characterization equivalence for `IsEntropicPotentialPair`. -/
theorem isEntropicPotentialPair_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ε : ℝ) (μ ν : Measure E) (φ ψ : E → ℝ) :
    IsEntropicPotentialPair ε μ ν φ ψ ↔
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ 0 < ε ∧
        Measurable φ ∧ Measurable ψ ∧ Integrable φ μ ∧ Integrable ψ ν ∧
        TauCeti.IsCoupling ((μ.prod ν).withDensity fun z ↦
          ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε))) μ ν := Iff.rfl

/-- **Schrödinger system and conditional expectation identity.**
An entropic potential pair $(\varphi, \psi)$ at temperature $\varepsilon > 0$ satisfies the
fiberwise normalization $\int p_\varepsilon(x, y)\,d\nu(y) = 1$,
$\int p_\varepsilon(x, y)\,d\mu(x) = 1$, and $\nabla \varphi(x) = \int y\,d\pi_\varepsilon^x(y)$. -/
def IsSchroedingerPotentialSystem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (ε : ℝ) (μ ν : Measure E) (φ ψ : E → ℝ) : Prop :=
  (∀ x : E, ∫ y : E, entropicGibbsDensity ε φ ψ (x, y) ∂ν = 1) ∧
    (∀ y : E, ∫ x : E, entropicGibbsDensity ε φ ψ (x, y) ∂μ = 1) ∧
    (∀ x : E, ∇ φ x =
      ∫ y : E, y ∂(ν.withDensity fun y ↦ ENNReal.ofReal (entropicGibbsDensity ε φ ψ (x, y))))

/-- Characterization equivalence for `IsSchroedingerPotentialSystem`. -/
theorem isSchroedingerPotentialSystem_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ε : ℝ) (μ ν : Measure E) (φ ψ : E → ℝ) :
    IsSchroedingerPotentialSystem ε μ ν φ ψ ↔
      (∀ x : E, ∫ y : E, entropicGibbsDensity ε φ ψ (x, y) ∂ν = 1) ∧
        (∀ y : E, ∫ x : E, entropicGibbsDensity ε φ ψ (x, y) ∂μ = 1) ∧
        (∀ x : E, ∇ φ x = ∫ y : E, y ∂(ν.withDensity fun y ↦
          ENNReal.ofReal (entropicGibbsDensity ε φ ψ (x, y)))) := Iff.rfl

/-- When $(\varphi, \psi)$ is an entropic potential pair between probability measures $\mu, \nu$
with finite second moments, the associated Gibbs plan attains the entropic optimal transport cost
`TauCeti.entropicTransportCost (quadraticCost E) ⟨ε, hε.le⟩ μ ν`. -/
theorem isOptimalCoupling_of_isEntropicPotentialPair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ε : ℝ} {μ ν : Measure E} {φ ψ : E → ℝ}
    (hpair : IsEntropicPotentialPair ε μ ν φ ψ)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) (hν2 : TauCeti.HasFiniteMoment 2 ν) :
    let π := (μ.prod ν).withDensity fun z ↦
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε))
    let ε₀ : ℝ≥0 := ⟨ε, ((isEntropicPotentialPair_iff ε μ ν φ ψ).mp hpair).2.2.1.le⟩
    ∫⁻ z, quadraticCost E z ∂π + (ε₀ : ℝ≥0∞) * InformationTheory.klDiv π (μ.prod ν) =
      TauCeti.entropicTransportCost (quadraticCost E) ε₀ μ ν := by
  obtain ⟨hμ, hν, hε, _, _, hφi, hψi, hπ⟩ := (isEntropicPotentialPair_iff ε μ ν φ ψ).mp hpair
  let ε₀ : ℝ≥0 := ⟨ε, hε.le⟩
  have hε₀ : ε₀ ≠ 0 := fun h ↦ hε.ne' (congrArg NNReal.toReal h)
  have hf_int : Integrable (dualPotentialOfEntropic E φ) μ := by
    have hnorm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
      simpa using (hμ2.memLp_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
    exact (hnorm2.div_const 2).sub hφi
  have hg_int : Integrable (dualPotentialOfEntropic E ψ) ν := by
    have hnorm2 : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν := by
      simpa using (hν2.memLp_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
    exact (hnorm2.div_const 2).sub hψi
  have hπc : ((μ.prod ν).withDensity fun z ↦
        ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε))) =
      (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (Real.exp
        ((dualPotentialOfEntropic E φ z.1 + dualPotentialOfEntropic E ψ z.2 -
          (quadraticCost E z).toReal) / (ε₀ : ℝ))) := by
    congr 1 with z; rw [gibbsExponent_eq_dual_sub_quadraticCost ε φ ψ z.1 z.2]; rfl
  exact hπ.lintegral_add_mul_klDiv_eq_entropicTransportCost_of_eq_withDensity
    (measurable_quadraticCost E).aemeasurable
    (ae_of_all _ fun z ↦ quadraticCost_ne_top E z) hε₀ hπc hf_int hg_int

private lemma memLp_rpow_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ} (hp : 0 < p) (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable (fun x ↦ f x ^ p) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  have heq : (fun x ↦ ‖f x‖ₑ ^ p) = fun x ↦ ENNReal.ofReal (f x ^ p) := by
    ext x
    rw [Real.eNorm_of_nonneg (hf_nonneg x), ENNReal.ofReal_rpow_of_nonneg (hf_nonneg x) hp.le]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hf_int
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (hf_nonneg x) p)]
  exact ENNReal.ofReal_lt_top

/-- **Global convexity of conjugate Schrödinger potentials.** For any probability measure $\nu$,
temperature $\varepsilon > 0$, and measurable potential $\psi$ with integrable exponential kernel,
the conjugate Schrödinger potential $x \mapsto \varepsilon \log \int \exp((\langle x, y \rangle -
\psi(y))/\varepsilon)\,d\nu(y)$ is globally convex on $E$. -/
theorem convexOn_schroedingerPotentialOfConjugate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε)
    {ψ : E → ℝ} (hψ : Measurable ψ)
    (hint : ∀ x : E, Integrable (fun y : E ↦ Real.exp ((⟪x, y⟫ - ψ y) / ε)) ν) :
    ConvexOn ℝ Set.univ (schroedingerPotentialOfConjugate E ν ε ψ) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  have hpq : a⁻¹.HolderConjugate b⁻¹ := by
    rw [Real.holderConjugate_iff]; exact ⟨(one_lt_inv₀ ha_pos).mpr (by linarith), by simp [hab]⟩
  let f : E → ℝ := fun y ↦ Real.exp (a * ((⟪x₁, y⟫ - ψ y) / ε))
  let g : E → ℝ := fun y ↦ Real.exp (b * ((⟪x₂, y⟫ - ψ y) / ε))
  have hf_meas : Measurable f := by
    have : Measurable fun y : E ↦ ⟪x₁, y⟫ := (continuous_const.inner continuous_id).measurable
    dsimp only [f]; fun_prop
  have hg_meas : Measurable g := by
    have : Measurable fun y : E ↦ ⟪x₂, y⟫ := (continuous_const.inner continuous_id).measurable
    dsimp only [g]; fun_prop
  have hfp : (fun y ↦ f y ^ a⁻¹) = fun y ↦ Real.exp ((⟪x₁, y⟫ - ψ y) / ε) := by
    ext y; dsimp only [f]
    have hexp : a * ((⟪x₁, y⟫ - ψ y) / ε) * a⁻¹ = (⟪x₁, y⟫ - ψ y) / ε := by field_simp
    rw [← Real.exp_mul, hexp]
  have hgq : (fun y ↦ g y ^ b⁻¹) = fun y ↦ Real.exp ((⟪x₂, y⟫ - ψ y) / ε) := by
    ext y; dsimp only [g]
    have hexp : b * ((⟪x₂, y⟫ - ψ y) / ε) * b⁻¹ = (⟪x₂, y⟫ - ψ y) / ε := by field_simp
    rw [← Real.exp_mul, hexp]
  have hf_lp := memLp_rpow_of_integrable (inv_pos.mpr ha_pos) hf_meas
    (fun _ ↦ (Real.exp_pos _).le) (hfp ▸ hint x₁)
  have hg_lq := memLp_rpow_of_integrable (inv_pos.mpr hb_pos) hg_meas
    (fun _ ↦ (Real.exp_pos _).le) (hgq ▸ hint x₂)
  have hfg : (fun y ↦ f y * g y) =
      fun y ↦ Real.exp ((⟪a • x₁ + b • x₂, y⟫ - ψ y) / ε) := by
    ext y; dsimp only [f, g]; rw [← Real.exp_add]; congr 1
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
    have hψ_split : ψ y = (a + b) * ψ y := by rw [hab, one_mul]
    calc a * ((⟪x₁, y⟫ - ψ y) / ε) + b * ((⟪x₂, y⟫ - ψ y) / ε)
        = (a * ⟪x₁, y⟫ + b * ⟪x₂, y⟫ - (a + b) * ψ y) / ε := by ring
      _ = (a * ⟪x₁, y⟫ + b * ⟪x₂, y⟫ - ψ y) / ε := by rw [← hψ_split]
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hf_lp hg_lq
  rw [hfg, hfp, hgq] at hholder; simp only [one_div, inv_inv] at hholder
  set I₁ := ∫ y : E, Real.exp ((⟪x₁, y⟫ - ψ y) / ε) ∂ν
  set I₂ := ∫ y : E, Real.exp ((⟪x₂, y⟫ - ψ y) / ε) ∂ν
  set Iab := ∫ y : E, Real.exp ((⟪a • x₁ + b • x₂, y⟫ - ψ y) / ε) ∂ν
  have hI₁_pos : 0 < I₁ := MeasureTheory.integral_exp_pos (hint x₁)
  have hI₂_pos : 0 < I₂ := MeasureTheory.integral_exp_pos (hint x₂)
  have hIab_pos : 0 < Iab := MeasureTheory.integral_exp_pos (hint (a • x₁ + b • x₂))
  have hlog : Real.log Iab ≤ a * Real.log I₁ + b * Real.log I₂ := by
    calc Real.log Iab ≤ Real.log (I₁ ^ a * I₂ ^ b) := Real.log_le_log hIab_pos hholder
      _ = Real.log (I₁ ^ a) + Real.log (I₂ ^ b) :=
          Real.log_mul (Real.rpow_pos_of_pos hI₁_pos a).ne' (Real.rpow_pos_of_pos hI₂_pos b).ne'
      _ = a * Real.log I₁ + b * Real.log I₂ := by
          rw [Real.log_rpow hI₁_pos, Real.log_rpow hI₂_pos]
  simp only [schroedingerPotentialOfConjugate_apply, smul_eq_mul]
  calc ε * Real.log Iab ≤ ε * (a * Real.log I₁ + b * Real.log I₂) :=
        mul_le_mul_of_nonneg_left hlog hε.le
    _ = a * (ε * Real.log I₁) + b * (ε * Real.log I₂) := by ring

/-! ### 3. Standing assumptions (A1)–(A3) on canonical `volume` and Remarks 2.1–2.3 -/

/-- A measure $\mu$ on a finite-dimensional real inner product space $E$ has Gibbs density
$e^{-V}$ with respect to canonical Lebesgue/Haar measure `volume`. -/
def IsGibbsDensityMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (V : E → ℝ) (μ : Measure E) : Prop :=
  μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))

/-- Characterization equivalence for `IsGibbsDensityMeasure`. -/
theorem isGibbsDensityMeasure_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (V : E → ℝ) (μ : Measure E) :
    IsGibbsDensityMeasure V μ ↔
      μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)) := Iff.rfl

/-- A Gibbs measure $\mu = e^{-V}\,d\mathrm{vol}$ is absolutely continuous with respect to
canonical Lebesgue/Haar measure `volume`. -/
theorem IsGibbsDensityMeasure.absolutelyContinuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {μ : Measure E} (hμ : IsGibbsDensityMeasure V μ) : μ ≪ volume := by
  rw [hμ]; exact withDensity_absolutelyContinuous _ _

/-- When $V$ is measurable, canonical Lebesgue/Haar `volume` is also absolutely continuous with
respect to $\mu = e^{-V}\,d\mathrm{vol}$ because $e^{-V} > 0$ everywhere. -/
theorem IsGibbsDensityMeasure.volume_absolutelyContinuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {μ : Measure E} (hμ : IsGibbsDensityMeasure V μ) (hV : Measurable V) :
    volume ≪ μ := by
  rw [hμ]
  refine withDensity_absolutelyContinuous'
    (ENNReal.measurable_ofReal.comp hV.neg.exp).aemeasurable ?_
  exact ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

/-- Equivalence of `μ`-a.e. and `volume`-a.e. properties for a measurable Gibbs density measure. -/
theorem IsGibbsDensityMeasure.ae_volume_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {μ : Measure E} (hμ : IsGibbsDensityMeasure V μ) (hV : Measurable V)
  {P : E → Prop} : (∀ᵐ x ∂μ, P x) ↔ ∀ᵐ x ∂volume, P x := by
  have hf : Measurable fun x : E ↦ ENNReal.ofReal (Real.exp (-V x)) :=
    ENNReal.measurable_ofReal.comp hV.neg.exp
  rw [hμ, ae_withDensity_iff hf]
  refine ⟨fun h ↦ h.mono fun x hx ↦ hx (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne',
    fun h ↦ h.mono fun x hx _ ↦ hx⟩

/-- Every nonempty open set has strictly positive measure under a measurable Gibbs density. -/
theorem IsGibbsDensityMeasure.measure_pos_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {μ : Measure E} (hμ : IsGibbsDensityMeasure V μ) (hV : Measurable V)
    {s : Set E} (hs_open : IsOpen s) (hs_ne : s.Nonempty) : 0 < μ s := by
  by_contra! h0
  have hzero : μ s = 0 := le_antisymm h0 bot_le
  exact hs_open.measure_ne_zero (μ := volume) hs_ne (hμ.volume_absolutelyContinuous hV hzero)

/-- A probability measure with Gibbs density $e^{-V}$ has partition function $1$ and coincides
with `MeasureTheory.logConcaveMeasure V`. -/
theorem IsGibbsDensityMeasure.eq_logConcaveMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsGibbsDensityMeasure V μ) (hint : Integrable (fun x : E ↦ Real.exp (-V x)) volume) :
    μ = logConcaveMeasure V := by
  have huniv : ∫⁻ x : E, ENNReal.ofReal (Real.exp (-V x)) ∂volume = 1 := by
    have h1 : μ Set.univ = 1 := measure_univ
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1; exact h1
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at huniv
  have hZ : ∫ x : E, Real.exp (-V x) ∂volume = 1 := (ENNReal.ofReal_eq_one).mp huniv
  rw [logConcaveMeasure_eq_withDensity_of_integral_eq hZ, inv_one]
  simpa only [one_mul] using (isGibbsDensityMeasure_iff V μ).mp hμ

/-- **Assumption (A1).** Probability measures $\mu = e^{-V}\,dx$ and $\nu = e^{-W}\,dy$ with
respect to canonical `volume` have smooth potentials $V, W : E \to \mathbb{R}$ satisfying
$\nabla^2 V(x) \preccurlyeq \alpha I$ and $\nabla^2 W(y) \succcurlyeq \beta I$ for constants
$\alpha, \beta > 0$. -/
def SatisfiesAssumptionA1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (V W : E → ℝ) (μ ν : Measure E) (α β : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    IsGibbsDensityMeasure V μ ∧ IsGibbsDensityMeasure W ν ∧
    ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ W ∧ 0 < α ∧ 0 < β ∧
    (∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ α * ‖v‖ ^ 2) ∧
    (∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫)

/-- Characterization equivalence for `SatisfiesAssumptionA1`. -/
theorem satisfiesAssumptionA1_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (V W : E → ℝ) (μ ν : Measure E) (α β : ℝ) :
    SatisfiesAssumptionA1 V W μ ν α β ↔
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        IsGibbsDensityMeasure V μ ∧ IsGibbsDensityMeasure W ν ∧
        ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ W ∧ 0 < α ∧ 0 < β ∧
        (∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ α * ‖v‖ ^ 2) ∧
        (∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫) := Iff.rfl

/-- **Assumption (A2).** The measure $\mu$ satisfies a Poincaré inequality with constant
$c_{\mathrm{P}} > 0$. -/
def SatisfiesAssumptionA2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (cP : ℝ) : Prop :=
  0 < cP ∧ MeasureTheory.Measure.PoincareInequality μ cP

/-- Characterization equivalence for `SatisfiesAssumptionA2`. -/
theorem satisfiesAssumptionA2_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (cP : ℝ) :
    SatisfiesAssumptionA2 μ cP ↔ 0 < cP ∧ MeasureTheory.Measure.PoincareInequality μ cP := Iff.rfl

/-- Centered $L^2(\mu)$ Poincaré bound under `SatisfiesAssumptionA2`: for every smooth $h$ with
$\int h\,d\mu = 0$, $\int h^2\,d\mu \le c_{\mathrm{P}} \int \|\nabla h\|^2\,d\mu$. -/
theorem SatisfiesAssumptionA2.integral_sq_le_of_integral_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    {μ : Measure E} {cP : ℝ} (hA2 : SatisfiesAssumptionA2 μ cP) {h : E → ℝ}
    (hh : ContDiff ℝ ∞ h) (hh2 : MemLp h 2 μ) (hdh2 : MemLp (fun x ↦ ‖∇ h x‖) 2 μ)
    (hmean : ∫ x, h x ∂μ = 0) : ∫ x, h x ^ 2 ∂μ ≤ cP * ∫ x, ‖∇ h x‖ ^ 2 ∂μ := by
  have hnorm : ∀ x : E, ‖fderiv ℝ h x‖ = ‖∇ h x‖ := fun x ↦ by
    rw [← toDual_gradient (𝕜 := ℝ) (f := h) (x := x), LinearIsometryEquiv.norm_map]
  have hpoinc := hA2.2.apply h hh hh2 (by simpa only [hnorm] using hdh2)
  rw [variance_of_integral_eq_zero hh2.aemeasurable hmean] at hpoinc
  simpa only [hnorm] using hpoinc

/-- **Assumption (A3).** The Gibbs potential $V : E \to \mathbb{R}$ defines a finite differential
entropy $-\infty < \mathrm{H}(\mu) = -\int_E V(x) e^{-V(x)}\,d\mathrm{vol}(x) < +\infty$. -/
def SatisfiesAssumptionA3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (V : E → ℝ) : Prop :=
  Integrable (fun x : E ↦ V x * Real.exp (-V x)) volume

/-- Characterization equivalence for `SatisfiesAssumptionA3`. -/
theorem satisfiesAssumptionA3_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (V : E → ℝ) :
    SatisfiesAssumptionA3 V ↔
      Integrable (fun x : E ↦ V x * Real.exp (-V x)) volume := Iff.rfl

/-- **Finite moments under a Poincaré inequality.** Under `SatisfiesAssumptionA2 μ cP`, a Borel
probability measure $\mu$ has finite moments of all orders `p ≠ ⊤`. -/
theorem hasFiniteMoment_of_satisfiesAssumptionA2 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {cP : ℝ}
    (hA2 : SatisfiesAssumptionA2 μ cP) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    TauCeti.HasFiniteMoment p μ := by
  let Cnn : ℝ≥0 := ⟨cP, hA2.1.le⟩
  have hP : μ.PoincareInequality Cnn := hA2.2
  let q : ℝ≥0 := p.toNNReal
  have hq : (q : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp
  have hmem : MemLp (fun y : E ↦ dist (0 : E) y) p μ := by
    rw [← hq]; exact hP.memLp_of_lipschitzWith (LipschitzWith.dist_right (0 : E)) q
  rw [TauCeti.hasFiniteMoment_def]
  have heq : (fun y : E ↦ edist (0 : E) y) = fun y : E ↦ ENNReal.ofReal (dist (0 : E) y) :=
    funext fun y ↦ edist_dist (0 : E) y
  have haesm : AEStronglyMeasurable (fun y : E ↦ ENNReal.ofReal (dist (0 : E) y)) μ :=
    (ENNReal.measurable_ofReal.comp
      (continuous_const.dist continuous_id).measurable).aestronglyMeasurable
  have hcongr : eLpNorm (fun y : E ↦ ENNReal.ofReal (dist (0 : E) y)) p μ =
      eLpNorm (fun y : E ↦ dist (0 : E) y) p μ := by
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [eLpNorm_exponent_zero haesm, eLpNorm_exponent_zero hmem.aestronglyMeasurable]
    · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp haesm,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmem.aestronglyMeasurable]
      congr 2; ext y; simp
  exact ⟨0, heq ▸ hcongr.trans_lt hmem⟩

/-- A $C^2$ function with everywhere positive-semidefinite Hessian is globally convex. -/
theorem convexOn_of_hessian_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hφ2 : ContDiff ℝ 2 φ)
    (hhess : ∀ y v : E, 0 ≤ ⟪fderiv ℝ (∇ φ) y v, v⟫) : ConvexOn ℝ Set.univ φ := by
  have hφ_diff : Differentiable ℝ φ := hφ2.differentiable two_ne_zero
  have hgrad_diff : Differentiable ℝ (∇ φ) :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      (hφ2.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  have hb_lt_one : b < 1 := by linarith
  let v : E := y - x
  let g : ℝ → ℝ := fun t ↦ φ (x + t • v)
  let g' : ℝ → ℝ := fun t ↦ ⟪∇ φ (x + t • v), v⟫
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have h1 := ((hφ_diff (x + t • v)).hasGradientAt.hasFDerivAt).comp_hasDerivAt t (hline t)
    simpa only [Function.comp_def, g, g', InnerProductSpace.toDual_apply_apply,
      real_inner_comm] using h1
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' ⟪fderiv ℝ (∇ φ) (x + t • v) v, v⟫ t := fun t ↦ by
    simpa [g'] using ((hgrad_diff (x + t • v)).hasFDerivAt.comp_hasDerivAt t (hline t)).inner ℝ
      (hasDerivAt_const t v)
  have hg'_mono : Monotone g' :=
    monotone_of_deriv_nonneg (fun t ↦ (hg'_deriv t).differentiableAt) fun t ↦ by
      rw [(hg'_deriv t).deriv]; exact hhess (x + t • v) v
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope g g' hb_pos
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope g g' hb_lt_one
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
  have h1 : g b - g 0 ≤ b * g' c₁ := by rw [hslope₁, sub_zero, mul_div_cancel₀ _ hb_pos.ne']
  have h2 : (1 - b) * g' c₂ ≤ g 1 - g b := by
    rw [hslope₂, mul_div_cancel₀ _ (sub_ne_zero.mpr hb_lt_one.ne')]
  have h3 : (1 - b) * (g b - g 0) ≤ b * (g 1 - g b) := by
    have hc_le : g' c₁ ≤ g' c₂ := hg'_mono (hc₁.2.le.trans hc₂.1.le)
    have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hb_lt_one.le)
    have h5 := mul_le_mul_of_nonneg_left h2 hb_pos.le
    have h6 := mul_le_mul_of_nonneg_left hc_le (mul_nonneg hb_pos.le (sub_nonneg.mpr hb_lt_one.le))
    linarith
  have hpt : a • x + b • y = x + b • v := by
    have ha_eq : a = 1 - b := by linarith
    dsimp only [v]; rw [ha_eq, sub_smul, one_smul, smul_sub]; abel
  have hg0 : g 0 = φ x := by simp [g]
  have hg1 : g 1 = φ y := by simp [g, v]
  have hgb : g b = φ (a • x + b • y) := by simp [g, hpt]
  rw [hg0, hg1, hgb] at h3
  have ha_eq : a = 1 - b := by linarith
  rw [ha_eq] at h3 ⊢; simp only [smul_eq_mul] at h3 ⊢; linarith

/-- A $C^2$ potential $W : E \to \mathbb{R}$ whose Hessian satisfies $\nabla^2 W(y) \succcurlyeq
\beta I$ everywhere is $\beta$-strongly convex on $E$. -/
theorem strongConvexOn_of_hessian_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {W : E → ℝ} (hW2 : ContDiff ℝ 2 W) {β : ℝ}
    (hhess : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫) :
    StrongConvexOn Set.univ β W := by
  rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
  let φ : E → ℝ := fun x ↦ W x - (β / 2) * ‖x‖ ^ 2
  have hφ2 : ContDiff ℝ 2 φ := hW2.sub (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hW_diff : Differentiable ℝ W := hW2.differentiable two_ne_zero
  have hgrad_eq : ∇ φ = fun x : E ↦ ∇ W x - β • x := by
    ext x
    have hq : HasFDerivAt (fun z : E ↦ (β / 2) * ‖z‖ ^ 2)
        ((InnerProductSpace.toDual ℝ E) (β • x)) x := by
      convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (β / 2) using 1
      ext w; simp [InnerProductSpace.toDual_apply_apply]; ring
    have hsub : HasFDerivAt φ ((InnerProductSpace.toDual ℝ E) (∇ W x - β • x)) x := by
      rw [map_sub]; exact (hW_diff x).hasGradientAt.hasFDerivAt.sub hq
    rw [hsub.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]
  have hhess_φ : ∀ y v : E, 0 ≤ ⟪fderiv ℝ (∇ φ) y v, v⟫ := by
    intro y v
    have hW_grad_diff : Differentiable ℝ (∇ W) :=
      ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
        (hW2.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
    have hfd_φ : fderiv ℝ (∇ φ) y = fderiv ℝ (∇ W) y - β • ContinuousLinearMap.id ℝ E := by
      rw [hgrad_eq]
      exact ((hW_grad_diff y).hasFDerivAt.sub ((hasFDerivAt_id y).const_smul β)).fderiv
    rw [hfd_φ, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      ContinuousLinearMap.id_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    linarith [hhess y v]
  exact convexOn_of_hessian_nonneg hφ2 hhess_φ

/-- **Finite differential entropy of log-concave Gibbs measures.** If $\mu =
e^{-V}\,d\mathrm{vol}$ is a log-concave Gibbs probability measure ($V \in C^1$ convex) with
finite second moment, then $V$ satisfies Assumption (A3), i.e., $V e^{-V} \in L^1(\mathrm{vol})$. -/
theorem satisfiesAssumptionA3_of_convexOn_hasFiniteMoment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {μ : Measure E} [IsProbabilityMeasure μ] (hμ : IsGibbsDensityMeasure V μ)
    (hV_conv : ConvexOn ℝ Set.univ V) (hV1 : ContDiff ℝ 1 V)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) : SatisfiesAssumptionA3 V := by
  rw [satisfiesAssumptionA3_iff]
  have hV_cont : Continuous V := hV1.continuous
  have hexp_meas : Measurable fun x : E ↦ ENNReal.ofReal (Real.exp (-V x)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hV_cont.neg.measurable)
  have hμ_n2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
    simpa using (hμ2.memLp_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
  have hμ_n1 : Integrable (fun x : E ↦ ‖x‖) μ := (hμ2.memLp_id.integrable one_le_two).norm
  have hμ_1 : Integrable (fun _ : E ↦ (1 : ℝ)) μ :=
    integrable_const (1 : ℝ)
  have hv_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2 * Real.exp (-V x)) volume := by
    rw [hμ, integrable_withDensity_iff_integrable_smul' hexp_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hμ_n2
    exact hμ_n2.congr (ae_of_all _ fun x ↦ by
      simp [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm])
  have hv_n1 : Integrable (fun x : E ↦ ‖x‖ * Real.exp (-V x)) volume := by
    rw [hμ, integrable_withDensity_iff_integrable_smul' hexp_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hμ_n1
    exact hμ_n1.congr (ae_of_all _ fun x ↦ by
      simp [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm])
  have hv_1 : Integrable (fun x : E ↦ Real.exp (-V x)) volume := by
    rw [hμ, integrable_withDensity_iff_integrable_smul' hexp_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hμ_1
    exact hμ_1.congr (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (Real.exp_pos _).le])
  let c₀ : ℝ := (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi)
  let γ : E → ℝ := fun x ↦ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-‖x‖ ^ 2 / 2)
  have hγ_int : Integrable γ volume := by
    have hγ_prob : IsProbabilityMeasure (stdGaussian E) := inferInstance
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E] at hγ_prob
    have h1 : Integrable (fun _ : E ↦ (1 : ℝ)) (volume.withDensity fun x ↦ ENNReal.ofReal (γ x)) :=
      integrable_const (1 : ℝ)
    have hγ_meas : Measurable fun x : E ↦ ENNReal.ofReal (γ x) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_const.mul (Real.continuous_exp.comp
          ((continuous_norm.pow 2).neg.div_const 2)))).measurable
    rw [integrable_withDensity_iff_integrable_smul' hγ_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    exact h1.congr (ae_of_all _ fun x ↦ by
      dsimp only [γ]
      rw [smul_eq_mul, mul_one, ENNReal.toReal_ofReal (by positivity)])
  have hdom : Integrable (fun x : E ↦
      ((|V 0| + |c₀ - 1|) * Real.exp (-V x) + ‖∇ V 0‖ * (‖x‖ * Real.exp (-V x)) +
        (1 / 2 : ℝ) * (‖x‖ ^ 2 * Real.exp (-V x))) + γ x) volume :=
    (((hv_1.const_mul (|V 0| + |c₀ - 1|)).add (hv_n1.const_mul ‖∇ V 0‖)).add
      (hv_sq.const_mul (1 / 2))).add hγ_int
  refine hdom.mono' (hV_cont.mul (Real.continuous_exp.comp hV_cont.neg)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hu : 0 < Real.exp (-V x) := Real.exp_pos _
  have hγx : 0 < γ x := by dsimp only [γ]; positivity
  have hlog : Real.log (γ x / Real.exp (-V x)) ≤ γ x / Real.exp (-V x) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hγx hu)
  have hlog_eq : Real.log (γ x / Real.exp (-V x)) = -c₀ - ‖x‖ ^ 2 / 2 + V x := by
    rw [Real.log_div hγx.ne' hu.ne', Real.log_exp]
    dsimp only [γ]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_rpow (by positivity), Real.log_exp]
    dsimp only [c₀]; ring
  rw [hlog_eq] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hu.le
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hu.ne'] at hmul
  have hup : V x * Real.exp (-V x) ≤
      (‖x‖ ^ 2 / 2 + (c₀ - 1)) * Real.exp (-V x) + γ x := by
    nlinarith
  have htan : V 0 + ⟪∇ V 0, x⟫ ≤ V x := by
    have ht := hV_conv.inner_gradient_sub_le ((hV1.differentiable one_ne_zero) 0) x
    rw [sub_zero] at ht; linarith
  have hcs : -(‖∇ V 0‖ * ‖x‖) ≤ ⟪∇ V 0, x⟫ := by
    linarith [(abs_le.mp (abs_real_inner_le_norm (∇ V 0) x)).1]
  have hlow : -((|V 0| + ‖∇ V 0‖ * ‖x‖) * Real.exp (-V x)) ≤ V x * Real.exp (-V x) := by
    have hV_low : -(|V 0| + ‖∇ V 0‖ * ‖x‖) ≤ V x := by
      linarith [neg_abs_le (V 0)]
    nlinarith [mul_le_mul_of_nonneg_right hV_low hu.le]
  have hpos_dom : ((|V 0| + |c₀ - 1|) * Real.exp (-V x) + ‖∇ V 0‖ * (‖x‖ * Real.exp (-V x)) +
      (1 / 2 : ℝ) * (‖x‖ ^ 2 * Real.exp (-V x))) + γ x ≥ 0 := by positivity
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : (|c₀ - 1| + (1 / 2 : ℝ) * ‖x‖ ^ 2) * Real.exp (-V x) + γ x ≥ 0 := by positivity
    linarith
  · have hc_abs : c₀ - 1 ≤ |c₀ - 1| := le_abs_self _
    have hc_mul := mul_le_mul_of_nonneg_right hc_abs hu.le
    have hnn1 : 0 ≤ |V 0| * Real.exp (-V x) := by positivity
    have hnn2 : 0 ≤ ‖∇ V 0‖ * (‖x‖ * Real.exp (-V x)) := by positivity
    linarith

/-- **Poincaré inequality from strong log-concavity.** If $\mu = e^{-V}\,d\mathrm{vol}$ is a
strongly log-concave Gibbs probability measure ($\lambda$-strongly convex with $\lambda > 0$),
then $\mu$ satisfies Assumption (A2) with Poincaré constant `1 / λ`. -/
theorem satisfiesAssumptionA2_of_strongConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsGibbsDensityMeasure V μ) {lam : ℝ} (hlam : 0 < lam)
    (hV_sc : StrongConvexOn Set.univ lam V) : SatisfiesAssumptionA2 μ (1 / lam) := by
  have hint : Integrable (fun x : E ↦ Real.exp (-V x)) volume :=
    Measure.integrable_exp_neg_of_strongConvexOn hV_sc hlam
  have huniv : ∫ x : E, Real.exp (-V x) ∂volume = 1 := by
    have h1 : μ Set.univ = 1 := measure_univ
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ENNReal.ofReal_eq_one] at h1
    exact h1
  have htilted : (volume : Measure E).tilted (fun x ↦ -V x) = μ := by
    ext s hs
    rw [MeasureTheory.tilted_apply' _ _ hs, hμ, withDensity_apply _ hs]
    simp only [huniv, div_one]
  refine ⟨div_pos one_pos hlam, ?_⟩
  rw [← htilted]
  exact Measure.poincareInequality_tilted_of_strongConvexOn hV_sc hlam

/-- **Moments and differential entropy under strong convexity.** Under the strong-convexity
Hessian lower bound $\nabla^2 W(y) \succcurlyeq \beta I$ ($\beta > 0$) of (A1), the Gibbs
probability measure `logConcaveMeasure W` has finite $p$-moments for all $p \neq \infty$ (in
particular $L^2$ identity membership) and $W$ has finite differential entropy
(`SatisfiesAssumptionA3 W`). -/
theorem hasFiniteMoment_and_finiteEntropy_of_strongConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {W : E → ℝ} (hW2 : ContDiff ℝ 2 W) {β : ℝ} (hβ : 0 < β)
    (hhess : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫) :
    (∀ {p : ℝ≥0∞}, p ≠ ⊤ → TauCeti.HasFiniteMoment p (logConcaveMeasure W)) ∧
      MemLp (id : E → E) 2 (logConcaveMeasure W) ∧ SatisfiesAssumptionA3 W := by
  have hW_sc : StrongConvexOn Set.univ β W := strongConvexOn_of_hessian_lower_bound hW2 hhess
  refine ⟨fun hp ↦ hW_sc.hasFiniteMoment_logConcaveMeasure hβ hp,
    hW_sc.memLp_id_two_logConcaveMeasure hβ, ?_⟩
  rw [satisfiesAssumptionA3_iff]
  obtain ⟨x₀, hx₀, _⟩ := hW_sc.existsUnique_isMinOn_univ hβ
  have hW_half_sc : StrongConvexOn Set.univ (β / 2) (fun y : E ↦ W y / 2) := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq] at hW_sc ⊢
    convert hW_sc.smul (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1; ext y; simp; ring
  have hint1 : Integrable (fun y : E ↦ Real.exp (-W y)) volume := hW_sc.integrable_exp_neg hβ
  have hint2 : Integrable (fun y : E ↦ Real.exp (-W y / 2)) volume := by
    simpa [neg_div] using hW_half_sc.integrable_exp_neg (half_pos hβ)
  have hdom : Integrable (fun y : E ↦ 2 * Real.exp (-W y / 2) + |W x₀| * Real.exp (-W y)) volume :=
    (hint2.const_mul 2).add (hint1.const_mul |W x₀|)
  have hcont : Continuous (fun y : E ↦ W y * Real.exp (-W y)) :=
    hW_sc.continuous_of_univ.mul (Real.continuous_exp.comp hW_sc.continuous_of_univ.neg)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-W y))]
  by_cases hy : 0 ≤ W y
  · rw [abs_of_nonneg hy]
    have hexp_ge : W y / 2 ≤ Real.exp (W y / 2) := by linarith [Real.add_one_le_exp (W y / 2)]
    have hprod : W y * Real.exp (-W y) ≤ 2 * Real.exp (-W y / 2) := by
      calc W y * Real.exp (-W y) ≤ (2 * Real.exp (W y / 2)) * Real.exp (-W y) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = 2 * Real.exp (-W y / 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith [mul_nonneg (abs_nonneg (W x₀)) (Real.exp_pos (-W y)).le]
  · push Not at hy
    have hmin : W x₀ ≤ W y := by
      linarith [hW_sc.le_of_isMinOn_univ hx₀ y, mul_nonneg (half_pos hβ).le (sq_nonneg ‖y - x₀‖)]
    have habs_le : |W y| ≤ |W x₀| := by
      rw [abs_of_neg hy, abs_of_neg (lt_of_le_of_lt hmin hy)]; linarith
    have hprod : |W y| * Real.exp (-W y) ≤ |W x₀| * Real.exp (-W y) :=
      mul_le_mul_of_nonneg_right habs_le (Real.exp_pos _).le
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos (-W y / 2)).le]

end Papers.arxiv_2502_00084

end

end

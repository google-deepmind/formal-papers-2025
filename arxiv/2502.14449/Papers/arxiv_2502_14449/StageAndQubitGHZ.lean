module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert C. Helling, "Bohmian Mechanics fails
   to compute multi-time correlations", arXiv:2502.14449 (v2), https://arxiv.org/abs/2502.14449v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ContinuityTransport
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Setting the Stage: Bohmian Continuity Transport and the Qubit GHZ System

Section 2 (`Setting the stage`) of R. C. Helling, *Bohmian Mechanics fails to compute multi-time
correlations*, `arXiv:2502.14449v2` (`GHZbohm.tex`, L125–289): Schrödinger continuity & Bohmian
equivariance, algebraic GHZ contradiction, and Pauli GHZ realization, proved under standard Lean
axioms.

## Main declarations

* `bohmDensity`, `bohmCurrent`, `bohmVelocity`, `IsClassicalSchrodingerSolution`,
  `isClassicalContinuityEquation_bohmDensity`,
  `bohmDensity_eq_charDensity_of_isClassicalSchrodingerSolution`,
  `bohm_equivariance_integral_on_open`, `bohm_equivariance_integral_on_open_between`,
  `bohm_equivariance_integral_subset`, `bohm_equivariance_integral_image`,
  `planeWave_bohm_equivariance_witness`, `planeWave_bohm_equivariance_proper_subset_witness`:
  Schrödinger probability current conservation and Bohmian equivariance on open domains and
  measurable subsets.
* `ghz_deduce_X_eq_YY`, `ghz_Xprod_eq_sq_and_one`, `ghz_Xc_forced_both_signs`,
  `ghz_no_local_realistic_assignment`, `ghz_no_real_pm_one_assignment`: algebraic GHZ
  contradiction for local realistic $\pm 1$ assignments.
* `hellingPauliYMat`, `hellingPauliYOp`, `qubitGHZState`, `isNormalizedState_qubitGHZState`,
  `pauliXXX_qubitGHZState`, `pauliXYY_qubitGHZState`, `complexExpectation_ghz_products`,
  `complexExpectation_single_pauli_qubitGHZState`, `complexExpectation_two_pauli_qubitGHZState`:
  three-qubit Pauli GHZ eigenstate realization and vanishing 1- and 2-qubit correlations.

## Source correspondence

* `GHZbohm.tex` (`arXiv:2502.14449v2`, Section 2, L125–289): `\label{eq:guidingeq}`, and
  `\label{GHZstate}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_14449

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### 1. Schrödinger Probability Current, Guiding Equation, and Equivariance -/

section BohmianContinuity

open PaperLib.Analysis.PDE TauCeti.PDE

variable {d : ℕ}

/-- Quantum probability density $\rho_\psi(t, x) = |\psi(t, x)|^2$ on $\mathbb{R}^d$. -/
def bohmDensity (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ‖ψ t x‖ ^ 2
/-- Function-level unfolding of `bohmDensity`. -/
theorem bohmDensity_def (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) :
    bohmDensity ψ = fun t x ↦ ‖ψ t x‖ ^ 2 := by rfl
/-- Pointwise evaluation of `bohmDensity`. -/
@[simp, grind =] theorem bohmDensity_apply (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : bohmDensity ψ t x = ‖ψ t x‖ ^ 2 := by rfl

/-- Schrödinger current $j_i(t, x) = \frac{1}{m_i}\mathrm{Im}(\overline{\psi}\,\partial_i\psi)$.
-/
def bohmCurrent (m : Fin d → ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
    (1 / m i) * (starRingEnd ℂ (ψ t x) * partialDeriv i (ψ t) x).im
/-- Definitional expansion of `bohmCurrent`. -/
theorem bohmCurrent_def (m : Fin d → ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : bohmCurrent m ψ t x = (WithLp.equiv 2 (Fin d → ℝ)).symm
      fun i ↦ (1 / m i) * (starRingEnd ℂ (ψ t x) * partialDeriv i (ψ t) x).im := by rfl
/-- Coordinate evaluation of `bohmCurrent`. -/
@[simp, grind =] theorem bohmCurrent_apply (m : Fin d → ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : bohmCurrent m ψ t x i =
      (1 / m i) * (starRingEnd ℂ (ψ t x) * partialDeriv i (ψ t) x).im := by rfl

/-- Guiding velocity:
$v_i(t, x) = \frac{1}{m_i}\mathrm{Im}(\partial_i \psi / \psi)$. -/
def bohmVelocity (m : Fin d → ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (1 / m i) * (partialDeriv i (ψ t) x / ψ t x).im
/-- Definitional expansion of `bohmVelocity`. -/
theorem bohmVelocity_def (m : Fin d → ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : bohmVelocity m ψ t x = (WithLp.equiv 2 (Fin d → ℝ)).symm
      fun i ↦ (1 / m i) * (partialDeriv i (ψ t) x / ψ t x).im := by rfl
/-- Coordinate evaluation of `bohmVelocity`. -/
@[simp, grind =] theorem bohmVelocity_apply (m : Fin d → ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    bohmVelocity m ψ t x i = (1 / m i) * (partialDeriv i (ψ t) x / ψ t x).im := by rfl

/-- Where `ψ t x ≠ 0`, `bohmDensity ψ t x • bohmVelocity m ψ t x = bohmCurrent m ψ t x`. -/
theorem bohmDensity_smul_bohmVelocity (m : Fin d → ℝ)
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : ψ t x ≠ 0) : bohmDensity ψ t x • bohmVelocity m ψ t x = bohmCurrent m ψ t x := by
  ext i; simp only [PiLp.smul_apply, smul_eq_mul, bohmDensity_apply, bohmVelocity_apply,
    bohmCurrent_apply]; rw [mul_left_comm]; congr 1
  have him := congrArg Complex.im (show ((‖ψ t x‖ ^ 2 : ℝ) : ℂ) * (partialDeriv i (ψ t) x /
      ψ t x) = starRingEnd ℂ (ψ t x) * partialDeriv i (ψ t) x by
    rw [Complex.ofReal_pow, ← Complex.conj_mul' (ψ t x), mul_assoc, mul_div_cancel₀ _ hψ])
  rw [Complex.im_ofReal_mul] at him; exact him

/-- Classical $C^2$-in-space solution of $i\partial_t\psi = -\sum_i \frac{1}{2m_i}\partial_i^2\psi
+ V\psi$ on `I × U`. -/
def IsClassicalSchrodingerSolution (m : Fin d → ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ U, HasDerivWithinAt (fun s ↦ ψ s x) ((-Complex.I) * (-∑ i : Fin d,
    ((1 / (2 * m i) : ℝ) : ℂ) * partialDeriv i (partialDeriv i (ψ t)) x +
      (V x : ℂ) * ψ t x)) I t ∧ ContDiffAt ℝ 2 (ψ t) x
/-- Definitional unfolding of `IsClassicalSchrodingerSolution`. -/
theorem isClassicalSchrodingerSolution_def (m : Fin d → ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d))) (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) :
    IsClassicalSchrodingerSolution m V I U ψ = (∀ t ∈ I, ∀ x ∈ U,
      HasDerivWithinAt (fun s ↦ ψ s x) ((-Complex.I) * (-∑ i : Fin d,
        ((1 / (2 * m i) : ℝ) : ℂ) * partialDeriv i (partialDeriv i (ψ t)) x +
          (V x : ℂ) * ψ t x)) I t ∧ ContDiffAt ℝ 2 (ψ t) x) := by rfl
/-- Characterization of `IsClassicalSchrodingerSolution`. -/
@[simp, grind =] theorem isClassicalSchrodingerSolution_iff (m : Fin d → ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) : IsClassicalSchrodingerSolution m V I U ψ ↔
      ∀ t ∈ I, ∀ x ∈ U, HasDerivWithinAt (fun s ↦ ψ s x) ((-Complex.I) * (-∑ i : Fin d,
        ((1 / (2 * m i) : ℝ) : ℂ) * partialDeriv i (partialDeriv i (ψ t)) x +
          (V x : ℂ) * ψ t x)) I t ∧ ContDiffAt ℝ 2 (ψ t) x := by exact Iff.rfl

private lemma differentiableAt_bohmVelocity (m : Fin d → ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) (hfnz : f x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
      (1 / m i) * (partialDeriv i f y / f y).im) x := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.differentiableAt.comp x
    (differentiableAt_pi.mpr fun i ↦ ?_)
  have hdiv : DifferentiableAt ℝ (fun y ↦ partialDeriv i f y / f y) x := by
    convert ((hf.partialDeriv (m := 1) (by norm_num) i).differentiableAt (by norm_num)).mul
      ((hf.differentiableAt (by norm_num)).inv hfnz) using 2; exact (div_eq_mul_inv _ _).symm
  exact (Complex.imCLM.differentiableAt.comp x hdiv).const_mul (1 / m i)

private lemma partialDeriv_bohmCurrent_coord (m : Fin d → ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin d) :
    partialDeriv i (fun y ↦ (1 / m i) * (starRingEnd ℂ (f y) * partialDeriv i f y).im) x =
      (1 / m i) * (starRingEnd ℂ (f x) * partialDeriv i (partialDeriv i f) x).im := by
  have hmul' : HasFDerivAt (fun y ↦ (starRingEnd ℂ (f y) * partialDeriv i f y).im)
      (Complex.imCLM.comp ((starRingEnd ℂ (f x)) • fderiv ℝ (partialDeriv i f) x +
        (partialDeriv i f x) •
          (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)))) x := by
    convert Complex.imCLM.hasFDerivAt.comp x ((Complex.conjCLE.hasFDerivAt.comp x
      (hf.differentiableAt (by norm_num)).hasFDerivAt).mul
      ((hf.partialDeriv (m := 1) (by norm_num) i).differentiableAt (by norm_num)).hasFDerivAt)
      <;> rfl
  change partialDeriv i (fun y ↦ (1 / m i) • (starRingEnd ℂ (f y) * partialDeriv i f y).im) x = _
  rw [partialDeriv_const_smul i (1 / m i) hmul'.differentiableAt, smul_eq_mul,
    partialDeriv_apply, hmul'.fderiv]
  congr 1; simp [partialDeriv_apply]; ring

private lemma hasDerivWithinAt_norm_sq {g : ℝ → ℂ} {g' : ℂ} {I : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g g' I t) :
    HasDerivWithinAt (fun s ↦ ‖g s‖ ^ 2) (2 * (starRingEnd ℂ (g t) * g').re) I t := by
  have hfun : (fun s ↦ ‖g s‖ ^ 2) = fun s ↦ (starRingEnd ℂ (g s) * g s).re := by
    funext s; rw [← Complex.ofReal_re (‖g s‖ ^ 2), Complex.ofReal_pow, ← Complex.conj_mul']
  have hre : (starRingEnd ℂ g' * g t + starRingEnd ℂ (g t) * g').re =
      2 * (starRingEnd ℂ (g t) * g').re := by
    rw [Complex.add_re, ← Complex.conj_re (starRingEnd ℂ g' * g t),
      show starRingEnd ℂ (starRingEnd ℂ g' * g t) = starRingEnd ℂ (g t) * g' by simp [mul_comm],
      two_mul]
  exact hfun ▸ hre ▸ Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
    ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hg).mul hg)

/-- **Conservation of the Schrödinger probability current**: on any open
nonvanishing region `U`, `bohmDensity ψ` solves `IsClassicalContinuityEquation
(bohmVelocity m ψ) I U (bohmDensity ψ)`. -/
theorem isClassicalContinuityEquation_bohmDensity
    {m : Fin d → ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ} (hU : IsOpen U) (hm : ∀ i, m i ≠ 0)
    (hsol : IsClassicalSchrodingerSolution m V I U ψ)
    (hψ_ne : ∀ t ∈ I, ∀ x ∈ U, ψ t x ≠ 0) :
    IsClassicalContinuityEquation (bohmVelocity m ψ) I U (bohmDensity ψ) := by
  intro t ht x hx; obtain ⟨hdt, hcx⟩ := hsol t ht x hx
  let rhs : ℂ := -∑ i : Fin d, ((1 / (2 * m i) : ℝ) : ℂ) *
    partialDeriv i (partialDeriv i (ψ t)) x + (V x : ℂ) * ψ t x
  have hdiv_eq : spatialDiv (fun y ↦ bohmDensity ψ t y • bohmVelocity m ψ t y) x =
      spatialDiv (bohmCurrent m ψ t) x := Finset.sum_congr rfl fun i _ ↦
    partialDeriv_congr_nhds i (by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [bohmDensity_smul_bohmVelocity m (hψ_ne t ht y hy)])
  have hsum : starRingEnd ℂ (ψ t x) * ((-Complex.I) * rhs) = (∑ i : Fin d, Complex.I *
      (((1 / (2 * m i) : ℝ) : ℂ) * (starRingEnd ℂ (ψ t x) *
        partialDeriv i (partialDeriv i (ψ t)) x))) -
      Complex.I * (((V x * ‖ψ t x‖ ^ 2 : ℝ) : ℂ)) := by
    have hV : starRingEnd ℂ (ψ t x) * (Complex.I * ((V x : ℂ) * ψ t x)) =
        Complex.I * (((V x * ‖ψ t x‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul' (ψ t x)]; ring
    simp only [rhs, mul_add, mul_neg, neg_mul, hV, Finset.mul_sum, Finset.sum_neg_distrib,
      neg_neg]; rw [← sub_eq_add_neg]
    exact congrArg (· - _) (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hslope : 2 * (starRingEnd ℂ (ψ t x) * ((-Complex.I) * rhs)).re =
      -spatialDiv (fun y ↦ bohmDensity ψ t y • bohmVelocity m ψ t y) x := by
    rw [hdiv_eq, show spatialDiv (bohmCurrent m ψ t) x = ∑ i : Fin d, (1 / m i) *
      (starRingEnd ℂ (ψ t x) * partialDeriv i (partialDeriv i (ψ t)) x).im from
      Finset.sum_congr rfl fun i _ ↦ partialDeriv_bohmCurrent_coord m hcx i,
      hsum, Complex.sub_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, sub_zero,
      Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.I_mul_re, Complex.im_ofReal_mul, mul_neg, ← mul_assoc,
      show 2 * (1 / (2 * m i)) = 1 / m i by field_simp [hm i]]
  have hfun : bohmDensity ψ t = fun y ↦ (starRingEnd ℂ (ψ t y) * ψ t y).re := funext fun y ↦ by
    rw [bohmDensity_apply, ← Complex.ofReal_re (‖ψ t y‖ ^ 2), Complex.ofReal_pow,
      ← Complex.conj_mul']
  have hf1 := hcx.differentiableAt (by norm_num)
  exact ⟨hslope ▸ hasDerivWithinAt_norm_sq hdt, hfun ▸ Complex.reCLM.differentiableAt.comp
    x ((Complex.conjCLE.differentiableAt.comp x hf1).mul hf1),
    differentiableAt_bohmVelocity m hcx (hψ_ne t ht x hx)⟩

/-- `derivWithin`-based Schrödinger continuity theorem for $C^2$ wavefunctions. -/
theorem isClassicalContinuityEquation_bohmDensity_of_derivWithin
    {m : Fin d → ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ} (hU : IsOpen U) (hm : ∀ i, m i ≠ 0)
    (hψ_space : ∀ t ∈ I, ContDiffOn ℝ 2 (ψ t) U)
    (ht_diff : ∀ t ∈ I, ∀ x ∈ U, DifferentiableWithinAt ℝ (fun s ↦ ψ s x) I t)
    (hψ_ne : ∀ t ∈ I, ∀ x ∈ U, ψ t x ≠ 0)
    (hpde : ∀ t ∈ I, ∀ x ∈ U, Complex.I * derivWithin (fun s ↦ ψ s x) I t =
      -∑ i : Fin d, ((1 / (2 * m i) : ℝ) : ℂ) * partialDeriv i (partialDeriv i (ψ t)) x +
        (V x : ℂ) * ψ t x) :
    IsClassicalContinuityEquation (bohmVelocity m ψ) I U (bohmDensity ψ) :=
  isClassicalContinuityEquation_bohmDensity (V := V) hU hm (fun t ht x hx ↦
    ⟨(show derivWithin (fun s ↦ ψ s x) I t = (-Complex.I) * (-∑ i : Fin d,
      ((1 / (2 * m i) : ℝ) : ℂ) * partialDeriv i (partialDeriv i (ψ t)) x + (V x : ℂ) * ψ t x) by
      rw [← hpde t ht x hx, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]) ▸
      (ht_diff t ht x hx).hasDerivWithinAt, (hψ_space t ht).contDiffAt (hU.mem_nhds hx)⟩) hψ_ne

/-- **Bohmian density conservation from Schrödinger's PDE**: on a convex
time interval `I` and open nonvanishing spatial domain `U`, any `C¹`-in-`(t,x)` classical
Schrödinger solution `ψ` with characteristic flow `ξ` satisfies
`bohmDensity ψ t₂ x = bohmDensity ψ t₁ (ξ t₂ x t₁) * det D_x(ξ t₂ · t₁)(x)` and positive Jacobian
determinant. -/
theorem bohmDensity_eq_pullback_det_of_isClassicalSchrodingerSolution
    {m : Fin d → ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {t₁ t₂ : ℝ} (hI : Convex ℝ I) (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (hU : IsOpen U)
    (hm : ∀ i, m i ≠ 0) (hsol : IsClassicalSchrodingerSolution m V I U ψ)
    (hψ_ne : ∀ s ∈ I, ∀ y ∈ U, ψ s y ≠ 0)
    (hψ_diff : DifferentiableOn ℝ (Function.uncurry ψ) (I ×ˢ U))
    (hξ : IsCharFlowOn (bohmVelocity m ψ) I U ξ)
    (hξ_diff : ∀ y ∈ U, ∀ τ ∈ I, DifferentiableAt ℝ (fun z ↦ ξ t₂ z τ) y)
    (hξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ξ t₂ p.1 p.2) (U ×ˢ I))
    (hDξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fderiv ℝ (fun z ↦ ξ t₂ z p.2) p.1) (U ×ˢ I))
    (hDv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (bohmVelocity m ψ p.1) p.2) (I ×ˢ U))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    bohmDensity ψ t₂ x =
      bohmDensity ψ t₁ (ξ t₂ x t₁) * (fderiv ℝ (fun y ↦ ξ t₂ y t₁) x).det ∧
      0 < (fderiv ℝ (fun y ↦ ξ t₂ y t₁) x).det := by
  let v := bohmVelocity m ψ
  let q := bohmDensity ψ
  have hcont : IsClassicalContinuityEquation v I U q :=
    isClassicalContinuityEquation_bohmDensity hU hm hsol hψ_ne
  have hvar : ∀ s ∈ I, HasDerivWithinAt (fun r ↦ fderiv ℝ (fun y ↦ ξ t₂ y r) x)
      ((fderiv ℝ (v s) (ξ t₂ x s)).comp (fderiv ℝ (fun y ↦ ξ t₂ y s) x)) I s := by
    intro s hs
    have hcomp_cont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (fderiv ℝ (v p.2) (ξ t₂ p.1 p.2)).comp (fderiv ℝ (fun z ↦ ξ t₂ z p.2) p.1))
        (U ×ˢ I) := by
      have hmap : MapsTo (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.2, ξ t₂ p.1 p.2))
          (U ×ˢ I) (I ×ˢ U) :=
        fun p hp ↦ ⟨hp.2, hξ.mem ht₂ hp.1 hp.2⟩
      exact (hDv_cont.comp (continuousOn_snd.prodMk hξ_cont) hmap).clm_comp hDξ_cont
    have hmem_nhds : U ×ˢ I ∈ nhdsWithin (x, s) (univ ×ˢ I) := by
      have heq : (univ ×ˢ I) ∩ (U ×ˢ (univ : Set ℝ)) = U ×ˢ I := by
        ext ⟨a, b⟩; simp [and_comm]
      rw [← heq]
      exact inter_mem_nhdsWithin (univ ×ˢ I)
        ((hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)
    exact hasDerivWithinAt_fderiv_charFlow hI hU hξ ht₂ hs hx hξ_diff
      (fun y hy τ hτ ↦ (hcont τ hτ y hy).2.2)
      ((hcomp_cont (x, s) ⟨hx, hs⟩).mono_of_mem_nhdsWithin hmem_nhds)
  have hγ_cont : ContinuousOn (fun s ↦ ξ t₂ x s) I :=
    fun s hs ↦ (hξ.hasDerivWithinAt ht₂ hx hs).continuousWithinAt
  have hDv_path : ContinuousOn (fun s ↦ fderiv ℝ (v s) (ξ t₂ x s)) I :=
    hDv_cont.comp (continuousOn_id.prodMk hγ_cont) fun s hs ↦ ⟨hs, hξ.mem ht₂ hx hs⟩
  have hdet_exp : ∀ τ ∈ I,
      (fderiv ℝ (fun y ↦ ξ t₂ y τ) x).det =
        Real.exp (∫ u in t₂..τ, spatialDiv (v u) (ξ t₂ x u)) :=
    fun τ hτ ↦ det_fderiv_charFlow_eq_exp_integral_spatialDiv hI.ordConnected hU hξ ht₂ hτ hx
      (fun s hs ↦ (hcont s hs _ (hξ.mem ht₂ hx hs)).2.2) hvar hDv_path
  have hdet_pos : 0 < (fderiv ℝ (fun y ↦ ξ t₂ y t₁) x).det := by
    rw [hdet_exp t₁ ht₁]
    exact Real.exp_pos _
  refine ⟨?_, hdet_pos⟩
  by_cases hne : t₁ = t₂
  · subst hne
    have hev : (fun y ↦ ξ t₁ y t₁) =ᶠ[𝓝 x] fun y ↦ y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hξ.init ht₁ hy
    rw [hξ.init ht₁ hx, hev.fderiv_eq, fderiv_fun_id]
    change q t₁ x = q t₁ x * LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)
    simp
  · let J : Set ℝ := uIcc t₂ t₁
    have hJ_sub : J ⊆ I := hI.ordConnected.uIcc_subset ht₂ ht₁
    have hJ_u : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (inf_lt_sup.mpr (Ne.symm hne))
    have hq_diff : DifferentiableOn ℝ (Function.uncurry q) (I ×ˢ U) := by
      intro p hp
      have hψp := hψ_diff p hp
      have hmul : DifferentiableWithinAt ℝ
          (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            Complex.reCLM (Complex.conjCLE (Function.uncurry ψ p) * Function.uncurry ψ p))
          (I ×ˢ U) p :=
        Complex.reCLM.differentiableAt.comp_differentiableWithinAt p
          ((Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp_differentiableWithinAt p
            hψp).mul hψp)
      have hfun : Function.uncurry q = fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          Complex.reCLM (Complex.conjCLE (Function.uncurry ψ p) * Function.uncurry ψ p) := by
        ext ⟨s, y⟩
        change bohmDensity ψ s y = (starRingEnd ℂ (ψ s y) * ψ s y).re
        rw [bohmDensity_apply, ← Complex.ofReal_re (‖ψ s y‖ ^ 2), Complex.ofReal_pow,
          ← Complex.conj_mul']
      exact hfun ▸ hmul
    have hq_along : ∀ s ∈ J, HasDerivWithinAt (fun r ↦ q r (ξ t₂ x r))
        (-(q s (ξ t₂ x s) * spatialDiv (v s) (ξ t₂ x s))) J s := by
      intro s hs
      have hsI : s ∈ I := hJ_sub hs
      let y := ξ t₂ x s
      have hy : y ∈ U := hξ.mem ht₂ hx hsI
      let L := fderivWithin ℝ (Function.uncurry q) (J ×ˢ U) (s, y)
      have hq_fd : HasFDerivWithinAt (Function.uncurry q) L (J ×ˢ U) (s, y) :=
        ((hq_diff.mono (prod_mono_left hJ_sub)) (s, y) ⟨hs, hy⟩).hasFDerivWithinAt
      have htime_L : HasDerivWithinAt (fun r ↦ q r y) (L (1, 0)) J s := by
        have hmap : MapsTo (fun r : ℝ ↦ (r, y)) J (J ×ˢ U) := fun r hr ↦ ⟨hr, hy⟩
        have hcurve : HasDerivWithinAt (fun r : ℝ ↦ (r, y))
            (1, (0 : EuclideanSpace ℝ (Fin d))) J s :=
          (hasDerivWithinAt_id s J).prodMk (hasDerivWithinAt_const s J y)
        simpa only [Function.comp_def, Function.uncurry] using
          hq_fd.comp_hasDerivWithinAt s hcurve hmap
      have htime_pde : HasDerivWithinAt (fun r ↦ q r y)
          (-(⟪spatialGrad (q s) y, v s y⟫_ℝ + q s y * spatialDiv (v s) y)) J s := by
        have hpde := (hcont s hsI y hy).1.mono hJ_sub
        rwa [spatialDiv_smul (hcont s hsI y hy).2.1 (hcont s hsI y hy).2.2] at hpde
      have hL10 : L (1, 0) = -(⟪spatialGrad (q s) y, v s y⟫_ℝ + q s y * spatialDiv (v s) y) :=
        (hJ_u s hs).eq_deriv J htime_L htime_pde
      have hqs_at : HasFDerivAt (q s) (L.comp (ContinuousLinearMap.inr ℝ ℝ _)) y := by
        have hmap : MapsTo (fun z : EuclideanSpace ℝ (Fin d) ↦ (s, z)) U (J ×ˢ U) :=
          fun z hz ↦ ⟨hs, hz⟩
        have hinner : HasFDerivWithinAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (s, z))
            (ContinuousLinearMap.inr ℝ ℝ _) U y :=
          ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)).hasFDerivWithinAt
        exact (hq_fd.comp y hinner hmap).hasFDerivAt (hU.mem_nhds hy)
      have hL0v : L (0, v s y) = ⟪spatialGrad (q s) y, v s y⟫_ℝ := by
        rw [spatialGrad_eq_gradient, inner_gradient_left, hqs_at.fderiv]
        rfl
      have hL1v : L ((1 : ℝ), v s y) = -(q s y * spatialDiv (v s) y) := by
        have hadd : ((1 : ℝ), v s y) =
            ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) + ((0 : ℝ), v s y) := by
          ext <;> simp
        rw [show L ((1 : ℝ), v s y) =
            L (((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) + ((0 : ℝ), v s y)) from
          congrArg L hadd, map_add, hL10, hL0v]
        ring
      have hmap : MapsTo (fun r : ℝ ↦ (r, ξ t₂ x r)) J (J ×ˢ U) :=
        fun r hr ↦ ⟨hr, hξ.mem ht₂ hx (hJ_sub hr)⟩
      have hcurve : HasDerivWithinAt (fun r ↦ (r, ξ t₂ x r)) (1, v s y) J s :=
        (hasDerivWithinAt_id s J).prodMk ((hξ.hasDerivWithinAt ht₂ hx hsI).mono hJ_sub)
      simpa only [Function.comp_def, Function.uncurry, hL1v] using
        hq_fd.comp_hasDerivWithinAt s hcurve hmap
    let a₀ : ℝ := t₂ ⊓ t₁
    let b₀ : ℝ := t₂ ⊔ t₁
    have h₀ : a₀ ≤ b₀ := inf_le_sup
    let g_ext : ℝ → ℝ := fun u ↦
      ∑ i : Fin d, (fderiv ℝ (v (projIcc a₀ b₀ h₀ u)) (ξ t₂ x (projIcc a₀ b₀ h₀ u))
        (EuclideanSpace.single i 1)) i
    have hg_ext_cont : Continuous g_ext := by
      have hproj_cont : Continuous (fun u : ℝ ↦ (projIcc a₀ b₀ h₀ u : ℝ)) :=
        continuous_subtype_val.comp continuous_projIcc
      have hDv_J : ContinuousOn (fun u ↦ fderiv ℝ (v u) (ξ t₂ x u)) J := hDv_path.mono hJ_sub
      have hDv_ext : Continuous
          (fun u : ℝ ↦ fderiv ℝ (v (projIcc a₀ b₀ h₀ u)) (ξ t₂ x (projIcc a₀ b₀ h₀ u))) :=
        hDv_J.comp_continuous hproj_cont fun u ↦ (projIcc a₀ b₀ h₀ u).2
      have hterm : ∀ i : Fin d, Continuous (fun u : ℝ ↦
          (fderiv ℝ (v (projIcc a₀ b₀ h₀ u)) (ξ t₂ x (projIcc a₀ b₀ h₀ u))
            (EuclideanSpace.single i 1)) i) := fun i ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace.single i (1 : ℝ))).continuous.comp hDv_ext)
      change Continuous (fun u ↦ ∑ i : Fin d,
        (fderiv ℝ (v (projIcc a₀ b₀ h₀ u)) (ξ t₂ x (projIcc a₀ b₀ h₀ u))
          (EuclideanSpace.single i 1)) i)
      fun_prop
    have hdiv_eq : ∀ u ∈ J, g_ext u = spatialDiv (v u) (ξ t₂ x u) := fun u hu ↦ by
      have hp : (projIcc a₀ b₀ h₀ u : ℝ) = u := by
        simpa only [a₀, b₀] using congrArg Subtype.val (projIcc_of_mem h₀ hu)
      dsimp only [g_ext]
      simp_rw [hp]
      rw [spatialDiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [partialDeriv_proj i i (hcont u (hJ_sub hu) _ (hξ.mem ht₂ hx (hJ_sub hu))).2.2,
        partialDeriv_apply]
    have hdet_deriv : ∀ s ∈ J, HasDerivWithinAt (fun r ↦ (fderiv ℝ (fun y ↦ ξ t₂ y r) x).det)
        ((fderiv ℝ (fun y ↦ ξ t₂ y s) x).det * spatialDiv (v s) (ξ t₂ x s)) J s := by
      intro s hs
      have hprim : HasDerivWithinAt (fun r ↦ ∫ u in t₂..r, g_ext u) (g_ext s) J s :=
        (hg_ext_cont.integral_hasStrictDerivAt t₂ s).hasDerivAt.hasDerivWithinAt
      have hexp := hprim.exp
      have h_int : ∀ r ∈ J, (fderiv ℝ (fun y ↦ ξ t₂ y r) x).det =
          Real.exp (∫ u in t₂..r, g_ext u) := fun r hr ↦ by
        rw [hdet_exp r (hJ_sub hr)]
        congr 1
        exact (intervalIntegral.integral_congr fun u hu ↦
          hdiv_eq u (uIcc_subset_Icc left_mem_uIcc hr hu)).symm
      rw [hdiv_eq s hs, ← h_int s hs] at hexp
      exact hexp.congr h_int (h_int s hs)
    let g : ℝ → ℝ := fun r ↦ q r (ξ t₂ x r) * (fderiv ℝ (fun y ↦ ξ t₂ y r) x).det
    have hg_deriv : ∀ s ∈ J, HasDerivWithinAt g 0 J s := fun s hs ↦ by
      have hmul := (hq_along s hs).mul (hdet_deriv s hs)
      refine hmul.congr_deriv ?_
      ring
    have hconst := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
      (fun _ _ ↦ norm_zero.le) (convex_uIcc t₂ t₁) right_mem_uIcc left_mem_uIcc
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
    have hev : (fun y ↦ ξ t₂ y t₂) =ᶠ[𝓝 x] fun y ↦ y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hξ.init ht₂ hy
    have hgt₂ : g t₂ = q t₂ x := by
      dsimp only [g]
      rw [hξ.init ht₂ hx, hev.fderiv_eq, fderiv_fun_id]
      change q t₂ x * LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) = q t₂ x
      simp
    exact hgt₂.symm.trans hconst

/-- `t₁ = 0` specialization of
`bohmDensity_eq_pullback_det_of_isClassicalSchrodingerSolution` producing
`charDensity (bohmDensity ψ 0) ξ t x` directly from Schrödinger's PDE. -/
theorem bohmDensity_eq_charDensity_of_isClassicalSchrodingerSolution
    {m : Fin d → ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} (hI : Convex ℝ I) (h0 : 0 ∈ I) (ht : t ∈ I) (hU : IsOpen U)
    (hm : ∀ i, m i ≠ 0) (hsol : IsClassicalSchrodingerSolution m V I U ψ)
    (hψ_ne : ∀ s ∈ I, ∀ y ∈ U, ψ s y ≠ 0)
    (hψ_diff : DifferentiableOn ℝ (Function.uncurry ψ) (I ×ˢ U))
    (hξ : IsCharFlowOn (bohmVelocity m ψ) I U ξ)
    (hξ_diff : ∀ y ∈ U, ∀ τ ∈ I, DifferentiableAt ℝ (fun z ↦ ξ t z τ) y)
    (hξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ξ t p.1 p.2) (U ×ˢ I))
    (hDξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fderiv ℝ (fun z ↦ ξ t z p.2) p.1) (U ×ˢ I))
    (hDv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (bohmVelocity m ψ p.1) p.2) (I ×ˢ U))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    bohmDensity ψ t x = charDensity (bohmDensity ψ 0) ξ t x ∧
      0 < (fderiv ℝ (fun y ↦ ξ t y 0) x).det :=
  bohmDensity_eq_pullback_det_of_isClassicalSchrodingerSolution hI h0 ht hU hm hsol hψ_ne
    hψ_diff hξ hξ_diff hξ_cont hDξ_cont hDv_cont hx

/-- **Two-time Bohmian equivariance on an open domain `U`** (`\label{eq:guidingeq}`, `L148–156`):
deriving probability density transport from `IsClassicalSchrodingerSolution` via current
conservation, expectations of observables `F` supported in `U` transport along `y ↦ ξ t₁ y t₂`
for any `t₁, t₂ ∈ I`. -/
theorem bohm_equivariance_integral_on_open_between
    {m : Fin d → ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {t₁ t₂ : ℝ}
    (hI : Convex ℝ I) (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (hU : IsOpen U) (hm : ∀ i, m i ≠ 0)
    (hsol : IsClassicalSchrodingerSolution m V I U ψ)
    (hψ_ne : ∀ s ∈ I, ∀ y ∈ U, ψ s y ≠ 0)
    (hψ_diff : DifferentiableOn ℝ (Function.uncurry ψ) (I ×ˢ U))
    (hξ : IsCharFlowOn (bohmVelocity m ψ) I U ξ)
    (hcocycle : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ x ∈ U, ξ b (ξ a x b) c = ξ a x c)
    (hξ_diff : ∀ y ∈ U, ∀ τ ∈ I, DifferentiableAt ℝ (fun z ↦ ξ t₂ z τ) y)
    (hξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ξ t₂ p.1 p.2) (U ×ˢ I))
    (hDξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fderiv ℝ (fun z ↦ ξ t₂ z p.2) p.1) (U ×ˢ I))
    (hDv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (bohmVelocity m ψ p.1) p.2) (I ×ˢ U))
    (hF : ∀ x ∉ U, F x = 0) :
    ∫ x in U, F x * bohmDensity ψ t₂ x = ∫ y in U, F (ξ t₁ y t₂) * bohmDensity ψ t₁ y := by
  let ξ' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun a x b ↦ ξ (t₁ + a) x (t₁ + b)
  let q₀ := U.indicator (bohmDensity ψ t₁)
  have hback : ∀ x ∈ U, ξ' (t₂ - t₁) x 0 ∈ U := fun x hx ↦ by
    simpa [ξ', add_sub_cancel, add_zero] using hξ.mem ht₂ hx ht₁
  have hfwd : ∀ y ∈ U, ξ' 0 y (t₂ - t₁) ∈ U := fun y hy ↦ by
    simpa [ξ', add_zero, add_sub_cancel] using hξ.mem ht₁ hy ht₂
  have hleft : ∀ x ∈ U, ξ' 0 (ξ' (t₂ - t₁) x 0) (t₂ - t₁) = x := fun x hx ↦ by
    simpa [ξ', add_zero, add_sub_cancel] using
      (hcocycle t₂ ht₂ t₁ ht₁ t₂ ht₂ x hx).trans (hξ.init ht₂ hx)
  have hright : ∀ y ∈ U, ξ' (t₂ - t₁) (ξ' 0 y (t₂ - t₁)) 0 = y := fun y hy ↦ by
    simpa [ξ', add_zero, add_sub_cancel] using
      (hcocycle t₁ ht₁ t₂ ht₂ t₁ ht₁ y hy).trans (hξ.init ht₁ hy)
  have hdiff' : ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ ξ' (t₂ - t₁) y 0) x := fun x hx ↦ by
    simpa only [ξ', add_sub_cancel, add_zero] using hξ_diff x hx t₁ ht₁
  have hdet' : ∀ x ∈ U, 0 ≤ (fderiv ℝ (fun y ↦ ξ' (t₂ - t₁) y 0) x).det := fun x hx ↦ by
    have hpos := (bohmDensity_eq_pullback_det_of_isClassicalSchrodingerSolution hI ht₁ ht₂ hU hm
      hsol hψ_ne hψ_diff hξ hξ_diff hξ_cont hDξ_cont hDv_cont hx).2
    simpa only [ξ', add_sub_cancel, add_zero] using hpos.le
  have hLHS : ∫ x in U, F x * bohmDensity ψ t₂ x =
      ∫ x in U, F x * charDensity q₀ ξ' (t₂ - t₁) x :=
    setIntegral_congr_fun hU.measurableSet fun x hx ↦ by
      have hpb := (bohmDensity_eq_pullback_det_of_isClassicalSchrodingerSolution hI ht₁ ht₂ hU hm
        hsol hψ_ne hψ_diff hξ hξ_diff hξ_cont hDξ_cont hDv_cont hx).1
      rw [hpb, charDensity_apply]
      have heq_y : ξ' (t₂ - t₁) x 0 = ξ t₂ x t₁ := by simp [ξ']
      have hfd_eq : fderiv ℝ (fun y ↦ ξ' (t₂ - t₁) y 0) x = fderiv ℝ (fun y ↦ ξ t₂ y t₁) x := by
        simp only [ξ', add_sub_cancel, add_zero]
      rw [heq_y, hfd_eq]
      simp [q₀, Set.indicator_of_mem (hξ.mem ht₂ hx ht₁)]
  have hRHS : ∫ y in U, F (ξ' 0 y (t₂ - t₁)) * q₀ y =
      ∫ y in U, F (ξ t₁ y t₂) * bohmDensity ψ t₁ y :=
    setIntegral_congr_fun hU.measurableSet fun y hy ↦ by
      have heq_y : ξ' 0 y (t₂ - t₁) = ξ t₁ y t₂ := by simp [ξ']
      rw [heq_y]
      simp [q₀, Set.indicator_of_mem hy]
  rw [hLHS, integral_mul_charDensity_eq hU hU.measurableSet Subset.rfl hback hfwd hleft hright
    hdiff' hdet' hF (fun y hy ↦ Set.indicator_of_notMem hy _), hRHS]

/-- **Bohmian equivariance on an open domain `U`** (`L148–156`): deriving density conservation from
`IsClassicalSchrodingerSolution`, expectations of observables `F` supported in `U` transport along
`y ↦ ξ 0 y t`. -/
theorem bohm_equivariance_integral_on_open
    {m : Fin d → ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (hI : Convex ℝ I) (h0 : 0 ∈ I) (ht : t ∈ I) (hU : IsOpen U) (hm : ∀ i, m i ≠ 0)
    (hsol : IsClassicalSchrodingerSolution m V I U ψ)
    (hψ_ne : ∀ s ∈ I, ∀ y ∈ U, ψ s y ≠ 0)
    (hψ_diff : DifferentiableOn ℝ (Function.uncurry ψ) (I ×ˢ U))
    (hξ : IsCharFlowOn (bohmVelocity m ψ) I U ξ)
    (hcocycle : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ x ∈ U, ξ b (ξ a x b) c = ξ a x c)
    (hξ_diff : ∀ y ∈ U, ∀ τ ∈ I, DifferentiableAt ℝ (fun z ↦ ξ t z τ) y)
    (hξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ξ t p.1 p.2) (U ×ˢ I))
    (hDξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fderiv ℝ (fun z ↦ ξ t z p.2) p.1) (U ×ˢ I))
    (hDv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (bohmVelocity m ψ p.1) p.2) (I ×ˢ U))
    (hF : ∀ x ∉ U, F x = 0) :
    ∫ x in U, F x * bohmDensity ψ t x = ∫ y in U, F (ξ 0 y t) * bohmDensity ψ 0 y :=
  bohm_equivariance_integral_on_open_between hI h0 ht hU hm hsol hψ_ne hψ_diff hξ hcocycle
    hξ_diff hξ_cont hDξ_cont hDv_cont hF

/-- **Bohmian equivariance on a measurable subset `𝒳 ⊆ U`** (`L148–156`): deriving density
conservation from `IsClassicalSchrodingerSolution`, expectations over `𝒳` transport to the
time-`0` Lagrangian preimage `(fun x ↦ ξ t x 0) '' 𝒳` along `ξ 0 · t`. -/
theorem bohm_equivariance_integral_subset
    {m : Fin d → ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U 𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (hI : Convex ℝ I) (h0 : 0 ∈ I) (ht : t ∈ I) (hU : IsOpen U) (hm : ∀ i, m i ≠ 0)
    (hsol : IsClassicalSchrodingerSolution m V I U ψ)
    (hψ_ne : ∀ s ∈ I, ∀ y ∈ U, ψ s y ≠ 0)
    (hψ_diff : DifferentiableOn ℝ (Function.uncurry ψ) (I ×ˢ U))
    (hξ : IsCharFlowOn (bohmVelocity m ψ) I U ξ)
    (hcocycle : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ x ∈ U, ξ b (ξ a x b) c = ξ a x c)
    (h𝒳_meas : MeasurableSet 𝒳) (h𝒳_sub : 𝒳 ⊆ U)
    (hξ_diff : ∀ y ∈ U, ∀ τ ∈ I, DifferentiableAt ℝ (fun z ↦ ξ t z τ) y)
    (hξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ξ t p.1 p.2) (U ×ˢ I))
    (hDξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fderiv ℝ (fun z ↦ ξ t z p.2) p.1) (U ×ˢ I))
    (hDv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (bohmVelocity m ψ p.1) p.2) (I ×ˢ U)) :
    ∫ x in 𝒳, F x * bohmDensity ψ t x =
      ∫ y in (fun x ↦ ξ t x 0) '' 𝒳, F (ξ 0 y t) * bohmDensity ψ 0 y := by
  have hpb : ∀ x ∈ U, bohmDensity ψ t x = charDensity (bohmDensity ψ 0) ξ t x ∧
      0 < (fderiv ℝ (fun y ↦ ξ t y 0) x).det := fun x hx ↦
    bohmDensity_eq_charDensity_of_isClassicalSchrodingerSolution hI h0 ht hU hm hsol hψ_ne
      hψ_diff hξ hξ_diff hξ_cont hDξ_cont hDv_cont hx
  have hinv : ∀ x ∈ 𝒳, ξ 0 (ξ t x 0) t = x := fun x hx ↦
    (hcocycle t ht 0 h0 t ht x (h𝒳_sub hx)).trans (hξ.init ht (h𝒳_sub hx))
  have hinj : InjOn (fun y ↦ ξ t y 0) 𝒳 := fun x₁ hx₁ x₂ hx₂ h ↦ by
    dsimp only at h
    calc x₁ = ξ 0 (ξ t x₁ 0) t := (hinv x₁ hx₁).symm
      _ = ξ 0 (ξ t x₂ 0) t := by rw [h]
      _ = x₂ := hinv x₂ hx₂
  have himg := integral_smul_charDensity_eq_image_of_isAddHaarMeasure volume h𝒳_meas
    (fun x hx ↦ hξ_diff x (h𝒳_sub hx) 0 h0) (fun x hx ↦ (hpb x (h𝒳_sub hx)).2.le)
    hinj hinv (q₀ := bohmDensity ψ 0) (V := F)
  have hLHS : ∫ x in 𝒳, F x * bohmDensity ψ t x =
      ∫ x in 𝒳, charDensity (bohmDensity ψ 0) ξ t x • F x :=
    setIntegral_congr_fun h𝒳_meas fun x hx ↦ by
      rw [(hpb x (h𝒳_sub hx)).1, smul_eq_mul, mul_comm]
  have hRHS : ∫ y in (fun x ↦ ξ t x 0) '' 𝒳, bohmDensity ψ 0 y • F (ξ 0 y t) =
      ∫ y in (fun x ↦ ξ t x 0) '' 𝒳, F (ξ 0 y t) * bohmDensity ψ 0 y :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [smul_eq_mul, mul_comm])
  exact hLHS.trans (himg.trans hRHS)

/-- **Forward-image Bohmian equivariance on a measurable subset `𝒳₀ ⊆ U`** (`L148–156`): for any
measurable initial region `𝒳₀ ⊆ U`, expectations over the time-`t` image `(fun y ↦ ξ 0 y t) '' 𝒳₀`
agree with expectations over `𝒳₀` of `F (ξ 0 y t)`. -/
theorem bohm_equivariance_integral_image
    {m : Fin d → ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U 𝒳₀ : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (hI : Convex ℝ I) (h0 : 0 ∈ I) (ht : t ∈ I) (hU : IsOpen U) (hm : ∀ i, m i ≠ 0)
    (hsol : IsClassicalSchrodingerSolution m V I U ψ)
    (hψ_ne : ∀ s ∈ I, ∀ y ∈ U, ψ s y ≠ 0)
    (hψ_diff : DifferentiableOn ℝ (Function.uncurry ψ) (I ×ˢ U))
    (hξ : IsCharFlowOn (bohmVelocity m ψ) I U ξ)
    (hcocycle : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ x ∈ U, ξ b (ξ a x b) c = ξ a x c)
    (h𝒳₀_meas : MeasurableSet 𝒳₀) (h𝒳₀_sub : 𝒳₀ ⊆ U)
    (hξ_diff : ∀ y ∈ U, ∀ τ ∈ I, DifferentiableAt ℝ (fun z ↦ ξ t z τ) y)
    (hξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ξ t p.1 p.2) (U ×ˢ I))
    (hDξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fderiv ℝ (fun z ↦ ξ t z p.2) p.1) (U ×ˢ I))
    (hDv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (bohmVelocity m ψ p.1) p.2) (I ×ˢ U)) :
    ∫ x in (fun y ↦ ξ 0 y t) '' 𝒳₀, F x * bohmDensity ψ t x =
      ∫ y in 𝒳₀, F (ξ 0 y t) * bohmDensity ψ 0 y := by
  let 𝒳 : Set (EuclideanSpace ℝ (Fin d)) := (fun y ↦ ξ 0 y t) '' 𝒳₀
  have h𝒳_eq : 𝒳 = U ∩ (fun x ↦ ξ t x 0) ⁻¹' 𝒳₀ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyU : y ∈ U := h𝒳₀_sub hy
      refine ⟨hξ.mem h0 hyU ht, ?_⟩
      change ξ t (ξ 0 y t) 0 ∈ 𝒳₀
      rw [hcocycle 0 h0 t ht 0 h0 y hyU, hξ.init h0 hyU]
      exact hy
    · rintro ⟨hxU, hx⟩
      exact ⟨ξ t x 0, hx, (hcocycle t ht 0 h0 t ht x hxU).trans (hξ.init ht hxU)⟩
  have h𝒳_sub : 𝒳 ⊆ U := h𝒳_eq ▸ inter_subset_left
  have hcont_sub : Continuous (fun x : U ↦ ξ t x.1 0) :=
    continuousOn_iff_continuous_domRestrict.mp
      (hξ_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, h0⟩)
  have h𝒳_meas : MeasurableSet 𝒳 := by
    rw [h𝒳_eq, show U ∩ (fun x ↦ ξ t x 0) ⁻¹' 𝒳₀ =
        Subtype.val '' ((fun x : U ↦ ξ t x.1 0) ⁻¹' 𝒳₀) by
      ext x
      exact ⟨fun ⟨hxU, hx⟩ ↦ ⟨⟨x, hxU⟩, hx, rfl⟩,
        fun ⟨⟨y, hyU⟩, hy, hyx⟩ ↦ hyx ▸ ⟨hyU, hy⟩⟩]
    exact (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr
      (h𝒳₀_meas.preimage hcont_sub.measurable)
  have hpre : (fun x ↦ ξ t x 0) '' 𝒳 = 𝒳₀ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [h𝒳_eq] at hx
      exact hx.2
    · intro hy
      have hyU : y ∈ U := h𝒳₀_sub hy
      exact ⟨ξ 0 y t, ⟨y, hy, rfl⟩, (hcocycle 0 h0 t ht 0 h0 y hyU).trans (hξ.init h0 hyU)⟩
  have h_eq := bohm_equivariance_integral_subset hI h0 ht hU hm hsol hψ_ne
    hψ_diff hξ hcocycle h𝒳_meas h𝒳_sub hξ_diff hξ_cont hDξ_cont hDv_cont (F := F)
  rwa [hpre] at h_eq

/-- Non-vacuity witness on `ℝ^d`: a plane wave `ψ t x = exp (i (⟪k, x⟫ - ω t))` with wavevector
`k` and dispersion `ω = ∑ i, k i ^ 2 / (2 * m i) + V₀` satisfies
`IsClassicalSchrodingerSolution`, `IsClassicalContinuityEquation`, constant velocity
`bohmVelocity m ψ s x = k / m`, `IsCharFlowOn`, and `bohm_equivariance_integral_on_open`. -/
theorem planeWave_bohm_equivariance_witness {m : Fin d → ℝ} (hm : ∀ i, m i ≠ 0)
    (V₀ : ℝ) (k : EuclideanSpace ℝ (Fin d)) (F : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    let ω : ℝ := (∑ i : Fin d, k i ^ 2 / (2 * m i)) + V₀
    let ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ :=
      fun s x ↦ Complex.exp (Complex.I * (((⟪k, x⟫_ℝ - ω * s : ℝ) : ℂ)))
    let v₀ : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ k i / m i
    let ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) :=
      fun a x b ↦ x + (b - a) • v₀
    IsClassicalSchrodingerSolution m (fun _ ↦ V₀) univ univ ψ ∧
      IsClassicalContinuityEquation (bohmVelocity m ψ) univ univ (bohmDensity ψ) ∧
      (∀ s x, bohmVelocity m ψ s x = v₀) ∧
      IsCharFlowOn (bohmVelocity m ψ) univ univ ξ ∧
      (∀ s x, bohmDensity ψ s x = 1) ∧
      ∫ x in (univ : Set (EuclideanSpace ℝ (Fin d))), F x * bohmDensity ψ t x =
        ∫ y in (univ : Set (EuclideanSpace ℝ (Fin d))), F (ξ 0 y t) * bohmDensity ψ 0 y := by
  intro ω ψ v₀ ξ
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
    Complex.I • Complex.ofRealCLM.comp (innerSL ℝ k)
  have hφ : ∀ s y, HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦ Complex.I * (((⟪k, z⟫_ℝ - ω * s : ℝ) : ℂ))) L y := by
    intro s y
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪k, z⟫_ℝ - ω * s)
        (innerSL ℝ k) y :=
      (innerSL ℝ k).hasFDerivAt.sub_const (ω * s)
    have hc := Complex.ofRealCLM.hasFDerivAt.comp y hsub
    simpa only [L, Function.comp_def, Complex.ofRealCLM_apply, Pi.smul_def, smul_eq_mul] using
      hc.const_smul Complex.I
  have hψ_fderiv : ∀ s y, HasFDerivAt (ψ s) (ψ s y • L) y := fun s y ↦ by
    simpa only [ψ, mul_comm (ψ s y)] using (hφ s y).cexp
  have hL_single : ∀ i : Fin d, L (EuclideanSpace.single i (1 : ℝ)) = Complex.I * (k i : ℂ) :=
    fun i ↦ by
      simp [L, EuclideanSpace.inner_single_right]
  have hpd1 : ∀ s y i, partialDeriv i (ψ s) y = (Complex.I * (k i : ℂ)) * ψ s y := by
    intro s y i
    rw [partialDeriv_apply, (hψ_fderiv s y).fderiv, smul_apply, hL_single, smul_eq_mul, mul_comm]
  have hpd2 : ∀ s y i,
      partialDeriv i (partialDeriv i (ψ s)) y = -((k i : ℂ) ^ 2) * ψ s y := by
    intro s y i
    have hfn : partialDeriv i (ψ s) = fun z ↦ (Complex.I * (k i : ℂ)) * ψ s z :=
      funext fun z ↦ hpd1 s z i
    rw [hfn, partialDeriv_apply]
    have hd : HasFDerivAt (fun z ↦ (Complex.I * (k i : ℂ)) * ψ s z)
        ((Complex.I * (k i : ℂ)) • (ψ s y • L)) y := (hψ_fderiv s y).const_mul _
    rw [hd.fderiv, smul_apply, smul_apply, hL_single]
    calc (Complex.I * (k i : ℂ)) • (ψ s y • (Complex.I * (k i : ℂ)))
        = (Complex.I * Complex.I) * ((k i : ℂ) ^ 2) * ψ s y := by
          simp only [smul_eq_mul]; ring
      _ = -((k i : ℂ) ^ 2) * ψ s y := by rw [Complex.I_mul_I]; ring
  have hcd : ∀ s y, ContDiffAt ℝ 2 (ψ s) y := fun s y ↦ by
    have hfun : ψ s = fun z ↦ Complex.exp (L z - Complex.I * ((ω * s : ℝ) : ℂ)) := by
      ext z; simp only [ψ, L, smul_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
      change Complex.exp (Complex.I * (↑⟪k, z⟫_ℝ - ↑ω * ↑s)) =
        Complex.exp (Complex.I * ↑(⟪k, z⟫_ℝ) - Complex.I * (↑ω * ↑s))
      ring_nf
    rw [hfun]
    exact ((L.contDiff.sub contDiff_const).cexp).contDiffAt
  have htime : ∀ s x, HasDerivWithinAt (fun r ↦ ψ r x) ((-Complex.I * (ω : ℂ)) * ψ s x) univ s := by
    intro s x
    have hlin : HasDerivAt (fun r : ℝ ↦ Complex.I * (((⟪k, x⟫_ℝ - ω * r : ℝ) : ℂ)))
        (-Complex.I * (ω : ℂ)) s := by
      have hr : HasDerivAt (fun r : ℝ ↦ ⟪k, x⟫_ℝ - ω * r) (-ω) s := by
        simpa using (((hasDerivAt_id s).const_mul ω).const_sub ⟪k, x⟫_ℝ)
      have hc : HasDerivAt (fun r : ℝ ↦ (((⟪k, x⟫_ℝ - ω * r : ℝ) : ℂ))) ((-ω : ℝ) : ℂ) s :=
        hr.ofReal_comp
      simpa [Complex.ofReal_neg] using (hc.const_mul Complex.I)
    simpa only [ψ, mul_comm (ψ s x)] using hlin.cexp.hasDerivWithinAt
  have hsol : IsClassicalSchrodingerSolution m (fun _ ↦ V₀) univ univ ψ := by
    intro s _ x _
    refine ⟨?_, hcd s x⟩
    have hrhs : (-Complex.I) * (-∑ i : Fin d, ((1 / (2 * m i) : ℝ) : ℂ) *
        partialDeriv i (partialDeriv i (ψ s)) x + (V₀ : ℂ) * ψ s x) =
        (-Complex.I * (ω : ℂ)) * ψ s x := by
      simp_rw [hpd2]
      have hsum : -∑ i : Fin d, ((1 / (2 * m i) : ℝ) : ℂ) * (-((k i : ℂ) ^ 2) * ψ s x) =
          (∑ i : Fin d, ((k i ^ 2 / (2 * m i) : ℝ) : ℂ)) * ψ s x := by
        rw [← Finset.sum_neg_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        push_cast; ring
      rw [hsum, ← add_mul]
      simp only [ω]; push_cast; ring
    rw [hrhs]; exact htime s x
  have hψ_ne : ∀ s x, ψ s x ≠ 0 := fun s x ↦ Complex.exp_ne_zero _
  have hψ_diff : DifferentiableOn ℝ (Function.uncurry ψ) (univ ×ˢ univ) := by
    have hfun : Function.uncurry ψ = fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (Complex.I * (Complex.ofRealCLM (⟪k, p.2⟫_ℝ - ω * p.1))) := rfl
    rw [hfun]
    have hinner : Differentiable ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ⟪k, p.2⟫_ℝ - ω * p.1) :=
      ((innerSL ℝ k).differentiable.comp differentiable_snd).sub
        (differentiable_fst.const_mul ω)
    exact ((Complex.ofRealCLM.differentiable.comp hinner).const_mul Complex.I).cexp.differentiableOn
  have hdens : ∀ s x, bohmDensity ψ s x = 1 := fun s x ↦ by
    rw [bohmDensity_apply, show ψ s x = Complex.exp (((⟪k, x⟫_ℝ - ω * s : ℝ) : ℂ) * Complex.I)
      by simp only [ψ, mul_comm Complex.I], Complex.norm_exp_ofReal_mul_I, one_pow]
  have hvel : ∀ s x, bohmVelocity m ψ s x = v₀ := fun s x ↦ by
    ext i
    rw [bohmVelocity_apply, hpd1 s x i, mul_div_cancel_right₀ _ (hψ_ne s x), Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simp [v₀, div_eq_inv_mul]
  have hcont := isClassicalContinuityEquation_bohmDensity isOpen_univ hm hsol
    (fun s _ x _ ↦ hψ_ne s x)
  have hξ_char : IsCharFlowOn (bohmVelocity m ψ) univ univ ξ := by
    refine ⟨fun a _ x _ ↦ by simp [ξ], fun _ _ _ _ _ _ ↦ mem_univ _, fun a _ x _ τ _ ↦ ?_⟩
    rw [hvel]
    have hd : HasDerivAt (fun s : ℝ ↦ x + (s - a) • v₀) v₀ τ := by
      simpa using ((((hasDerivAt_id τ).sub_const a).smul_const v₀).const_add x)
    exact hd.hasDerivWithinAt
  have hDv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (bohmVelocity m ψ p.1) p.2)
      (univ ×ˢ univ) := by
    have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (bohmVelocity m ψ p.1) p.2) =
        fun _ ↦ 0 := by
      ext p w
      rw [show bohmVelocity m ψ p.1 = fun _ ↦ v₀ from funext (hvel p.1), fderiv_fun_const]
      rfl
    rw [hfun]
    exact continuousOn_const
  have hDξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fderiv ℝ (fun z ↦ ξ t z p.2) p.1)
      (univ ×ˢ univ) := by
    have hfun : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fderiv ℝ (fun z ↦ ξ t z p.2) p.1) =
        fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
      funext p
      exact ((hasFDerivAt_id p.1).add_const ((p.2 - t) • v₀)).fderiv
    rw [hfun]
    exact continuousOn_const
  have heq := bohm_equivariance_integral_on_open (F := F) convex_univ (mem_univ 0) (mem_univ t)
    isOpen_univ hm hsol (fun s _ y _ ↦ hψ_ne s y) hψ_diff hξ_char
    (fun a _ b _ c _ x _ ↦ by
      simp only [ξ, add_assoc, ← add_smul]; congr 2; ring)
    (fun y _ τ _ ↦ by
      have : (fun z ↦ ξ t z τ) = fun z ↦ z + (τ - t) • v₀ := funext fun z ↦ rfl
      rw [this]; exact differentiableAt_id.add (differentiableAt_const _))
    (continuous_fst.add ((continuous_snd.sub continuous_const).smul continuous_const)).continuousOn
    hDξ_cont hDv_cont
    (fun x hx ↦ False.elim (hx (mem_univ x)))
  exact ⟨hsol, hcont, hvel, hξ_char, hdens, heq⟩

/-- Non-degenerate proper-subset Bohmian equivariance witness on `ℝ^(d + 1)`: for any nonzero
wavevector `k` and nonzero time `t`, the unit ball `𝒳 = Metric.closedBall 0 1 ⊂ Set.univ` has
strictly positive density integral, its Lagrangian preimage `(fun x ↦ ξ t x 0) '' 𝒳` genuinely
differs from `𝒳`, and both `bohm_equivariance_integral_subset` and
`bohm_equivariance_integral_image` hold non-trivially. -/
theorem planeWave_bohm_equivariance_proper_subset_witness
    {d : ℕ} {m : Fin (d + 1) → ℝ} (hm : ∀ i, m i ≠ 0) (V₀ : ℝ)
    {k : EuclideanSpace ℝ (Fin (d + 1))} (hk : k ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    let ω : ℝ := (∑ i : Fin (d + 1), k i ^ 2 / (2 * m i)) + V₀
    let ψ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
      fun s x ↦ Complex.exp (Complex.I * (((⟪k, x⟫_ℝ - ω * s : ℝ) : ℂ)))
    let v₀ : EuclideanSpace ℝ (Fin (d + 1)) :=
      (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm fun i ↦ k i / m i
    let ξ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ → EuclideanSpace ℝ (Fin (d + 1)) :=
      fun a x b ↦ x + (b - a) • v₀
    let 𝒳 : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
    let U : Set (EuclideanSpace ℝ (Fin (d + 1))) := Set.univ
    𝒳.Nonempty ∧ (U \ 𝒳).Nonempty ∧ 𝒳 ⊂ U ∧
      ((fun x ↦ ξ t x 0) '' 𝒳) ≠ 𝒳 ∧
      0 < ∫ x in 𝒳, (1 : ℝ) * bohmDensity ψ t x ∧
      (∫ x in 𝒳, (1 : ℝ) * bohmDensity ψ t x =
        ∫ y in (fun x ↦ ξ t x 0) '' 𝒳, (1 : ℝ) * bohmDensity ψ 0 y) ∧
      (∫ x in (fun y ↦ ξ 0 y t) '' 𝒳, (1 : ℝ) * bohmDensity ψ t x =
        ∫ y in 𝒳, (1 : ℝ) * bohmDensity ψ 0 y) := by
  intro ω ψ v₀ ξ 𝒳 U
  obtain ⟨hsol, _, hvel, hξ_char, hdens, _⟩ :=
    planeWave_bohm_equivariance_witness hm V₀ k (fun _ ↦ (1 : ℝ)) t
  have h𝒳_ne : 𝒳.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hUdiff : (U \ 𝒳).Nonempty := by
    refine ⟨(2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ), mem_univ _, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg zero_le_two]
    have hsingle : ‖EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)‖ = 1 := by simp
    rw [hsingle, mul_one]
    norm_num
  have h𝒳_ssub : 𝒳 ⊂ U := ⟨subset_univ _, fun h ↦ by
    obtain ⟨x, hx⟩ := hUdiff
    exact hx.2 (h hx.1)⟩
  have hv₀ : v₀ ≠ 0 := by
    intro hv
    apply hk
    ext i
    have hvi : k i / m i = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ x i) hv
    exact (div_eq_zero_iff.mp hvi).resolve_right (hm i)
  have himg_ne : ((fun x ↦ ξ t x 0) '' 𝒳) ≠ 𝒳 := by
    let u : EuclideanSpace ℝ (Fin (d + 1)) := (-t) • v₀
    have hu_ne : u ≠ 0 := smul_ne_zero (neg_ne_zero.mpr ht) hv₀
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let x₀ : EuclideanSpace ℝ (Fin (d + 1)) := (‖u‖⁻¹) • u
    have hx₀ : x₀ ∈ 𝒳 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hu_pos.ne']
    have hshift : ξ t x₀ 0 = (‖u‖⁻¹ + 1) • u := by
      change (‖u‖⁻¹) • u + (0 - t) • v₀ = (‖u‖⁻¹ + 1) • u
      rw [zero_sub, show (-t) • v₀ = u from rfl, add_smul, one_smul]
    have hnot : ξ t x₀ 0 ∉ 𝒳 := by
      rw [Metric.mem_closedBall, dist_zero_right, hshift, norm_smul,
        Real.norm_of_nonneg (add_pos (inv_pos.mpr hu_pos) zero_lt_one).le,
        add_mul, inv_mul_cancel₀ hu_pos.ne', one_mul, not_le]
      linarith
    intro heq
    exact hnot (heq ▸ ⟨x₀, hx₀, rfl⟩)
  have hint_pos : 0 < ∫ x in 𝒳, (1 : ℝ) * bohmDensity ψ t x := by
    have hfun : (fun x ↦ (1 : ℝ) * bohmDensity ψ t x) = fun _ ↦ (1 : ℝ) := funext fun x ↦ by
      rw [one_mul, hdens t x]
    rw [hfun, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    exact ENNReal.toReal_pos
      (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin (d + 1))) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  have hψ_diff : DifferentiableOn ℝ (Function.uncurry ψ) (univ ×ˢ univ) := by
    have hfun : Function.uncurry ψ = fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
        Complex.exp (Complex.I * (Complex.ofRealCLM (⟪k, p.2⟫_ℝ - ω * p.1))) := rfl
    rw [hfun]
    have hinner : Differentiable ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦ ⟪k, p.2⟫_ℝ - ω * p.1) :=
      ((innerSL ℝ k).differentiable.comp differentiable_snd).sub
        (differentiable_fst.const_mul ω)
    exact ((Complex.ofRealCLM.differentiable.comp hinner).const_mul
      Complex.I).cexp.differentiableOn
  have hcocycle : ∀ a ∈ univ, ∀ b ∈ univ, ∀ c ∈ univ, ∀ x ∈ univ,
      ξ b (ξ a x b) c = ξ a x c := fun a _ b _ c _ x _ ↦ by
    simp only [ξ, add_assoc, ← add_smul]; congr 2; ring
  have hξ_diff : ∀ y ∈ univ, ∀ τ ∈ univ, DifferentiableAt ℝ (fun z ↦ ξ t z τ) y :=
    fun y _ τ _ ↦ by
      have : (fun z ↦ ξ t z τ) = fun z ↦ z + (τ - t) • v₀ := funext fun z ↦ rfl
      rw [this]; exact differentiableAt_id.add (differentiableAt_const _)
  have hξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ ↦ ξ t p.1 p.2) (univ ×ˢ univ) :=
    (continuous_fst.add ((continuous_snd.sub continuous_const).smul continuous_const)).continuousOn
  have hDξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ ↦ fderiv ℝ (fun z ↦ ξ t z p.2) p.1)
      (univ ×ˢ univ) := by
    have hfun : (fun p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ ↦
          fderiv ℝ (fun z ↦ ξ t z p.2) p.1) =
        fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
      funext p
      exact ((hasFDerivAt_id p.1).add_const ((p.2 - t) • v₀)).fderiv
    rw [hfun]
    exact continuousOn_const
  have hDv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
        fderiv ℝ (bohmVelocity m ψ p.1) p.2) (univ ×ˢ univ) := by
    have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
          fderiv ℝ (bohmVelocity m ψ p.1) p.2) = fun _ ↦ 0 := by
      ext p w
      rw [show bohmVelocity m ψ p.1 = fun _ ↦ v₀ from funext (hvel p.1), fderiv_fun_const]
      rfl
    rw [hfun]
    exact continuousOn_const
  have hsub_eq := bohm_equivariance_integral_subset convex_univ (mem_univ 0) (mem_univ t)
    isOpen_univ hm hsol (fun _ _ _ _ ↦ Complex.exp_ne_zero _) hψ_diff hξ_char hcocycle
    (𝒳 := 𝒳) measurableSet_closedBall (subset_univ _) hξ_diff hξ_cont hDξ_cont hDv_cont
    (F := fun _ ↦ (1 : ℝ))
  have himg_eq := bohm_equivariance_integral_image convex_univ (mem_univ 0) (mem_univ t)
    isOpen_univ hm hsol (fun _ _ _ _ ↦ Complex.exp_ne_zero _) hψ_diff hξ_char hcocycle
    (𝒳₀ := 𝒳) measurableSet_closedBall (subset_univ _) hξ_diff hξ_cont hDξ_cont hDv_cont
    (F := fun _ ↦ (1 : ℝ))
  exact ⟨h𝒳_ne, hUdiff, h𝒳_ssub, himg_ne, hint_pos, hsub_eq, himg_eq⟩

end BohmianContinuity

/-! ### 2. The Algebraic GHZ Contradiction -/

section AlgebraicGHZ

/-- Algebraic step: $Y_i^2 = 1$ and $X_a Y_b Y_c = Y_a X_b Y_c = Y_a Y_b X_c =
1$ imply $X_a = Y_b Y_c$, $X_b = Y_a Y_c$, and $X_c = Y_a Y_b$. -/
theorem ghz_deduce_X_eq_YY {R : Type*} [CommRing R] {X_a X_b X_c Y_a Y_b Y_c : R}
    (hYa : Y_a ^ 2 = 1) (hYb : Y_b ^ 2 = 1) (hYc : Y_c ^ 2 = 1)
    (hXYY₁ : X_a * Y_b * Y_c = 1) (hXYY₂ : Y_a * X_b * Y_c = 1)
    (hXYY₃ : Y_a * Y_b * X_c = 1) : X_a = Y_b * Y_c ∧ X_b = Y_a * Y_c ∧ X_c = Y_a * Y_b :=
  ⟨by rw [← one_mul (Y_b * Y_c), ← hXYY₁]; linear_combination -X_a * hYb - X_a * Y_b ^ 2 * hYc,
   by rw [← one_mul (Y_a * Y_c), ← hXYY₂]; linear_combination -X_b * hYa - X_b * Y_a ^ 2 * hYc,
   by rw [← one_mul (Y_a * Y_b), ← hXYY₃]; linear_combination -X_c * hYa - X_c * Y_a ^ 2 * hYb⟩

/-- Product identity: $X_a X_b X_c = (Y_a Y_b Y_c)^2 = +1$. -/
theorem ghz_Xprod_eq_sq_and_one {R : Type*} [CommRing R] {X_a X_b X_c Y_a Y_b Y_c : R}
    (hYa : Y_a ^ 2 = 1) (hYb : Y_b ^ 2 = 1) (hYc : Y_c ^ 2 = 1)
    (hXYY₁ : X_a * Y_b * Y_c = 1) (hXYY₂ : Y_a * X_b * Y_c = 1)
    (hXYY₃ : Y_a * Y_b * X_c = 1) :
    X_a * X_b * X_c = (Y_a * Y_b * Y_c) ^ 2 ∧ X_a * X_b * X_c = 1 := by
  obtain ⟨h1, h2, h3⟩ := ghz_deduce_X_eq_YY hYa hYb hYc hXYY₁ hXYY₂ hXYY₃
  have hsq : X_a * X_b * X_c = (Y_a * Y_b * Y_c) ^ 2 := by rw [h1, h2, h3]; ring
  exact ⟨hsq, by rw [hsq]; linear_combination (Y_b * Y_c) ^ 2 * hYa + Y_c ^ 2 * hYb + hYc⟩

/-- When $X_a = X_b = 1$, `\label{eq:XXX}` forces $X_c = -1$ whereas `\label{Xprod}` forces
$X_c = +1$ (`L226–228`). -/
theorem ghz_Xc_forced_both_signs {R : Type*} [CommRing R] {X_a X_b X_c Y_a Y_b Y_c : R}
    (hYa : Y_a ^ 2 = 1) (hYb : Y_b ^ 2 = 1) (hYc : Y_c ^ 2 = 1) (hXa_one : X_a = 1)
    (hXb_one : X_b = 1) (hXXX : X_a * X_b * X_c = -1) (hXYY₁ : X_a * Y_b * Y_c = 1)
    (hXYY₂ : Y_a * X_b * Y_c = 1) (hXYY₃ : Y_a * Y_b * X_c = 1) : X_c = -1 ∧ X_c = 1 := by
  have hprod := (ghz_Xprod_eq_sq_and_one hYa hYb hYc hXYY₁ hXYY₂ hXYY₃).2
  rw [hXa_one, hXb_one, one_mul, one_mul] at hXXX hprod; exact ⟨hXXX, hprod⟩

/-- **Algebraic GHZ contradiction**: no
assignment with $Y_i^2 = 1$ in a characteristic-zero ring satisfies both $X_a X_b X_c = -1$ and
$X_a Y_b Y_c = Y_a X_b Y_c = Y_a Y_b X_c = 1$. -/
theorem ghz_no_local_realistic_assignment {R : Type*} [CommRing R] [CharZero R]
    (X_a X_b X_c Y_a Y_b Y_c : R) (hYa : Y_a ^ 2 = 1) (hYb : Y_b ^ 2 = 1) (hYc : Y_c ^ 2 = 1)
    (hXXX : X_a * X_b * X_c = -1) (hXYY₁ : X_a * Y_b * Y_c = 1)
    (hXYY₂ : Y_a * X_b * Y_c = 1) (hXYY₃ : Y_a * Y_b * X_c = 1) : False := by
  have h_eq := (ghz_Xprod_eq_sq_and_one hYa hYb hYc hXYY₁ hXYY₂ hXYY₃).2.symm.trans hXXX
  exact two_ne_zero (calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
    _ = 1 + -1 := by rw [← h_eq]
    _ = 0 := add_neg_cancel 1)

/-- Real $\pm 1$ specialization of the algebraic GHZ contradiction (only $Y_i \in \{-1, 1\}$ are
needed; $X_i \in \{-1, 1\}$ follow from `ghz_deduce_X_eq_YY`). -/
theorem ghz_no_real_pm_one_assignment (X_a X_b X_c Y_a Y_b Y_c : ℝ)
    (hYa : Y_a ∈ ({-1, 1} : Set ℝ)) (hYb : Y_b ∈ ({-1, 1} : Set ℝ))
    (hYc : Y_c ∈ ({-1, 1} : Set ℝ)) (hXXX : X_a * X_b * X_c = -1) (hXYY₁ : X_a * Y_b * Y_c = 1)
    (hXYY₂ : Y_a * X_b * Y_c = 1) (hXYY₃ : Y_a * Y_b * X_c = 1) : False :=
  ghz_no_local_realistic_assignment X_a X_b X_c Y_a Y_b Y_c
    (by rcases hYa with rfl | rfl <;> norm_num) (by rcases hYb with rfl | rfl <;> norm_num)
    (by rcases hYc with rfl | rfl <;> norm_num) hXXX hXYY₁ hXYY₂ hXYY₃

end AlgebraicGHZ

/-! ### 3. Quantum Pauli GHZ Realization -/

section QuantumPauliGHZ

open QuantumInformation

/-- Helling's Pauli-$Y$ matrix: $Y = \begin{pmatrix} 0 & i \\ -i & 0
\end{pmatrix} = -\sigma_y$. -/
def hellingPauliYMat : Matrix (Fin 2) (Fin 2) ℂ := -pauliYMat
/-- Definitional expansion of `hellingPauliYMat`. -/
theorem hellingPauliYMat_def : hellingPauliYMat = -pauliYMat := by rfl
/-- Entry evaluation of `hellingPauliYMat`. -/
@[simp, grind =] theorem hellingPauliYMat_apply (i j : Fin 2) :
    hellingPauliYMat i j = -pauliYMat i j := by rfl
/-- Off-diagonal entries of `hellingPauliYMat`: `0 1` is `I` and `1 0` is `-I`. -/
theorem hellingPauliYMat_offDiag :
    hellingPauliYMat 0 1 = Complex.I ∧ hellingPauliYMat 1 0 = -Complex.I := by simp
/-- `hellingPauliYMat` is Hermitian. -/
theorem hellingPauliYMat_isHermitian : hellingPauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- `hellingPauliYMat` squares to `1`. -/
@[simp] theorem hellingPauliYMat_mul_self : hellingPauliYMat * hellingPauliYMat = 1 := by
  rw [hellingPauliYMat_def, neg_mul_neg, pauliYMat_mul_self]

/-- Multi-qubit operator realizing Helling's $Y_i = -\sigma_{y,i}$ on `QubitSpace n`. -/
def hellingPauliYOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n := -pauliYOp i
/-- Definitional expansion of `hellingPauliYOp`. -/
theorem hellingPauliYOp_def {n : ℕ} (i : Fin n) : hellingPauliYOp i = -pauliYOp i := by rfl
/-- Coordinate evaluation of `hellingPauliYOp`. -/
@[simp, grind =] theorem hellingPauliYOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (hellingPauliYOp i ψ).ofLp x = Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x) := by
  simp [hellingPauliYOp_def, pauliYOp_apply]

/-- Conjugating `hellingPauliYOp 0` by `singleQubitSpaceEquiv` gives `hellingPauliYMat`. -/
theorem singleQubitSpaceEquiv_hellingPauliYOp :
    singleQubitSpaceEquiv.toLinearMap ∘ₗ hellingPauliYOp 0 ∘ₗ
      singleQubitSpaceEquiv.symm.toLinearMap = Matrix.toEuclideanLin hellingPauliYMat := by
  rw [hellingPauliYOp_def, hellingPauliYMat_def, LinearMap.neg_comp, LinearMap.comp_neg,
    singleQubitSpaceEquiv_pauliYOp, map_neg]

/-- `hellingPauliYOp i` is symmetric (Hermitian) on `QubitSpace n`. -/
theorem isSymmetric_hellingPauliYOp {n : ℕ} (i : Fin n) : (hellingPauliYOp i).IsSymmetric := by
  intro ψ φ; simp only [hellingPauliYOp_def, LinearMap.neg_apply, inner_neg_left, inner_neg_right]
  exact congrArg Neg.neg (isSymmetric_pauliYOp i ψ φ)

/-- `hellingPauliYOp i ∘ₗ hellingPauliYOp i = LinearMap.id`. -/
@[simp] theorem hellingPauliYOp_comp_self {n : ℕ} (i : Fin n) :
    hellingPauliYOp i ∘ₗ hellingPauliYOp i = LinearMap.id := by
  rw [hellingPauliYOp_def, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, pauliYOp_comp_self]

/-- Action of `hellingPauliYOp i` on a computational basis ket $|x\rangle$. -/
theorem hellingPauliYOp_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    hellingPauliYOp i (ket x) = (-Complex.I * (bitSpin (x i) : ℂ)) • ket (bitFlip i x) := by
  simp [hellingPauliYOp_def, pauliYOp_ket, neg_mul]

/-- Same-site commutation `[pauliXOp i, hellingPauliYOp i] = -(2 * I) • pauliZOp i`. -/
theorem commutatorOp_pauliXOp_hellingPauliYOp_same {n : ℕ} (i : Fin n) :
    commutatorOp (pauliXOp i) (hellingPauliYOp i) = -((2 : ℂ) * Complex.I) • pauliZOp i := by
  rw [hellingPauliYOp_def, commutatorOp_neg_right, commutatorOp_pauliXOp_pauliYOp_same, neg_smul]

/-- Non-commutativity of $X_i$ and $Y_i^{\mathrm{Helling}}$ on the same site (`L272–275`). -/
theorem commutatorOp_pauliXOp_hellingPauliYOp_ne_zero {n : ℕ} (i : Fin n) :
    commutatorOp (pauliXOp i) (hellingPauliYOp i) ≠ 0 := by
  intro h; have hv := congrArg (fun T ↦ T (ket (fun _ : Fin n ↦ false))) h
  rw [commutatorOp_pauliXOp_hellingPauliYOp_same, LinearMap.smul_apply, LinearMap.zero_apply,
    pauliZOp_ket] at hv
  simp only [bitSpin_false, Complex.ofReal_one, one_smul] at hv
  exact absurd (congrArg (fun ψ : QubitSpace n ↦ ψ.ofLp (fun _ ↦ false)) hv)
    (by simp [ket_apply])

private lemma ketUp3_ne_ketDown3 : (fun _ : Fin 3 ↦ false) ≠ (fun _ : Fin 3 ↦ true) :=
  fun h ↦ absurd (congrFun h 0) (by decide)

/-- Three-qubit GHZ state: $\Psi_{GHZ} =
\frac{1}{\sqrt{2}}(|\uparrow\uparrow\uparrow\rangle - |\downarrow\downarrow\downarrow\rangle)$.
-/
def qubitGHZState : QubitSpace 3 :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ket (fun _ ↦ false) - ket (fun _ ↦ true))
/-- Definitional expansion of `qubitGHZState`. -/
theorem qubitGHZState_def : qubitGHZState =
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ket (fun _ ↦ false) - ket (fun _ ↦ true)) := by rfl
/-- Coordinate evaluation of `qubitGHZState`. -/
@[simp, grind =] theorem qubitGHZState_apply (x : Fin 3 → Bool) :
    qubitGHZState.ofLp x = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      ((if x = fun _ ↦ false then 1 else 0) - (if x = fun _ ↦ true then 1 else 0)) := by
  rw [qubitGHZState_def]; simp [ket_apply]

/-- The three-qubit GHZ state `qubitGHZState` is normalized: $\|\Psi_{GHZ}\| = 1$. -/
theorem isNormalizedState_qubitGHZState : IsNormalizedState qubitGHZState := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), qubitGHZState_def, inner_smul_left,
    inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right, inner_ket_self,
    inner_ket_self, inner_ket_of_ne ketUp3_ne_ketDown3, inner_ket_of_ne ketUp3_ne_ketDown3.symm]
  simp only [Complex.conj_ofReal, sub_zero, zero_sub, sub_neg_eq_add]
  rw [show (1 + 1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (by rw [← mul_assoc, one_div_mul_one_div, mul_comm,
    mul_div_assoc', mul_one, ← sq, Real.sq_sqrt (by norm_num)]; norm_num)

/-- Eigenvalue equation `X_0 X_1 X_2 Ψ_GHZ = -Ψ_GHZ`. -/
theorem pauliXXX_qubitGHZState :
    (pauliXOp 0 ∘ₗ pauliXOp 1 ∘ₗ pauliXOp 2) qubitGHZState = -qubitGHZState := by
  rw [qubitGHZState_def]; simp only [LinearMap.comp_apply, map_smul, map_sub, pauliXOp_ket,
    show bitFlip 0 (bitFlip 1 (bitFlip 2 (fun _ : Fin 3 ↦ false))) = fun _ ↦ true by
      ext i; fin_cases i <;> decide,
    show bitFlip 0 (bitFlip 1 (bitFlip 2 (fun _ : Fin 3 ↦ true))) = fun _ ↦ false by
      ext i; fin_cases i <;> decide]; rw [← smul_neg, neg_sub]

private lemma pauliXYY_std_action (a b c : Fin 3) (hbc : b ≠ c)
    (hf : bitFlip a (bitFlip b (bitFlip c (fun _ : Fin 3 ↦ false))) = fun _ ↦ true)
    (ht : bitFlip a (bitFlip b (bitFlip c (fun _ : Fin 3 ↦ true))) = fun _ ↦ false) :
    (pauliXOp a ∘ₗ pauliYOp b ∘ₗ pauliYOp c) qubitGHZState = qubitGHZState := by
  have hup : (pauliXOp a ∘ₗ pauliYOp b ∘ₗ pauliYOp c) (ket (fun _ : Fin 3 ↦ false)) =
      (-1 : ℂ) • ket (fun _ : Fin 3 ↦ true) := by
    simp [pauliYOp_ket, pauliXOp_ket, hf, bitFlip_ne _ hbc, smul_smul]
  have hdn : (pauliXOp a ∘ₗ pauliYOp b ∘ₗ pauliYOp c) (ket (fun _ : Fin 3 ↦ true)) =
      (-1 : ℂ) • ket (fun _ : Fin 3 ↦ false) := by
    simp [pauliYOp_ket, pauliXOp_ket, ht, bitFlip_ne _ hbc, smul_smul]
  rw [qubitGHZState_def, map_smul, map_sub, hup, hdn, neg_one_smul, neg_one_smul, neg_sub_neg]

private lemma pauliXY_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) (ψ : QubitSpace n) :
    pauliYOp j (pauliXOp i ψ) = pauliXOp i (pauliYOp j ψ) := by
  have h := DFunLike.congr_fun (commutatorOp_pauliXOp_pauliYOp_of_ne hij) ψ
  rw [commutatorOp_apply, LinearMap.zero_apply, sub_eq_zero] at h; exact h.symm

/-- Eigenvalue equations `XYY`, `YXY`, `YYX` for `pauliYOp` on `qubitGHZState`. -/
theorem pauliXYY_std_qubitGHZState :
    (pauliXOp 0 ∘ₗ pauliYOp 1 ∘ₗ pauliYOp 2) qubitGHZState = qubitGHZState ∧
    (pauliYOp 0 ∘ₗ pauliXOp 1 ∘ₗ pauliYOp 2) qubitGHZState = qubitGHZState ∧
    (pauliYOp 0 ∘ₗ pauliYOp 1 ∘ₗ pauliXOp 2) qubitGHZState = qubitGHZState :=
  ⟨pauliXYY_std_action 0 1 2 (by decide) (by ext i; fin_cases i <;> decide)
    (by ext i; fin_cases i <;> decide),
  by dsimp only [LinearMap.comp_apply]; rw [pauliXY_swap (by decide)]
     exact pauliXYY_std_action 1 0 2 (by decide) (by ext i; fin_cases i <;> decide)
       (by ext i; fin_cases i <;> decide),
  by dsimp only [LinearMap.comp_apply]; rw [pauliXY_swap (by decide), pauliXY_swap (by decide)]
     exact pauliXYY_std_action 2 0 1 (by decide) (by ext i; fin_cases i <;> decide)
       (by ext i; fin_cases i <;> decide)⟩

/-- Eigenvalue equations `XYY`, `YXY`, `YYX` with `hellingPauliYOp`. -/
theorem pauliXYY_qubitGHZState :
    (pauliXOp 0 ∘ₗ hellingPauliYOp 1 ∘ₗ hellingPauliYOp 2) qubitGHZState = qubitGHZState ∧
    (hellingPauliYOp 0 ∘ₗ pauliXOp 1 ∘ₗ hellingPauliYOp 2) qubitGHZState = qubitGHZState ∧
    (hellingPauliYOp 0 ∘ₗ hellingPauliYOp 1 ∘ₗ pauliXOp 2) qubitGHZState = qubitGHZState := by
  simp only [LinearMap.comp_apply, hellingPauliYOp_def, LinearMap.neg_apply, map_neg, neg_neg]
  exact pauliXYY_std_qubitGHZState

/-- Quantum expectation values of $X_0 X_1 X_2$ (`-1`) and the three $X Y Y$ permutations (`1`)
in `qubitGHZState`. -/
theorem complexExpectation_ghz_products :
    complexExpectation (pauliXOp 0 ∘ₗ pauliXOp 1 ∘ₗ pauliXOp 2) qubitGHZState = -1 ∧
    complexExpectation (pauliXOp 0 ∘ₗ hellingPauliYOp 1 ∘ₗ hellingPauliYOp 2) qubitGHZState = 1 ∧
    complexExpectation (hellingPauliYOp 0 ∘ₗ pauliXOp 1 ∘ₗ hellingPauliYOp 2) qubitGHZState = 1 ∧
    complexExpectation (hellingPauliYOp 0 ∘ₗ hellingPauliYOp 1 ∘ₗ pauliXOp 2) qubitGHZState =
      1 := by
  have hn := IsNormalizedState.inner_self_eq_one (𝕜 := ℂ) isNormalizedState_qubitGHZState
  simp only [complexExpectation_apply, pauliXXX_qubitGHZState, pauliXYY_qubitGHZState,
    inner_neg_right (𝕜 := ℂ), hn, and_self]

/-- Real quantum expectation values of $X_0 X_1 X_2$ (`-1`) and the three $X Y Y$ permutations
(`1`) in `qubitGHZState`. -/
theorem expectationValue_ghz_products :
    expectationValue (pauliXOp 0 ∘ₗ pauliXOp 1 ∘ₗ pauliXOp 2) qubitGHZState = -1 ∧
    expectationValue (pauliXOp 0 ∘ₗ hellingPauliYOp 1 ∘ₗ hellingPauliYOp 2) qubitGHZState = 1 ∧
    expectationValue (hellingPauliYOp 0 ∘ₗ pauliXOp 1 ∘ₗ hellingPauliYOp 2) qubitGHZState = 1 ∧
    expectationValue (hellingPauliYOp 0 ∘ₗ hellingPauliYOp 1 ∘ₗ pauliXOp 2) qubitGHZState = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := complexExpectation_ghz_products
  simp only [complexExpectation_apply, LinearMap.comp_apply] at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [expectationValue_apply, LinearMap.comp_apply]
  · rw [h0]; simp
  · rw [h1]; simp
  · rw [h2]; simp
  · rw [h3]; simp

private lemma complexExpectation_ghz_eq_zero_of_kets {A : QubitSpace 3 →ₗ[ℂ] QubitSpace 3}
    {x₁ x₂ : Fin 3 → Bool} (hup : ∃ c₁ : ℂ, A (ket (fun _ : Fin 3 ↦ false)) = c₁ • ket x₁)
    (hdn : ∃ c₂ : ℂ, A (ket (fun _ : Fin 3 ↦ true)) = c₂ • ket x₂)
    (hx₁ : x₁ ≠ (fun _ ↦ false) ∧ x₁ ≠ (fun _ ↦ true))
    (hx₂ : x₂ ≠ (fun _ ↦ false) ∧ x₂ ≠ (fun _ ↦ true)) :
    complexExpectation A qubitGHZState = 0 := by
  obtain ⟨c₁, hup⟩ := hup; obtain ⟨c₂, hdn⟩ := hdn
  rw [complexExpectation_apply, qubitGHZState_def, map_smul, map_sub, hup, hdn]
  simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    inner_ket_of_ne hx₁.1.symm, inner_ket_of_ne hx₂.1.symm, inner_ket_of_ne hx₁.2.symm,
    inner_ket_of_ne hx₂.2.symm, mul_zero, sub_self]

private lemma bitFlip_one_ne (i : Fin 3) (b : Bool) :
    bitFlip i (fun _ : Fin 3 ↦ b) ≠ (fun _ ↦ false) ∧
    bitFlip i (fun _ : Fin 3 ↦ b) ≠ (fun _ ↦ true) := by
  have hi : i + 1 ≠ i := by fin_cases i <;> decide
  cases b <;> constructor <;> intro h <;> first
    | exact False.elim (by simpa using congrFun h i)
    | exact False.elim (by simpa [bitFlip_ne _ hi] using congrFun h (i + 1))

private lemma bitFlip_two_ne {i j : Fin 3} (hij : i ≠ j) (b : Bool) :
    bitFlip i (bitFlip j (fun _ : Fin 3 ↦ b)) ≠ (fun _ ↦ false) ∧
    bitFlip i (bitFlip j (fun _ : Fin 3 ↦ b)) ≠ (fun _ ↦ true) := by
  fin_cases i <;> fin_cases j <;> dsimp <;> cases b <;> try exact absurd rfl hij
  all_goals constructor <;> intro h <;> first
    | exact absurd (congrFun h 0) (by rw [bitFlip_eval, bitFlip_eval]; decide)
    | exact absurd (congrFun h 1) (by rw [bitFlip_eval, bitFlip_eval]; decide)
    | exact absurd (congrFun h 2) (by rw [bitFlip_eval, bitFlip_eval]; decide)

/-- Single-qubit `pauliXOp`, `hellingPauliYOp`, and `pauliZOp` expectations vanish in
`qubitGHZState`. -/
theorem complexExpectation_single_pauli_qubitGHZState (i : Fin 3) :
    complexExpectation (pauliXOp i) qubitGHZState = 0 ∧
    complexExpectation (hellingPauliYOp i) qubitGHZState = 0 ∧
    complexExpectation (pauliZOp i) qubitGHZState = 0 :=
  ⟨complexExpectation_ghz_eq_zero_of_kets ⟨1, by rw [pauliXOp_ket, one_smul]⟩
    ⟨1, by rw [pauliXOp_ket, one_smul]⟩ (bitFlip_one_ne i false) (bitFlip_one_ne i true),
  complexExpectation_ghz_eq_zero_of_kets ⟨_, hellingPauliYOp_ket i _⟩
    ⟨_, hellingPauliYOp_ket i _⟩ (bitFlip_one_ne i false) (bitFlip_one_ne i true),
  by rw [complexExpectation_apply, qubitGHZState_def, map_smul, map_sub, pauliZOp_ket,
       pauliZOp_ket]
     simp [inner_smul_left, inner_smul_right, inner_sub_left, inner_add_right,
       inner_ket_of_ne ketUp3_ne_ketDown3, inner_ket_of_ne ketUp3_ne_ketDown3.symm]⟩

/-- All two-qubit correlations (`XX`, `XY`, `YX`, `YY`) for `i ≠ j` vanish in `qubitGHZState`. -/
theorem complexExpectation_two_pauli_qubitGHZState {i j : Fin 3} (hij : i ≠ j) :
    complexExpectation (pauliXOp i ∘ₗ pauliXOp j) qubitGHZState = 0 ∧
    complexExpectation (pauliXOp i ∘ₗ hellingPauliYOp j) qubitGHZState = 0 ∧
    complexExpectation (hellingPauliYOp i ∘ₗ pauliXOp j) qubitGHZState = 0 ∧
    complexExpectation (hellingPauliYOp i ∘ₗ hellingPauliYOp j) qubitGHZState = 0 := by
  have hne := fun b ↦ bitFlip_two_ne hij b
  refine ⟨complexExpectation_ghz_eq_zero_of_kets ⟨1, by simp [pauliXOp_ket]⟩
    ⟨1, by simp [pauliXOp_ket]⟩ (hne false) (hne true),
  complexExpectation_ghz_eq_zero_of_kets ⟨_, by rw [LinearMap.comp_apply, hellingPauliYOp_ket,
    map_smul, pauliXOp_ket]⟩ ⟨_, by rw [LinearMap.comp_apply, hellingPauliYOp_ket, map_smul,
    pauliXOp_ket]⟩ (hne false) (hne true),
  complexExpectation_ghz_eq_zero_of_kets ⟨_, by rw [LinearMap.comp_apply, pauliXOp_ket,
    hellingPauliYOp_ket]⟩ ⟨_, by rw [LinearMap.comp_apply, pauliXOp_ket,
    hellingPauliYOp_ket]⟩ (hne false) (hne true),
  complexExpectation_ghz_eq_zero_of_kets ⟨_, by rw [LinearMap.comp_apply, hellingPauliYOp_ket,
    map_smul, hellingPauliYOp_ket, smul_smul]⟩ ⟨_, by rw [LinearMap.comp_apply,
    hellingPauliYOp_ket, map_smul, hellingPauliYOp_ket, smul_smul]⟩ (hne false) (hne true)⟩

end QuantumPauliGHZ

end Papers.arxiv_2502_14449

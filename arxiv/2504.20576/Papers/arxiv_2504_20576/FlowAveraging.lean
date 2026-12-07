module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Marangon, Antonio Ponno, Lorenzo
   Zanelli, "From Klein-Gordon-Wave to Schrödinger-Wave: a Normal Form Approach",
   arXiv:2504.20576 (v2), https://arxiv.org/abs/2504.20576, DOI:
   https://doi.org/10.1088/1751-8121/ae31c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20576.BirkhoffSymplectic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Unperturbed Flows, Time Averaging, Homological Inversion, and Normal Form Theory

This module formalizes the unperturbed Hamiltonian flows `Φ_h^s`, `Φ_k^s`, and `Φ_{H_0}^s` on
`BirkhoffPhaseSpace E`, the Lie derivative operator `L_K` and Hamiltonian vector field `X_K`, Lie
series Taylor expansions along Hamiltonian flows, ergodic time averaging `⟨F⟩` and mean-zero
deviations `{F}` along the `2π`-periodic harmonic-oscillator flow, inversion of `L_h` via the
time-weighted integral `L_h^{-1}`, finite Neumann-series homological inversion for `L_{H_0}`, and
the normal-form definition with respect to `h` together with orbital conservation of `h` for the
truncated normal form under standard Lean axioms (`arXiv:2504.20576v2`, Marangon, Ponno, and
Zanelli).

## Main declarations

- `Papers.«arxiv-2504.20576».flowH`, `Papers.«arxiv-2504.20576».flowK`,
  `Papers.«arxiv-2504.20576».flowH0`, `Papers.«arxiv-2504.20576».tendsto_l2NormSq_flowK_atTop`
- `Papers.«arxiv-2504.20576».lieDeriv`, `Papers.«arxiv-2504.20576».IsRealSymplecticGrad`,
  `Papers.«arxiv-2504.20576».hamiltonianVecField`,
  `Papers.«arxiv-2504.20576».lieDeriv_eq_varGradPair_hamiltonianVecField`
- `Papers.«arxiv-2504.20576».IsHamiltonianFlow`, `Papers.«arxiv-2504.20576».lieSeries`,
  `Papers.«arxiv-2504.20576».IsHamiltonianFlow.iteratedDeriv_comp`,
  `Papers.«arxiv-2504.20576».IsHamiltonianFlow.comp_eq_lieSeries_of_iterate_eq_zero`,
  `Papers.«arxiv-2504.20576».IsHamiltonianFlow.isBigO_sub_lieSeries`
- `Papers.«arxiv-2504.20576».tendsto_inv_mul_intervalIntegral_periodic`,
  `Papers.«arxiv-2504.20576».flowAvg`, `Papers.«arxiv-2504.20576».flowDev`,
  `Papers.«arxiv-2504.20576».IsPhaseHomogeneous`, `Papers.«arxiv-2504.20576».lieDerivHInv`,
  `Papers.«arxiv-2504.20576».lieDeriv_kgwH_eq_flowDev_iff`,
  `Papers.«arxiv-2504.20576».homologicalGen`, `Papers.«arxiv-2504.20576».homologicalGen_solves`
- `Papers.«arxiv-2504.20576».truncNormalForm`,
  `Papers.«arxiv-2504.20576».IsInNormalFormToOrder`,
  `Papers.«arxiv-2504.20576».IsInNormalFormToOrder.fieldPoissonBracket_truncNormalForm`,
  `Papers.«arxiv-2504.20576».IsInNormalFormToOrder.conserves_along_orbit`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.20576v2`):
- Section 2 (`\label{sec:model}`, lines 317--338): unperturbed equations and decoupled flows
  `\Phi_h^s`, `\Phi_k^s`, and `\Phi_{H_0}^s = \Phi_h^s \circ \Phi_k^s`, conservation of `h` and
  `k`, and unbounded `L^2` growth of `\Phi_k^s`.
- Subsection 2.1 (`\label{def:lieDeriv}`, `\label{lem:flowComposition}`,
  `\label{def:timeAverages}`, `\label{lem:eqLhG}`, `\eqref{eq:defLh-1}`, lines 340--397): Lie
  derivatives, flow composition and Lie series, periodic time averages, deviations from the
  average, and inversion of `L_h`.
- Section 3 (`\label{def:normalForm}`, lines 412--426): normal form to order `n` with respect to
  `h` and conservation of `h` along the truncated normal-form dynamics.
- Subsections 4.1--4.2 & 4.5 (`\eqref{eq:Z1def_fistOrder}`, `\eqref{eq:operatorSeries}`,
  `\label{sec:higherOrders}`, `\eqref{eq:KGW_nthOrdHomol}`, lines 690--802, 935--958): phase
  homogeneity under `\Phi_h^s`, explicit action of `L_h^{-1}`, and finite Neumann-series solution
  of the `n`-th order homological equation.

-/

public section

noncomputable section

namespace Papers.arxiv_2504_20576

open MeasureTheory Filter Asymptotics
open scoped SchwartzMap LineDeriv Laplacian Topology

private lemma hasDerivAt_mul_complex {u v : ℝ → ℂ} {u' v' : ℂ} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun τ ↦ u τ * v τ) (u s * v' + u' * v s) s :=
  ((((ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp_hasDerivAt s hu).clm_apply
    hv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by simp [add_comm])

private lemma hasDerivAt_ofReal_complex (s : ℝ) : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 s :=
  ((Complex.ofRealCLM.hasDerivAt (x := s)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv Complex.ofReal_one

private lemma hasDerivAt_ofReal_comp_complex {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun τ : ℝ ↦ (f τ : ℂ)) (f' : ℂ) s :=
  (((Complex.ofRealCLM.hasFDerivAt (x := f s)).comp_hasDerivAt s hf).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)

private lemma exp_I_mul_real_eq (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) = (Real.cos r : ℂ) + Complex.I * (Real.sin r : ℂ) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    mul_comm _ Complex.I]

private lemma hasDerivAt_exp_I_mul_real (r s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * (τ : ℂ)))
      ((Complex.I * (r : ℂ)) * Complex.exp (Complex.I * (r : ℂ) * (s : ℂ))) s := by
  have hfun : (fun τ : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * (τ : ℂ))) =
      fun τ : ℝ ↦ (Real.cos (r * τ) : ℂ) + Complex.I * (Real.sin (r * τ) : ℂ) := by
    ext τ; rw [mul_assoc, ← Complex.ofReal_mul, exp_I_mul_real_eq]
  have hlin : HasDerivAt (fun τ : ℝ ↦ r * τ) r s :=
    ((hasDerivAt_id s).const_mul r).congr_deriv (mul_one r)
  have hcos := hasDerivAt_ofReal_comp_complex hlin.cos
  have hsin := hasDerivAt_mul_complex (hasDerivAt_const s Complex.I)
    (hasDerivAt_ofReal_comp_complex hlin.sin)
  rw [hfun]; refine (hcos.add hsin).congr_deriv ?_
  have hexp : Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)) =
      (Real.cos (r * s) : ℂ) + Complex.I * (Real.sin (r * s) : ℂ) := by
    rw [mul_assoc, ← Complex.ofReal_mul, exp_I_mul_real_eq]
  rw [hexp]; simp only [Complex.ofReal_neg, Complex.ofReal_mul, zero_mul, add_zero]
  calc
    -(Real.sin (r * s) : ℂ) * (r : ℂ) + Complex.I * ((Real.cos (r * s) : ℂ) * (r : ℂ))
      = Complex.I ^ 2 * ((r : ℂ) * (Real.sin (r * s) : ℂ)) +
          Complex.I * (r : ℂ) * (Real.cos (r * s) : ℂ) := by rw [Complex.I_sq]; ring
    _ = Complex.I * (r : ℂ) * ((Real.cos (r * s) : ℂ) + Complex.I * (Real.sin (r * s) : ℂ)) := by
          ring

private lemma two_pi_complex_ne_zero : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'

/-! ### 1. Unperturbed Flows and Phase-Space Averaging Operators -/

section PhaseSpaceDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Harmonic-oscillator unperturbed flow `Φ_h^s(ψ, ϕ, p_ϕ) = (e^{-is} ψ, ϕ, p_ϕ)` on
`BirkhoffPhaseSpace E`. -/
def flowH (s : ℝ) (w : BirkhoffPhaseSpace E) : BirkhoffPhaseSpace E :=
  (Complex.exp (-Complex.I * (s : ℂ)) • w.1, w.2.1, w.2.2)

theorem flowH_def (s : ℝ) (w : BirkhoffPhaseSpace E) :
    flowH s w = (Complex.exp (-Complex.I * (s : ℂ)) • w.1, w.2.1, w.2.2) := by rfl
@[simp] theorem flowH_fst (s : ℝ) (w : BirkhoffPhaseSpace E) :
    (flowH s w).1 = Complex.exp (-Complex.I * (s : ℂ)) • w.1 := by rfl
@[simp] theorem flowH_snd_fst (s : ℝ) (w : BirkhoffPhaseSpace E) : (flowH s w).2.1 = w.2.1 := by
  rfl
@[simp] theorem flowH_snd_snd (s : ℝ) (w : BirkhoffPhaseSpace E) : (flowH s w).2.2 = w.2.2 := by
  rfl
@[simp] theorem flowH_zero (w : BirkhoffPhaseSpace E) : flowH 0 w = w := Prod.ext (by simp) rfl

/-- One-parameter group law `Φ_h^{s+t} = Φ_h^s ∘ Φ_h^t`. -/
theorem flowH_add (s t : ℝ) (w : BirkhoffPhaseSpace E) :
    flowH (s + t) w = flowH s (flowH t w) := by
  refine Prod.ext ?_ rfl
  rw [flowH_fst, flowH_fst, flowH_fst, ← mul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Exact `2π`-periodicity identity `Φ_h^{2π}(w) = w`. -/
@[simp] theorem flowH_two_pi (w : BirkhoffPhaseSpace E) : flowH (2 * Real.pi) w = w := by
  refine Prod.ext ?_ rfl
  have harg : -Complex.I * ((2 * Real.pi : ℝ) : ℂ) = -(2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [flowH_fst, harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_smul]

/-- The harmonic-oscillator flow `s ↦ flowH s w` is periodic of period `2π`. -/
theorem periodic_flowH (w : BirkhoffPhaseSpace E) :
    Function.Periodic (fun s ↦ flowH s w) (2 * Real.pi) :=
  fun s ↦ by dsimp only; rw [flowH_add, flowH_two_pi]

/-- Action of `flowH` on the conjugate massive field: `(Φ_h^s ψ)* = e^{is} ψ*`. -/
theorem conjSchwartz_flowH_fst (s : ℝ) (w : BirkhoffPhaseSpace E) :
    conjSchwartz (flowH s w).1 = Complex.exp (Complex.I * (s : ℂ)) • conjSchwartz w.1 := by
  rw [flowH_fst, conjSchwartz_smul]; congr 1
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]

/-- Free-particle unperturbed flow `Φ_k^s(ψ, ϕ, p_ϕ) = (ψ, ϕ + s p_ϕ, p_ϕ)` on
`BirkhoffPhaseSpace E`. -/
def flowK (s : ℝ) (w : BirkhoffPhaseSpace E) : BirkhoffPhaseSpace E :=
  (w.1, w.2.1 + s • w.2.2, w.2.2)

theorem flowK_def (s : ℝ) (w : BirkhoffPhaseSpace E) :
    flowK s w = (w.1, w.2.1 + s • w.2.2, w.2.2) := by rfl
@[simp] theorem flowK_fst (s : ℝ) (w : BirkhoffPhaseSpace E) : (flowK s w).1 = w.1 := by rfl
@[simp] theorem flowK_snd_fst (s : ℝ) (w : BirkhoffPhaseSpace E) :
    (flowK s w).2.1 = w.2.1 + s • w.2.2 := by rfl
@[simp] theorem flowK_snd_snd (s : ℝ) (w : BirkhoffPhaseSpace E) : (flowK s w).2.2 = w.2.2 := by
  rfl
@[simp] theorem flowK_zero (w : BirkhoffPhaseSpace E) : flowK 0 w = w :=
  Prod.ext rfl (Prod.ext (by simp) rfl)

/-- One-parameter group law `Φ_k^{s+t} = Φ_k^s ∘ Φ_k^t`. -/
theorem flowK_add (s t : ℝ) (w : BirkhoffPhaseSpace E) :
    flowK (s + t) w = flowK s (flowK t w) :=
  Prod.ext rfl (Prod.ext (by ext x; simp [add_smul]; ring) rfl)

/-- Unperturbed Klein--Gordon--Wave flow `Φ_{H_0}^s = Φ_h^s ∘ Φ_k^s` on `BirkhoffPhaseSpace E`. -/
def flowH0 (s : ℝ) (w : BirkhoffPhaseSpace E) : BirkhoffPhaseSpace E := flowH s (flowK s w)

theorem flowH0_def (s : ℝ) (w : BirkhoffPhaseSpace E) : flowH0 s w = flowH s (flowK s w) := by rfl
@[simp] theorem flowH0_fst (s : ℝ) (w : BirkhoffPhaseSpace E) :
    (flowH0 s w).1 = Complex.exp (-Complex.I * (s : ℂ)) • w.1 := by rfl
@[simp] theorem flowH0_snd_fst (s : ℝ) (w : BirkhoffPhaseSpace E) :
    (flowH0 s w).2.1 = w.2.1 + s • w.2.2 := by rfl
@[simp] theorem flowH0_snd_snd (s : ℝ) (w : BirkhoffPhaseSpace E) :
    (flowH0 s w).2.2 = w.2.2 := by rfl

/-- Commutativity of the harmonic-oscillator and free-particle flows:
`Φ_h^s ∘ Φ_k^t = Φ_k^t ∘ Φ_h^s`. -/
theorem flowH_flowK_comm (s t : ℝ) (w : BirkhoffPhaseSpace E) :
    flowH s (flowK t w) = flowK t (flowH s w) := by rfl

@[simp] theorem flowH0_zero (w : BirkhoffPhaseSpace E) : flowH0 0 w = w := by
  rw [flowH0_def, flowK_zero, flowH_zero]

/-- One-parameter group law `Φ_{H_0}^{s+t} = Φ_{H_0}^s ∘ Φ_{H_0}^t`. -/
theorem flowH0_add (s t : ℝ) (w : BirkhoffPhaseSpace E) :
    flowH0 (s + t) w = flowH0 s (flowH0 t w) := by
  rw [flowH0_def, flowK_add, flowH_add, flowH_flowK_comm t s (flowK t w), ← flowH0_def,
    ← flowH0_def]

/-- Pointwise unperturbed massive-field evolution equation `∂_t ψ = -i ψ` along `flowH0`. -/
theorem hasDerivAt_flowH0_psi (w : BirkhoffPhaseSpace E) (t : ℝ) (x : E) :
    HasDerivAt (fun s : ℝ ↦ (flowH0 s w).1 x) (-Complex.I * (flowH0 t w).1 x) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)))
      (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) t := by
    simpa using hasDerivAt_exp_I_mul_real (-1) t
  refine ((hasDerivAt_mul_complex hexp (hasDerivAt_const t (w.1 x))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp [flowH0_fst])).congr_deriv ?_
  simp [flowH0_fst, mul_assoc]

/-- Pointwise unperturbed conjugate-field evolution equation `∂_t ψ* = i ψ*` along `flowH0`. -/
theorem hasDerivAt_flowH0_psiConj (w : BirkhoffPhaseSpace E) (t : ℝ) (x : E) :
    HasDerivAt (fun s : ℝ ↦ conjSchwartz (flowH0 s w).1 x)
      (Complex.I * conjSchwartz (flowH0 t w).1 x) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    simpa using hasDerivAt_exp_I_mul_real 1 t
  refine ((hasDerivAt_mul_complex hexp
    (hasDerivAt_const t (conjSchwartz w.1 x))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · rw [flowH0_def, conjSchwartz_flowH_fst]; simp
  · rw [flowH0_def, conjSchwartz_flowH_fst]; simp [mul_assoc]

/-- Pointwise unperturbed wave-field evolution equation `∂_t ϕ = p_ϕ` along `flowH0`. -/
theorem hasDerivAt_flowH0_phi (w : BirkhoffPhaseSpace E) (t : ℝ) (x : E) :
    HasDerivAt (fun s : ℝ ↦ (flowH0 s w).2.1 x) ((flowH0 t w).2.2 x) t := by
  simpa [flowH0_snd_fst, flowH0_snd_snd, add_apply, smul_apply] using
    ((hasDerivAt_id t).mul_const (w.2.2 x)).const_add (w.2.1 x)

/-- Pointwise unperturbed wave-momentum evolution equation `∂_t p_ϕ = 0` along `flowH0`. -/
theorem hasDerivAt_flowH0_pPhi (w : BirkhoffPhaseSpace E) (t : ℝ) (x : E) :
    HasDerivAt (fun s : ℝ ↦ (flowH0 s w).2.2 x) 0 t :=
  hasDerivAt_const t (w.2.2 x)

/-- Reality condition on a Birkhoff variational gradient `(δK/δψ, δK/δψ*, δK/δϕ, δK/δp_ϕ)` of a
real-valued Hamiltonian `K`: `δK/δψ* = (δK/δψ)*` and `δK/δϕ`, `δK/δp_ϕ` have zero imaginary
part. -/
def IsRealSymplecticGrad (g : VarGrad E) : Prop :=
  g.dPsiConj = conjSchwartz g.dPsi ∧ (∀ x, (g.dPhi x).im = 0) ∧ (∀ x, (g.dPPhi x).im = 0)

theorem isRealSymplecticGrad_def (g : VarGrad E) :
    IsRealSymplecticGrad g ↔
      g.dPsiConj = conjSchwartz g.dPsi ∧
        (∀ x, (g.dPhi x).im = 0) ∧ (∀ x, (g.dPPhi x).im = 0) := by rfl

/-- Time average `⟨F⟩(w) := (1 / 2π) ∫_0^{2π} F(Φ_h^s w) ds` along the `2π`-periodic
harmonic-oscillator flow `flowH`. -/
def flowAvg (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), F (flowH s w)

theorem flowAvg_def (F : BirkhoffPhaseSpace E → ℂ) :
    flowAvg F = fun w ↦
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), F (flowH s w) := by rfl
theorem flowAvg_apply (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    flowAvg F w =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), F (flowH s w) := by rfl

@[simp] theorem flowAvg_const (c : ℂ) (w : BirkhoffPhaseSpace E) :
    flowAvg (fun _ ↦ c) w = c := by
  rw [flowAvg_apply, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
    ← mul_assoc, inv_mul_cancel₀ two_pi_complex_ne_zero, one_mul]
@[simp] theorem flowAvg_zero (w : BirkhoffPhaseSpace E) :
    flowAvg (0 : BirkhoffPhaseSpace E → ℂ) w = 0 := flowAvg_const 0 w
theorem flowAvg_smul (c : ℂ) (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    flowAvg (c • F) w = c * flowAvg F w := by
  simp only [flowAvg_apply, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]; ring

private lemma flowAvg_add_of_continuous {F₁ F₂ : BirkhoffPhaseSpace E → ℂ}
    {w : BirkhoffPhaseSpace E} (h₁ : Continuous (fun s ↦ F₁ (flowH s w)))
    (h₂ : Continuous (fun s ↦ F₂ (flowH s w))) :
    flowAvg (F₁ + F₂) w = flowAvg F₁ w + flowAvg F₂ w := by
  simp only [flowAvg_apply, Pi.add_apply]
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    mul_add]

private lemma flowAvg_sub_of_continuous {F₁ F₂ : BirkhoffPhaseSpace E → ℂ}
    {w : BirkhoffPhaseSpace E} (h₁ : Continuous (fun s ↦ F₁ (flowH s w)))
    (h₂ : Continuous (fun s ↦ F₂ (flowH s w))) :
    flowAvg (F₁ - F₂) w = flowAvg F₁ w - flowAvg F₂ w := by
  have hneg : -F₂ = (-1 : ℂ) • F₂ := by ext u; simp
  rw [sub_eq_add_neg, flowAvg_add_of_continuous h₁ h₂.neg, hneg, flowAvg_smul]; ring

/-- Invariance of `flowAvg` under composition with `flowH`: `⟨F⟩(Φ_h^t w) = ⟨F⟩(w)`. -/
@[simp] theorem flowAvg_comp_flowH (F : BirkhoffPhaseSpace E → ℂ) (t : ℝ)
    (w : BirkhoffPhaseSpace E) : flowAvg F (flowH t w) = flowAvg F w := by
  simp only [flowAvg_apply, ← flowH_add]; congr 1
  have hper : Function.Periodic (fun r ↦ F (flowH r w)) (2 * Real.pi) := (periodic_flowH w).comp F
  have hshift := intervalIntegral.integral_comp_add_right (fun r ↦ F (flowH r w)) t
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  rw [zero_add, add_comm (2 * Real.pi) t] at hshift
  rw [hshift, hper.intervalIntegral_add_eq t 0, zero_add]

/-- Idempotence of the time-averaging projection: `⟨⟨F⟩⟩ = ⟨F⟩`. -/
@[simp] theorem flowAvg_idem (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    flowAvg (flowAvg F) w = flowAvg F w := by
  rw [flowAvg_apply]; simp_rw [flowAvg_comp_flowH]; exact flowAvg_const (flowAvg F w) w

/-- Deviation `{F} := F - ⟨F⟩` of a functional `F` from its time average along `flowH`. -/
def flowDev (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) : ℂ := F w - flowAvg F w

theorem flowDev_def (F : BirkhoffPhaseSpace E → ℂ) : flowDev F = fun w ↦ F w - flowAvg F w := by
  rfl
theorem flowDev_apply (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    flowDev F w = F w - flowAvg F w := by rfl
@[simp] theorem flowDev_const (c : ℂ) : flowDev (fun _ : BirkhoffPhaseSpace E ↦ c) = 0 := by
  ext w; simp [flowDev_apply]
@[simp] theorem flowDev_zero : flowDev (0 : BirkhoffPhaseSpace E → ℂ) = 0 := flowDev_const 0
theorem flowDev_smul (c : ℂ) (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    flowDev (c • F) w = c * flowDev F w := by
  simp only [flowDev_apply, Pi.smul_apply, smul_eq_mul, flowAvg_smul]; ring

private lemma flowAvg_flowDev_of_continuous {F : BirkhoffPhaseSpace E → ℂ}
    {w : BirkhoffPhaseSpace E} (hcont : Continuous (fun s ↦ F (flowH s w))) :
    flowAvg (flowDev F) w = 0 := by
  change flowAvg (F - flowAvg F) w = 0
  rw [flowAvg_sub_of_continuous hcont (by simpa [flowAvg_comp_flowH] using continuous_const),
    flowAvg_idem, sub_self]

/-- Phase homogeneity of integer degree `m : ℤ` under `flowH`: `F(Φ_h^s w) = e^{i m s} F(w)`. -/
def IsPhaseHomogeneous (m : ℤ) (F : BirkhoffPhaseSpace E → ℂ) : Prop :=
  ∀ (s : ℝ) (w : BirkhoffPhaseSpace E),
    F (flowH s w) = Complex.exp (Complex.I * (m : ℂ) * (s : ℂ)) * F w

theorem isPhaseHomogeneous_def (m : ℤ) (F : BirkhoffPhaseSpace E → ℂ) :
    IsPhaseHomogeneous m F ↔
      ∀ (s : ℝ) (w : BirkhoffPhaseSpace E),
        F (flowH s w) = Complex.exp (Complex.I * (m : ℂ) * (s : ℂ)) * F w := by rfl
theorem isPhaseHomogeneous_const (c : ℂ) :
    IsPhaseHomogeneous 0 (fun _ : BirkhoffPhaseSpace E ↦ c) := fun _ _ ↦ by simp
theorem isPhaseHomogeneous_zero (m : ℤ) :
    IsPhaseHomogeneous m (0 : BirkhoffPhaseSpace E → ℂ) := fun _ _ ↦ by simp
theorem IsPhaseHomogeneous.add {m : ℤ} {F₁ F₂ : BirkhoffPhaseSpace E → ℂ}
    (h₁ : IsPhaseHomogeneous m F₁) (h₂ : IsPhaseHomogeneous m F₂) :
    IsPhaseHomogeneous m (F₁ + F₂) :=
  fun s w ↦ by simp only [Pi.add_apply, h₁ s w, h₂ s w]; ring
theorem IsPhaseHomogeneous.sub {m : ℤ} {F₁ F₂ : BirkhoffPhaseSpace E → ℂ}
    (h₁ : IsPhaseHomogeneous m F₁) (h₂ : IsPhaseHomogeneous m F₂) :
    IsPhaseHomogeneous m (F₁ - F₂) :=
  fun s w ↦ by simp only [Pi.sub_apply, h₁ s w, h₂ s w]; ring
theorem IsPhaseHomogeneous.smul {m : ℤ} (c : ℂ) {F : BirkhoffPhaseSpace E → ℂ}
    (h : IsPhaseHomogeneous m F) : IsPhaseHomogeneous m (c • F) :=
  fun s w ↦ by simp only [Pi.smul_apply, smul_eq_mul, h s w]; ring

theorem IsPhaseHomogeneous.flowAvg_eq_self {F : BirkhoffPhaseSpace E → ℂ}
    (hm : IsPhaseHomogeneous 0 F) : flowAvg F = F := by
  ext w; have hconst : ∀ s : ℝ, F (flowH s w) = F w := fun s ↦ by simpa using hm s w
  simp_rw [flowAvg_apply, hconst]; exact flowAvg_const (F w) w

theorem IsPhaseHomogeneous.flowDev_eq_zero {F : BirkhoffPhaseSpace E → ℂ}
    (hm : IsPhaseHomogeneous 0 F) : flowDev F = 0 := by
  ext w; simp [flowDev_apply, hm.flowAvg_eq_self]

private lemma exp_I_mul_int_two_pi (m : ℤ) :
    Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
  have harg : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

private lemma integral_exp_I_mul_int_eq_zero {m : ℤ} (hm : m ≠ 0) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (s : ℂ))) = 0 := by
  set c : ℂ := Complex.I * (m : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
  have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * (t : ℂ)))
      (Complex.exp (c * (s : ℂ))) s := fun s ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
        (c * Complex.exp (c * (s : ℂ))) s := by
      simpa [c] using hasDerivAt_exp_I_mul_real (m : ℝ) s
    refine (hasDerivAt_mul_complex (hasDerivAt_const s c⁻¹) hexp).congr_deriv ?_
    rw [zero_mul, add_zero, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hcont : Continuous (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (hcont.intervalIntegrable 0 (2 * Real.pi))
  rw [hftc, show c * ((2 * Real.pi : ℝ) : ℂ) = Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)
    from rfl, exp_I_mul_int_two_pi m]; simp

theorem IsPhaseHomogeneous.flowAvg_eq_zero {m : ℤ} {F : BirkhoffPhaseSpace E → ℂ}
    (hm : IsPhaseHomogeneous m F) (hm0 : m ≠ 0) : flowAvg F = 0 := by
  ext w; simp_rw [flowAvg_apply, hm _ w, intervalIntegral.integral_mul_const,
    integral_exp_I_mul_int_eq_zero hm0, zero_mul, mul_zero, Pi.zero_apply]

theorem IsPhaseHomogeneous.flowDev_eq_self {m : ℤ} {F : BirkhoffPhaseSpace E → ℂ}
    (hm : IsPhaseHomogeneous m F) (hm0 : m ≠ 0) : flowDev F = F := by
  ext w; simp [flowDev_apply, hm.flowAvg_eq_zero hm0]

/-- Weighted period-integral operator `L_h^{-1} F(w) := (1 / 2π) ∫_0^{2π} s F(Φ_h^s w) ds`
inverting `L_h` on zero-average functionals. -/
def lieDerivHInv (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), (s : ℂ) * F (flowH s w)

theorem lieDerivHInv_def (F : BirkhoffPhaseSpace E → ℂ) :
    lieDerivHInv F = fun w ↦
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), (s : ℂ) * F (flowH s w) := by rfl
theorem lieDerivHInv_apply (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    lieDerivHInv F w =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), (s : ℂ) * F (flowH s w) := by rfl
@[simp] theorem lieDerivHInv_zero (w : BirkhoffPhaseSpace E) :
    lieDerivHInv (0 : BirkhoffPhaseSpace E → ℂ) w = 0 := by simp [lieDerivHInv_apply]
theorem lieDerivHInv_smul (c : ℂ) (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    lieDerivHInv (c • F) w = c * lieDerivHInv F w := by
  simp only [lieDerivHInv_apply, Pi.smul_apply, smul_eq_mul]
  have hpull : (fun s : ℝ ↦ (s : ℂ) * (c * F (flowH s w))) =
      fun s : ℝ ↦ c * ((s : ℂ) * F (flowH s w)) := funext fun _ ↦ by ring
  rw [hpull, intervalIntegral.integral_const_mul]; ring

private lemma lieDerivHInv_add_of_continuous {F₁ F₂ : BirkhoffPhaseSpace E → ℂ}
    {w : BirkhoffPhaseSpace E} (h₁ : Continuous (fun s ↦ F₁ (flowH s w)))
    (h₂ : Continuous (fun s ↦ F₂ (flowH s w))) :
    lieDerivHInv (F₁ + F₂) w = lieDerivHInv F₁ w + lieDerivHInv F₂ w := by
  simp only [lieDerivHInv_apply, Pi.add_apply, mul_add]
  have hi₁ : IntervalIntegrable (fun s : ℝ ↦ (s : ℂ) * F₁ (flowH s w)) volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.mul h₁).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun s : ℝ ↦ (s : ℂ) * F₂ (flowH s w)) volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.mul h₂).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi₁ hi₂, mul_add]

/-- Action of `lieDerivHInv` on a phase-invariant (`m = 0`) functional: `L_h^{-1} F = π F`. -/
theorem IsPhaseHomogeneous.lieDerivHInv_zero_deg {F : BirkhoffPhaseSpace E → ℂ}
    (hm : IsPhaseHomogeneous 0 F) : lieDerivHInv F = (Real.pi : ℂ) • F := by
  ext w; have hconst : ∀ s : ℝ, F (flowH s w) = F w := fun s ↦ by simpa using hm s w
  have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ ((t ^ 2 / 2 : ℝ) : ℂ)) (s : ℂ) s := fun s ↦
    hasDerivAt_ofReal_comp_complex (by simpa using ((hasDerivAt_id s).pow 2).div_const (2 : ℝ))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (Complex.continuous_ofReal.intervalIntegrable 0 (2 * Real.pi))
  simp_rw [lieDerivHInv_apply, hconst, intervalIntegral.integral_mul_const, hint,
    Pi.smul_apply, smul_eq_mul]
  have hpi : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ((((2 * Real.pi) ^ 2 / 2 : ℝ) : ℂ) - (((0 : ℝ) ^ 2 / 2 : ℝ) : ℂ)) = (Real.pi : ℂ) := by
    have h2pi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [h2pi]; ring
  rw [← mul_assoc, hpi]

/-- Action of `lieDerivHInv` on a phase-homogeneous functional of nonzero degree `m ≠ 0`:
`L_h^{-1} F = (i m)^{-1} F`. -/
theorem IsPhaseHomogeneous.lieDerivHInv_eq {m : ℤ} {F : BirkhoffPhaseSpace E → ℂ}
    (hm : IsPhaseHomogeneous m F) (hm0 : m ≠ 0) :
    lieDerivHInv F = (Complex.I * (m : ℂ))⁻¹ • F := by
  ext w; set c : ℂ := Complex.I * (m : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm0)
  have hd : ∀ s : ℝ, HasDerivAt
      (fun t : ℝ ↦ ((t : ℂ) * c⁻¹ - c⁻¹ ^ 2) * Complex.exp (c * (t : ℂ)))
      ((s : ℂ) * Complex.exp (c * (s : ℂ))) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * c⁻¹ - c⁻¹ ^ 2) c⁻¹ s :=
      ((hasDerivAt_mul_complex (hasDerivAt_ofReal_complex s)
        (hasDerivAt_const s c⁻¹)).sub_const (c⁻¹ ^ 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
        (c * Complex.exp (c * (s : ℂ))) s := by
      simpa [c] using hasDerivAt_exp_I_mul_real (m : ℝ) s
    refine (hasDerivAt_mul_complex h1 h2).congr_deriv ?_; field_simp [hc]; ring
  have hcont : Continuous (fun s : ℝ ↦ (s : ℂ) * Complex.exp (c * (s : ℂ))) :=
    Complex.continuous_ofReal.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (hcont.intervalIntegrable 0 (2 * Real.pi))
  have hval : (∫ s in (0 : ℝ)..(2 * Real.pi), (s : ℂ) * Complex.exp (c * (s : ℂ))) =
      ((2 * Real.pi : ℝ) : ℂ) * c⁻¹ := by
    rw [hftc, show c * ((2 * Real.pi : ℝ) : ℂ) = Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)
      from rfl, exp_I_mul_int_two_pi m]; simp
  have hrewrite : (fun s : ℝ ↦ (s : ℂ) * F (flowH s w)) =
      fun s : ℝ ↦ ((s : ℂ) * Complex.exp (c * (s : ℂ))) * F w := by
    ext s; rw [hm s w]; simp [c, mul_assoc]
  simp only [lieDerivHInv_apply, hrewrite, intervalIntegral.integral_mul_const, hval,
    Pi.smul_apply, smul_eq_mul, c]
  have h2pi := two_pi_complex_ne_zero; field_simp [h2pi, hc]

/-- `lieDerivHInv` preserves phase homogeneity of every integer degree `m : ℤ`. -/
theorem IsPhaseHomogeneous.lieDerivHInv {m : ℤ} {F : BirkhoffPhaseSpace E → ℂ}
    (hm : IsPhaseHomogeneous m F) : IsPhaseHomogeneous m (lieDerivHInv F) := by
  by_cases hm0 : m = 0
  · subst hm0; rw [hm.lieDerivHInv_zero_deg]; exact hm.smul _
  · rw [hm.lieDerivHInv_eq hm0]; exact hm.smul _

/-- Truncated order-`n` normal form Hamiltonian `(h + k) + ∑_{j=1}^n ε^j Z_j`. -/
def truncNormalForm (h k : BirkhoffPhaseSpace E → ℂ) (n : ℕ)
    (Z : ℕ → BirkhoffPhaseSpace E → ℂ) (ε : ℝ) (w : BirkhoffPhaseSpace E) : ℂ :=
  (h w + k w) + ∑ j ∈ Finset.Icc 1 n, ((ε ^ j : ℝ) : ℂ) * Z j w

theorem truncNormalForm_def (h k : BirkhoffPhaseSpace E → ℂ) (n : ℕ)
    (Z : ℕ → BirkhoffPhaseSpace E → ℂ) (ε : ℝ) :
    truncNormalForm h k n Z ε = fun w ↦
      (h w + k w) + ∑ j ∈ Finset.Icc 1 n, ((ε ^ j : ℝ) : ℂ) * Z j w := by rfl
theorem truncNormalForm_apply (h k : BirkhoffPhaseSpace E → ℂ) (n : ℕ)
    (Z : ℕ → BirkhoffPhaseSpace E → ℂ) (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    truncNormalForm h k n Z ε w =
      (h w + k w) + ∑ j ∈ Finset.Icc 1 n, ((ε ^ j : ℝ) : ℂ) * Z j w := by rfl
@[simp] theorem truncNormalForm_zero_order (h k : BirkhoffPhaseSpace E → ℂ)
    (Z : ℕ → BirkhoffPhaseSpace E → ℂ) (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    truncNormalForm h k 0 Z ε w = h w + k w := by simp [truncNormalForm_apply]

end PhaseSpaceDefs

/-! ### 2. Ergodic Periodic Integral Limit and Weighted Primitive Identity -/

/-- Ergodic time-average equivalence for continuous periodic functions: if `g : ℝ → ℂ` is
continuous and periodic of period `T > 0`, then `(1 / t) ∫_0^t g(s) ds` converges as `t → ∞` to
the period average `(1 / T) ∫_0^T g(s) ds`. -/
theorem tendsto_inv_mul_intervalIntegral_periodic {g : ℝ → ℂ} {T : ℝ}
    (hg : Continuous g) (hT : 0 < T) (hper : Function.Periodic g T) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * ∫ s in (0 : ℝ)..t, g s) atTop
      (𝓝 (((T : ℝ) : ℂ)⁻¹ * ∫ s in (0 : ℝ)..T, g s)) := by
  set I : ℂ := ∫ s in (0 : ℝ)..T, g s
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ hg.intervalIntegrable a b
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) T)
    (intervalIntegral.continuous_primitive hint 0).continuousOn
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ (B + ‖I‖) * t⁻¹) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    set r := Int.fract (t / T) * T
    have hr_mem : r ∈ Set.Ico 0 T := Int.fract_div_mul_self_mem_Ico T t hT
    have hdecomp_t : r + ⌊t / T⌋ • T = t := Int.fract_div_mul_self_add_zsmul_eq T t hT.ne'
    have hint_t : (∫ s in (0 : ℝ)..t, g s) = (∫ s in (0 : ℝ)..r, g s) + (⌊t / T⌋ : ℂ) * I := by
      conv_lhs => rw [← hdecomp_t]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 r)
          (hint r (r + ⌊t / T⌋ • T)),
        hper.intervalIntegral_add_zsmul_eq ⌊t / T⌋ r hint,
        hper.intervalIntegral_add_eq r 0, zero_add, zsmul_eq_mul]
    have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hfloor : (⌊t / T⌋ : ℂ) = ((t : ℂ) - (r : ℂ)) * (T : ℂ)⁻¹ := by
      have hreal : (⌊t / T⌋ : ℝ) * T = t - r := by
        have h := hdecomp_t; rw [zsmul_eq_mul] at h; linarith
      have hc : (⌊t / T⌋ : ℂ) * (T : ℂ) = (t : ℂ) - (r : ℂ) := by exact_mod_cast hreal
      rw [← hc, mul_assoc, mul_inv_cancel₀ hT_ne, mul_one]
    have hdiff : (t : ℂ)⁻¹ * (∫ s in (0 : ℝ)..t, g s) - (T : ℂ)⁻¹ * I =
        (t : ℂ)⁻¹ * ((∫ s in (0 : ℝ)..r, g s) - ((r : ℂ) * (T : ℂ)⁻¹) * I) := by
      rw [hint_t, hfloor]; field_simp [hT_ne, ht_ne]; ring
    rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have hrT : ‖(r : ℂ) * (T : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hr_mem.1, Real.norm_of_nonneg hT.le]
      exact (mul_inv_le_iff₀ hT).mpr (by linarith [hr_mem.2])
    have hsub_norm : ‖(∫ s in (0 : ℝ)..r, g s) - ((r : ℂ) * (T : ℂ)⁻¹) * I‖ ≤ B + ‖I‖ :=
      (norm_sub_le _ _).trans (by
        rw [norm_mul]
        simpa using add_le_add (hB r ⟨hr_mem.1, hr_mem.2.le⟩)
          (mul_le_mul_of_nonneg_right hrT (norm_nonneg I)))
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hsub_norm (inv_nonneg.mpr ht.le)
  · simpa using (tendsto_const_nhds (x := B + ‖I‖)).mul tendsto_inv_atTop_zero

private lemma weighted_periodic_integral_eq_primitive_sub {g : ℝ → ℂ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi))
    (hzero : (∫ r in (0 : ℝ)..(2 * Real.pi), g r) = 0) (t : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ s in (0 : ℝ)..(2 * Real.pi), (s : ℂ) * g (s + t)) =
      (∫ r in (0 : ℝ)..t, g r) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), (∫ r in (0 : ℝ)..u, g r) := by
  let A : ℝ → ℂ := fun u ↦ ∫ r in (0 : ℝ)..u, g r
  have hint_g : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ hg.intervalIntegrable a b
  have hdA : ∀ u : ℝ, HasDerivAt A (g u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hint_g 0 u)
      (hg.stronglyMeasurableAtFilter volume (𝓝 u)) hg.continuousAt
  have hcontA : Continuous A := intervalIntegral.continuous_primitive hint_g 0
  have hperA : Function.Periodic A (2 * Real.pi) := fun u ↦ by
    dsimp only [A]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_g 0 u)
        (hint_g u (u + 2 * Real.pi)),
      hper.intervalIntegral_add_eq u 0, zero_add, hzero, add_zero]
  have hd_prod : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) * A (τ + t))
      (A (s + t) + (s : ℂ) * g (s + t)) s := fun s ↦ by
    have hcomp := (hdA (s + t)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).add_const t)
    have hAt : HasDerivAt (fun τ : ℝ ↦ A (τ + t)) (g (s + t)) s :=
      (hcomp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    exact (hasDerivAt_mul_complex (hasDerivAt_ofReal_complex s) hAt).congr_deriv (by ring)
  have hcont1 : Continuous (fun s : ℝ ↦ A (s + t)) :=
    hcontA.comp (continuous_id.add continuous_const)
  have hcont2 : Continuous (fun s : ℝ ↦ (s : ℂ) * g (s + t)) :=
    Complex.continuous_ofReal.mul (hg.comp (continuous_id.add continuous_const))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd_prod s)
    ((hcont1.add hcont2).intervalIntegrable 0 (2 * Real.pi))
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _)
      (hcont2.intervalIntegrable _ _)] at hftc
  have hA_end : A (2 * Real.pi + t) = A t := by rw [add_comm]; exact hperA t
  have hA_shift : (∫ s in (0 : ℝ)..(2 * Real.pi), A (s + t)) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), A u := by
    have hs := intervalIntegral.integral_comp_add_right A t (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [zero_add, add_comm (2 * Real.pi) t] at hs
    rw [hs, hperA.intervalIntegral_add_eq t 0, zero_add]
  rw [hA_end, Complex.ofReal_zero, zero_mul, sub_zero, hA_shift] at hftc
  rw [eq_sub_of_add_eq' hftc, mul_sub, ← mul_assoc, inv_mul_cancel₀ two_pi_complex_ne_zero,
    one_mul]

/-! ### 3. Symplectic Dynamics, Lie Series, Homological Solver, and Normal Form Conservation -/

section HamiltonianFlowTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

@[simp] theorem kgwH_flowH (s : ℝ) (w : BirkhoffPhaseSpace E) : kgwH (flowH s w) = kgwH w := by
  rw [kgwH_def, kgwH_def]; congr 1; ext x
  have hconj := congrArg (· x) (conjSchwartz_flowH_fst s w)
  simp only [conjSchwartz_apply, smul_apply, smul_eq_mul] at hconj
  rw [hconj, flowH_fst, smul_apply, smul_eq_mul]
  calc
    Complex.exp (-Complex.I * (s : ℂ)) * w.1 x *
        (Complex.exp (Complex.I * (s : ℂ)) * star (w.1 x))
      = Complex.exp (-Complex.I * (s : ℂ) + Complex.I * (s : ℂ)) *
          (w.1 x * star (w.1 x)) := by rw [Complex.exp_add]; ring
    _ = w.1 x * star (w.1 x) := by simp

@[simp] theorem kgwK_flowH (s : ℝ) (w : BirkhoffPhaseSpace E) : kgwK (flowH s w) = kgwK w := by
  simp [kgwK_def]
@[simp] theorem kgwH_flowK (s : ℝ) (w : BirkhoffPhaseSpace E) : kgwH (flowK s w) = kgwH w := by
  simp [kgwH_def]
@[simp] theorem kgwK_flowK (s : ℝ) (w : BirkhoffPhaseSpace E) : kgwK (flowK s w) = kgwK w := by
  simp [kgwK_def]
@[simp] theorem kgwH_flowH0 (s : ℝ) (w : BirkhoffPhaseSpace E) : kgwH (flowH0 s w) = kgwH w := by
  rw [flowH0_def, kgwH_flowH, kgwH_flowK]
@[simp] theorem kgwK_flowH0 (s : ℝ) (w : BirkhoffPhaseSpace E) : kgwK (flowH0 s w) = kgwK w := by
  rw [flowH0_def, kgwK_flowH, kgwK_flowK]
@[simp] theorem kgwH0_flowH0 (s : ℝ) (w : BirkhoffPhaseSpace E) :
    kgwH0 (flowH0 s w) = kgwH0 w := by
  rw [kgwH0_def, kgwH0_def, kgwH_flowH0, kgwK_flowH0]

/-- Unbounded `L²`-norm growth of `(flowK s w).2.1 = ϕ + s p_ϕ` as `s → ∞` when `w.2.2 ≠ 0`. -/
theorem tendsto_l2NormSq_flowK_atTop {w : BirkhoffPhaseSpace E} (hw : w.2.2 ≠ 0) :
    Tendsto (fun s : ℝ ↦ ∫ x, ‖(flowK s w).2.1 x‖ ^ 2) atTop atTop := by
  set a : ℝ := ∫ x, ‖w.2.1 x‖ ^ 2
  set b : ℝ := ∫ x, w.2.1 x * w.2.2 x
  set c : ℝ := ∫ x, ‖w.2.2 x‖ ^ 2
  have hc_ne : c ≠ 0 := fun hc0 ↦
    hw ((SchwartzMap.integral_norm_sq_eq_zero_iff (μ := volume)).mp hc0)
  have hc_pos : 0 < c := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) hc_ne.symm
  have hquad : ∀ s : ℝ, (∫ x, ‖(flowK s w).2.1 x‖ ^ 2) =
      (a - b ^ 2 / c) + c * (s + b / c) ^ 2 := fun s ↦ by
    have hpt : (fun x ↦ ‖(flowK s w).2.1 x‖ ^ 2) =
        fun x ↦ (w.2.1 x * w.2.1 x + 2 * s * (w.2.1 x * w.2.2 x)) +
          s ^ 2 * (w.2.2 x * w.2.2 x) := by
      ext x; simp only [flowK_snd_fst, add_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs,
        sq_abs]; ring
    have hi1 := integral_add (μ := volume)
      (schwartzMul w.2.1 w.2.1 + (2 * s) • schwartzMul w.2.1 w.2.2).integrable
      ((s ^ 2) • schwartzMul w.2.2 w.2.2).integrable
    have hi2 := integral_add (μ := volume) (schwartzMul w.2.1 w.2.1).integrable
      ((2 * s) • schwartzMul w.2.1 w.2.2).integrable
    simp only [add_apply, smul_apply, smul_eq_mul, schwartzMul_apply] at hi1 hi2
    rw [hpt, hi1, hi2, integral_const_mul, integral_const_mul]
    have ha : ∫ x, w.2.1 x * w.2.1 x = a := by simp [a, Real.norm_eq_abs, sq]
    have hc : ∫ x, w.2.2 x * w.2.2 x = c := by simp [c, Real.norm_eq_abs, sq]
    rw [ha, hc]; field_simp [hc_ne]; ring
  simp_rw [hquad]
  exact tendsto_atTop_add_const_left atTop (a - b ^ 2 / c) (Tendsto.const_mul_atTop hc_pos
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_atTop_add_const_right atTop (b / c) tendsto_id)))

/-- Lie derivative operator `L_K F := {F, K}` along the Hamiltonian vector field of `K`. -/
def lieDeriv (K F : BirkhoffPhaseSpace E → ℂ) : BirkhoffPhaseSpace E → ℂ :=
  fieldPoissonBracket F K

theorem lieDeriv_def (K F : BirkhoffPhaseSpace E → ℂ) :
    lieDeriv K F = fieldPoissonBracket F K := by rfl
theorem lieDeriv_apply (K F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    lieDeriv K F w = fieldPoissonBracket F K w := by rfl

/-- Hamiltonian vector field `X_K(w) = (-i δK/δψ*, Re(δK/δp_ϕ), -Re(δK/δϕ))` on
`BirkhoffPhaseSpace E`. -/
def hamiltonianVecField (K : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    BirkhoffPhaseSpace E :=
  (-Complex.I • (varGradAt K w).dPsiConj,
    reSchwartz (varGradAt K w).dPPhi,
    -reSchwartz (varGradAt K w).dPhi)

theorem hamiltonianVecField_def (K : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    hamiltonianVecField K w =
      (-Complex.I • (varGradAt K w).dPsiConj,
        reSchwartz (varGradAt K w).dPPhi,
        -reSchwartz (varGradAt K w).dPhi) := by rfl
@[simp] theorem hamiltonianVecField_fst (K : BirkhoffPhaseSpace E → ℂ)
    (w : BirkhoffPhaseSpace E) :
    (hamiltonianVecField K w).1 = -Complex.I • (varGradAt K w).dPsiConj := by rfl
@[simp] theorem hamiltonianVecField_snd_fst (K : BirkhoffPhaseSpace E → ℂ)
    (w : BirkhoffPhaseSpace E) :
    (hamiltonianVecField K w).2.1 = reSchwartz (varGradAt K w).dPPhi := by rfl
@[simp] theorem hamiltonianVecField_snd_snd (K : BirkhoffPhaseSpace E → ℂ)
    (w : BirkhoffPhaseSpace E) :
    (hamiltonianVecField K w).2.2 = -reSchwartz (varGradAt K w).dPhi := by rfl

/-- Directional-derivative representation `L_K F(w) = {F, K}(w) = X_K(w) · ∇F(w)` when
`varGradAt K w` satisfies `IsRealSymplecticGrad`. -/
theorem lieDeriv_eq_varGradPair_hamiltonianVecField (K F : BirkhoffPhaseSpace E → ℂ)
    {w : BirkhoffPhaseSpace E} (hK : IsRealSymplecticGrad (varGradAt K w)) :
    lieDeriv K F w = varGradPair (varGradAt F w) (hamiltonianVecField K w) := by
  rcases hK with ⟨hpsi, hphi, hpphi⟩
  rw [lieDeriv_apply, fieldPoissonBracket_def, varGradPair_def]; congr 1; ext x
  have hstar : star ((varGradAt K w).dPsiConj x) = (varGradAt K w).dPsi x := by
    rw [hpsi, conjSchwartz_apply, star_star]
  have hI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  have hphi_eq : (((varGradAt K w).dPhi x).re : ℂ) = (varGradAt K w).dPhi x := by
    conv_rhs => rw [← Complex.re_add_im ((varGradAt K w).dPhi x), hphi x]
    simp
  have hpphi_eq : (((varGradAt K w).dPPhi x).re : ℂ) = (varGradAt K w).dPPhi x := by
    conv_rhs => rw [← Complex.re_add_im ((varGradAt K w).dPPhi x), hpphi x]
    simp
  simp only [hamiltonianVecField_fst, hamiltonianVecField_snd_fst, hamiltonianVecField_snd_snd,
    neg_smul, smul_apply, neg_apply, reSchwartz_apply, smul_eq_mul, star_neg, star_mul',
    hstar, hI, Complex.ofReal_neg, hphi_eq, hpphi_eq]; ring

theorem isRealSymplecticGrad_varGradAt_kgwH (w : BirkhoffPhaseSpace E) :
    IsRealSymplecticGrad (varGradAt kgwH w) := by simp [IsRealSymplecticGrad]
theorem isRealSymplecticGrad_varGradAt_kgwK (w : BirkhoffPhaseSpace E) :
    IsRealSymplecticGrad (varGradAt kgwK w) := by simp [IsRealSymplecticGrad]
theorem isRealSymplecticGrad_varGradAt_kgwH0 (w : BirkhoffPhaseSpace E) :
    IsRealSymplecticGrad (varGradAt kgwH0 w) := by simp [IsRealSymplecticGrad]

theorem isRealSymplecticGrad_varGradAt_kgwH1 (w : BirkhoffPhaseSpace E) :
    IsRealSymplecticGrad (varGradAt kgwH1 w) := by
  rw [(hasVarGradAt_kgwH1 w).varGradAt_eq, isRealSymplecticGrad_def]
  have hself : conjSchwartz (w.1 + conjSchwartz w.1) = w.1 + conjSchwartz w.1 := by
    rw [conjSchwartz_add, conjSchwartz_conjSchwartz, add_comm]
  refine ⟨?_, ?_, fun _ ↦ rfl⟩
  · rw [conjSchwartz_add, conjSchwartz_smul, conjSchwartz_laplacian, conjSchwartz_schwartzMul,
      conjSchwartz_ofRealSchwartz, hself]; simp
  · intro x
    have hlap : Δ (ofRealSchwartz w.2.1) x = ((Δ w.2.1 x : ℝ) : ℂ) := by
      rw [← ofRealSchwartz_laplacian, ofRealSchwartz_apply]
    have hre : w.1 x + conjSchwartz w.1 x = ((2 * (w.1 x).re : ℝ) : ℂ) := by
      rw [conjSchwartz_apply, Complex.star_def, Complex.add_conj]
    simp only [add_apply, neg_apply, smul_apply, schwartzMul_apply, hlap, hre, smul_eq_mul]
    norm_num [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_add]

@[simp] theorem hamiltonianVecField_kgwH (w : BirkhoffPhaseSpace E) :
    hamiltonianVecField kgwH w = (-Complex.I • w.1, 0, 0) := by simp [hamiltonianVecField_def]
@[simp] theorem hamiltonianVecField_kgwK (w : BirkhoffPhaseSpace E) :
    hamiltonianVecField kgwK w = (0, w.2.2, 0) := by simp [hamiltonianVecField_def]
@[simp] theorem hamiltonianVecField_kgwH0 (w : BirkhoffPhaseSpace E) :
    hamiltonianVecField kgwH0 w = (-Complex.I • w.1, w.2.2, 0) := by
  simp [hamiltonianVecField_def]

/-- Antisymmetry of the Lie derivative: `L_{K_1} K_2 = -L_{K_2} K_1`. -/
theorem lieDeriv_antisymm (K₁ K₂ : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    lieDeriv K₁ K₂ w = -lieDeriv K₂ K₁ w := fieldPoissonBracket_antisymm K₂ K₁ w
@[simp] theorem lieDeriv_self (K : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    lieDeriv K K w = 0 := fieldPoissonBracket_self K w
@[simp] theorem lieDeriv_const_right (K : BirkhoffPhaseSpace E → ℂ) (c : ℂ)
    (w : BirkhoffPhaseSpace E) : lieDeriv K (fun _ ↦ c) w = 0 :=
  fieldPoissonBracket_const_left c K w
@[simp] theorem lieDeriv_const_left (c : ℂ) (F : BirkhoffPhaseSpace E → ℂ)
    (w : BirkhoffPhaseSpace E) : lieDeriv (fun _ ↦ c) F w = 0 :=
  fieldPoissonBracket_const_right F c w
theorem lieDeriv_add_left {K₁ K₂ : BirkhoffPhaseSpace E → ℂ} (F : BirkhoffPhaseSpace E → ℂ)
    (h₁ : HasVarGrad K₁) (h₂ : HasVarGrad K₂) (w : BirkhoffPhaseSpace E) :
    lieDeriv (K₁ + K₂) F w = lieDeriv K₁ F w + lieDeriv K₂ F w :=
  fieldPoissonBracket_add_right F h₁ h₂ w
theorem lieDeriv_sub_left {K₁ K₂ : BirkhoffPhaseSpace E → ℂ} (F : BirkhoffPhaseSpace E → ℂ)
    (h₁ : HasVarGrad K₁) (h₂ : HasVarGrad K₂) (w : BirkhoffPhaseSpace E) :
    lieDeriv (K₁ - K₂) F w = lieDeriv K₁ F w - lieDeriv K₂ F w :=
  fieldPoissonBracket_sub_right F h₁ h₂ w
theorem lieDeriv_smul_left (c : ℂ) {K : BirkhoffPhaseSpace E → ℂ} (F : BirkhoffPhaseSpace E → ℂ)
    (hK : HasVarGrad K) (w : BirkhoffPhaseSpace E) :
    lieDeriv (c • K) F w = c * lieDeriv K F w :=
  fieldPoissonBracket_smul_right F c hK w
theorem lieDeriv_add_right (K : BirkhoffPhaseSpace E → ℂ) {F₁ F₂ : BirkhoffPhaseSpace E → ℂ}
    (h₁ : HasVarGrad F₁) (h₂ : HasVarGrad F₂) (w : BirkhoffPhaseSpace E) :
    lieDeriv K (F₁ + F₂) w = lieDeriv K F₁ w + lieDeriv K F₂ w :=
  fieldPoissonBracket_add_left K h₁ h₂ w
theorem lieDeriv_sub_right (K : BirkhoffPhaseSpace E → ℂ) {F₁ F₂ : BirkhoffPhaseSpace E → ℂ}
    (h₁ : HasVarGrad F₁) (h₂ : HasVarGrad F₂) (w : BirkhoffPhaseSpace E) :
    lieDeriv K (F₁ - F₂) w = lieDeriv K F₁ w - lieDeriv K F₂ w :=
  fieldPoissonBracket_sub_left K h₁ h₂ w
theorem lieDeriv_smul_right (K : BirkhoffPhaseSpace E → ℂ) (c : ℂ) {F : BirkhoffPhaseSpace E → ℂ}
    (hF : HasVarGrad F) (w : BirkhoffPhaseSpace E) :
    lieDeriv K (c • F) w = c * lieDeriv K F w :=
  fieldPoissonBracket_smul_left c K hF w

theorem lieDeriv_sum_right {ι : Type*} (K : BirkhoffPhaseSpace E → ℂ) (s : Finset ι)
    {F : ι → BirkhoffPhaseSpace E → ℂ} (hF : ∀ i ∈ s, HasVarGrad (F i))
    (w : BirkhoffPhaseSpace E) :
    lieDeriv K (∑ i ∈ s, F i) w = ∑ i ∈ s, lieDeriv K (F i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(show (0 : BirkhoffPhaseSpace E → ℂ) = fun _ ↦ 0 from rfl)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      lieDeriv_add_right K (hF a (Finset.mem_insert_self a s))
        (HasVarGrad.sum s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) w,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- Decomposition `L_{H_0} F = L_h F + L_k F` of the unperturbed Lie derivative. -/
theorem lieDeriv_kgwH0 (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    lieDeriv kgwH0 F w = lieDeriv kgwH F w + lieDeriv kgwK F w := by
  have heq : kgwH0 (E := E) = kgwH + kgwK := funext kgwH0_def
  rw [heq]; exact lieDeriv_add_left F hasVarGrad_kgwH hasVarGrad_kgwK w

/-- One-parameter Hamiltonian flow `Φ` generated by `K`: `Φ^0 = id`, `Φ^{s+t} = Φ^s ∘ Φ^t`, and
`d/dt (F ∘ Φ^t)(s) = (L_K F)(Φ^s w)` for every differentiable functional `F`. -/
def IsHamiltonianFlow (K : BirkhoffPhaseSpace E → ℂ)
    (Φ : ℝ → BirkhoffPhaseSpace E → BirkhoffPhaseSpace E) : Prop :=
  (∀ w, Φ 0 w = w) ∧
    (∀ s t w, Φ (s + t) w = Φ s (Φ t w)) ∧
    ∀ F : BirkhoffPhaseSpace E → ℂ, HasVarGrad F →
      ∀ s w, HasDerivAt (fun t ↦ F (Φ t w)) (lieDeriv K F (Φ s w)) s

theorem isHamiltonianFlow_def (K : BirkhoffPhaseSpace E → ℂ)
    (Φ : ℝ → BirkhoffPhaseSpace E → BirkhoffPhaseSpace E) :
    IsHamiltonianFlow K Φ ↔
      (∀ w, Φ 0 w = w) ∧
        (∀ s t w, Φ (s + t) w = Φ s (Φ t w)) ∧
        ∀ F : BirkhoffPhaseSpace E → ℂ, HasVarGrad F →
          ∀ s w, HasDerivAt (fun t ↦ F (Φ t w)) (lieDeriv K F (Φ s w)) s := by rfl

theorem IsHamiltonianFlow.map_zero {K : BirkhoffPhaseSpace E → ℂ}
    {Φ : ℝ → BirkhoffPhaseSpace E → BirkhoffPhaseSpace E} (hΦ : IsHamiltonianFlow K Φ)
    (w : BirkhoffPhaseSpace E) : Φ 0 w = w := hΦ.1 w
theorem IsHamiltonianFlow.hasDerivAt {K : BirkhoffPhaseSpace E → ℂ}
    {Φ : ℝ → BirkhoffPhaseSpace E → BirkhoffPhaseSpace E} (hΦ : IsHamiltonianFlow K Φ)
    {F : BirkhoffPhaseSpace E → ℂ} (hF : HasVarGrad F) (s : ℝ) (w : BirkhoffPhaseSpace E) :
    HasDerivAt (fun t ↦ F (Φ t w)) (lieDeriv K F (Φ s w)) s := hΦ.2.2 F hF s w

private lemma exp_neg_I_mul_eq_cos_sub_I_sin (r : ℝ) :
    Complex.exp (-Complex.I * (r : ℂ)) = (Real.cos r : ℂ) + (Real.sin r : ℂ) * (-Complex.I) := by
  have harg : -Complex.I * (r : ℂ) = Complex.I * ((-r : ℝ) : ℂ) := by push_cast; ring
  rw [harg, exp_I_mul_real_eq, Real.cos_neg, Real.sin_neg]; push_cast; ring

private lemma hasDerivAt_comp_flow_step {F : BirkhoffPhaseSpace E → ℂ} (hF : HasVarGrad F)
    (α β s : ℝ) (u : BirkhoffPhaseSpace E) :
    HasDerivAt
      (fun t ↦ F (Complex.exp (-Complex.I * ((α * (t - s) : ℝ) : ℂ)) • u.1,
        u.2.1 + (β * (t - s)) • u.2.2, u.2.2))
      (varGradPair (varGradAt F u) (α • (-Complex.I • u.1), β • u.2.2, 0)) s := by
  let δw : Fin 3 → BirkhoffPhaseSpace E := ![(u.1, 0, 0), (-Complex.I • u.1, 0, 0), (0, u.2.2, 0)]
  let γ : ℝ → Fin 3 → ℝ :=
    fun t ↦ ![Real.cos (α * (t - s)) - 1, Real.sin (α * (t - s)), β * (t - s)]
  have hlin : ∀ c : ℝ, HasDerivAt (fun t ↦ c * (t - s)) c s := fun c ↦ by
    simpa using ((hasDerivAt_id s).sub_const s).const_mul c
  have hγ0 : γ s = 0 := by ext i; fin_cases i <;> simp [γ]
  have hγ : ∀ i, HasDerivAt (fun t ↦ γ t i) (![0, α, β] i) s := fun i ↦ by
    fin_cases i
    · simpa [γ] using (hlin α).cos.sub_const (1 : ℝ)
    · simpa [γ] using (hlin α).sin
    · exact hlin β
  have hpath : ∀ t : ℝ,
      (Complex.exp (-Complex.I * ((α * (t - s) : ℝ) : ℂ)) • u.1,
        u.2.1 + (β * (t - s)) • u.2.2, u.2.2) = u + ∑ i, γ t i • δw i := fun t ↦ by
    refine Prod.ext ?_ (Prod.ext (by simp [δw, γ, Fin.sum_univ_three])
      (by simp [δw, γ, Fin.sum_univ_three]))
    ext x; rw [exp_neg_I_mul_eq_cos_sub_I_sin (α * (t - s))]
    simp [δw, γ, Fin.sum_univ_three, Complex.real_smul]; ring
  refine (((hF.hasVarGradAt u).hasDerivAt_comp_fin δw γ ![0, α, β] hγ0 hγ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by rw [hpath t])).congr_deriv ?_
  rw [Fin.sum_univ_three]
  have h2 : (![0, α, β] : Fin 3 → ℝ) 2 = β := rfl
  have hδ1 : δw 1 = (-Complex.I • u.1, 0, 0) := rfl
  have hδ2 : δw 2 = (0, u.2.2, 0) := rfl
  simp only [Matrix.cons_val_zero, Complex.ofReal_zero, zero_mul, Matrix.cons_val_one, h2, hδ1,
    hδ2, zero_add, ← varGradPair_smul, ← varGradPair_add]
  congr 1; ext <;> simp

/-- `flowH` is the Hamiltonian flow generated by `kgwH`. -/
theorem isHamiltonianFlow_flowH : IsHamiltonianFlow (kgwH (E := E)) flowH := by
  refine ⟨flowH_zero, flowH_add, fun F hF s w ↦ ?_⟩
  refine ((hasDerivAt_comp_flow_step hF 1 0 s (flowH s w)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · congr 1; conv_lhs => rw [← sub_add_cancel t s, flowH_add]
    simp [flowH_def]
  · rw [lieDeriv_eq_varGradPair_hamiltonianVecField kgwH F
      (isRealSymplecticGrad_varGradAt_kgwH _), hamiltonianVecField_kgwH, one_smul, zero_smul]

/-- `flowK` is the Hamiltonian flow generated by `kgwK`. -/
theorem isHamiltonianFlow_flowK : IsHamiltonianFlow (kgwK (E := E)) flowK := by
  refine ⟨flowK_zero, flowK_add, fun F hF s w ↦ ?_⟩
  refine ((hasDerivAt_comp_flow_step hF 0 1 s (flowK s w)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · congr 1; conv_lhs => rw [← sub_add_cancel t s, flowK_add]
    simp [flowK_def]
  · rw [lieDeriv_eq_varGradPair_hamiltonianVecField kgwK F
      (isRealSymplecticGrad_varGradAt_kgwK _), hamiltonianVecField_kgwK, zero_smul, one_smul]

/-- `flowH0` is the Hamiltonian flow generated by `kgwH0`. -/
theorem isHamiltonianFlow_flowH0 : IsHamiltonianFlow (kgwH0 (E := E)) flowH0 := by
  refine ⟨flowH0_zero, flowH0_add, fun F hF s w ↦ ?_⟩
  refine ((hasDerivAt_comp_flow_step hF 1 1 s (flowH0 s w)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · congr 1; conv_lhs => rw [← sub_add_cancel t s, flowH0_add]
    simp [flowH0_def, flowH_def, flowK_def]
  · rw [lieDeriv_eq_varGradPair_hamiltonianVecField kgwH0 F
      (isRealSymplecticGrad_varGradAt_kgwH0 _), hamiltonianVecField_kgwH0, one_smul, one_smul]

/-- Truncated order-`n` Lie series `∑_{m=0}^n (s^m / m!) (L_K^m F)(w)`. -/
def lieSeries (n : ℕ) (s : ℝ) (K F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) : ℂ :=
  ∑ m ∈ Finset.range (n + 1),
    (((s ^ m : ℝ) / (m.factorial : ℝ) : ℝ) : ℂ) * ((lieDeriv K)^[m] F) w

theorem lieSeries_def (n : ℕ) (s : ℝ) (K F : BirkhoffPhaseSpace E → ℂ)
    (w : BirkhoffPhaseSpace E) :
    lieSeries n s K F w =
      ∑ m ∈ Finset.range (n + 1),
        (((s ^ m : ℝ) / (m.factorial : ℝ) : ℝ) : ℂ) * ((lieDeriv K)^[m] F) w := by rfl
@[simp] theorem lieSeries_zero_order (s : ℝ) (K F : BirkhoffPhaseSpace E → ℂ)
    (w : BirkhoffPhaseSpace E) : lieSeries 0 s K F w = F w := by simp [lieSeries_def]
@[simp] theorem lieSeries_at_zero (n : ℕ) (K F : BirkhoffPhaseSpace E → ℂ)
    (w : BirkhoffPhaseSpace E) : lieSeries n 0 K F w = F w := by
  rw [lieSeries_def, Finset.sum_range_succ']; simp

/-- Derivative of `(L_K^n F)(Φ^t w)` along a Hamiltonian flow `Φ`. -/
theorem IsHamiltonianFlow.hasDerivAt_iterate {K : BirkhoffPhaseSpace E → ℂ}
    {Φ : ℝ → BirkhoffPhaseSpace E → BirkhoffPhaseSpace E} (hΦ : IsHamiltonianFlow K Φ)
    (n : ℕ) {F : BirkhoffPhaseSpace E → ℂ} (hF : HasVarGrad ((lieDeriv K)^[n] F))
    (s : ℝ) (w : BirkhoffPhaseSpace E) :
    HasDerivAt (fun t ↦ ((lieDeriv K)^[n] F) (Φ t w)) (((lieDeriv K)^[n + 1] F) (Φ s w)) s := by
  rw [Function.iterate_succ_apply']; exact hΦ.hasDerivAt hF s w

/-- Iterated time derivative identity `d^n / dt^n (F ∘ Φ^t)(s) = (L_K^n F)(Φ^s w)` along `Φ`. -/
theorem IsHamiltonianFlow.iteratedDeriv_comp {K : BirkhoffPhaseSpace E → ℂ}
    {Φ : ℝ → BirkhoffPhaseSpace E → BirkhoffPhaseSpace E} (hΦ : IsHamiltonianFlow K Φ)
    (n : ℕ) {F : BirkhoffPhaseSpace E → ℂ} (hF : ∀ m ≤ n, HasVarGrad ((lieDeriv K)^[m] F))
    (s : ℝ) (w : BirkhoffPhaseSpace E) :
    iteratedDeriv n (fun t ↦ F (Φ t w)) s = ((lieDeriv K)^[n] F) (Φ s w) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun t ↦ F (Φ t w)) =
      fun t ↦ ((lieDeriv K)^[n] F) (Φ t w) from
        funext fun t ↦ ih (fun m hm ↦ hF m (Nat.le_succ_of_le hm)) t]
    exact (hΦ.hasDerivAt_iterate n (hF n (Nat.le_succ n)) s w).deriv

/-- Exact integral remainder identity for the order-`n` Lie series along `Φ`. -/
theorem IsHamiltonianFlow.sub_lieSeries_eq_intervalIntegral {K : BirkhoffPhaseSpace E → ℂ}
    {Φ : ℝ → BirkhoffPhaseSpace E → BirkhoffPhaseSpace E} (hΦ : IsHamiltonianFlow K Φ)
    (n : ℕ) {F : BirkhoffPhaseSpace E → ℂ} (hF : ∀ m ≤ n, HasVarGrad ((lieDeriv K)^[m] F))
    {w : BirkhoffPhaseSpace E} (hcont : Continuous (fun t ↦ ((lieDeriv K)^[n + 1] F) (Φ t w)))
    (s : ℝ) :
    F (Φ s w) - lieSeries n s K F w =
      ∫ t in (0 : ℝ)..s,
        ((((s - t) ^ n : ℝ) / (n.factorial : ℝ) : ℝ) : ℂ) *
          ((lieDeriv K)^[n + 1] F) (Φ t w) := by
  let term : ℕ → ℝ → ℂ := fun m t ↦
    ((((s - t) ^ m : ℝ) / (m.factorial : ℝ) : ℝ) : ℂ) * ((lieDeriv K)^[m] F) (Φ t w)
  let rem : ℕ → ℝ → ℂ := fun m t ↦
    ((((s - t) ^ m : ℝ) / (m.factorial : ℝ) : ℝ) : ℂ) * ((lieDeriv K)^[m + 1] F) (Φ t w)
  have hderiv_sum : ∀ k ≤ n, ∀ t : ℝ,
      HasDerivAt (fun τ ↦ ∑ m ∈ Finset.range (k + 1), term m τ) (rem k t) t := by
    intro k hk
    induction k with
    | zero =>
      intro t; simpa [term, rem] using hΦ.hasDerivAt_iterate 0 (hF 0 (Nat.zero_le n)) t w
    | succ k ih =>
      intro t
      have hc_real : HasDerivAt (fun τ : ℝ ↦ (s - τ) ^ (k + 1) / ((k + 1).factorial : ℝ))
          (-((s - t) ^ k / (k.factorial : ℝ))) t := by
        have hsub : HasDerivAt (fun τ : ℝ ↦ s - τ) (-1) t :=
          (((hasDerivAt_const t s).sub (hasDerivAt_id t)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
        refine ((hsub.pow (k + 1)).div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one]
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]
      have hterm_succ : HasDerivAt (term (k + 1)) (rem (k + 1) t - rem k t) t := by
        refine (hasDerivAt_mul_complex (hasDerivAt_ofReal_comp_complex hc_real)
          (hΦ.hasDerivAt_iterate (k + 1) (hF (k + 1) hk) t w)).congr_deriv ?_
        simp only [rem, Complex.ofReal_neg]; ring
      refine (((ih (Nat.le_of_succ_le hk) t).add hterm_succ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ ?_)).congr_deriv (add_sub_cancel _ _)
      simp [Finset.sum_range_succ]
  have hint : IntervalIntegrable (rem n) volume 0 s := by
    have hpoly : Continuous (fun t : ℝ ↦ ((((s - t) ^ n : ℝ) / (n.factorial : ℝ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (((continuous_const.sub continuous_id).pow n).div_const _)
    exact (hpoly.mul hcont).intervalIntegrable 0 s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hderiv_sum n le_rfl t) hint
  have hGs : (∑ m ∈ Finset.range (n + 1), term m s) = F (Φ s w) := by
    rw [Finset.sum_range_succ']; simp [term]
  have hG0 : (∑ m ∈ Finset.range (n + 1), term m 0) = lieSeries n s K F w := by
    simp [term, lieSeries_def, hΦ.map_zero w]
  rw [hGs, hG0] at hftc; exact hftc.symm

/-- Exact polynomial Lie series identity when `L_K^{n+1} F = 0`. -/
theorem IsHamiltonianFlow.comp_eq_lieSeries_of_iterate_eq_zero {K : BirkhoffPhaseSpace E → ℂ}
    {Φ : ℝ → BirkhoffPhaseSpace E → BirkhoffPhaseSpace E} (hΦ : IsHamiltonianFlow K Φ)
    (n : ℕ) {F : BirkhoffPhaseSpace E → ℂ} (hF : ∀ m ≤ n, HasVarGrad ((lieDeriv K)^[m] F))
    (hzero : (lieDeriv K)^[n + 1] F = 0) (s : ℝ) (w : BirkhoffPhaseSpace E) :
    F (Φ s w) = lieSeries n s K F w := by
  have hsub := hΦ.sub_lieSeries_eq_intervalIntegral n hF (w := w)
    (by simp [hzero, continuous_const]) s
  simp only [hzero, Pi.zero_apply, mul_zero, intervalIntegral.integral_zero] at hsub
  exact sub_eq_zero.mp hsub

/-- Asymptotic Taylor remainder estimate `F(Φ^s w) - lieSeries n s K F w = O(s^{n+1})` as
`s → 0` along a Hamiltonian flow `Φ`. -/
theorem IsHamiltonianFlow.isBigO_sub_lieSeries {K : BirkhoffPhaseSpace E → ℂ}
    {Φ : ℝ → BirkhoffPhaseSpace E → BirkhoffPhaseSpace E} (hΦ : IsHamiltonianFlow K Φ)
    (n : ℕ) {F : BirkhoffPhaseSpace E → ℂ} (hF : ∀ m ≤ n + 1, HasVarGrad ((lieDeriv K)^[m] F))
    (w : BirkhoffPhaseSpace E) :
    (fun s : ℝ ↦ F (Φ s w) - lieSeries n s K F w) =O[𝓝 0] (fun s : ℝ ↦ s ^ (n + 1)) := by
  have hcont : Continuous (fun t ↦ ((lieDeriv K)^[n + 1] F) (Φ t w)) :=
    Differentiable.continuous fun t ↦
      (hΦ.hasDerivAt_iterate (n + 1) (hF (n + 1) le_rfl) t w).differentiableAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hcont.continuousOn
  rw [Asymptotics.isBigO_iff]; refine ⟨M, ?_⟩
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with s hs
  rw [hΦ.sub_lieSeries_eq_intervalIntegral n (fun m hm ↦ hF m (Nat.le_succ_of_le hm)) hcont s]
  have hbound : ∀ t ∈ Set.uIoc 0 s,
      ‖((((s - t) ^ n : ℝ) / (n.factorial : ℝ) : ℝ) : ℂ) *
          ((lieDeriv K)^[n + 1] F) (Φ t w)‖ ≤ |s| ^ n * M := fun t ht ↦ by
    have htIcc : t ∈ Set.Icc (-1 : ℝ) 1 :=
      Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hs (Set.uIoc_subset_uIcc ht)
    have hst : |s - t| ≤ |s| := by
      rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc ht) with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (le_trans h0 h1)]; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr h0), abs_of_nonpos (le_trans h0 h1)]; linarith
    have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hcoef : ‖((((s - t) ^ n : ℝ) / (n.factorial : ℝ) : ℝ) : ℂ)‖ ≤ |s| ^ n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < n.factorial)]
      exact (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) n) zero_lt_one hfac).trans
        (by rw [div_one]; exact pow_le_pow_left₀ (abs_nonneg _) hst n)
    rw [norm_mul]
    exact mul_le_mul hcoef (hM t htIcc) (norm_nonneg _) (pow_nonneg (abs_nonneg _) n)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq ?_
  rw [sub_zero, Real.norm_eq_abs, abs_pow, pow_succ]; ring

/-- Continuity of `s ↦ F (flowH s w)` for any functional admitting a Schwartz variational
gradient. -/
theorem continuous_comp_flowH {F : BirkhoffPhaseSpace E → ℂ} (hF : HasVarGrad F)
    (w : BirkhoffPhaseSpace E) : Continuous (fun s : ℝ ↦ F (flowH s w)) :=
  Differentiable.continuous fun s ↦ (isHamiltonianFlow_flowH.hasDerivAt hF s w).differentiableAt

/-- Equivalence between the infinite-horizon ergodic time average along `flowH` and `flowAvg`. -/
theorem tendsto_timeAvg_flowH {F : BirkhoffPhaseSpace E → ℂ} (hF : HasVarGrad F)
    (w : BirkhoffPhaseSpace E) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * ∫ s in (0 : ℝ)..t, F (flowH s w)) atTop
      (𝓝 (flowAvg F w)) :=
  tendsto_inv_mul_intervalIntegral_periodic (continuous_comp_flowH hF w) Real.two_pi_pos
    ((periodic_flowH w).comp F)

theorem flowAvg_add {F₁ F₂ : BirkhoffPhaseSpace E → ℂ} (h₁ : HasVarGrad F₁)
    (h₂ : HasVarGrad F₂) (w : BirkhoffPhaseSpace E) :
    flowAvg (F₁ + F₂) w = flowAvg F₁ w + flowAvg F₂ w :=
  flowAvg_add_of_continuous (continuous_comp_flowH h₁ w) (continuous_comp_flowH h₂ w)
theorem flowAvg_sub {F₁ F₂ : BirkhoffPhaseSpace E → ℂ} (h₁ : HasVarGrad F₁)
    (h₂ : HasVarGrad F₂) (w : BirkhoffPhaseSpace E) :
    flowAvg (F₁ - F₂) w = flowAvg F₁ w - flowAvg F₂ w :=
  flowAvg_sub_of_continuous (continuous_comp_flowH h₁ w) (continuous_comp_flowH h₂ w)
theorem flowAvg_sum {ι : Type*} (s : Finset ι) {F : ι → BirkhoffPhaseSpace E → ℂ}
    (h : ∀ i ∈ s, HasVarGrad (F i)) (w : BirkhoffPhaseSpace E) :
    flowAvg (∑ i ∈ s, F i) w = ∑ i ∈ s, flowAvg (F i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      flowAvg_add (h a (Finset.mem_insert_self a s))
        (HasVarGrad.sum s fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) w,
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

/-- Any differentiable time average Poisson-commutes with `kgwH`: `L_h ⟨F⟩ = 0`. -/
theorem lieDeriv_kgwH_flowAvg {F : BirkhoffPhaseSpace E → ℂ} (hFavg : HasVarGrad (flowAvg F))
    (w : BirkhoffPhaseSpace E) : lieDeriv kgwH (flowAvg F) w = 0 := by
  have hd1 : HasDerivAt (fun t ↦ flowAvg F (flowH t w)) (lieDeriv kgwH (flowAvg F) w) 0 := by
    simpa using isHamiltonianFlow_flowH.hasDerivAt hFavg 0 w
  have hd2 : HasDerivAt (fun t ↦ flowAvg F (flowH t w)) 0 0 := by
    simpa [flowAvg_comp_flowH] using hasDerivAt_const (0 : ℝ) (flowAvg F w)
  exact hd1.unique hd2

/-- If `L_h F = 0`, then `F` is invariant under `flowH` and satisfies `⟨F⟩ = F`. -/
theorem flowAvg_eq_self_of_lieDeriv_kgwH_eq_zero {F : BirkhoffPhaseSpace E → ℂ}
    (hF : HasVarGrad F) (h0 : lieDeriv kgwH F = 0) : flowAvg F = F := by
  ext w
  have hconst : ∀ s : ℝ, F (flowH s w) = F w := fun s ↦ by
    have hd : ∀ t : ℝ, HasDerivAt (fun τ ↦ F (flowH τ w)) 0 t := fun t ↦ by
      simpa [h0] using isHamiltonianFlow_flowH.hasDerivAt hF t w
    simpa using is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) s 0
  simp_rw [flowAvg_apply, hconst]; exact flowAvg_const (F w) w

/-- The time average of `L_h G` along `flowH` vanishes by periodicity. -/
theorem flowAvg_lieDeriv_kgwH {G : BirkhoffPhaseSpace E → ℂ} (hG : HasVarGrad G)
    {w : BirkhoffPhaseSpace E} (hcont : Continuous (fun s ↦ lieDeriv kgwH G (flowH s w))) :
    flowAvg (lieDeriv kgwH G) w = 0 := by
  rw [flowAvg_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ isHamiltonianFlow_flowH.hasDerivAt hG s w) (hcont.intervalIntegrable _ _)]
  simp

theorem flowAvg_lieDeriv_kgwH_of_hasVarGrad {G : BirkhoffPhaseSpace E → ℂ}
    (hG : HasVarGrad G) (hLG : HasVarGrad (lieDeriv kgwH G)) (w : BirkhoffPhaseSpace E) :
    flowAvg (lieDeriv kgwH G) w = 0 :=
  flowAvg_lieDeriv_kgwH hG (continuous_comp_flowH hLG w)

/-- Every differentiable functional has zero-average deviation: `⟨{F}⟩ = 0`. -/
theorem flowAvg_flowDev {F : BirkhoffPhaseSpace E → ℂ} (hF : HasVarGrad F)
    (w : BirkhoffPhaseSpace E) : flowAvg (flowDev F) w = 0 :=
  flowAvg_flowDev_of_continuous (continuous_comp_flowH hF w)
theorem flowDev_add {F₁ F₂ : BirkhoffPhaseSpace E → ℂ} (h₁ : HasVarGrad F₁)
    (h₂ : HasVarGrad F₂) (w : BirkhoffPhaseSpace E) :
    flowDev (F₁ + F₂) w = flowDev F₁ w + flowDev F₂ w := by
  simp only [flowDev_apply, Pi.add_apply, flowAvg_add h₁ h₂]; ring
theorem flowDev_sub {F₁ F₂ : BirkhoffPhaseSpace E → ℂ} (h₁ : HasVarGrad F₁)
    (h₂ : HasVarGrad F₂) (w : BirkhoffPhaseSpace E) :
    flowDev (F₁ - F₂) w = flowDev F₁ w - flowDev F₂ w := by
  simp only [flowDev_apply, Pi.sub_apply, flowAvg_sub h₁ h₂]; ring

/-- `lieDeriv kgwK` preserves phase homogeneity of degree `m` because `flowK` and `flowH`
commute. -/
theorem IsPhaseHomogeneous.lieDeriv_kgwK {m : ℤ} {F : BirkhoffPhaseSpace E → ℂ}
    (hm : IsPhaseHomogeneous m F) (hF : HasVarGrad F) :
    IsPhaseHomogeneous m (lieDeriv kgwK F) := by
  intro s w
  have hd1 : HasDerivAt (fun t : ℝ ↦ F (flowK t (flowH s w)))
      (lieDeriv kgwK F (flowH s w)) 0 := by
    simpa using isHamiltonianFlow_flowK.hasDerivAt hF 0 (flowH s w)
  have hd2 : HasDerivAt (fun t : ℝ ↦ F (flowK t (flowH s w)))
      (Complex.exp (Complex.I * (m : ℂ) * (s : ℂ)) * lieDeriv kgwK F w) 0 := by
    have hfun : (fun t : ℝ ↦ F (flowK t (flowH s w))) =
        fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (s : ℂ)) * F (flowK t w) := by
      ext t; rw [← flowH_flowK_comm, hm s (flowK t w)]
    rw [hfun]
    simpa using (hasDerivAt_mul_complex
      (hasDerivAt_const 0 (Complex.exp (Complex.I * (m : ℂ) * (s : ℂ))))
      (isHamiltonianFlow_flowK.hasDerivAt hF 0 w))
  exact hd1.unique hd2

/-- Eigenvalue action `L_h F = (i m) F` on any differentiable phase-homogeneous functional. -/
theorem IsPhaseHomogeneous.lieDeriv_kgwH_eq {m : ℤ} {F : BirkhoffPhaseSpace E → ℂ}
    (hm : IsPhaseHomogeneous m F) (hF : HasVarGrad F) :
    lieDeriv kgwH F = (Complex.I * (m : ℂ)) • F := by
  ext w
  have hd1 : HasDerivAt (fun t : ℝ ↦ F (flowH t w)) (lieDeriv kgwH F w) 0 := by
    simpa using isHamiltonianFlow_flowH.hasDerivAt hF 0 w
  have hd2 : HasDerivAt (fun t : ℝ ↦ F (flowH t w)) ((Complex.I * (m : ℂ)) * F w) 0 := by
    simp_rw [hm _ w]
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)))
        (Complex.I * (m : ℂ)) 0 := by simpa using hasDerivAt_exp_I_mul_real (m : ℝ) 0
    simpa using hasDerivAt_mul_complex hexp (hasDerivAt_const 0 (F w))
  simpa [Pi.smul_apply, smul_eq_mul] using hd1.unique hd2

theorem IsPhaseHomogeneous.lieDeriv_kgwH_eq_zero {F : BirkhoffPhaseSpace E → ℂ}
    (hm : IsPhaseHomogeneous 0 F) (hF : HasVarGrad F) : lieDeriv kgwH F = 0 := by
  simpa using hm.lieDeriv_kgwH_eq hF

/-- Commutation `L_h (L_k F) = L_k (L_h F)` on differentiable phase-homogeneous functionals. -/
theorem lieDeriv_kgwH_comm_lieDeriv_kgwK_of_isPhaseHomogeneous {m : ℤ}
    {F : BirkhoffPhaseSpace E → ℂ} (hm : IsPhaseHomogeneous m F) (hF : HasVarGrad F)
    (hKF : HasVarGrad (lieDeriv kgwK F)) :
    lieDeriv kgwH (lieDeriv kgwK F) = lieDeriv kgwK (lieDeriv kgwH F) := by
  rw [(hm.lieDeriv_kgwK hF).lieDeriv_kgwH_eq hKF, hm.lieDeriv_kgwH_eq hF]
  ext w; exact (lieDeriv_smul_right kgwK (Complex.I * (m : ℂ)) hF w).symm

/-- Commutation `L_h (L_k F) = L_k (L_h F)` on finite sums of phase-homogeneous functionals. -/
theorem lieDeriv_kgwH_comm_lieDeriv_kgwK_sum {ι : Type*} (s : Finset ι) {m : ι → ℤ}
    {F : ι → BirkhoffPhaseSpace E → ℂ} (hm : ∀ i ∈ s, IsPhaseHomogeneous (m i) (F i))
    (hF : ∀ i ∈ s, HasVarGrad (F i)) (hKF : ∀ i ∈ s, HasVarGrad (lieDeriv kgwK (F i))) :
    lieDeriv kgwH (lieDeriv kgwK (∑ i ∈ s, F i)) =
      lieDeriv kgwK (lieDeriv kgwH (∑ i ∈ s, F i)) := by
  have hK_eq : lieDeriv kgwK (∑ i ∈ s, F i) = ∑ i ∈ s, lieDeriv kgwK (F i) := by
    ext w; rw [lieDeriv_sum_right kgwK s hF w, Finset.sum_apply]
  have hH_eq : lieDeriv kgwH (∑ i ∈ s, F i) = ∑ i ∈ s, lieDeriv kgwH (F i) := by
    ext w; rw [lieDeriv_sum_right kgwH s hF w, Finset.sum_apply]
  have hHF : ∀ i ∈ s, HasVarGrad (lieDeriv kgwH (F i)) := fun i hi ↦ by
    rw [(hm i hi).lieDeriv_kgwH_eq (hF i hi)]; exact (hF i hi).smul _
  ext w
  rw [hK_eq, hH_eq, lieDeriv_sum_right kgwH s hKF w, lieDeriv_sum_right kgwK s hHF w]
  exact Finset.sum_congr rfl fun i hi ↦ congrArg (· w)
    (lieDeriv_kgwH_comm_lieDeriv_kgwK_of_isPhaseHomogeneous (hm i hi) (hF i hi) (hKF i hi))

theorem lieDerivHInv_add {F₁ F₂ : BirkhoffPhaseSpace E → ℂ} (h₁ : HasVarGrad F₁)
    (h₂ : HasVarGrad F₂) (w : BirkhoffPhaseSpace E) :
    lieDerivHInv (F₁ + F₂) w = lieDerivHInv F₁ w + lieDerivHInv F₂ w :=
  lieDerivHInv_add_of_continuous (continuous_comp_flowH h₁ w) (continuous_comp_flowH h₂ w)
theorem lieDerivHInv_sub {F₁ F₂ : BirkhoffPhaseSpace E → ℂ} (h₁ : HasVarGrad F₁)
    (h₂ : HasVarGrad F₂) (w : BirkhoffPhaseSpace E) :
    lieDerivHInv (F₁ - F₂) w = lieDerivHInv F₁ w - lieDerivHInv F₂ w := by
  have hneg : -F₂ = (-1 : ℂ) • F₂ := by ext u; simp
  rw [sub_eq_add_neg, lieDerivHInv_add h₁ h₂.neg, hneg, lieDerivHInv_smul (-1) F₂]; ring

private lemma lieDerivHInv_flowDev_comp_flowH_eq {F : BirkhoffPhaseSpace E → ℂ}
    (hF : HasVarGrad F) (w : BirkhoffPhaseSpace E) (t : ℝ) :
    lieDerivHInv (flowDev F) (flowH t w) =
      (∫ r in (0 : ℝ)..t, flowDev F (flowH r w)) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ u in (0 : ℝ)..(2 * Real.pi), (∫ r in (0 : ℝ)..u, flowDev F (flowH r w)) := by
  have hg_cont : Continuous (fun r ↦ flowDev F (flowH r w)) :=
    (continuous_comp_flowH hF w).sub (by simpa [flowAvg_comp_flowH] using continuous_const)
  have hg_zero : (∫ r in (0 : ℝ)..(2 * Real.pi), flowDev F (flowH r w)) = 0 := by
    have havg := flowAvg_flowDev hF w; rw [flowAvg_apply] at havg
    exact (mul_eq_zero.mp havg).resolve_left (inv_ne_zero two_pi_complex_ne_zero)
  simpa [lieDerivHInv_apply, flowH_add] using
    weighted_periodic_integral_eq_primitive_sub hg_cont ((periodic_flowH w).comp (flowDev F))
      hg_zero t

/-- Differentiating `t ↦ L_h^{-1} {F}(Φ_h^t w)` at `t = 0` recovers `{F}(w)`. -/
theorem hasDerivAt_lieDerivHInv_flowDev_comp_flowH {F : BirkhoffPhaseSpace E → ℂ}
    (hF : HasVarGrad F) (w : BirkhoffPhaseSpace E) :
    HasDerivAt (fun t : ℝ ↦ lieDerivHInv (flowDev F) (flowH t w)) (flowDev F w) 0 := by
  have hg_cont : Continuous (fun r ↦ flowDev F (flowH r w)) :=
    (continuous_comp_flowH hF w).sub (by simpa [flowAvg_comp_flowH] using continuous_const)
  simp_rw [lieDerivHInv_flowDev_comp_flowH_eq hF w]
  have hd0 : HasDerivAt (fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, flowDev F (flowH r w))
      (flowDev F w) 0 := by
    simpa using intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 0)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 0)) hg_cont.continuousAt
  exact hd0.sub_const _

/-- Exact right-inverse identity `L_h (L_h^{-1} {F}) = {F}` when `L_h^{-1} {F}` is
differentiable. -/
theorem lieDeriv_kgwH_lieDerivHInv_flowDev {F : BirkhoffPhaseSpace E → ℂ}
    (hF : HasVarGrad F) (hInv : HasVarGrad (lieDerivHInv (flowDev F))) :
    lieDeriv kgwH (lieDerivHInv (flowDev F)) = flowDev F := by
  ext w
  have hd1 : HasDerivAt (fun t : ℝ ↦ lieDerivHInv (flowDev F) (flowH t w))
      (lieDeriv kgwH (lieDerivHInv (flowDev F)) w) 0 := by
    simpa using isHamiltonianFlow_flowH.hasDerivAt hInv 0 w
  exact hd1.unique (hasDerivAt_lieDerivHInv_flowDev_comp_flowH hF w)

/-- Zero-average property `⟨L_h^{-1} {F}⟩ = 0` for every differentiable functional `F`. -/
theorem flowAvg_lieDerivHInv_flowDev {F : BirkhoffPhaseSpace E → ℂ}
    (hF : HasVarGrad F) (w : BirkhoffPhaseSpace E) :
    flowAvg (lieDerivHInv (flowDev F)) w = 0 := by
  have hg_cont : Continuous (fun r ↦ flowDev F (flowH r w)) :=
    (continuous_comp_flowH hF w).sub (by simpa [flowAvg_comp_flowH] using continuous_const)
  have hcontA : Continuous (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, flowDev F (flowH r w)) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0
  rw [flowAvg_apply]; simp_rw [lieDerivHInv_flowDev_comp_flowH_eq hF w]
  rw [intervalIntegral.integral_sub (hcontA.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ two_pi_complex_ne_zero, one_mul, sub_self]

/-- Complete solution set of the periodic homological equation `L_h G = {F}`: `G` solves
`L_h G = {F}` if and only if `G = G₀ + L_h^{-1} {F}` with `{G₀, h} = 0`. -/
theorem lieDeriv_kgwH_eq_flowDev_iff {F G : BirkhoffPhaseSpace E → ℂ}
    (hF : HasVarGrad F) (hG : HasVarGrad G) (hInv : HasVarGrad (lieDerivHInv (flowDev F))) :
    lieDeriv kgwH G = flowDev F ↔
      ∃ G₀, HasVarGrad G₀ ∧ fieldPoissonBracket G₀ kgwH = 0 ∧
        G = G₀ + lieDerivHInv (flowDev F) := by
  constructor
  · intro hLG
    refine ⟨G - lieDerivHInv (flowDev F), hG.sub hInv, ?_, by ext w; simp⟩
    ext w
    rw [fieldPoissonBracket_sub_left kgwH hG hInv w, ← lieDeriv_apply, ← lieDeriv_apply, hLG,
      lieDeriv_kgwH_lieDerivHInv_flowDev hF hInv, sub_self, Pi.zero_apply]
  · rintro ⟨G₀, hG₀, hker, rfl⟩
    ext w
    rw [lieDeriv_add_right kgwH hG₀ hInv w, lieDeriv_apply kgwH G₀ w, hker, Pi.zero_apply,
      zero_add, lieDeriv_kgwH_lieDerivHInv_flowDev hF hInv]

/-- Truncated Neumann-series homological generator
`G = ∑_{m=0}^d (-1)^m (L_h^{-1} L_k)^m (L_h^{-1} {F})` for `L_{H_0} = L_h + L_k`. -/
def homologicalGen (d : ℕ) (F : BirkhoffPhaseSpace E → ℂ) : BirkhoffPhaseSpace E → ℂ :=
  ∑ m ∈ Finset.range (d + 1),
    ((-1 : ℂ) ^ m) • ((lieDerivHInv ∘ lieDeriv kgwK)^[m] (lieDerivHInv (flowDev F)))

theorem homologicalGen_def (d : ℕ) (F : BirkhoffPhaseSpace E → ℂ) :
    homologicalGen d F =
      ∑ m ∈ Finset.range (d + 1),
        ((-1 : ℂ) ^ m) • ((lieDerivHInv ∘ lieDeriv kgwK)^[m] (lieDerivHInv (flowDev F))) := by
  rfl

/-- Finite Neumann-series solution of the `n`-th order homological equation: when the iterated
operator `(L_h^{-1} L_k)` applied to `L_h^{-1} {F}` has zero-average `L_k`-steps and terminates at
`L_k (L_h^{-1} L_k)^d (L_h^{-1} {F}) = 0`, `homologicalGen d F` is differentiable, has zero
`flowH`-average, and solves `-L_{H_0} (homologicalGen d F) + F = ⟨F⟩`. -/
theorem homologicalGen_solves (d : ℕ) {F : BirkhoffPhaseSpace E → ℂ} (hF : HasVarGrad F)
    (hA : ∀ m ≤ d,
      HasVarGrad ((lieDerivHInv ∘ lieDeriv kgwK)^[m] (lieDerivHInv (flowDev F))))
    (hKA : ∀ m < d,
      HasVarGrad (lieDeriv kgwK ((lieDerivHInv ∘ lieDeriv kgwK)^[m] (lieDerivHInv (flowDev F)))) ∧
        flowAvg (lieDeriv kgwK
          ((lieDerivHInv ∘ lieDeriv kgwK)^[m] (lieDerivHInv (flowDev F)))) = 0)
    (hterm :
      lieDeriv kgwK ((lieDerivHInv ∘ lieDeriv kgwK)^[d] (lieDerivHInv (flowDev F))) = 0) :
    HasVarGrad (homologicalGen d F) ∧
      flowAvg (homologicalGen d F) = 0 ∧
      lieDeriv kgwH0 (homologicalGen d F) = flowDev F ∧
      -lieDeriv kgwH0 (homologicalGen d F) + F = flowAvg F := by
  let A : ℕ → BirkhoffPhaseSpace E → ℂ :=
    fun m ↦ (lieDerivHInv ∘ lieDeriv kgwK)^[m] (lieDerivHInv (flowDev F))
  have hdev_K : ∀ j < d, flowDev (lieDeriv kgwK (A j)) = lieDeriv kgwK (A j) := fun j hj ↦ by
    ext w; rw [flowDev_apply, congrFun (hKA j hj).2 w, Pi.zero_apply, sub_zero]
  have hA_succ : ∀ j < d, A (j + 1) = lieDerivHInv (flowDev (lieDeriv kgwK (A j))) :=
    fun j hj ↦ by
      rw [hdev_K j hj]; exact Function.iterate_succ_apply' (lieDerivHInv ∘ lieDeriv kgwK) j (A 0)
  have hgrad_term : ∀ m ∈ Finset.range (d + 1), HasVarGrad (((-1 : ℂ) ^ m) • A m) :=
    fun m hm ↦ (hA m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).smul _
  have hgrad : HasVarGrad (homologicalGen d F) := HasVarGrad.sum _ hgrad_term
  have havg_A : ∀ m ≤ d, ∀ w, flowAvg (A m) w = 0 := by
    intro m hm w; cases m with
    | zero => exact flowAvg_lieDerivHInv_flowDev hF w
    | succ j =>
      rw [hA_succ j (Nat.lt_of_succ_le hm)]
      exact flowAvg_lieDerivHInv_flowDev (hKA j (Nat.lt_of_succ_le hm)).1 w
  have havg : flowAvg (homologicalGen d F) = 0 := by
    ext w; rw [homologicalGen_def, flowAvg_sum _ hgrad_term w]
    exact Finset.sum_eq_zero fun m hm ↦ by
      rw [flowAvg_smul, havg_A m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) w, mul_zero]
  have hLH_A0 : lieDeriv kgwH (A 0) = flowDev F :=
    lieDeriv_kgwH_lieDerivHInv_flowDev hF (hA 0 (Nat.zero_le d))
  have hLH_succ : ∀ j < d, lieDeriv kgwH (A (j + 1)) = lieDeriv kgwK (A j) := fun j hj ↦ by
    rw [← hdev_K j hj, hA_succ j hj]
    exact lieDeriv_kgwH_lieDerivHInv_flowDev (hKA j hj).1
      (by rw [← hA_succ j hj]; exact hA (j + 1) (Nat.succ_le_of_lt hj))
  have htele : ∀ k ≤ d, ∀ w,
      (∑ m ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ m * (lieDeriv kgwH (A m) w + lieDeriv kgwK (A m) w)) =
        flowDev F w + (-1 : ℂ) ^ k * lieDeriv kgwK (A k) w := by
    intro k hk w; induction k with
    | zero => simp [hLH_A0]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk), hLH_succ j (Nat.lt_of_succ_le hk),
        pow_succ]; ring
  have hLH0 : lieDeriv kgwH0 (homologicalGen d F) = flowDev F := by
    ext w; rw [homologicalGen_def, lieDeriv_sum_right kgwH0 _ hgrad_term w]
    have hterms : (∑ m ∈ Finset.range (d + 1), lieDeriv kgwH0 (((-1 : ℂ) ^ m) • A m) w) =
        ∑ m ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ m * (lieDeriv kgwH (A m) w + lieDeriv kgwK (A m) w) :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [lieDeriv_smul_right kgwH0 _ (hA m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) w,
          lieDeriv_kgwH0]
    rw [hterms, htele d le_rfl w, congrFun hterm w, Pi.zero_apply, mul_zero, add_zero]
  exact ⟨hgrad, havg, hLH0, by ext w; simp [hLH0, flowDev_apply]⟩

/-- Normal form to order `n` with respect to `h` for a perturbed Hamiltonian `H_ε`. -/
def IsInNormalFormToOrder (h k : BirkhoffPhaseSpace E → ℂ) (n : ℕ)
    (H : ℝ → BirkhoffPhaseSpace E → ℂ) (Z : ℕ → BirkhoffPhaseSpace E → ℂ)
    (R : ℝ → BirkhoffPhaseSpace E → ℂ) : Prop :=
  HasVarGrad h ∧ HasVarGrad k ∧ fieldPoissonBracket h k = 0 ∧
    (∀ ε w, H ε w = truncNormalForm h k n Z ε w + R ε w) ∧
    (∀ j ∈ Finset.Icc 1 n, HasVarGrad (Z j) ∧ fieldPoissonBracket (Z j) h = 0) ∧
    ∀ w, (fun ε : ℝ ↦ R ε w) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ (n + 1))

theorem isInNormalFormToOrder_def (h k : BirkhoffPhaseSpace E → ℂ) (n : ℕ)
    (H : ℝ → BirkhoffPhaseSpace E → ℂ) (Z : ℕ → BirkhoffPhaseSpace E → ℂ)
    (R : ℝ → BirkhoffPhaseSpace E → ℂ) :
    IsInNormalFormToOrder h k n H Z R ↔
      HasVarGrad h ∧ HasVarGrad k ∧ fieldPoissonBracket h k = 0 ∧
        (∀ ε w, H ε w = truncNormalForm h k n Z ε w + R ε w) ∧
        (∀ j ∈ Finset.Icc 1 n, HasVarGrad (Z j) ∧ fieldPoissonBracket (Z j) h = 0) ∧
        ∀ w, (fun ε : ℝ ↦ R ε w) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ (n + 1)) := by rfl

/-- Zero-order normal-form commutation: if `{h, k} = 0`, then `{h + k, h} = 0`. -/
theorem fieldPoissonBracket_add_right_zero_order {h k : BirkhoffPhaseSpace E → ℂ}
    (hh : HasVarGrad h) (hk : HasVarGrad k) (hcomm : fieldPoissonBracket h k = 0) :
    fieldPoissonBracket (h + k) h = 0 := by
  ext w; rw [fieldPoissonBracket_add_left h hh hk w, fieldPoissonBracket_self,
    fieldPoissonBracket_antisymm k h, hcomm]; simp

theorem IsInNormalFormToOrder.hasVarGrad_truncNormalForm {h k : BirkhoffPhaseSpace E → ℂ}
    {n : ℕ} {H : ℝ → BirkhoffPhaseSpace E → ℂ} {Z : ℕ → BirkhoffPhaseSpace E → ℂ}
    {R : ℝ → BirkhoffPhaseSpace E → ℂ} (hnf : IsInNormalFormToOrder h k n H Z R) (ε : ℝ) :
    HasVarGrad (truncNormalForm h k n Z ε) := by
  rcases hnf with ⟨hh, hk, _, _, hZ, _⟩
  refine ((hh.add hk).add (HasVarGrad.sum (Finset.Icc 1 n) fun j hj ↦
    (hZ j hj).1.smul ((ε ^ j : ℝ) : ℂ))).congr fun w ↦ ?_
  simp [truncNormalForm_apply, Finset.sum_apply]

/-- The truncated normal form Hamiltonian Poisson-commutes with `h` to every finite order `n`. -/
theorem IsInNormalFormToOrder.fieldPoissonBracket_truncNormalForm
    {h k : BirkhoffPhaseSpace E → ℂ} {n : ℕ} {H : ℝ → BirkhoffPhaseSpace E → ℂ}
    {Z : ℕ → BirkhoffPhaseSpace E → ℂ} {R : ℝ → BirkhoffPhaseSpace E → ℂ}
    (hnf : IsInNormalFormToOrder h k n H Z R) (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket (truncNormalForm h k n Z ε) h w = 0 := by
  rcases hnf with ⟨hh, hk, hcomm, _, hZ, _⟩
  have hfun : truncNormalForm h k n Z ε =
      (h + k) + ∑ j ∈ Finset.Icc 1 n, ((ε ^ j : ℝ) : ℂ) • Z j := by
    ext u; simp [truncNormalForm_apply, Finset.sum_apply]
  have hsum_grad : ∀ j ∈ Finset.Icc 1 n, HasVarGrad (((ε ^ j : ℝ) : ℂ) • Z j) :=
    fun j hj ↦ (hZ j hj).1.smul _
  rw [hfun, fieldPoissonBracket_add_left h (hh.add hk) (HasVarGrad.sum _ hsum_grad) w,
    congrFun (fieldPoissonBracket_add_right_zero_order hh hk hcomm) w, Pi.zero_apply, zero_add,
    ← lieDeriv_apply, lieDeriv_sum_right h _ hsum_grad w]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [lieDeriv_smul_right h _ (hZ j hj).1 w, lieDeriv_apply, (hZ j hj).2, Pi.zero_apply,
      mul_zero]

/-- Conservation of `h` as an exact integral of motion along any orbit `γ` whose `h`-evolution is
governed by the truncated normal form Hamiltonian `truncNormalForm h k n Z ε`. -/
theorem IsInNormalFormToOrder.conserves_along_orbit
    {h k : BirkhoffPhaseSpace E → ℂ} {n : ℕ} {H : ℝ → BirkhoffPhaseSpace E → ℂ}
    {Z : ℕ → BirkhoffPhaseSpace E → ℂ} {R : ℝ → BirkhoffPhaseSpace E → ℂ}
    (hnf : IsInNormalFormToOrder h k n H Z R) {ε : ℝ} {γ : ℝ → BirkhoffPhaseSpace E}
    (hγ : ∀ τ, HasDerivAt (fun s ↦ h (γ s)) (lieDeriv (truncNormalForm h k n Z ε) h (γ τ)) τ)
    (τ : ℝ) : h (γ τ) = h (γ 0) := by
  have hd0 : ∀ t : ℝ, HasDerivAt (fun s ↦ h (γ s)) 0 t := fun t ↦ by
    have hlie : lieDeriv (truncNormalForm h k n Z ε) h (γ t) = 0 := by
      rw [lieDeriv_apply, fieldPoissonBracket_antisymm,
        hnf.fieldPoissonBracket_truncNormalForm ε (γ t), neg_zero]
    simpa [hlie] using hγ t
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd0 t).differentiableAt) (fun t ↦ (hd0 t).deriv) τ 0

end HamiltonianFlowTheory

end Papers.arxiv_2504_20576

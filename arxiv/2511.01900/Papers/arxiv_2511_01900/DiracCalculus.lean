module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Boris Zilber (B. Zilber), "Dirac - von Neumann axioms in the setting of Continuous
Model Theory", arXiv:2511.01900, https://arxiv.org/abs/2511.01900. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Dirac Calculus, Quantum Mechanics Axioms, and Fresnel Propagators (`arXiv:2511.01900`)

This module formalizes the Hilbert-space Dirac–von Neumann axioms, the Stone dynamical
reformulation of unitary time evolution, improper symmetric Dirac integration, Fresnel Gaussian
integrals, and the free-particle propagator kernel in Sections 2 and 3 of Boris Zilber,
*Dirac - von Neumann axioms in the setting of Continuous Model Theory*
(`afterDaxioms.tex`, lines 163–433 and 889, `arXiv:2511.01900`)
under standard Lean axioms, together with counterexamples documenting statement discrepancies in
the compiled source text.

## Main declarations

- `Papers.arxiv_2511_01900.IsQuantumState`, `Papers.arxiv_2511_01900.braFunctional`,
  `Papers.arxiv_2511_01900.norm_sq_eq_norm_inner_self`,
  `Papers.arxiv_2511_01900.norm_eq_norm_inner_self_of_isQuantumState`,
  `Papers.arxiv_2511_01900.hilbertBasis_hasSum_repr`: unit-norm quantum states, continuous
  linear bra functionals $\langle\psi|$, inner-product norm identity, and Hilbert basis expansion.
- `Papers.arxiv_2511_01900.im_eigenvalue_eq_zero_of_isSelfAdjoint`,
  `Papers.arxiv_2511_01900.inner_eq_zero_of_isSelfAdjoint_eigenvalues_ne`,
  `Papers.arxiv_2511_01900.hasSum_spectral_resolution`,
  `Papers.arxiv_2511_01900.hasSum_resolution_of_identity`: real eigenvalues, eigenstate
  orthogonality, discrete spectral resolution, and resolution of the identity.
- `Papers.arxiv_2511_01900.bornProb`, `Papers.arxiv_2511_01900.bornProb_le_one`,
  `Papers.arxiv_2511_01900.bornProb_self`,
  `Papers.arxiv_2511_01900.hasSum_bornProb_hilbertBasis`: Born transition probabilities
  $|\langle f|\psi\rangle|^2$ and Parseval normalization over an orthonormal basis.
- `Papers.arxiv_2511_01900.unitaryEvolution`, `Papers.arxiv_2511_01900.unitaryEvolution_add`,
  `Papers.arxiv_2511_01900.adjoint_unitaryEvolution`,
  `Papers.arxiv_2511_01900.inner_unitaryEvolution`,
  `Papers.arxiv_2511_01900.unitaryEvolution_apply_eigenstate`,
  `Papers.arxiv_2511_01900.hasDerivAt_unitaryEvolution_zero`,
  `Papers.arxiv_2511_01900.eq_of_unitaryEvolution_eq`,
  `Papers.arxiv_2511_01900.norm_inner_unitaryEvolution_le_one`: one-parameter unitary evolution
  group $K^t = \exp(-i H t / \hbar)$, eigenstate phase evolution, strong derivative at $t = 0$,
  generator uniqueness, and transition-amplitude bound.
- `Papers.arxiv_2511_01900.tendsto_symmIntervalIntegral_of_integrable`,
  `Papers.arxiv_2511_01900.tendsto_fresnelGaussian_pos`,
  `Papers.arxiv_2511_01900.tendsto_fresnelGaussian_neg_half`,
  `Papers.arxiv_2511_01900.tendsto_fresnelGaussian_ne_zero`,
  `Papers.arxiv_2511_01900.freePropagatorKernel`,
  `Papers.arxiv_2511_01900.tendsto_freePropagator_integral`: improper Dirac limits, oscillatory
  Fresnel Gaussian integrals in both normalizations, and the free-particle propagator integral.
- `Papers.arxiv_2511_01900.exists_norm_ne_norm_inner_self`,
  `Papers.arxiv_2511_01900.exists_norm_inner_unitaryEvolution_ne_one`,
  `Papers.arxiv_2511_01900.not_tendsto_fresnelGaussian_neg_phase`,
  `Papers.arxiv_2511_01900.freePropagatorKernel_ne_unparenthesized`,
  `Papers.arxiv_2511_01900.not_tendsto_symmIntervalIntegral_one`,
  `Papers.arxiv_2511_01900.not_tendsto_symmIntervalIntegral_exp_two_pi`,
  `Papers.arxiv_2511_01900.not_tendsto_symmIntervalIntegral_exp_real`,
  `Papers.arxiv_2511_01900.tendsto_symmIntervalIntegral_fresnel_one_div`,
  `Papers.arxiv_2511_01900.fresnel_unperturbed_ne_line347`: counterexamples to source
  statement discrepancies.

## Source correspondence

`afterDaxioms.tex` (Sections 2–3, lines 163–433, and line 889):
- Axiom 1 (`\label{psi}`, lines 168–182): `IsQuantumState`, `braFunctional`,
  `norm_sq_eq_norm_inner_self`, `norm_eq_norm_inner_self_of_isQuantumState`,
  `exists_norm_ne_norm_inner_self`, `hilbertBasis_hasSum_repr`.
- Axioms 2–3 (`\label{f}`, lines 185–202): `im_eigenvalue_eq_zero_of_isSelfAdjoint`,
  `inner_eq_zero_of_isSelfAdjoint_eigenvalues_ne`, `hasSum_spectral_resolution`,
  `hasSum_resolution_of_identity`.
- Axiom 4 (lines 205–209): `bornProb`, `bornProb_nonneg`, `bornProb_comm`, `bornProb_le_one`,
  `bornProb_self`, `hasSum_bornProb_hilbertBasis`.
- Axiom 5 & Stone reformulation (lines 212–226, 386–388): `unitaryEvolution`,
  `unitaryEvolution_zero`, `unitaryEvolution_add`, `adjoint_unitaryEvolution`,
  `inner_unitaryEvolution`, `norm_unitaryEvolution`, `isQuantumState_unitaryEvolution`,
  `unitaryEvolution_apply_eigenstate`, `hasDerivAt_unitaryEvolution_zero`,
  `eq_of_unitaryEvolution_eq`, `norm_inner_unitaryEvolution_le_one`,
  `exists_norm_inner_unitaryEvolution_ne_one`.
- Improper Dirac integration, Fresnel Gaussian integrals, and free propagator (`\label{p2}`,
  lines 317–350, 415–433, 889):
  `tendsto_symmIntervalIntegral_of_integrable`, `tendsto_fresnelGaussian_pos`,
  `tendsto_fresnelGaussian_neg_half`, `tendsto_fresnelGaussian_ne_zero`,
  `not_tendsto_fresnelGaussian_neg_phase`, `freePropagatorKernel`,
  `tendsto_freePropagator_integral`, `freePropagatorKernel_ne_unparenthesized`,
  `not_tendsto_symmIntervalIntegral_one`, `not_tendsto_symmIntervalIntegral_exp_two_pi`,
  `not_tendsto_symmIntervalIntegral_exp_real`, `tendsto_symmIntervalIntegral_fresnel_one_div`,
  `fresnel_unperturbed_ne_line347`.

## Formalization Notes

- Line 174 writes $\|\psi\| = |\langle\psi|\psi\rangle|$ for a generic vector $|\psi\rangle$
  instead of $\|\psi\|^2 = |\langle\psi|\psi\rangle|$ (`exists_norm_ne_norm_inner_self`,
  `norm_sq_eq_norm_inner_self`).
- Line 387 asserts $|\langle\phi_{t_0}|\phi_t\rangle| = 1$ for every evolved state, whereas
  $|\langle\phi_{t_0}|\phi_t\rangle| \le 1$ (`norm_inner_unitaryEvolution_le_one`) and
  eigenstate interference can yield $0$ (`exists_norm_inner_unitaryEvolution_ne_one`).
- Line 339 flips the Fresnel phase sign to $e^{-\pi i / 4}$ for
  $a > 0$ (`not_tendsto_fresnelGaussian_neg_phase`, `tendsto_fresnelGaussian_pos`,
  `tendsto_fresnelGaussian_ne_zero`).
- Lines 330–331 write $e^{i(x - x_0^2)/(2t)}$ instead of
  $e^{i(x - x_0)^2/(2t)}$ (`freePropagatorKernel_ne_unparenthesized`).
- Line 342 asserts $\int_\mathbb{R} e^{-2\pi i b x}\,dx = \delta(b) =
  b^{-1}\delta(0)$, while the symmetric integral diverges (`not_tendsto_symmIntervalIntegral_one`,
  `not_tendsto_symmIntervalIntegral_exp_two_pi`).
- Line 347 (`\label{beyond}`, Etingof citation) omits the $1/2$ in $x^2/(2h)$, differing from
  $\sqrt{2\pi h}\,e^{\pi i / 4}$ already at $\lambda = 0$ (`fresnel_unperturbed_ne_line347`).
- Line 432 omits the imaginary unit $i$ in $\int_\mathbb{R} e^{-2\pi b x}\,
  \delta_x := \delta^{\mathrm{Kr}}_{0,b}$, whose improper integral diverges
  (`not_tendsto_symmIntervalIntegral_exp_real`).
-/

public section

namespace Papers.arxiv_2511_01900

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal Topology

/-! ### States, bra functionals, and Hilbert basis expansion -/

/-- A normalized quantum state vector in a normed space, characterized by unit norm `‖ψ‖ = 1`. -/
def IsQuantumState {H : Type*} [NormedAddCommGroup H] (ψ : H) : Prop := ‖ψ‖ = 1

/-- Unapplied defining formula for `IsQuantumState`. -/
theorem isQuantumState_def {H : Type*} [NormedAddCommGroup H] :
    IsQuantumState (H := H) = fun ψ ↦ ‖ψ‖ = 1 := by rfl

/-- Characterization of `IsQuantumState` by `‖ψ‖ = 1`. -/
@[simp, grind =]
theorem isQuantumState_iff {H : Type*} [NormedAddCommGroup H] (ψ : H) :
    IsQuantumState ψ ↔ ‖ψ‖ = 1 := by rfl

/-- The continuous `ℂ`-linear bra functional `⟨ψ| : H →L[ℂ] ℂ` associated with a ket `ψ : H`. -/
noncomputable def braFunctional {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : H) : H →L[ℂ] ℂ := innerSL ℂ ψ

/-- Defining formula for `braFunctional` in terms of `innerSL`. -/
theorem braFunctional_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ψ : H) :
    braFunctional ψ = innerSL ℂ ψ := by rfl

/-- Evaluation of `braFunctional` on a ket `φ` gives `inner ℂ ψ φ`. -/
@[simp, grind =]
theorem braFunctional_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ φ : H) : braFunctional ψ φ = inner ℂ ψ φ := by rfl

/-- For every vector `ψ` in a complex inner product space, `‖ψ‖ ^ 2 = ‖inner ℂ ψ ψ‖`. -/
theorem norm_sq_eq_norm_inner_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : H) : ‖ψ‖ ^ 2 = ‖inner ℂ ψ ψ‖ := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

/-- For a unit-norm quantum state `ψ`, `‖ψ‖ = ‖inner ℂ ψ ψ‖`. -/
theorem norm_eq_norm_inner_self_of_isQuantumState {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ψ : H} (hψ : IsQuantumState ψ) : ‖ψ‖ = ‖inner ℂ ψ ψ‖ := by
  rw [← norm_sq_eq_norm_inner_self, (isQuantumState_iff ψ).mp hψ, one_pow]

/-- Non-unit vectors need not satisfy `‖ψ‖ = ‖inner ℂ ψ ψ‖` (witnessed by `ψ = 2` in `ℂ`). -/
theorem exists_norm_ne_norm_inner_self : ∃ ψ : ℂ, ψ ≠ 0 ∧ ‖ψ‖ ≠ ‖inner ℂ ψ ψ‖ := by
  refine ⟨(2 : ℂ), two_ne_zero, ?_⟩; rw [← norm_sq_eq_norm_inner_self]; norm_num

/-- Every vector `ψ` in a complex Hilbert space expands along a Hilbert basis `b`. -/
theorem hilbertBasis_hasSum_repr {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (ψ : H) :
    HasSum (fun α ↦ inner ℂ (b α) ψ • b α) ψ := by
  simpa only [b.repr_apply_apply] using b.hasSum_repr ψ

/-! ### Self-adjoint observables, real eigenvalues, and spectral resolution -/

/-- Every eigenvalue of a continuous self-adjoint operator on a complex Hilbert space is real. -/
theorem im_eigenvalue_eq_zero_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : H →L[ℂ] H} (hF : IsSelfAdjoint F)
    {ψ : H} (hψ : ψ ≠ 0) {c : ℂ} (heig : F ψ = c • ψ) : c.im = 0 := by
  have hsymm : inner ℂ (F ψ) ψ = inner ℂ ψ (F ψ) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hF.star_eq]
  rw [heig, inner_smul_left, inner_smul_right] at hsymm
  exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ (inner_self_ne_zero.mpr hψ) hsymm)

/-- Eigenvectors of a self-adjoint operator for distinct real eigenvalues are orthogonal. -/
theorem inner_eq_zero_of_isSelfAdjoint_eigenvalues_ne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : H →L[ℂ] H} (hF : IsSelfAdjoint F)
    {ψ₁ ψ₂ : H} {f₁ f₂ : ℝ} (heig₁ : F ψ₁ = (f₁ : ℂ) • ψ₁) (heig₂ : F ψ₂ = (f₂ : ℂ) • ψ₂)
    (hne : f₁ ≠ f₂) : inner ℂ ψ₁ ψ₂ = 0 := by
  have hsymm : inner ℂ (F ψ₁) ψ₂ = inner ℂ ψ₁ (F ψ₂) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hF.star_eq]
  rw [heig₁, heig₂, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsymm
  have hsub : ((f₁ : ℂ) - (f₂ : ℂ)) * inner ℂ ψ₁ ψ₂ = 0 := by linear_combination hsymm
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h ↦ hne (Complex.ofReal_inj.mp h))

/-- Spectral resolution `F ψ = ∑_i (f_i ⟨b_i | ψ⟩) b_i` along an orthonormal eigenbasis `b`. -/
theorem hasSum_spectral_resolution {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {F : H →L[ℂ] H} {f : ι → ℝ}
    (heig : ∀ i, F (b i) = (f i : ℂ) • b i) (ψ : H) :
    HasSum (fun i ↦ ((f i : ℂ) * braFunctional (b i) ψ) • b i) (F ψ) := by
  refine ((hilbertBasis_hasSum_repr b ψ).map F F.continuous).congr_fun fun i ↦ ?_
  rw [Function.comp_apply, map_smul, heig i, smul_smul, mul_comm, braFunctional_apply]

/-- Strong resolution of the identity `∑_i |b_i⟩⟨b_i| ψ = ψ` along a Hilbert basis `b`. -/
theorem hasSum_resolution_of_identity {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (ψ : H) :
    HasSum (fun i ↦ (braFunctional (b i) ψ) • b i) ψ := by
  simpa only [braFunctional_apply] using hilbertBasis_hasSum_repr b ψ

/-! ### Born transition probability -/

/-- Born transition probability `|⟨f | ψ⟩| ^ 2` between vectors `f` and `ψ`. -/
noncomputable def bornProb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f ψ : H) : ℝ := ‖inner ℂ f ψ‖ ^ 2

/-- Unapplied defining formula for `bornProb`. -/
theorem bornProb_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    bornProb (H := H) = fun f ψ ↦ ‖inner ℂ f ψ‖ ^ 2 := by rfl

/-- Evaluation formula for `bornProb`. -/
@[simp, grind =]
theorem bornProb_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f ψ : H) :
    bornProb f ψ = ‖inner ℂ f ψ‖ ^ 2 := by rfl

/-- Born transition probabilities are nonnegative. -/
theorem bornProb_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f ψ : H) :
    0 ≤ bornProb f ψ := by rw [bornProb_apply]; exact sq_nonneg _

/-- Symmetry of the Born transition probability: `bornProb f ψ = bornProb ψ f`. -/
theorem bornProb_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f ψ : H) :
    bornProb f ψ = bornProb ψ f := by rw [bornProb_apply, bornProb_apply, norm_inner_symm]

/-- Between normalized quantum states `f` and `ψ`, `bornProb f ψ ≤ 1`. -/
theorem bornProb_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {f ψ : H}
    (hf : IsQuantumState f) (hψ : IsQuantumState ψ) : bornProb f ψ ≤ 1 := by
  rw [bornProb_apply]
  have hle : ‖inner ℂ f ψ‖ ≤ 1 := (norm_inner_le_norm f ψ).trans_eq
    (by rw [(isQuantumState_iff f).mp hf, (isQuantumState_iff ψ).mp hψ, mul_one])
  nlinarith [norm_nonneg (inner ℂ f ψ)]

/-- A normalized quantum state `ψ` transitions to itself with Born probability `1`. -/
theorem bornProb_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ψ : H}
    (hψ : IsQuantumState ψ) : bornProb ψ ψ = 1 := by
  rw [bornProb_apply, ← norm_sq_eq_norm_inner_self, (isQuantumState_iff ψ).mp hψ]
  norm_num

/-- Parseval probability conservation: `∑_i bornProb (b i) ψ = 1` for normalized `ψ`. -/
theorem hasSum_bornProb_hilbertBasis {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {ψ : H} (hψ : IsQuantumState ψ) :
    HasSum (fun i ↦ bornProb (b i) ψ) 1 := by
  have hre := (b.hasSum_inner_mul_inner ψ ψ).map Complex.reCLM Complex.reCLM.continuous
  have hrhs : Complex.reCLM (inner ℂ ψ ψ) = 1 := by
    rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      (isQuantumState_iff ψ).mp hψ, Complex.ofReal_one, one_pow, Complex.one_re]
  rw [hrhs] at hre
  refine hre.congr_fun fun i ↦ ?_
  rw [Function.comp_apply, Complex.reCLM_apply, ← inner_conj_symm ψ (b i),
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, bornProb_apply]

/-! ### Unitary time evolution and generator uniqueness -/

/-- Unitary Schrödinger time-evolution operator `exp((-t / ħ) • I • ham)`. -/
noncomputable def unitaryEvolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ham : H →L[ℂ] H) (ħ t : ℝ) : H →L[ℂ] H :=
  NormedSpace.exp (((-t / ħ : ℝ) : ℂ) • Complex.I • ham)

/-- Defining formula for `unitaryEvolution`. -/
theorem unitaryEvolution_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ham : H →L[ℂ] H) (ħ t : ℝ) :
    unitaryEvolution ham ħ t = NormedSpace.exp (((-t / ħ : ℝ) : ℂ) • Complex.I • ham) := by rfl

/-- At `t = 0`, `unitaryEvolution` is the identity continuous linear map. -/
@[simp]
theorem unitaryEvolution_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ham : H →L[ℂ] H) (ħ : ℝ) :
    unitaryEvolution ham ħ 0 = ContinuousLinearMap.id ℂ H := by
  rw [unitaryEvolution_def, neg_zero, zero_div, Complex.ofReal_zero, zero_smul,
    NormedSpace.exp_zero, ContinuousLinearMap.one_def]

/-- One-parameter group law `unitaryEvolution ham ħ (s + t) = K^s ∘L K^t`. -/
theorem unitaryEvolution_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ham : H →L[ℂ] H) (ħ s t : ℝ) :
    unitaryEvolution ham ħ (s + t) =
      (unitaryEvolution ham ħ s).comp (unitaryEvolution ham ħ t) := by
  rw [unitaryEvolution_def, unitaryEvolution_def, unitaryEvolution_def,
    show (-(s + t) / ħ : ℝ) = -s / ħ + -t / ħ by ring, Complex.ofReal_add, add_smul]
  have hcomm : Commute (((-s / ħ : ℝ) : ℂ) • Complex.I • ham)
      (((-t / ħ : ℝ) : ℂ) • Complex.I • ham) :=
    ((Commute.refl (Complex.I • ham)).smul_left _).smul_right _
  have hball : ∀ A : H →L[ℂ] H, A ∈ Metric.eball 0 (NormedSpace.expSeries ℂ (H →L[ℂ] H)).radius :=
    fun A ↦ (NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top A 0
  rw [NormedSpace.exp_add_of_commute_of_mem_ball hcomm (hball _) (hball _),
    ContinuousLinearMap.mul_def]

/-- For self-adjoint `ham`, `(unitaryEvolution ham ħ t).adjoint = unitaryEvolution ham ħ (-t)`. -/
theorem adjoint_unitaryEvolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ham : H →L[ℂ] H} (hham : IsSelfAdjoint ham) (ħ t : ℝ) :
    (unitaryEvolution ham ħ t).adjoint = unitaryEvolution ham ħ (-t) := by
  rw [unitaryEvolution_def, unitaryEvolution_def, ← ContinuousLinearMap.star_eq_adjoint,
    NormedSpace.star_exp]; congr 1
  rw [star_smul, star_smul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    hham.star_eq, neg_smul, smul_neg, ← neg_smul, ← Complex.ofReal_neg, neg_div', neg_neg]

/-- Unitary time evolution generated by a self-adjoint Hamiltonian preserves inner products. -/
theorem inner_unitaryEvolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ham : H →L[ℂ] H} (hham : IsSelfAdjoint ham) (ħ t : ℝ) (φ ψ : H) :
    inner ℂ (unitaryEvolution ham ħ t φ) (unitaryEvolution ham ħ t ψ) = inner ℂ φ ψ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_unitaryEvolution hham,
    ← ContinuousLinearMap.comp_apply, ← unitaryEvolution_add, neg_add_cancel,
    unitaryEvolution_zero, ContinuousLinearMap.id_apply]

/-- Unitary time evolution generated by a self-adjoint Hamiltonian preserves norms. -/
theorem norm_unitaryEvolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ham : H →L[ℂ] H} (hham : IsSelfAdjoint ham) (ħ t : ℝ) (ψ : H) :
    ‖unitaryEvolution ham ħ t ψ‖ = ‖ψ‖ := by
  have hsq : ‖unitaryEvolution ham ħ t ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_norm_inner_self, norm_sq_eq_norm_inner_self, inner_unitaryEvolution hham]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Unitary time evolution generated by a self-adjoint Hamiltonian preserves `IsQuantumState`. -/
theorem isQuantumState_unitaryEvolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ham : H →L[ℂ] H} (hham : IsSelfAdjoint ham) (ħ t : ℝ) {ψ : H}
    (hψ : IsQuantumState ψ) : IsQuantumState (unitaryEvolution ham ħ t ψ) := by
  rw [isQuantumState_iff, norm_unitaryEvolution hham, (isQuantumState_iff ψ).mp hψ]

/-- Eigenstate phase evolution under `unitaryEvolution` when `ham φ = c • φ`. -/
theorem unitaryEvolution_apply_eigenstate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ham : H →L[ℂ] H} {φ : H} {c : ℂ}
    (heig : ham φ = c • φ) (ħ t : ℝ) :
    unitaryEvolution ham ħ t φ = Complex.exp (((-t / ħ : ℝ) : ℂ) * Complex.I * c) • φ := by
  set α : ℂ := ((-t / ħ : ℝ) : ℂ) * Complex.I
  set T : H →L[ℂ] H := α • ham
  have hT_eq : unitaryEvolution ham ħ t = NormedSpace.exp T := by
    rw [unitaryEvolution_def, smul_smul]
  have hpow : ∀ n : ℕ, (T ^ n) φ = (α * c) ^ n • φ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
        FunLike.coe_smul, Pi.smul_apply, heig, smul_smul, smul_smul, pow_succ']; congr 1; ring
  have hexpT := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T).map
    (ContinuousLinearMap.apply ℂ H φ) (ContinuousLinearMap.apply ℂ H φ).continuous
  have hexpC_scalar : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (α * c) ^ n)
      (Complex.exp (α * c)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (α * c)
  let smulPhi : ℂ →L[ℂ] H := (ContinuousLinearMap.id ℂ ℂ).smulRight φ
  have hexpC := hexpC_scalar.map smulPhi smulPhi.continuous
  have hcongr : (smulPhi ∘ fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (α * c) ^ n) =
      (ContinuousLinearMap.apply ℂ H φ ∘ fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • T ^ n) :=
    funext fun n ↦ by
      simp only [Function.comp_apply, smulPhi, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.apply_apply,
        FunLike.coe_smul, Pi.smul_apply, hpow n, smul_eq_mul, smul_smul]
  rw [hT_eq]
  simpa only [smulPhi, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.apply_apply] using hexpT.unique (hcongr ▸ hexpC)

/-- Strong derivative of the time-evolved state `t ↦ unitaryEvolution ham ħ t ψ` at `t = 0`. -/
theorem hasDerivAt_unitaryEvolution_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ham : H →L[ℂ] H) (ħ : ℝ) (ψ : H) :
    HasDerivAt (fun t : ℝ ↦ unitaryEvolution ham ħ t ψ)
      (((-1 / ħ : ℝ) : ℂ) • Complex.I • ham ψ) 0 := by
  set A : H →L[ℂ] H := ((-1 / ħ : ℝ) : ℂ) • Complex.I • ham
  have hfun : (fun t : ℝ ↦ unitaryEvolution ham ħ t) = fun t : ℝ ↦ NormedSpace.exp (t • A) := by
    funext t; rw [unitaryEvolution_def, show t • A = (t : ℂ) • A from (Complex.coe_smul t A).symm]
    congr 1; dsimp only [A]; rw [smul_smul (t : ℂ)]; congr 1; push_cast; ring
  have hderivOp : HasDerivAt (fun t : ℝ ↦ unitaryEvolution ham ħ t) A 0 := by
    rw [hfun]
    simpa [zero_smul, NormedSpace.exp_zero, one_mul] using hasDerivAt_exp_smul_const A (0 : ℝ)
  let ev : (H →L[ℂ] H) →L[ℝ] H := (ContinuousLinearMap.apply ℂ H ψ).restrictScalars ℝ
  simpa only [Function.comp_def, ev, A, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply, FunLike.coe_smul, Pi.smul_apply] using
    ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hderivOp

/-- Generator uniqueness: if `ħ ≠ 0` and `unitaryEvolution ham₁ ħ = unitaryEvolution ham₂ ħ`,
then `ham₁ = ham₂`. -/
theorem eq_of_unitaryEvolution_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ham₁ ham₂ : H →L[ℂ] H} {ħ : ℝ} (hħ : ħ ≠ 0)
    (heq : ∀ t : ℝ, unitaryEvolution ham₁ ħ t = unitaryEvolution ham₂ ħ t) : ham₁ = ham₂ := by
  ext ψ
  have hfun : (fun t : ℝ ↦ unitaryEvolution ham₁ ħ t ψ) =
      fun t : ℝ ↦ unitaryEvolution ham₂ ħ t ψ := funext fun t ↦ by rw [heq t]
  have hd₁ := hasDerivAt_unitaryEvolution_zero ham₁ ħ ψ; rw [hfun] at hd₁
  have hderiv_eq := hd₁.unique (hasDerivAt_unitaryEvolution_zero ham₂ ħ ψ)
  rw [smul_smul, smul_smul] at hderiv_eq
  have hc : ((-1 / ħ : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num) hħ)) Complex.I_ne_zero
  exact smul_right_injective H hc hderiv_eq

/-- Transition-amplitude modulus bound `‖inner ℂ ψ₀ (unitaryEvolution ham ħ t ψ₀)‖ ≤ 1`. -/
theorem norm_inner_unitaryEvolution_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ham : H →L[ℂ] H} (hham : IsSelfAdjoint ham)
    (ħ t : ℝ) {ψ₀ : H} (hψ₀ : IsQuantumState ψ₀) :
    ‖inner ℂ ψ₀ (unitaryEvolution ham ħ t ψ₀)‖ ≤ 1 :=
  (norm_inner_le_norm _ _).trans_eq
    (by rw [norm_unitaryEvolution hham, (isQuantumState_iff ψ₀).mp hψ₀, mul_one])

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` where `inner ℂ ψ₀ (unitaryEvolution ham 1 π ψ₀)`
vanishes for a normalized state `ψ₀` and self-adjoint `ham`, so its modulus is not `1`. -/
theorem exists_norm_inner_unitaryEvolution_ne_one :
    ∃ (ham : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (ψ₀ : EuclideanSpace ℂ (Fin 2)),
      IsSelfAdjoint ham ∧ IsQuantumState ψ₀ ∧
        ‖inner ℂ ψ₀ (unitaryEvolution ham 1 Real.pi ψ₀)‖ ≠ 1 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let ham : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (innerSL ℂ e₁).smulRight e₁
  have he₀₀ : inner ℂ e₀ e₀ = 1 := by simp [e₀]
  have he₁₁ : inner ℂ e₁ e₁ = 1 := by simp [e₁]
  have he₁₀ : inner ℂ e₁ e₀ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he₀₁ : inner ℂ e₀ e₁ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hham_sa : IsSelfAdjoint ham := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [ham, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_left, inner_smul_right, inner_conj_symm]; exact mul_comm _ _
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let ψ₀ : EuclideanSpace ℂ (Fin 2) := c • (e₀ + e₁)
  have hψ₀_inner : inner ℂ ψ₀ ψ₀ = 1 := by
    simp only [ψ₀, c, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      he₀₀, he₁₁, he₁₀, he₀₁, map_inv₀, Complex.conj_ofReal, add_zero, zero_add, mul_one]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt zero_le_two
    rw [← two_mul, show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
      (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * 2 by ring,
      hsq, inv_mul_cancel₀ two_ne_zero]
  have hψ₀_state : IsQuantumState ψ₀ := by
    rw [isQuantumState_iff]
    have hsq : ‖ψ₀‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_eq_norm_inner_self, hψ₀_inner, norm_one, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have heig₀ : ham e₀ = (0 : ℂ) • e₀ := by simp [ham, he₁₀]
  have heig₁ : ham e₁ = (1 : ℂ) • e₁ := by
    simp only [ham, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, he₁₁]
  have hev₀ : unitaryEvolution ham 1 Real.pi e₀ = e₀ := by
    rw [unitaryEvolution_apply_eigenstate heig₀, mul_zero, Complex.exp_zero, one_smul]
  have hev₁ : unitaryEvolution ham 1 Real.pi e₁ = -e₁ := by
    rw [unitaryEvolution_apply_eigenstate heig₁]
    have hexp : Complex.exp (((-Real.pi / 1 : ℝ) : ℂ) * Complex.I * 1) = -1 := by
      rw [div_one, mul_one, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
        Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexp, neg_one_smul]
  have hinterf : inner ℂ ψ₀ (unitaryEvolution ham 1 Real.pi ψ₀) = 0 := by
    rw [show unitaryEvolution ham 1 Real.pi ψ₀ = c • (e₀ - e₁) by
      simp only [ψ₀, map_smul, map_add, hev₀, hev₁, sub_eq_add_neg]]
    simp only [ψ₀, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      he₀₀, he₁₁, he₁₀, he₀₁]; ring
  refine ⟨ham, ψ₀, hham_sa, hψ₀_state, ?_⟩; rw [hinterf, norm_zero]; exact zero_ne_one

/-! ### Improper Dirac integration, Fresnel Gaussian integrals, and free propagator -/

/-- For every Lebesgue-integrable `f : ℝ → ℂ`, `∫ x in (-R)..R, f x` tends to `∫ x, f x`. -/
theorem tendsto_symmIntervalIntegral_of_integrable {f : ℝ → ℂ} (hf : Integrable f volume) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, f x) atTop (𝓝 (∫ x, f x)) :=
  MeasureTheory.intervalIntegral_tendsto_integral hf tendsto_neg_atTop_atBot tendsto_id

/-- Fresnel Gaussian improper integral with positive quadratic phase `a > 0`. -/
theorem tendsto_fresnelGaussian_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto
      (fun R : ℝ ↦ ∫ x in (-R)..R,
        Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (x : ℂ) ^ 2 + 2 * (b : ℂ) * (x : ℂ))))
      atTop
      (𝓝 ((Real.sqrt a : ℂ)⁻¹ * Complex.exp (Real.pi * Complex.I / 4) *
        Complex.exp (-Real.pi * Complex.I * (b : ℂ) ^ 2 / (a : ℂ)))) := by
  set s : ℝ := Real.sqrt (2 * a)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  let u : ℝ → ℝ := fun x ↦ s * x + s * b / a
  set C₀ : ℂ := (s : ℂ)⁻¹ * Complex.exp (-Real.pi * Complex.I * (b : ℂ) ^ 2 / (a : ℂ))
  let F : ℝ → ℂ := fun x ↦
    C₀ * ((Real.fresnelC (u x) : ℂ) + Complex.I * (Real.fresnelS (u x) : ℂ))
  let g : ℝ → ℂ := fun x ↦
    Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (x : ℂ) ^ 2 + 2 * (b : ℂ) * (x : ℂ)))
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (g x) x := fun x ↦ by
    have hu : HasDerivAt u s x := by
      simpa [u] using ((hasDerivAt_id x).const_mul s).add_const (s * b / a)
    have hC := ((Real.hasDerivAt_fresnelC (u x)).comp x hu).ofReal_comp
    have hS := ((Real.hasDerivAt_fresnelS (u x)).comp x hu).ofReal_comp
    refine ((hC.fun_add (hS.const_mul Complex.I)).const_mul C₀).congr_deriv ?_
    have hsC_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have haC_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have htrig : ((Real.cos (Real.pi / 2 * u x ^ 2) * s : ℝ) : ℂ) +
        Complex.I * ((Real.sin (Real.pi / 2 * u x ^ 2) * s : ℝ) : ℂ) =
        (s : ℂ) * Complex.exp (((Real.pi / 2 * u x ^ 2 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_mul,
        Complex.ofReal_mul]; ring
    have hu_sq : u x ^ 2 = 2 * a * (x + b / a) ^ 2 := by
      rw [show u x = s * (x + b / a) by dsimp only [u]; field_simp [ha.ne'], mul_pow, hs_sq]
    rw [htrig, show C₀ * ((s : ℂ) * Complex.exp (((Real.pi / 2 * u x ^ 2 : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-Real.pi * Complex.I * (b : ℂ) ^ 2 / (a : ℂ)) *
          Complex.exp (((Real.pi / 2 * u x ^ 2 : ℝ) : ℂ) * Complex.I) by
          dsimp only [C₀]; field_simp [hsC_ne], ← Complex.exp_add]
    dsimp only [g]; congr 1; rw [hu_sq]; push_cast; field_simp [haC_ne]; ring
  have hint_eq : ∀ R : ℝ, (∫ x in (-R)..R, g x) = F R - F (-R) := fun R ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x)
      (hg_cont.intervalIntegrable (-R) R)
  have hu_top : Tendsto u atTop atTop :=
    (tendsto_id.const_mul_atTop hs_pos).atTop_add tendsto_const_nhds
  have hu_bot : Tendsto (fun R : ℝ ↦ u (-R)) atTop atBot :=
    ((tendsto_id.const_mul_atBot hs_pos).atBot_add tendsto_const_nhds).comp
      tendsto_neg_atTop_atBot
  have hF_top : Tendsto F atTop
      (𝓝 (C₀ * (((1 / 2 : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)))) :=
    (((Complex.continuous_ofReal.tendsto (1 / 2)).comp
      (Real.tendsto_fresnelC_atTop.comp hu_top)).add
      (((Complex.continuous_ofReal.tendsto (1 / 2)).comp
        (Real.tendsto_fresnelS_atTop.comp hu_top)).const_mul Complex.I)).const_mul C₀
  have hF_bot : Tendsto (fun R : ℝ ↦ F (-R)) atTop
      (𝓝 (C₀ * (((-1 / 2 : ℝ) : ℂ) + Complex.I * ((-1 / 2 : ℝ) : ℂ)))) :=
    (((Complex.continuous_ofReal.tendsto (-1 / 2)).comp
      (Real.tendsto_fresnelC_atBot.comp hu_bot)).add
      (((Complex.continuous_ofReal.tendsto (-1 / 2)).comp
        (Real.tendsto_fresnelS_atBot.comp hu_bot)).const_mul Complex.I)).const_mul C₀
  have hlim := hF_top.sub hF_bot
  have hrhs : C₀ * (((1 / 2 : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)) -
      C₀ * (((-1 / 2 : ℝ) : ℂ) + Complex.I * ((-1 / 2 : ℝ) : ℂ)) =
      (Real.sqrt a : ℂ)⁻¹ * Complex.exp (Real.pi * Complex.I / 4) *
        Complex.exp (-Real.pi * Complex.I * (b : ℂ) ^ 2 / (a : ℂ)) := by
    have hphase : Complex.exp (Real.pi * Complex.I / 4) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I) := by
      rw [show Real.pi * Complex.I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt zero_le_two
      have hne2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
      push_cast; field_simp [hne2]; linear_combination (1 + Complex.I) * hsq2
    have hs_prod : (s : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Real.sqrt a : ℂ)⁻¹ := by
      dsimp only [s]; rw [Real.sqrt_mul zero_le_two a, Complex.ofReal_mul, mul_inv]
    dsimp only [C₀]; push_cast; rw [hs_prod, hphase]; ring
  rw [hrhs] at hlim; exact hlim.congr fun R ↦ (hint_eq R).symm

private lemma intervalIntegral_conj {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    (∫ x in a..b, conj (f x)) = conj (∫ x in a..b, f x) :=
  Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (hf.intervalIntegrable a b)

/-- Fresnel Gaussian improper integral in the `-i (a x^2 + 2 x b) / 2` normalization (`a > 0`). -/
theorem tendsto_fresnelGaussian_neg_half {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto
      (fun R : ℝ ↦ ∫ x in (-R)..R,
        Complex.exp (-Complex.I * ((a : ℂ) * (x : ℂ) ^ 2 + 2 * (x : ℂ) * (b : ℂ)) / 2))
      atTop
      (𝓝 ((Real.sqrt (2 * Real.pi / a) : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) *
        Complex.exp (Complex.I * (b : ℂ) ^ 2 / (2 * (a : ℂ))))) := by
  set a' : ℝ := a / (2 * Real.pi); set b' : ℝ := b / (2 * Real.pi)
  have hconj := (Complex.continuous_conj.tendsto _).comp
    (tendsto_fresnelGaussian_pos (div_pos ha Real.two_pi_pos) b')
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hrhs : conj ((Real.sqrt a' : ℂ)⁻¹ * Complex.exp (Real.pi * Complex.I / 4) *
      Complex.exp (-Real.pi * Complex.I * (b' : ℂ) ^ 2 / (a' : ℂ))) =
      (Real.sqrt (2 * Real.pi / a) : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) *
        Complex.exp (Complex.I * (b : ℂ) ^ 2 / (2 * (a : ℂ))) := by
    have hsqrt : (Real.sqrt a')⁻¹ = Real.sqrt (2 * Real.pi / a) := by
      dsimp only [a']; rw [← Real.sqrt_inv, inv_div]
    rw [map_mul, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv, hsqrt,
      ← Complex.exp_conj, ← Complex.exp_conj]
    congr 2
    · simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
    · dsimp only [a', b']; push_cast
      simp only [map_div₀, map_mul, map_neg, map_pow, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I]
      field_simp [hpi_ne, ha_ne]
  rw [hrhs] at hconj; refine hconj.congr fun R ↦ ?_
  rw [Function.comp_apply, ← intervalIntegral_conj (by fun_prop)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← Complex.exp_conj]; congr 1; dsimp only [a', b']; push_cast
  simp only [map_div₀, map_mul, map_add, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  field_simp [hpi_ne]

/-- General Fresnel Gaussian improper integral for any nonzero real coefficient `a ≠ 0`. -/
theorem tendsto_fresnelGaussian_ne_zero {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Tendsto
      (fun R : ℝ ↦ ∫ x in (-R)..R,
        Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (x : ℂ) ^ 2 + 2 * (b : ℂ) * (x : ℂ))))
      atTop
      (𝓝 ((Real.sqrt |a| : ℂ)⁻¹ *
        (if 0 < a then Complex.exp (Real.pi * Complex.I / 4)
         else Complex.exp (-Real.pi * Complex.I / 4)) *
        Complex.exp (-Real.pi * Complex.I * (b : ℂ) ^ 2 / (a : ℂ)))) := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · rw [abs_of_neg ha_neg, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ha_neg.le h).elim]
    have hconj := (Complex.continuous_conj.tendsto _).comp
      (tendsto_fresnelGaussian_pos (neg_pos.mpr ha_neg) (-b))
    have hrhs : conj ((Real.sqrt (-a) : ℂ)⁻¹ * Complex.exp (Real.pi * Complex.I / 4) *
        Complex.exp (-Real.pi * Complex.I * ((-b : ℝ) : ℂ) ^ 2 / ((-a : ℝ) : ℂ))) =
        (Real.sqrt (-a) : ℂ)⁻¹ * Complex.exp (-Real.pi * Complex.I / 4) *
          Complex.exp (-Real.pi * Complex.I * (b : ℂ) ^ 2 / (a : ℂ)) := by
      rw [map_mul, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, ← Complex.exp_conj]
      congr 2
      · simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
      · push_cast
        simp only [map_div₀, map_mul, map_neg, map_pow, Complex.conj_ofReal, Complex.conj_I,
          div_neg]
        ring
    rw [hrhs] at hconj; refine hconj.congr fun R ↦ ?_
    rw [Function.comp_apply, ← intervalIntegral_conj (by fun_prop)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← Complex.exp_conj]; congr 1; push_cast
    simp only [map_mul, map_add, map_neg, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  · rw [abs_of_pos ha_pos, ite_eq_left_iff.mpr fun h ↦ (h ha_pos).elim]
    exact tendsto_fresnelGaussian_pos ha_pos b

/-- At `a = 1, b = 0`, `∫_{-R}^R exp(π i x^2) dx` does not converge to `exp(-π i / 4)`. -/
theorem not_tendsto_fresnelGaussian_neg_phase :
    ¬ Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, Complex.exp (Real.pi * Complex.I * (x : ℂ) ^ 2))
        atTop (𝓝 (Complex.exp (-Real.pi * Complex.I / 4))) := by
  intro hneg
  have hpos' : Tendsto
      (fun R : ℝ ↦ ∫ x in (-R)..R, Complex.exp (Real.pi * Complex.I * (x : ℂ) ^ 2))
      atTop (𝓝 (Complex.exp (Real.pi * Complex.I / 4))) := by
    simpa using tendsto_fresnelGaussian_pos zero_lt_one 0
  have him := congrArg Complex.im (tendsto_nhds_unique hpos' hneg)
  rw [show Real.pi * Complex.I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -Real.pi * Complex.I / 4 = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
    Real.sin_pi_div_four] at him
  linarith [Real.sqrt_pos.mpr zero_lt_two]

/-- Free-particle propagator kernel `(√(2π t))⁻¹ exp(-π i / 4) exp(i (x - x₀)^2 / (2 t))`. -/
noncomputable def freePropagatorKernel (t x x₀ : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi * t) : ℂ)⁻¹ * Complex.exp (-Real.pi * Complex.I / 4) *
    Complex.exp (Complex.I * ((x - x₀ : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ)))

/-- Defining formula for `freePropagatorKernel`. -/
theorem freePropagatorKernel_def (t x x₀ : ℝ) :
    freePropagatorKernel t x x₀ =
      (Real.sqrt (2 * Real.pi * t) : ℂ)⁻¹ * Complex.exp (-Real.pi * Complex.I / 4) *
        Complex.exp (Complex.I * ((x - x₀ : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ))) := by rfl

/-- Improper momentum-integral representation of `freePropagatorKernel t x x₀` for `t > 0`. -/
theorem tendsto_freePropagator_integral {t : ℝ} (ht : 0 < t) (x x₀ : ℝ) :
    Tendsto
      (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ p in (-R)..R,
        Complex.exp (Complex.I * ((p : ℂ) * ((x₀ - x : ℝ) : ℂ) - (t : ℂ) * (p : ℂ) ^ 2 / 2)))
      atTop
      (𝓝 (freePropagatorKernel t x x₀)) := by
  have hgauss := (tendsto_fresnelGaussian_neg_half ht (x - x₀)).const_mul (2 * Real.pi : ℂ)⁻¹
  have hpref : (2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi / t) : ℂ) =
      (Real.sqrt (2 * Real.pi * t) : ℂ)⁻¹ := by
    have hreal : (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi / t) =
        (Real.sqrt (2 * Real.pi * t))⁻¹ := by
      rw [← Real.sqrt_inv (2 * Real.pi * t),
        show (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi / t) =
          Real.sqrt ((2 * Real.pi)⁻¹ ^ 2) * Real.sqrt (2 * Real.pi / t) by
          rw [Real.sqrt_sq (inv_nonneg.mpr Real.two_pi_pos.le)],
        ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [Real.pi_ne_zero, ht.ne']
    calc
      (2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi / t) : ℂ)
          = (((2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi / t) : ℝ) : ℂ) := by push_cast; rfl
      _ = (Real.sqrt (2 * Real.pi * t) : ℂ)⁻¹ := by rw [hreal, Complex.ofReal_inv]
  have hrhs : (2 * Real.pi : ℂ)⁻¹ *
      ((Real.sqrt (2 * Real.pi / t) : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) *
        Complex.exp (Complex.I * ((x - x₀ : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ)))) =
      freePropagatorKernel t x x₀ := by
    rw [freePropagatorKernel_def, ← mul_assoc, ← mul_assoc, hpref]
  rw [hrhs] at hgauss; refine hgauss.congr fun R ↦ ?_
  congr 1; refine intervalIntegral.integral_congr fun p _ ↦ ?_; congr 1; push_cast; ring

/-- At `t = 1, x = 1, x₀ = 2`, `freePropagatorKernel 1 1 2` differs from the unparenthesized
expression with `1 - 2 ^ 2` in the numerator of the phase. -/
theorem freePropagatorKernel_ne_unparenthesized :
    freePropagatorKernel 1 1 2 ≠
      (Real.sqrt (2 * Real.pi * 1) : ℂ)⁻¹ * Complex.exp (-Real.pi * Complex.I / 4) *
        Complex.exp (Complex.I * ((1 - 2 ^ 2 : ℝ) : ℂ) / 2) := by
  rw [freePropagatorKernel_def]; intro heq
  have h1 : (Real.sqrt (2 * Real.pi * 1) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith [Real.pi_pos])).ne')
  have him := congrArg Complex.im (mul_left_cancel₀ (mul_ne_zero h1 (Complex.exp_ne_zero _)) heq)
  rw [show Complex.I * ((1 - 2 : ℝ) : ℂ) ^ 2 / (2 * (1 : ℝ)) =
      ((1 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I * ((1 - 2 ^ 2 : ℝ) : ℂ) / 2 =
      ((-(3 / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
  have hs1 : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hs2 : 0 < Real.sin (3 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  linarith

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  simpa [mul_one, mul_comm c] using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp

/-- The symmetric improper integral `∫_{-R}^R (1 : ℂ)` diverges, refuting unrenormalized
convergence at `b = 0` in eqs. `(\ref{Gpx})` and `(\ref{intR})`. -/
theorem not_tendsto_symmIntervalIntegral_one :
    ¬ ∃ L : ℂ, Tendsto (fun R : ℝ ↦ ∫ _x in (-R)..R, (1 : ℂ)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hval : ∀ R : ℝ, ∫ _x in (-R)..R, (1 : ℂ) = ((2 * R : ℝ) : ℂ) := fun R ↦ by
    simp [intervalIntegral.integral_const]; ring
  have hre := (Complex.continuous_re.tendsto L).comp (hL.congr fun R ↦ hval R)
  simp only [Function.comp_def, Complex.ofReal_re] at hre
  have htop : Tendsto (fun R : ℝ ↦ 2 * R) atTop atTop :=
    tendsto_id.const_mul_atTop zero_lt_two
  obtain ⟨R, hR1, hR2⟩ :=
    ((hre.eventually (Metric.ball_mem_nhds L.re zero_lt_one)).and
      (htop.eventually (eventually_gt_atTop (L.re + 2)))).exists
  rw [Real.dist_eq] at hR1
  linarith [(abs_lt.1 hR1).2]

/-- The symmetric improper integral `∫_{-R}^R exp(-2π i b x) dx` fails to converge in `ℂ` for
every `b : ℝ`, refuting pointwise convergence in eq. `(\ref{Gpx})` (`afterDaxioms.tex`, line 342).
-/
theorem not_tendsto_symmIntervalIntegral_exp_two_pi (b : ℝ) :
    ¬ ∃ L : ℂ, Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R,
      Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ) * (x : ℂ))) atTop (𝓝 L) := by
  by_cases hb : b = 0
  · subst hb; simpa using not_tendsto_symmIntervalIntegral_one
  rintro ⟨L, hL⟩
  let c : ℂ := -2 * Real.pi * Complex.I * (b : ℂ)
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hb]
  have hcalc : ∀ R : ℝ,
      ∫ x in (-R)..R, Complex.exp (c * (x : ℂ)) =
        ((Real.sin (2 * Real.pi * b * R) / (Real.pi * b) : ℝ) : ℂ) := fun R ↦ by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ c⁻¹ * Complex.exp (c * (t : ℂ)))
      (f' := fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (a := -R) (b := R)
      (fun x _ ↦ by
        have hd := (hasDerivAt_cexp_const_mul c x).const_mul c⁻¹
        simpa [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using hd)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hint]
    have hdiff : Complex.exp (c * (R : ℂ)) - Complex.exp (c * ((-R : ℝ) : ℂ)) =
        -2 * Complex.I * (Real.sin (2 * Real.pi * b * R) : ℂ) := by
      have hcR : c * (R : ℂ) = (((-(2 * Real.pi * b * R) : ℝ) : ℂ)) * Complex.I := by
        dsimp [c]; push_cast; ring
      have hcneg : c * ((-R : ℝ) : ℂ) = ((2 * Real.pi * b * R : ℝ) : ℂ) * Complex.I := by
        dsimp [c]; push_cast; ring
      rw [hcR, hcneg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      push_cast; simp only [Complex.cos_neg, Complex.sin_neg]; ring
    rw [← mul_sub, hdiff]
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    dsimp [c]; push_cast; field_simp
  have hre := (Complex.continuous_re.tendsto L).comp (hL.congr fun R ↦ hcalc R)
  simp only [Function.comp_def, Complex.ofReal_re] at hre
  let r0 : ℕ → ℝ := fun k ↦ (k : ℝ) / |b|
  let r1 : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1 / 4) / |b|
  have hr0_tend : Tendsto r0 atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (abs_pos.2 hb)
  have hr1_tend : Tendsto r1 atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (abs_pos.2 hb)
  have h0_seq : Tendsto (fun k : ℕ ↦ Real.sin (2 * Real.pi * b * r0 k) / (Real.pi * b))
      atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ by
      have hper : Real.sin (0 + (k : ℝ) * (2 * Real.pi)) = 0 := by
        simpa [nsmul_eq_mul, Real.sin_zero] using (Real.sin_periodic.nat_mul k) 0
      rcases lt_or_gt_of_ne hb with hneg | hpos
      · rw [show 2 * Real.pi * b * r0 k = -(0 + (k : ℝ) * (2 * Real.pi)) by
          dsimp [r0]; rw [abs_of_neg hneg]; field_simp [hneg.ne]; ring, Real.sin_neg, hper]
        norm_num
      · rw [show 2 * Real.pi * b * r0 k = 0 + (k : ℝ) * (2 * Real.pi) by
          dsimp [r0]; rw [abs_of_pos hpos]; field_simp [hpos.ne]; ring, hper]
        norm_num
  have h1_seq : Tendsto (fun k : ℕ ↦ Real.sin (2 * Real.pi * b * r1 k) / (Real.pi * b))
      atTop (𝓝 (1 / (Real.pi * |b|))) := by
    have hconst : ∀ k : ℕ,
        Real.sin (2 * Real.pi * b * r1 k) / (Real.pi * b) = 1 / (Real.pi * |b|) := fun k ↦ by
      have hper : Real.sin (Real.pi / 2 + (k : ℝ) * (2 * Real.pi)) = 1 := by
        simp [(Real.sin_periodic.nat_mul k) (Real.pi / 2)]
      rcases lt_or_gt_of_ne hb with hneg | hpos
      · rw [show 2 * Real.pi * b * r1 k = -(Real.pi / 2 + (k : ℝ) * (2 * Real.pi)) by
          dsimp [r1]; rw [abs_of_neg hneg]; field_simp [hneg.ne]; ring,
          Real.sin_neg, hper, abs_of_neg hneg]
        ring
      · rw [show 2 * Real.pi * b * r1 k = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by
          dsimp [r1]; rw [abs_of_pos hpos]; field_simp [hpos.ne]; ring, hper, abs_of_pos hpos]
    exact tendsto_const_nhds.congr fun k ↦ (hconst k).symm
  have hL0 := tendsto_nhds_unique (hre.comp hr0_tend) h0_seq
  have hL1 := tendsto_nhds_unique (hre.comp hr1_tend) h1_seq
  have hne : (1 / (Real.pi * |b|) : ℝ) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero Real.pi_ne_zero (abs_ne_zero.2 hb))
  exact hne (hL1.symm.trans hL0)

/-- The symmetric improper integral `∫_{-R}^R exp(-2π b x) dx` (omitting `i` in eq.
`(\ref{intR})`, `afterDaxioms.tex`, line 432) diverges for every `b : ℝ`. -/
theorem not_tendsto_symmIntervalIntegral_exp_real (b : ℝ) :
    ¬ ∃ L : ℂ, Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R,
      Complex.exp (-2 * Real.pi * (b : ℂ) * (x : ℂ))) atTop (𝓝 L) := by
  by_cases hb : b = 0
  · subst hb; simpa using not_tendsto_symmIntervalIntegral_one
  rintro ⟨L, hL⟩
  let c : ℝ := -2 * Real.pi * b
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hb
  have hreal : ∀ R : ℝ,
      ∫ x in (-R)..R, Complex.exp (-2 * Real.pi * (b : ℂ) * (x : ℂ)) =
        (((Real.exp (c * R) - Real.exp (-(c * R))) / c : ℝ) : ℂ) := fun R ↦ by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ Real.exp (c * t) / c) (f' := fun t : ℝ ↦ Real.exp (c * t))
      (a := -R) (b := R)
      (fun x _ ↦ by
        have hd := (((hasDerivAt_id x).const_mul c).exp).div_const c
        simpa [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hc, mul_one] using hd)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hlift : ∫ x in (-R)..R, Complex.exp (-2 * Real.pi * (b : ℂ) * (x : ℂ)) =
        ((∫ x in (-R)..R, Real.exp (c * x) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [Complex.ofReal_exp]; congr 1; dsimp [c]; push_cast; ring
    rw [hlift, hint]; push_cast; ring
  have hre := (Complex.continuous_re.tendsto L).comp (hL.congr fun R ↦ hreal R)
  simp only [Function.comp_def, Complex.ofReal_re] at hre
  have hpos_div : ∀ R : ℝ,
      (Real.exp (c * R) - Real.exp (-(c * R))) / c =
        (Real.exp (|c| * R) - Real.exp (-(|c| * R))) / |c| := fun R ↦ by
    rcases lt_or_gt_of_ne hc with hcneg | hcpos
    · rw [abs_of_neg hcneg]; ring
    · rw [abs_of_pos hcpos]
  have hdiv_top : Tendsto (fun R : ℝ ↦ (Real.exp (|c| * R) - Real.exp (-(|c| * R))) / |c|)
      atTop atTop := by
    have h1 : Tendsto (fun R : ℝ ↦ Real.exp (|c| * R)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (abs_pos.2 hc))
    have h2 : Tendsto (fun R : ℝ ↦ -Real.exp (-(|c| * R))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (abs_pos.2 hc)))).neg
    exact (h1.atTop_add h2).atTop_div_const (abs_pos.2 hc)
  have hre_top := hdiv_top.congr fun R ↦ (hpos_div R).symm
  obtain ⟨R, hR1, hR2⟩ :=
    ((hre.eventually (Metric.ball_mem_nhds L.re zero_lt_one)).and
      (hre_top.eventually (eventually_gt_atTop (L.re + 2)))).exists
  rw [Real.dist_eq] at hR1
  linarith [(abs_lt.1 hR1).2]

/-- At `λ = 0`, the unperturbed improper integral in `(\ref{beyond})` (`afterDaxioms.tex`, line
347) evaluates to `exp(π i / 4) * √(π * h)` rather than `exp(π i / 4) * √(2 * π * h)`. -/
theorem tendsto_symmIntervalIntegral_fresnel_one_div {h : ℝ} (hh : 0 < h) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, Complex.exp (Complex.I * (x : ℂ) ^ 2 / (h : ℂ)))
      atTop (𝓝 (Complex.exp (Real.pi * Complex.I / 4) * (Real.sqrt (Real.pi * h) : ℂ))) := by
  have ha : 0 < (Real.pi * h)⁻¹ := inv_pos.2 (mul_pos Real.pi_pos hh)
  have hg := tendsto_fresnelGaussian_pos ha 0
  have hpref : (Real.sqrt (Real.pi * h)⁻¹ : ℂ)⁻¹ * Complex.exp (Real.pi * Complex.I / 4) *
      Complex.exp (-Real.pi * Complex.I * ((0 : ℝ) : ℂ) ^ 2 / (((Real.pi * h)⁻¹ : ℝ) : ℂ)) =
      Complex.exp (Real.pi * Complex.I / 4) * (Real.sqrt (Real.pi * h) : ℂ) := by
    rw [Real.sqrt_inv, Complex.ofReal_inv, inv_inv, Complex.ofReal_zero]; simp [mul_comm]
  rw [hpref] at hg; refine hg.congr fun R ↦ ?_
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  congr 1; push_cast; field_simp [Real.pi_ne_zero, hh.ne']; ring

/-- For every `h > 0`, the `λ = 0` value in eq. `(\ref{beyond})` (`afterDaxioms.tex`, line 347)
differs from the printed right-hand side `exp(π i / 4) * √(2 * π * h)`. -/
theorem fresnel_unperturbed_ne_line347 {h : ℝ} (hh : 0 < h) :
    Complex.exp (Real.pi * Complex.I / 4) * (Real.sqrt (Real.pi * h) : ℂ) ≠
      Complex.exp (Real.pi * Complex.I / 4) * (Real.sqrt (2 * Real.pi * h) : ℂ) := by
  intro heq
  have h1 := congrArg Complex.re (mul_left_cancel₀ (Complex.exp_ne_zero _) heq)
  rw [Complex.ofReal_re, Complex.ofReal_re] at h1
  have hsq := congrArg (· ^ 2) h1
  rw [Real.sq_sqrt (mul_pos Real.pi_pos hh).le,
    Real.sq_sqrt (mul_pos Real.two_pi_pos hh).le] at hsq
  linarith [mul_pos Real.pi_pos hh]

end Papers.arxiv_2511_01900

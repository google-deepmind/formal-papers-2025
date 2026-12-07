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

public import PaperLib.Analysis.KineticTransport.NewtonianPotential
public import PaperLib.Analysis.Wave.SphericalMean
public import Papers.arxiv_2504_20576.NormalFormFirstOrder
public import Papers.arxiv_2504_20576.PdeReductions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution

/-!
# First-Order Normal Form Dynamics and Schrödinger--Wave to Schrödinger--Poisson Decomposition

This module formalizes the first-order truncated Birkhoff normal-form Hamiltonian dynamics, the
gauge and slow-time reductions to the Schrödinger--Wave (SW) PDE system, and the three-dimensional
radiative decomposition into the Schrödinger--Poisson (SP) equation plus a causal retarded wave
potential under standard Lean axioms (`arXiv:2504.20576v2`, Marangon, Ponno, and Zanelli):

1. **First-order truncated normal form Hamiltonian `\widetilde{H}_{(1)} = H_0 + ε Z_1`**:
   explicit integral representation `kgwTruncHam1_eq_explicit`, variational gradient
   `varGradAt_kgwTruncHam1`, reality `isRealSymplecticGrad_varGradAt_kgwTruncHam1`, Poisson
   commutation `{H̃_{(1)}, h} = 0`, and first-order Birkhoff Hamilton equations
   `IsFirstOrderKGWHamiltonEq`, together with the repaired conjugate equation `firstOrder_conj_eq`
   and a concrete three-dimensional Hermite ground-state witness
   `counterexample_printed_conj_sign_space3`.
2. **Gauge removal and slow-time reduction to `IsSWSystem`**: exact equivalence
   `isFirstOrderKGWHamiltonEq_iff_fastSW` under `ψ(τ) = e^{-i τ} Ψ(τ)` and slow-time rescaling
   equivalence `isFirstOrderKGWHamiltonEq_iff_isSWSystem` under `T = ε τ` for `ε ≠ 0`.
3. **SW-to-SP radiative decomposition and causal retarded wave inverse on `Space3`**: canonical
   Poisson inverse `spPoissonPotential`, rescaled wave operator `rescaledWaveBox`, exact radiative
   splitting `isSWSystem_iff_radiativeDecomp` (verified automatically on standing waves and finite
   sums of compactly supported modes), causal Duhamel spherical-mean wave inverse
   `retardedWaveBoxInv` solving `□_ε (□_ε⁻¹ g) = g` with homogeneous initial data at `T = 0`,
   nonlocal effective Schrödinger substitution, and exact vanishing of the radiative correction on
   standing waves.

## Main declarations

- `Papers.«arxiv-2504.20576».kgwTruncHam1`, `Papers.«arxiv-2504.20576».kgwTruncHam1_eq_explicit`,
  `Papers.«arxiv-2504.20576».varGradAt_kgwTruncHam1`,
  `Papers.«arxiv-2504.20576».isRealSymplecticGrad_varGradAt_kgwTruncHam1`
- `Papers.«arxiv-2504.20576».IsFirstOrderKGWHamiltonEq`,
  `Papers.«arxiv-2504.20576».firstOrder_conj_eq`,
  `Papers.«arxiv-2504.20576».counterexample_printed_conj_sign_space3`
- `Papers.«arxiv-2504.20576».fastGaugePsi`, `Papers.«arxiv-2504.20576».slowGaugePsi`,
  `Papers.«arxiv-2504.20576».isFirstOrderKGWHamiltonEq_iff_fastSW`,
  `Papers.«arxiv-2504.20576».isFirstOrderKGWHamiltonEq_iff_isSWSystem`
- `Papers.«arxiv-2504.20576».spPoissonPotential`,
  `Papers.«arxiv-2504.20576».laplacian_spPoissonPotential`,
  `Papers.«arxiv-2504.20576».rescaledWaveBox`,
  `Papers.«arxiv-2504.20576».isSWSystem_iff_radiativeDecomp`,
  `Papers.«arxiv-2504.20576».retardedWaveBoxInv`,
  `Papers.«arxiv-2504.20576».rescaledWaveBox_retardedWaveBoxInv`,
  `Papers.«arxiv-2504.20576».standingWave_radiative_correction_eq_zero`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.20576v2`):
- Subsection 3.1 (`\label{sec:firstHamEq}`, `\label{sec:SWtoSP}`,
  `\eqref{eq:KGW_firstOrdHamEquas}`, `\eqref{eq:SWvarphi}`, lines 484--541): first-order truncated
  normal form Hamiltonian, Birkhoff Hamilton equations, gauge removal and slow-time SW reduction,
  Poisson potential decomposition, causal retarded wave inverse, and vanishing on standing waves.

## Formalization notes

In `arXiv:2504.20576v2`, Subsection 3.1 (`main.tex`, line 497), the rightmost expanded expression
in the conjugate Hamilton equation `i ∂_τ ψ* = -δH̃_{(1)}/δψ = ψ* + ε [-(1/2) Δψ* + ϕ ψ*]` omits
the overall minus sign from `-δH̃_{(1)}/δψ`: taking the complex conjugate of
`i ∂_τ ψ = ψ + ε [-(1/2) Δψ + ϕ ψ]` yields `i ∂_τ ψ* = -(ψ* + ε [-(1/2) Δψ* + ϕ ψ*])`. See
`Papers.«arxiv-2504.20576».firstOrder_conj_eq` and the unit-normalized `Space3` Hermite
ground-state witness `Papers.«arxiv-2504.20576».counterexample_printed_conj_sign_space3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_20576

open MeasureTheory Filter
open scoped SchwartzMap LineDeriv Laplacian Topology

private lemma hasDerivAt_const_mul_arg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (a : ℝ) (hf : ∀ t, DifferentiableAt ℝ f t) (s : ℝ) :
    HasDerivAt (fun r ↦ f (a * r)) (a • deriv f (a * s)) s := by
  have hlin : HasDerivAt (fun r : ℝ ↦ a * r) a s := by simpa using (hasDerivAt_id' s).const_mul a
  simpa only [Function.comp_def] using (hf (a * s)).hasDerivAt.scomp s hlin

private lemma deriv2_const_mul_arg {f : ℝ → ℝ} (a : ℝ)
    (hf1 : ∀ t, DifferentiableAt ℝ f t) (hf2 : ∀ t, DifferentiableAt ℝ (deriv f) t) (s : ℝ) :
    DifferentiableAt ℝ (fun r ↦ f (a * r)) s ∧
      DifferentiableAt ℝ (fun r ↦ deriv (fun q ↦ f (a * q)) r) s ∧
      deriv (fun r ↦ deriv (fun q ↦ f (a * q)) r) s = a ^ 2 * deriv (deriv f) (a * s) := by
  have hd1 : ∀ r, HasDerivAt (fun q ↦ f (a * q)) (a * deriv f (a * r)) r := fun r ↦ by
    simpa only [smul_eq_mul] using hasDerivAt_const_mul_arg a hf1 r
  have hfun : (fun r ↦ deriv (fun q ↦ f (a * q)) r) = fun r ↦ a * deriv f (a * r) :=
    funext fun r ↦ (hd1 r).deriv
  have hd2 : HasDerivAt (fun r ↦ deriv (fun q ↦ f (a * q)) r)
      (a ^ 2 * deriv (deriv f) (a * s)) s := by
    rw [hfun]
    have hc := (hasDerivAt_const_mul_arg a hf2 s).const_mul a
    simpa only [smul_eq_mul, sq, mul_assoc] using hc
  exact ⟨(hd1 s).differentiableAt, hd2.differentiableAt, hd2.deriv⟩

/-! ### 1. First-Order Truncated Normal Form Hamiltonian and Hamilton Equations -/

section FirstOrderHamiltonEq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- First-order truncated Birkhoff normal-form Hamiltonian `\widetilde{H}_{(1)} := H_0 + ε Z_1` on
`BirkhoffPhaseSpace E`. -/
def kgwTruncHam1 (ε : ℝ) : BirkhoffPhaseSpace E → ℂ :=
  truncNormalForm kgwH kgwK 1 (fun _ ↦ kgwZ1) ε

theorem kgwTruncHam1_def (ε : ℝ) :
    kgwTruncHam1 (E := E) ε = truncNormalForm kgwH kgwK 1 (fun _ ↦ kgwZ1) ε := by rfl

@[simp, grind =]
theorem kgwTruncHam1_apply (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    kgwTruncHam1 ε w = kgwH0 w + (ε : ℂ) * kgwZ1 w := by
  simp [kgwTruncHam1_def, truncNormalForm_apply, kgwH0_def]

/-- At `ε = 0`, `kgwTruncHam1 0` reduces to the unperturbed Hamiltonian `kgwH0`. -/
theorem kgwTruncHam1_zero (w : BirkhoffPhaseSpace E) : kgwTruncHam1 0 w = kgwH0 w := by
  simp

/-- Explicit integral formula for `kgwTruncHam1 ε`:
`H̃_{(1)} = (∫ |ψ|² + (1/2) ∫ p_ϕ²) + ε ((1/2) ∫ |∇ϕ|² + (1/2) ∫ |∇ψ|² + ∫ ϕ |ψ|²)`. -/
theorem kgwTruncHam1_eq_explicit (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    kgwTruncHam1 ε w =
      ((∫ x, w.1 x * star (w.1 x)) +
        (1 / 2 : ℂ) * ∫ x, (w.2.2 x : ℂ) * (w.2.2 x : ℂ)) +
      (ε : ℂ) *
        ((1 / 2 : ℂ) * (∫ x, gradDot (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1) x) +
          (1 / 2 : ℂ) * (∫ x, gradDot w.1 (conjSchwartz w.1) x) +
          ∫ x, (w.2.1 x : ℂ) * (w.1 x * star (w.1 x))) := by
  rw [kgwTruncHam1_apply, kgwH0_def, kgwH_def, kgwK_def, kgwZ1_eq_explicit]

/-- Pointwise Schwartz variational gradient of `kgwTruncHam1 ε` on `BirkhoffPhaseSpace E`. -/
theorem hasVarGradAt_kgwTruncHam1 (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    HasVarGradAt (kgwTruncHam1 ε)
      ⟨conjSchwartz w.1 + (ε : ℂ) • (-(1 / 2 : ℂ) • Δ (conjSchwartz w.1) +
          schwartzMul (ofRealSchwartz w.2.1) (conjSchwartz w.1)),
       w.1 + (ε : ℂ) • (-(1 / 2 : ℂ) • Δ w.1 +
          schwartzMul (ofRealSchwartz w.2.1) w.1),
       (ε : ℂ) • (-Δ (ofRealSchwartz w.2.1) + schwartzMul w.1 (conjSchwartz w.1)),
       ofRealSchwartz w.2.2⟩ w := by
  refine (((hasVarGradAt_kgwH0 w).add
    ((hasVarGradAt_kgwZ1 w).const_mul (ε : ℂ))).congr fun u ↦
      (kgwTruncHam1_apply ε u).symm).congr_grad ?_
  ext1 <;> simp

/-- Global Schwartz variational differentiability of `kgwTruncHam1 ε`. -/
theorem hasVarGrad_kgwTruncHam1 (ε : ℝ) : HasVarGrad (kgwTruncHam1 (E := E) ε) :=
  HasVarGrad.of_forall (hasVarGradAt_kgwTruncHam1 ε)

@[simp]
theorem varGradAt_kgwTruncHam1 (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    varGradAt (kgwTruncHam1 ε) w =
      ⟨conjSchwartz w.1 + (ε : ℂ) • (-(1 / 2 : ℂ) • Δ (conjSchwartz w.1) +
          schwartzMul (ofRealSchwartz w.2.1) (conjSchwartz w.1)),
       w.1 + (ε : ℂ) • (-(1 / 2 : ℂ) • Δ w.1 +
          schwartzMul (ofRealSchwartz w.2.1) w.1),
       (ε : ℂ) • (-Δ (ofRealSchwartz w.2.1) + schwartzMul w.1 (conjSchwartz w.1)),
       ofRealSchwartz w.2.2⟩ :=
  (hasVarGradAt_kgwTruncHam1 ε w).varGradAt_eq

/-- Explicit formula `δH̃_{(1)}/δψ* = ψ + ε (-(1/2) Δψ + ϕ ψ)`. -/
theorem varGradAt_kgwTruncHam1_dPsiConj (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    (varGradAt (kgwTruncHam1 ε) w).dPsiConj =
      w.1 + (ε : ℂ) • (-(1 / 2 : ℂ) • Δ w.1 + schwartzMul (ofRealSchwartz w.2.1) w.1) := by
  simp

/-- Explicit formula `δH̃_{(1)}/δψ = ψ* + ε (-(1/2) Δψ* + ϕ ψ*)`. -/
theorem varGradAt_kgwTruncHam1_dPsi (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    (varGradAt (kgwTruncHam1 ε) w).dPsi =
      conjSchwartz w.1 + (ε : ℂ) • (-(1 / 2 : ℂ) • Δ (conjSchwartz w.1) +
        schwartzMul (ofRealSchwartz w.2.1) (conjSchwartz w.1)) := by
  simp

/-- Explicit formula `δH̃_{(1)}/δp_ϕ = p_ϕ`. -/
theorem varGradAt_kgwTruncHam1_dPPhi (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    (varGradAt (kgwTruncHam1 ε) w).dPPhi = ofRealSchwartz w.2.2 := by
  simp

/-- Explicit formula `-δH̃_{(1)}/δϕ = ε (Δϕ - ψ ψ*)`. -/
theorem neg_varGradAt_kgwTruncHam1_dPhi (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    -(varGradAt (kgwTruncHam1 ε) w).dPhi =
      (ε : ℂ) • (Δ (ofRealSchwartz w.2.1) - schwartzMul w.1 (conjSchwartz w.1)) := by
  ext x; simp [sub_eq_add_neg]; ring

/-- Reality of the variational gradient of `kgwTruncHam1 ε` on `BirkhoffPhaseSpace E`. -/
theorem isRealSymplecticGrad_varGradAt_kgwTruncHam1 (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    IsRealSymplecticGrad (varGradAt (kgwTruncHam1 ε) w) := by
  have hZ := isRealSymplecticGrad_varGradAt_kgwZ1 w
  rw [varGradAt_kgwZ1, isRealSymplecticGrad_def] at hZ
  rcases hZ with ⟨hZpsi, hZphi, _⟩
  rw [varGradAt_kgwTruncHam1, isRealSymplecticGrad_def]
  refine ⟨?_, ?_, fun _ ↦ by simp⟩
  · rw [conjSchwartz_add, conjSchwartz_conjSchwartz, conjSchwartz_smul, Complex.star_def,
      Complex.conj_ofReal]
    exact congrArg (w.1 + (ε : ℂ) • ·) hZpsi
  · intro x
    simp only [smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      hZphi x, mul_zero, zero_mul, add_zero]

/-- Exact Poisson commutation `{H̃_{(1)}, h} = 0` between the first-order truncated normal form
Hamiltonian and the harmonic-oscillator action `kgwH`. -/
@[simp]
theorem fieldPoissonBracket_kgwTruncHam1_kgwH (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket (kgwTruncHam1 ε) kgwH w = 0 := by
  have hfn : kgwTruncHam1 (E := E) ε = kgwH0 + (ε : ℂ) • kgwZ1 :=
    funext fun u ↦ kgwTruncHam1_apply ε u
  have hH0 : kgwH0 (E := E) = kgwH + kgwK := funext kgwH0_def
  rw [hfn, fieldPoissonBracket_add_left kgwH hasVarGrad_kgwH0 (hasVarGrad_kgwZ1.smul _) w,
    hH0, fieldPoissonBracket_add_left kgwH hasVarGrad_kgwH hasVarGrad_kgwK w,
    fieldPoissonBracket_self, fieldPoissonBracket_kgwK_kgwH,
    fieldPoissonBracket_smul_left _ kgwH hasVarGrad_kgwZ1 w, fieldPoissonBracket_kgwZ1_kgwH]
  simp

/-- First-order Birkhoff Hamilton equations associated with `kgwTruncHam1 ε`:
`i ∂_τ ψ = δH̃_{(1)}/δψ*`, `∂_τ ϕ = Re(δH̃_{(1)}/δp_ϕ)`, and `∂_τ p_ϕ = -Re(δH̃_{(1)}/δϕ)`. -/
def IsFirstOrderKGWHamiltonEq (ε : ℝ) (w : ℝ → BirkhoffPhaseSpace E) : Prop :=
  (∀ τ x, DifferentiableAt ℝ (fun s ↦ (w s).1 x) τ ∧
      DifferentiableAt ℝ (fun s ↦ (w s).2.1 x) τ ∧
      DifferentiableAt ℝ (fun s ↦ (w s).2.2 x) τ) ∧
    (∀ τ x, Complex.I * deriv (fun s ↦ (w s).1 x) τ =
      (varGradAt (kgwTruncHam1 ε) (w τ)).dPsiConj x) ∧
    (∀ τ x, deriv (fun s ↦ (w s).2.1 x) τ =
      ((varGradAt (kgwTruncHam1 ε) (w τ)).dPPhi x).re) ∧
    (∀ τ x, deriv (fun s ↦ (w s).2.2 x) τ =
      -((varGradAt (kgwTruncHam1 ε) (w τ)).dPhi x).re)

theorem isFirstOrderKGWHamiltonEq_def (ε : ℝ) (w : ℝ → BirkhoffPhaseSpace E) :
    IsFirstOrderKGWHamiltonEq ε w ↔
      (∀ τ x, DifferentiableAt ℝ (fun s ↦ (w s).1 x) τ ∧
          DifferentiableAt ℝ (fun s ↦ (w s).2.1 x) τ ∧
          DifferentiableAt ℝ (fun s ↦ (w s).2.2 x) τ) ∧
        (∀ τ x, Complex.I * deriv (fun s ↦ (w s).1 x) τ =
          (varGradAt (kgwTruncHam1 ε) (w τ)).dPsiConj x) ∧
        (∀ τ x, deriv (fun s ↦ (w s).2.1 x) τ =
          ((varGradAt (kgwTruncHam1 ε) (w τ)).dPPhi x).re) ∧
        (∀ τ x, deriv (fun s ↦ (w s).2.2 x) τ =
          -((varGradAt (kgwTruncHam1 ε) (w τ)).dPhi x).re) := by rfl

/-- Explicit PDE characterization of `IsFirstOrderKGWHamiltonEq ε w` with expanded variational
derivatives `ψ + ε (-(1/2) Δψ + ϕ ψ)`, `p_ϕ`, and `ε (Δϕ - ‖ψ‖²)`. -/
theorem isFirstOrderKGWHamiltonEq_iff_explicit (ε : ℝ) (w : ℝ → BirkhoffPhaseSpace E) :
    IsFirstOrderKGWHamiltonEq ε w ↔
      (∀ τ x, DifferentiableAt ℝ (fun s ↦ (w s).1 x) τ ∧
          DifferentiableAt ℝ (fun s ↦ (w s).2.1 x) τ ∧
          DifferentiableAt ℝ (fun s ↦ (w s).2.2 x) τ) ∧
        (∀ τ x, Complex.I * deriv (fun s ↦ (w s).1 x) τ =
          (w τ).1 x + (ε : ℂ) * (-(1 / 2 : ℂ) * Δ ((w τ).1 : E → ℂ) x +
            ((w τ).2.1 x : ℂ) * (w τ).1 x)) ∧
        (∀ τ x, deriv (fun s ↦ (w s).2.1 x) τ = (w τ).2.2 x) ∧
        (∀ τ x, deriv (fun s ↦ (w s).2.2 x) τ =
          ε * (Δ ((w τ).2.1 : E → ℝ) x - ‖(w τ).1 x‖ ^ 2)) := by
  rw [isFirstOrderKGWHamiltonEq_def]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ ?_)
  · refine forall₂_congr fun τ x ↦ ?_
    rw [varGradAt_kgwTruncHam1_dPsiConj]
    simp only [add_apply, smul_apply, schwartzMul_apply, ofRealSchwartz_apply,
      SchwartzMap.laplacian_apply, smul_eq_mul]
  · refine forall₂_congr fun τ x ↦ ?_
    rw [varGradAt_kgwTruncHam1_dPPhi, ofRealSchwartz_apply, Complex.ofReal_re]
  · refine forall₂_congr fun τ x ↦ ?_
    have hneg := congrArg (fun f : 𝓢(E, ℂ) ↦ (f x).re) (neg_varGradAt_kgwTruncHam1_dPhi ε (w τ))
    simp only [neg_apply, Complex.neg_re] at hneg
    rw [hneg]
    have hlap : Δ (ofRealSchwartz (w τ).2.1) x = ((Δ ((w τ).2.1 : E → ℝ) x : ℝ) : ℂ) := by
      rw [← ofRealSchwartz_laplacian, ofRealSchwartz_apply, SchwartzMap.laplacian_apply]
    have hnorm : (w τ).1 x * star ((w τ).1 x) = ((‖(w τ).1 x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj']; norm_cast
    simp only [smul_apply, sub_apply, schwartzMul_apply, conjSchwartz_apply, hlap, hnorm,
      smul_eq_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- For every initial state `w₀`, the unperturbed flow `τ ↦ flowH0 τ w₀` solves
`IsFirstOrderKGWHamiltonEq 0`. -/
theorem isFirstOrderKGWHamiltonEq_zero_flowH0 (w₀ : BirkhoffPhaseSpace E) :
    IsFirstOrderKGWHamiltonEq 0 (fun τ ↦ flowH0 τ w₀) := by
  rw [isFirstOrderKGWHamiltonEq_iff_explicit]
  refine ⟨fun τ x ↦ ⟨(hasDerivAt_flowH0_psi w₀ τ x).differentiableAt,
      (hasDerivAt_flowH0_phi w₀ τ x).differentiableAt,
      (hasDerivAt_flowH0_pPhi w₀ τ x).differentiableAt⟩,
    fun τ x ↦ ?_, fun τ x ↦ (hasDerivAt_flowH0_phi w₀ τ x).deriv,
    fun τ x ↦ by rw [(hasDerivAt_flowH0_pPhi w₀ τ x).deriv, zero_mul]⟩
  rw [(hasDerivAt_flowH0_psi w₀ τ x).deriv]
  simp [← mul_assoc]

/-- Repaired conjugate first-order Hamilton equation: along any solution `w` of
`IsFirstOrderKGWHamiltonEq ε w`, complex conjugation of `i ∂_τ ψ = δH̃_{(1)}/δψ*` gives
`i ∂_τ ψ* = -δH̃_{(1)}/δψ = -(ψ* + ε (-(1/2) Δψ* + ϕ ψ*))`, with an overall minus sign. -/
theorem firstOrder_conj_eq {ε : ℝ} {w : ℝ → BirkhoffPhaseSpace E}
    (hw : IsFirstOrderKGWHamiltonEq ε w) (τ : ℝ) (x : E) :
    DifferentiableAt ℝ (fun s ↦ star ((w s).1 x)) τ ∧
      Complex.I * deriv (fun s ↦ star ((w s).1 x)) τ =
        -(varGradAt (kgwTruncHam1 ε) (w τ)).dPsi x ∧
      -(varGradAt (kgwTruncHam1 ε) (w τ)).dPsi x =
        -(star ((w τ).1 x) + (ε : ℂ) * (-(1 / 2 : ℂ) * Δ (conjSchwartz (w τ).1) x +
          ((w τ).2.1 x : ℂ) * star ((w τ).1 x))) := by
  rcases hw with ⟨hdiff, hdψ, _, _⟩
  have hstar_fn : (fun s ↦ star ((w s).1 x)) =
      fun s ↦ Complex.conjCLE.toContinuousLinearMap ((w s).1 x) := rfl
  have hd_conj : HasDerivAt (fun s ↦ star ((w s).1 x))
      (star (deriv (fun s ↦ (w s).1 x) τ)) τ := by
    rw [hstar_fn]
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ
      ((hdiff τ x).1.hasDerivAt)
  have hreal :=
    ((isRealSymplecticGrad_def _).mp (isRealSymplecticGrad_varGradAt_kgwTruncHam1 ε (w τ))).1
  refine ⟨hd_conj.differentiableAt, ?_, ?_⟩
  · rw [hd_conj.deriv]
    have hconj_eq := congrArg star (hdψ τ x)
    rw [star_mul', Complex.star_def, Complex.conj_I, ← Complex.star_def, hreal,
      conjSchwartz_apply, star_star] at hconj_eq
    linear_combination -hconj_eq
  · rw [varGradAt_kgwTruncHam1_dPsi]
    simp only [add_apply, smul_apply, schwartzMul_apply, ofRealSchwartz_apply,
      conjSchwartz_apply, smul_eq_mul]

/-- Unit-normalized three-dimensional Hermite ground-state counterexample demonstrating that
omitting the overall minus sign in `-δH̃_{(1)}/δψ` fails at `ε = 0` and `x = 0` both for the static
variational identity and along the exact unperturbed flow `τ ↦ flowH0 τ w₀`. -/
theorem counterexample_printed_conj_sign_space3 :
    let w₀ : BirkhoffPhaseSpace Space3 := (ofRealSchwartz hermiteGroundState3, 0, 0)
    let w : ℝ → BirkhoffPhaseSpace Space3 := fun τ ↦ flowH0 τ w₀
    kgwH w₀ = 1 ∧
      (∫ x : Space3, ‖w₀.1 x‖ ^ 2) = 1 ∧
      IsFirstOrderKGWHamiltonEq 0 w ∧
      -(varGradAt (kgwTruncHam1 0) w₀).dPsi 0 ≠
        star (w₀.1 0) + (0 : ℂ) *
          (-(1 / 2 : ℂ) * Δ (conjSchwartz w₀.1) 0 + (w₀.2.1 0 : ℂ) * star (w₀.1 0)) ∧
      Complex.I * deriv (fun s ↦ star ((w s).1 0)) 0 = -(hermiteGroundState3 0 : ℂ) ∧
      Complex.I * deriv (fun s ↦ star ((w s).1 0)) 0 ≠ (hermiteGroundState3 0 : ℂ) ∧
      Complex.I * deriv (fun s ↦ star ((w s).1 0)) 0 ≠
        star ((w 0).1 0) + (0 : ℂ) *
          (-(1 / 2 : ℂ) * Δ (conjSchwartz (w 0).1) 0 + ((w 0).2.1 0 : ℂ) * star ((w 0).1 0)) := by
  intro w₀ w
  have hnorm_pt : ∀ x : Space3, ‖w₀.1 x‖ ^ 2 = (hermiteGroundState3 x) ^ 2 := fun x ↦ by
    simp [w₀, Real.norm_eq_abs, sq_abs]
  have hint1 : (∫ x : Space3, ‖w₀.1 x‖ ^ 2) = 1 := by
    simp_rw [hnorm_pt]; exact integral_hermiteGroundState3_sq
  have hof : (∫ x : Space3, ((‖w₀.1 x‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ x : Space3, ‖w₀.1 x‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
  have hkgwH : kgwH w₀ = 1 := by
    rw [kgwH_eq_integral_norm_sq, hof, hint1, Complex.ofReal_one]
  have hw_eq : IsFirstOrderKGWHamiltonEq 0 w := isFirstOrderKGWHamiltonEq_zero_flowH0 w₀
  have hpos : (hermiteGroundState3 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hermiteGroundState3_zero_pos.ne'
  have hneg_ne : -(hermiteGroundState3 0 : ℂ) ≠ (hermiteGroundState3 0 : ℂ) := fun h ↦
    hpos (by linear_combination -h / 2)
  have hdPsi0 : -(varGradAt (kgwTruncHam1 0) w₀).dPsi 0 = -(hermiteGroundState3 0 : ℂ) := by
    simp [w₀]
  have hrhs0 : star (w₀.1 0) + (0 : ℂ) *
      (-(1 / 2 : ℂ) * Δ (conjSchwartz w₀.1) 0 + (w₀.2.1 0 : ℂ) * star (w₀.1 0)) =
      (hermiteGroundState3 0 : ℂ) := by
    simp [w₀]
  have hconj0 : Complex.I * deriv (fun s ↦ star ((w s).1 0)) 0 =
      -(hermiteGroundState3 0 : ℂ) := by
    rw [(firstOrder_conj_eq hw_eq 0 0).2.1, show w 0 = w₀ from flowH0_zero w₀, hdPsi0]
  refine ⟨hkgwH, hint1, hw_eq, ?_, hconj0, ?_, ?_⟩
  · rw [hdPsi0, hrhs0]; exact hneg_ne
  · rw [hconj0]; exact hneg_ne
  · rw [hconj0, show w 0 = w₀ from flowH0_zero w₀, hrhs0]; exact hneg_ne

end FirstOrderHamiltonEq

/-! ### 2. Gauge Removal and Slow-Time Reduction to `IsSWSystem` -/

section GaugeDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fast-time gauge-transformed wavefunction `Ψ_fast(τ) := e^{i τ} • ψ(τ)` removing the rest-mass
oscillation `ψ(τ) = e^{-i τ} • Ψ_fast(τ)`. -/
def fastGaugePsi (w : ℝ → BirkhoffPhaseSpace E) (τ : ℝ) : 𝓢(E, ℂ) :=
  Complex.exp (Complex.I * (τ : ℂ)) • (w τ).1

theorem fastGaugePsi_def (w : ℝ → BirkhoffPhaseSpace E) (τ : ℝ) :
    fastGaugePsi w τ = Complex.exp (Complex.I * (τ : ℂ)) • (w τ).1 := by rfl

@[simp, grind =]
theorem fastGaugePsi_apply (w : ℝ → BirkhoffPhaseSpace E) (τ : ℝ) (x : E) :
    fastGaugePsi w τ x = Complex.exp (Complex.I * (τ : ℂ)) * (w τ).1 x := by rfl

/-- Exact gauge inversion `(w τ).1 = e^{-i τ} • fastGaugePsi w τ`. -/
theorem exp_neg_smul_fastGaugePsi (w : ℝ → BirkhoffPhaseSpace E) (τ : ℝ) :
    Complex.exp (-Complex.I * (τ : ℂ)) • fastGaugePsi w τ = (w τ).1 := by
  ext x
  simp only [fastGaugePsi_apply, smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  have h0 : -Complex.I * (τ : ℂ) + Complex.I * (τ : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero, one_mul]

/-- Slow-time rescaled wavefunction `Ψ(T) := e^{i (T / ε)} • ψ(T / ε)` under `T = ε τ`. -/
def slowGaugePsi (ε : ℝ) (w : ℝ → BirkhoffPhaseSpace E) (T : ℝ) : 𝓢(E, ℂ) :=
  Complex.exp (Complex.I * ((T / ε : ℝ) : ℂ)) • (w (T / ε)).1

theorem slowGaugePsi_def (ε : ℝ) (w : ℝ → BirkhoffPhaseSpace E) (T : ℝ) :
    slowGaugePsi ε w T = Complex.exp (Complex.I * ((T / ε : ℝ) : ℂ)) • (w (T / ε)).1 := by rfl

@[simp, grind =]
theorem slowGaugePsi_apply (ε : ℝ) (w : ℝ → BirkhoffPhaseSpace E) (T : ℝ) (x : E) :
    slowGaugePsi ε w T x = Complex.exp (Complex.I * ((T / ε : ℝ) : ℂ)) * (w (T / ε)).1 x := by
  rfl

end GaugeDefs

section GaugeAndSlowTime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma hasDerivAt_exp_mul_I (c τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((c : ℂ) * Complex.I * (s : ℂ)))
      ((c : ℂ) * Complex.I * Complex.exp ((c : ℂ) * Complex.I * (τ : ℂ))) τ := by
  have harg : HasDerivAt (fun s : ℝ ↦ (c : ℂ) * Complex.I * (s : ℂ))
      ((c : ℂ) * Complex.I) τ := by
    simpa using ((hasDerivAt_id' τ).ofReal_comp).const_mul ((c : ℂ) * Complex.I)
  exact (((Complex.hasDerivAt_exp _).comp τ harg).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

/-- Equivalence between `IsFirstOrderKGWHamiltonEq ε w` and the gauge-reduced fast-time
Schrödinger--Wave system `i ∂_τ Ψ_fast = ε (-(1/2) ΔΨ_fast + ϕ Ψ_fast)`,
`∂_τ² ϕ = ε (Δϕ - ‖Ψ_fast‖²)` with `p_ϕ = ∂_τ ϕ`, under `ψ(τ) = e^{-i τ} • Ψ_fast(τ)`. -/
theorem isFirstOrderKGWHamiltonEq_iff_fastSW (ε : ℝ) (w : ℝ → BirkhoffPhaseSpace E)
    (Ψ_fast : ℝ → 𝓢(E, ℂ))
    (hΨ : ∀ τ, (w τ).1 = Complex.exp (-Complex.I * (τ : ℂ)) • Ψ_fast τ) :
    IsFirstOrderKGWHamiltonEq ε w ↔
      (∀ τ x, DifferentiableAt ℝ (fun s ↦ Ψ_fast s x) τ) ∧
        (∀ τ x, DifferentiableAt ℝ (fun s ↦ (w s).2.1 x) τ ∧
          DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ (w r).2.1 x) s) τ) ∧
        (∀ τ x, (w τ).2.2 x = deriv (fun s ↦ (w s).2.1 x) τ) ∧
        (∀ τ x, Complex.I * deriv (fun s ↦ Ψ_fast s x) τ =
          (ε : ℂ) * (-(1 / 2 : ℂ) * Δ (Ψ_fast τ : E → ℂ) x +
            ((w τ).2.1 x : ℂ) * Ψ_fast τ x)) ∧
        (∀ τ x, deriv (fun s ↦ deriv (fun r ↦ (w r).2.1 x) s) τ =
          ε * (Δ ((w τ).2.1 : E → ℝ) x - ‖Ψ_fast τ x‖ ^ 2)) := by
  have hΨ_inv : ∀ s x, Ψ_fast s x = Complex.exp (Complex.I * (s : ℂ)) * (w s).1 x := fun s x ↦ by
    rw [hΨ s, smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    have h0 : Complex.I * (s : ℂ) + -Complex.I * (s : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  have hnorm_eq : ∀ τ x, ‖(w τ).1 x‖ ^ 2 = ‖Ψ_fast τ x‖ ^ 2 := fun τ x ↦ by
    rw [hΨ τ, smul_apply, smul_eq_mul, norm_mul,
      show -Complex.I * (τ : ℂ) = ((-τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hexp_pos : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (τ : ℂ))) τ := fun τ ↦ by
    simpa using hasDerivAt_exp_mul_I 1 τ
  have hexp_neg : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)))
      (-Complex.I * Complex.exp (-Complex.I * (τ : ℂ))) τ := fun τ ↦ by
    simpa using hasDerivAt_exp_mul_I (-1) τ
  have hlap_smul : ∀ τ x, Δ ((w τ).1 : E → ℂ) x =
      Complex.exp (-Complex.I * (τ : ℂ)) * Δ (Ψ_fast τ : E → ℂ) x := fun τ x ↦ by
    have hcd : ContDiff ℝ 2 (Ψ_fast τ : E → ℂ) := ((Ψ_fast τ).smooth ⊤).of_le (by simp)
    have hfn : ((w τ).1 : E → ℂ) = Complex.exp (-Complex.I * (τ : ℂ)) • (Ψ_fast τ : E → ℂ) := by
      rw [hΨ τ]; rfl
    rw [hfn, InnerProductSpace.laplacian_smul _ hcd.contDiffAt, smul_eq_mul]
  rw [isFirstOrderKGWHamiltonEq_iff_explicit]
  constructor
  · rintro ⟨hdiff, hdψ, hdϕ, hdpϕ⟩
    have hp_eq : ∀ τ x, (w τ).2.2 x = deriv (fun s ↦ (w s).2.1 x) τ := fun τ x ↦ (hdϕ τ x).symm
    have hp_fn : ∀ x, (fun s ↦ (w s).2.2 x) = fun s ↦ deriv (fun r ↦ (w r).2.1 x) s :=
      fun x ↦ funext fun s ↦ hp_eq s x
    have hdΨ : ∀ τ x, HasDerivAt (fun s ↦ Ψ_fast s x)
        (Complex.I * Ψ_fast τ x +
          Complex.exp (Complex.I * (τ : ℂ)) * deriv (fun s ↦ (w s).1 x) τ) τ := fun τ x ↦ by
      have hprod := (hexp_pos τ).mul ((hdiff τ x).1.hasDerivAt)
      refine (hprod.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by rw [Pi.mul_apply, hΨ_inv s x])).congr_deriv ?_
      rw [hΨ_inv τ x]; ring
    refine ⟨fun τ x ↦ (hdΨ τ x).differentiableAt,
      fun τ x ↦ ⟨(hdiff τ x).2.1, hp_fn x ▸ (hdiff τ x).2.2⟩, hp_eq, fun τ x ↦ ?_, fun τ x ↦ ?_⟩
    · rw [(hdΨ τ x).deriv]
      have h1 := hdψ τ x
      have he1 : Complex.exp (Complex.I * (τ : ℂ)) * Complex.exp (-Complex.I * (τ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have hw_val : (w τ).1 x = Complex.exp (-Complex.I * (τ : ℂ)) * Ψ_fast τ x := by
        rw [hΨ τ]; rfl
      rw [hlap_smul τ x, hw_val] at h1
      calc Complex.I * (Complex.I * Ψ_fast τ x +
            Complex.exp (Complex.I * (τ : ℂ)) * deriv (fun s ↦ (w s).1 x) τ)
          = -Ψ_fast τ x + Complex.exp (Complex.I * (τ : ℂ)) *
              (Complex.I * deriv (fun s ↦ (w s).1 x) τ) := by
              linear_combination (Ψ_fast τ x) * Complex.I_mul_I
        _ = -Ψ_fast τ x + (Complex.exp (Complex.I * (τ : ℂ)) *
              Complex.exp (-Complex.I * (τ : ℂ))) *
              (Ψ_fast τ x + (ε : ℂ) * (-(1 / 2 : ℂ) * Δ (Ψ_fast τ : E → ℂ) x +
                ((w τ).2.1 x : ℂ) * Ψ_fast τ x)) := by rw [h1]; ring
        _ = _ := by rw [he1]; ring
    · rw [← hp_fn x, hdpϕ τ x, hnorm_eq τ x]
  · rintro ⟨hdΨ_diff, hdϕ_diff, hp_eq, heqΨ, heqϕ⟩
    have hp_fn : ∀ x, (fun s ↦ (w s).2.2 x) = fun s ↦ deriv (fun r ↦ (w r).2.1 x) s :=
      fun x ↦ funext fun s ↦ hp_eq s x
    have hdψ : ∀ τ x, HasDerivAt (fun s ↦ (w s).1 x)
        (-Complex.I * (w τ).1 x +
          Complex.exp (-Complex.I * (τ : ℂ)) * deriv (fun s ↦ Ψ_fast s x) τ) τ := fun τ x ↦ by
      have hprod := (hexp_neg τ).mul ((hdΨ_diff τ x).hasDerivAt)
      refine (hprod.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by rw [Pi.mul_apply, hΨ s]; rfl)).congr_deriv ?_
      rw [hΨ τ, smul_apply, smul_eq_mul]; ring
    refine ⟨fun τ x ↦ ⟨(hdψ τ x).differentiableAt, (hdϕ_diff τ x).1, hp_fn x ▸ (hdϕ_diff τ x).2⟩,
      fun τ x ↦ ?_, fun τ x ↦ (hp_eq τ x).symm, fun τ x ↦ ?_⟩
    · rw [(hdψ τ x).deriv]
      have hw_val : (w τ).1 x = Complex.exp (-Complex.I * (τ : ℂ)) * Ψ_fast τ x := by
        rw [hΨ τ]; rfl
      rw [hlap_smul τ x]
      calc Complex.I * (-Complex.I * (w τ).1 x +
            Complex.exp (-Complex.I * (τ : ℂ)) * deriv (fun s ↦ Ψ_fast s x) τ)
          = (w τ).1 x + Complex.exp (-Complex.I * (τ : ℂ)) *
              (Complex.I * deriv (fun s ↦ Ψ_fast s x) τ) := by
              linear_combination -((w τ).1 x) * Complex.I_mul_I
        _ = _ := by rw [heqΨ τ x, hw_val]; ring
    · rw [hp_fn x, heqϕ τ x, hnorm_eq τ x]

/-- Slow-time equivalence (`T = ε τ`, `ε ≠ 0`) between `IsFirstOrderKGWHamiltonEq ε w` and the
Schrödinger--Wave PDE system `IsSWSystem ε` on `Ψ(T) = e^{i (T / ε)} • (w (T / ε)).1` and
`ϕ_slow(T) = (w (T / ε)).2.1`, paired with the canonical momentum relation `p_ϕ = ∂_τ ϕ`. -/
theorem isFirstOrderKGWHamiltonEq_iff_isSWSystem {ε : ℝ} (hε : ε ≠ 0)
    (w : ℝ → BirkhoffPhaseSpace E) :
    let Ψ : ℝ → 𝓢(E, ℂ) := fun T ↦ Complex.exp (Complex.I * ((T / ε : ℝ) : ℂ)) • (w (T / ε)).1
    let ϕ_slow : ℝ → 𝓢(E, ℝ) := fun T ↦ (w (T / ε)).2.1
    IsFirstOrderKGWHamiltonEq ε w ↔
      IsSWSystem ε (fun T x ↦ Ψ T x) (fun T x ↦ ϕ_slow T x) ∧
        ∀ τ x, (w τ).2.2 x = deriv (fun s ↦ (w s).2.1 x) τ := by
  intro Ψ ϕ_slow
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  rw [isFirstOrderKGWHamiltonEq_iff_fastSW ε w (fastGaugePsi w)
    (fun τ ↦ (exp_neg_smul_fastGaugePsi w τ).symm), isSWSystem_def]
  constructor
  · rintro ⟨hdΨ, hdϕ, hp_eq, heqΨ, heqϕ⟩
    have hΨ_fn : ∀ x, (fun s ↦ Ψ s x) = fun r ↦ fastGaugePsi w (ε⁻¹ * r) x := fun x ↦
      funext fun r ↦ by dsimp only [Ψ, fastGaugePsi_apply]; rw [div_eq_inv_mul]; rfl
    have hϕ_fn : ∀ x, (fun s ↦ ϕ_slow s x) = fun r ↦ (w (ε⁻¹ * r)).2.1 x := fun x ↦
      funext fun r ↦ by dsimp only [ϕ_slow]; rw [div_eq_inv_mul]
    have hdΨ_slow : ∀ T x, HasDerivAt (fun s ↦ Ψ s x)
        (ε⁻¹ • deriv (fun τ ↦ fastGaugePsi w τ x) (T / ε)) T := fun T x ↦ by
      rw [hΨ_fn x, div_eq_inv_mul]
      exact hasDerivAt_const_mul_arg ε⁻¹ (fun τ ↦ hdΨ τ x) T
    have hdϕ_slow : ∀ T x,
        DifferentiableAt ℝ (fun s ↦ ϕ_slow s x) T ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ ϕ_slow r x) s) T ∧
        deriv (fun s ↦ deriv (fun r ↦ ϕ_slow r x) s) T =
          (ε⁻¹) ^ 2 * deriv (deriv (fun τ ↦ (w τ).2.1 x)) (T / ε) := fun T x ↦ by
      rw [hϕ_fn x, div_eq_inv_mul]
      exact deriv2_const_mul_arg ε⁻¹ (fun τ ↦ (hdϕ τ x).1) (fun τ ↦ (hdϕ τ x).2) T
    refine ⟨⟨fun T ↦ ⟨((Ψ T).smooth ⊤).of_le (by simp), ((ϕ_slow T).smooth ⊤).of_le (by simp)⟩,
      fun T x ↦ (hdΨ_slow T x).differentiableAt,
      fun T x ↦ ⟨(hdϕ_slow T x).1, (hdϕ_slow T x).2.1⟩,
      fun T x ↦ ?_, fun T x ↦ ?_⟩, hp_eq⟩
    · rw [(hdΨ_slow T x).deriv, Complex.real_smul]
      have hmul : Complex.I * (((ε⁻¹ : ℝ) : ℂ) * deriv (fun τ ↦ fastGaugePsi w τ x) (T / ε)) =
          (ε : ℂ)⁻¹ * (Complex.I * deriv (fun τ ↦ fastGaugePsi w τ x) (T / ε)) := by
        push_cast; ring
      rw [hmul, heqΨ (T / ε) x, inv_mul_cancel_left₀ hεC]; rfl
    · rw [(hdϕ_slow T x).2.2, heqϕ (T / ε) x]
      change ε * ((ε⁻¹) ^ 2 * (ε * (Δ (ϕ_slow T : E → ℝ) x - ‖Ψ T x‖ ^ 2))) = _
      field_simp [hε]
  · rintro ⟨⟨_, hdΨ_slow, hdϕ_slow, heqΨ_slow, heqϕ_slow⟩, hp_eq⟩
    have hback_Ψ : ∀ x, (fun s ↦ fastGaugePsi w s x) = fun s ↦ Ψ (ε * s) x :=
      fun x ↦ funext fun s ↦ by dsimp only [Ψ]; rw [mul_div_cancel_left₀ s hε]; rfl
    have hback_ϕ : ∀ x, (fun s ↦ (w s).2.1 x) = fun s ↦ ϕ_slow (ε * s) x :=
      fun x ↦ funext fun s ↦ by dsimp only [ϕ_slow]; rw [mul_div_cancel_left₀ s hε]
    have hdΨ : ∀ τ x, HasDerivAt (fun s ↦ fastGaugePsi w s x)
        (ε • deriv (fun T ↦ Ψ T x) (ε * τ)) τ := fun τ x ↦ by
      rw [hback_Ψ x]
      exact hasDerivAt_const_mul_arg ε (fun T ↦ hdΨ_slow T x) τ
    have hdϕ : ∀ τ x,
        DifferentiableAt ℝ (fun s ↦ (w s).2.1 x) τ ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ (w r).2.1 x) s) τ ∧
        deriv (fun s ↦ deriv (fun r ↦ (w r).2.1 x) s) τ =
          ε ^ 2 * deriv (deriv (fun T ↦ ϕ_slow T x)) (ε * τ) := fun τ x ↦ by
      rw [hback_ϕ x]
      exact deriv2_const_mul_arg ε (fun T ↦ (hdϕ_slow T x).1) (fun T ↦ (hdϕ_slow T x).2) τ
    refine ⟨fun τ x ↦ (hdΨ τ x).differentiableAt,
      fun τ x ↦ ⟨(hdϕ τ x).1, (hdϕ τ x).2.1⟩, hp_eq, fun τ x ↦ ?_, fun τ x ↦ ?_⟩
    · rw [(hdΨ τ x).deriv, Complex.real_smul,
        show Complex.I * ((ε : ℂ) * deriv (fun T ↦ Ψ T x) (ε * τ)) =
          (ε : ℂ) * (Complex.I * deriv (fun T ↦ Ψ T x) (ε * τ)) by ring,
        heqΨ_slow (ε * τ) x]
      have hΨeq : Ψ (ε * τ) = fastGaugePsi w τ := by
        dsimp only [Ψ]; rw [mul_div_cancel_left₀ τ hε]; rfl
      have hϕeq : ϕ_slow (ε * τ) = (w τ).2.1 := by
        dsimp only [ϕ_slow]; rw [mul_div_cancel_left₀ τ hε]
      rw [hΨeq, hϕeq]
    · rw [(hdϕ τ x).2.2,
        show ε ^ 2 * deriv (deriv (fun T ↦ ϕ_slow T x)) (ε * τ) =
          ε * (ε * deriv (fun s ↦ deriv (fun r ↦ ϕ_slow r x) s) (ε * τ)) by ring,
        heqϕ_slow (ε * τ) x]
      have hΨeq : Ψ (ε * τ) = fastGaugePsi w τ := by
        dsimp only [Ψ]; rw [mul_div_cancel_left₀ τ hε]; rfl
      have hϕeq : ϕ_slow (ε * τ) = (w τ).2.1 := by
        dsimp only [ϕ_slow]; rw [mul_div_cancel_left₀ τ hε]
      rw [hΨeq, hϕeq]

end GaugeAndSlowTime

/-! ### 3. SW-to-SP Radiative Decomposition and Retarded Wave Inverse on `Space3` -/

section SWtoSPRadiative

private lemma contDiff_norm_sq_complex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : WithTop ℕ∞} {f : X → ℂ} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun x ↦ ‖f x‖ ^ 2) := by
  have hfn : (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ (Complex.reCLM (f x)) ^ 2 + (Complex.imCLM (f x)) ^ 2 :=
    funext fun x ↦ by rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  rw [hfn]
  exact ((Complex.reCLM.contDiff.comp hf).pow 2).add ((Complex.imCLM.contDiff.comp hf).pow 2)

private lemma hasCompactSupport_norm_sq_complex {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ ‖f x‖ ^ 2) :=
  HasCompactSupport.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) hf (by simp)

/-- Canonical three-dimensional Poisson inverse potential `(Δ⁻¹ ‖Ψ‖²)(x)` vanishing at spatial
infinity on `Space3`, defined via `KineticTransport.newtonianPotential 3`. -/
def spPoissonPotential (Ψ : Space3 → ℂ) : Space3 → ℝ :=
  KineticTransport.newtonianPotential 3 (fun x ↦ ‖Ψ x‖ ^ 2)

theorem spPoissonPotential_def (Ψ : Space3 → ℂ) :
    spPoissonPotential Ψ = KineticTransport.newtonianPotential 3 (fun x ↦ ‖Ψ x‖ ^ 2) := by rfl

theorem spPoissonPotential_apply (Ψ : Space3 → ℂ) (x : Space3) :
    spPoissonPotential Ψ x = KineticTransport.newtonianPotential 3 (fun y ↦ ‖Ψ y‖ ^ 2) x := by rfl

@[simp]
theorem spPoissonPotential_zero : spPoissonPotential 0 = 0 := by
  ext x; simp [spPoissonPotential_def]

/-- `C^k` regularity of `spPoissonPotential Ψ` for any `Ψ ∈ C_c^k(Space3, ℂ)`. -/
theorem contDiff_spPoissonPotential {k : ℕ∞} {Ψ : Space3 → ℂ}
    (hΨ : ContDiff ℝ k Ψ) (hcs : HasCompactSupport Ψ) :
    ContDiff ℝ k (spPoissonPotential Ψ) :=
  KineticTransport.contDiff_newtonianPotential (contDiff_norm_sq_complex hΨ)
    (hasCompactSupport_norm_sq_complex hcs)

/-- Exact Poisson equation `Δ(spPoissonPotential Ψ) = ‖Ψ‖²` on `Space3` for `Ψ ∈ C_c^2`. -/
theorem laplacian_spPoissonPotential {Ψ : Space3 → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (hcs : HasCompactSupport Ψ) :
    Δ (spPoissonPotential Ψ) = fun x ↦ ‖Ψ x‖ ^ 2 :=
  KineticTransport.laplacian_newtonianPotential_eq (by decide) (contDiff_norm_sq_complex hΨ)
    (hasCompactSupport_norm_sq_complex hcs)

/-- Decay at spatial infinity `spPoissonPotential Ψ (x) → 0` along `Filter.cocompact Space3` for
continuous compactly supported `Ψ`. -/
theorem tendsto_spPoissonPotential_cocompact {Ψ : Space3 → ℂ}
    (hΨ : Continuous Ψ) (hcs : HasCompactSupport Ψ) :
    Tendsto (spPoissonPotential Ψ) (Filter.cocompact Space3) (𝓝 0) := by
  let _ := hΨ
  have hfn : spPoissonPotential Ψ =
      -(MeasureTheory.convolution (TauCeti.newtonianKernel 3) (fun x ↦ ‖Ψ x‖ ^ 2)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume) :=
    funext (KineticTransport.newtonianPotential_def 3 _)
  rw [hfn, ← neg_zero]
  have hd : 3 ≤ 3 := by decide
  exact (TauCeti.tendsto_newtonianKernel_convolution_cocompact hd
    (hasCompactSupport_norm_sq_complex hcs)).neg

/-- Combined regularity, decay at infinity, and Poisson equation for `spPoissonPotential Ψ` on
`Space3`. -/
theorem spPoissonPotential_spec {Ψ : Space3 → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (hcs : HasCompactSupport Ψ) :
    ContDiff ℝ 2 (spPoissonPotential Ψ) ∧
      Tendsto (spPoissonPotential Ψ) (Filter.cocompact Space3) (𝓝 0) ∧
      Δ (spPoissonPotential Ψ) = fun x ↦ ‖Ψ x‖ ^ 2 :=
  ⟨contDiff_spPoissonPotential hΨ hcs,
    tendsto_spPoissonPotential_cocompact hΨ.continuous hcs,
    laplacian_spPoissonPotential hΨ hcs⟩

/-- Rescaled three-dimensional wave operator `□_ε φ(T, x) := Δ(φ(T))(x) - ε ∂_T² φ(T, x)` on
`Space3`. -/
def rescaledWaveBox (ε : ℝ) (φ : ℝ → Space3 → ℝ) (T : ℝ) (x : Space3) : ℝ :=
  Δ (φ T) x - ε * deriv (fun s ↦ deriv (fun r ↦ φ r x) s) T

theorem rescaledWaveBox_def (ε : ℝ) (φ : ℝ → Space3 → ℝ) (T : ℝ) (x : Space3) :
    rescaledWaveBox ε φ T x = Δ (φ T) x - ε * deriv (fun s ↦ deriv (fun r ↦ φ r x) s) T := by rfl

@[simp]
theorem rescaledWaveBox_zero_eps (φ : ℝ → Space3 → ℝ) (T : ℝ) (x : Space3) :
    rescaledWaveBox 0 φ T x = Δ (φ T) x := by
  simp [rescaledWaveBox_def]

/-- Exact radiative decomposition of `IsSWSystem ε Ψ ϕ` on `Space3`: setting
`φ(T, x) := ϕ(T, x) - spPoissonPotential (Ψ T) x` (`ϕ = φ + Δ⁻¹ ‖Ψ‖²`) transforms the
Schrödinger--Wave system equivalently into the Schrödinger--Poisson equation perturbed by `φ Ψ`
coupled to the inhomogeneous wave equation `□_ε φ = ε Δ⁻¹ ∂_T² ‖Ψ‖²`. -/
theorem isSWSystem_iff_radiativeDecomp (ε : ℝ) (Ψ : ℝ → Space3 → ℂ) (ϕ : ℝ → Space3 → ℝ)
    (hV_cd : ∀ T, ContDiff ℝ 2 (spPoissonPotential (Ψ T)))
    (hV_lap : ∀ T x, Δ (spPoissonPotential (Ψ T)) x = ‖Ψ T x‖ ^ 2)
    (hV_d1 : ∀ T x, DifferentiableAt ℝ (fun s ↦ spPoissonPotential (Ψ s) x) T)
    (hV_d2 : ∀ T x,
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ spPoissonPotential (Ψ r) x) s) T)
    (hV_comm : ∀ T x,
      deriv (fun s ↦ deriv (fun r ↦ spPoissonPotential (Ψ r) x) s) T =
        KineticTransport.newtonianPotential 3
          (fun y ↦ deriv (deriv (fun s ↦ ‖Ψ s y‖ ^ 2)) T) x) :
    let φ : ℝ → Space3 → ℝ := fun T x ↦ ϕ T x - spPoissonPotential (Ψ T) x
    IsSWSystem ε Ψ ϕ ↔
      (∀ T, ContDiff ℝ 2 (Ψ T) ∧ ContDiff ℝ 2 (φ T)) ∧
        (∀ T x, DifferentiableAt ℝ (fun s ↦ Ψ s x) T) ∧
        (∀ T x, DifferentiableAt ℝ (fun s ↦ φ s x) T ∧
          DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ φ r x) s) T) ∧
        (∀ T x, Complex.I * deriv (fun s ↦ Ψ s x) T =
          -(1 / 2 : ℂ) * Δ (Ψ T) x + (spPoissonPotential (Ψ T) x : ℂ) * Ψ T x +
            (φ T x : ℂ) * Ψ T x) ∧
        (∀ T x, rescaledWaveBox ε φ T x =
          ε * KineticTransport.newtonianPotential 3
            (fun y ↦ deriv (deriv (fun s ↦ ‖Ψ s y‖ ^ 2)) T) x) := by
  intro φ
  set V : ℝ → Space3 → ℝ := fun T ↦ spPoissonPotential (Ψ T)
  have hϕ_eq : ∀ T, ϕ T = φ T + V T := fun T ↦ funext fun x ↦ by simp [φ, V]
  rw [isSWSystem_def]
  constructor
  · rintro ⟨hcd, hdΨ, hdϕ, heqΨ, heqϕ⟩
    have hφ_cd : ∀ T, ContDiff ℝ 2 (φ T) := fun T ↦ (hcd T).2.sub (hV_cd T)
    have hderiv_φ : ∀ x, (fun s ↦ deriv (fun r ↦ φ r x) s) =
        fun s ↦ deriv (fun r ↦ ϕ r x) s - deriv (fun r ↦ V r x) s :=
      fun x ↦ funext fun s ↦ deriv_sub (hdϕ s x).1 (hV_d1 s x)
    refine ⟨fun T ↦ ⟨(hcd T).1, hφ_cd T⟩, hdΨ,
      fun T x ↦ ⟨(hdϕ T x).1.sub (hV_d1 T x),
        by rw [hderiv_φ x]; exact (hdϕ T x).2.sub (hV_d2 T x)⟩,
      fun T x ↦ by rw [heqΨ T x]; dsimp only [φ]; push_cast; ring, fun T x ↦ ?_⟩
    have hlap_ϕ : Δ (ϕ T) x = Δ (φ T) x + ‖Ψ T x‖ ^ 2 := by
      rw [hϕ_eq T, (hφ_cd T).contDiffAt.laplacian_add (hV_cd T).contDiffAt, hV_lap T x]
    have hd2_φ : deriv (fun s ↦ deriv (fun r ↦ φ r x) s) T =
        deriv (fun s ↦ deriv (fun r ↦ ϕ r x) s) T - deriv (fun s ↦ deriv (fun r ↦ V r x) s) T := by
      rw [hderiv_φ x]; exact deriv_sub (hdϕ T x).2 (hV_d2 T x)
    rw [rescaledWaveBox_def, hd2_φ, ← hV_comm T x]; linarith [heqϕ T x, hlap_ϕ]
  · rintro ⟨hcd, hdΨ, hdφ, heqΨ, heqφ⟩
    have hϕ_fn : ∀ x, (fun s ↦ ϕ s x) = fun s ↦ φ s x + V s x :=
      fun x ↦ funext fun s ↦ by simp [φ, V]
    have hderiv_ϕ : ∀ x, (fun s ↦ deriv (fun r ↦ ϕ r x) s) =
        fun s ↦ deriv (fun r ↦ φ r x) s + deriv (fun r ↦ V r x) s :=
      fun x ↦ funext fun s ↦ by rw [hϕ_fn x]; exact deriv_add (hdφ s x).1 (hV_d1 s x)
    refine ⟨fun T ↦ ⟨(hcd T).1, by rw [hϕ_eq T]; exact (hcd T).2.add (hV_cd T)⟩, hdΨ,
      fun T x ↦ ⟨by rw [hϕ_fn x]; exact (hdφ T x).1.add (hV_d1 T x),
        by rw [hderiv_ϕ x]; exact (hdφ T x).2.add (hV_d2 T x)⟩,
      fun T x ↦ by rw [heqΨ T x]; dsimp only [φ]; push_cast; ring, fun T x ↦ ?_⟩
    have hlap_ϕ : Δ (ϕ T) x = Δ (φ T) x + ‖Ψ T x‖ ^ 2 := by
      rw [hϕ_eq T, (hcd T).2.contDiffAt.laplacian_add (hV_cd T).contDiffAt, hV_lap T x]
    have hd2_ϕ : deriv (fun s ↦ deriv (fun r ↦ ϕ r x) s) T =
        deriv (fun s ↦ deriv (fun r ↦ φ r x) s) T + deriv (fun s ↦ deriv (fun r ↦ V r x) s) T := by
      rw [hderiv_ϕ x]; exact deriv_add (hdφ T x).2 (hV_d2 T x)
    have hbox := heqφ T x
    rw [rescaledWaveBox_def, ← hV_comm T x] at hbox
    rw [hd2_ϕ, hlap_ϕ]; linarith

private lemma newtonianPotential_finsetSum_three {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (ρ : ι → Space3 → ℝ)
    (hρ_cont : ∀ i ∈ s, Continuous (ρ i))
    (hρ_cs : ∀ i ∈ s, HasCompactSupport (ρ i)) :
    Continuous (fun y ↦ ∑ i ∈ s, a i * ρ i y) ∧
      HasCompactSupport (fun y ↦ ∑ i ∈ s, a i * ρ i y) ∧
      ∀ x, KineticTransport.newtonianPotential 3 (fun y ↦ ∑ i ∈ s, a i * ρ i y) x =
        ∑ i ∈ s, a i * KineticTransport.newtonianPotential 3 (ρ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨continuous_const, ?_, fun x ↦ by simp⟩
    change HasCompactSupport (0 : Space3 → ℝ); exact HasCompactSupport.zero
  | insert j t hjt ih =>
    have h₁c : Continuous (fun y ↦ a j * ρ j y) :=
      continuous_const.mul (hρ_cont j (Finset.mem_insert_self j t))
    have h₁s : HasCompactSupport (fun y ↦ a j * ρ j y) :=
      HasCompactSupport.comp_left (g := (a j * ·))
        (hρ_cs j (Finset.mem_insert_self j t)) (mul_zero (a j))
    obtain ⟨h₂c, h₂s, h₂eq⟩ := ih (fun i hi ↦ hρ_cont i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hρ_cs i (Finset.mem_insert_of_mem hi))
    have hsplit : (fun y ↦ ∑ i ∈ insert j t, a i * ρ i y) =
        (fun y ↦ a j * ρ j y) + fun y ↦ ∑ i ∈ t, a i * ρ i y :=
      funext fun y ↦ Finset.sum_insert hjt
    refine ⟨by rw [hsplit]; exact h₁c.add h₂c, by rw [hsplit]; exact h₁s.add h₂s, fun x ↦ ?_⟩
    have hc₁ := h₁s.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (TauCeti.locallyIntegrable_newtonianKernel 3) h₁c
    have hc₂ := h₂s.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (TauCeti.locallyIntegrable_newtonianKernel 3) h₂c
    have hadd : KineticTransport.newtonianPotential 3
        ((fun y ↦ a j * ρ j y) + fun y ↦ ∑ i ∈ t, a i * ρ i y) x =
        KineticTransport.newtonianPotential 3 (fun y ↦ a j * ρ j y) x +
          KineticTransport.newtonianPotential 3 (fun y ↦ ∑ i ∈ t, a i * ρ i y) x := by
      simp only [KineticTransport.newtonianPotential_def, hc₁.distrib_add hc₂, Pi.add_apply,
        neg_add]
    rw [hsplit, hadd, KineticTransport.newtonianPotential_const_mul, h₂eq x, Finset.sum_insert hjt]

private lemma norm_sq_finsetSum_decomp {ι : Type*} (s : Finset ι)
    (c : ι → ℝ → ℂ) (f : ι → Space3 → ℂ) (T : ℝ) (y : Space3) :
    let _ := Classical.decEq ι
    ‖(∑ i ∈ s, c i T • f i) y‖ ^ 2 =
      ∑ q ∈ (s ×ˢ s) ×ˢ (Finset.univ : Finset Bool),
        (if q.2 then (c q.1.1 T * star (c q.1.2 T)).re
          else -(c q.1.1 T * star (c q.1.2 T)).im) *
        (if q.2 then (f q.1.1 y * star (f q.1.2 y)).re
          else (f q.1.1 y * star (f q.1.2 y)).im) := by
  classical
  dsimp only
  have hval : (∑ i ∈ s, c i T • f i) y = ∑ i ∈ s, c i T * f i y := by simp [Finset.sum_apply]
  have hnorm : ‖(∑ i ∈ s, c i T • f i) y‖ ^ 2 =
      (((∑ i ∈ s, c i T * f i y) * star (∑ j ∈ s, c j T * f j y))).re := by
    rw [hval, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hnorm, star_sum, Finset.sum_mul, Complex.re_sum]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  rw [← Finset.sum_product',
    Finset.sum_product (s := s ×ˢ s) (t := (Finset.univ : Finset Bool))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hprod : c p.1 T * f p.1 y * star (c p.2 T * f p.2 y) =
      (c p.1 T * star (c p.2 T)) * (f p.1 y * star (f p.2 y)) := by rw [star_mul]; ring
  rw [hprod, Complex.mul_re]; ring

/-- Automatic verification of all Poisson regularity, spatial Laplacian, and second-time-derivative
interchange hypotheses of `isSWSystem_iff_radiativeDecomp` on any finite sum of compactly supported
spatial modes `Ψ(T) = ∑_{i ∈ s} c_i(T) • f_i` with `c_i ∈ C^2(ℝ, ℂ)` and `f_i ∈ C_c^2(Space3, ℂ)`.
-/
theorem spPoissonPotential_finsetSum_modes {ι : Type*} (s : Finset ι)
    (c : ι → ℝ → ℂ) (f : ι → Space3 → ℂ)
    (hc : ∀ i ∈ s, ContDiff ℝ 2 (c i))
    (hf_cd : ∀ i ∈ s, ContDiff ℝ 2 (f i))
    (hf_cs : ∀ i ∈ s, HasCompactSupport (f i)) :
    let Ψ : ℝ → Space3 → ℂ := fun T ↦ ∑ i ∈ s, c i T • f i
    (∀ T, ContDiff ℝ 2 (spPoissonPotential (Ψ T))) ∧
      (∀ T x, Δ (spPoissonPotential (Ψ T)) x = ‖Ψ T x‖ ^ 2) ∧
      (∀ T x, DifferentiableAt ℝ (fun r ↦ spPoissonPotential (Ψ r) x) T) ∧
      (∀ T x, DifferentiableAt ℝ (fun t ↦ deriv (fun r ↦ spPoissonPotential (Ψ r) x) t) T) ∧
      (∀ T x, deriv (fun t ↦ deriv (fun r ↦ spPoissonPotential (Ψ r) x) t) T =
        KineticTransport.newtonianPotential 3
          (fun y ↦ deriv (deriv (fun r ↦ ‖Ψ r y‖ ^ 2)) T) x) := by
  classical
  intro Ψ
  have hΨ_cd : ∀ T, ContDiff ℝ 2 (Ψ T) := fun T ↦ by
    have hfn : Ψ T = fun x ↦ ∑ i ∈ s, c i T • f i x :=
      funext fun x ↦ Finset.sum_apply x s (fun i ↦ c i T • f i)
    rw [hfn]
    exact ContDiff.sum fun i hi ↦ (hf_cd i hi).const_smul (c i T)
  have hΨ_cs : ∀ T, HasCompactSupport (Ψ T) := fun T ↦ by
    dsimp only [Ψ]
    clear hΨ_cd Ψ
    induction s using Finset.induction_on with
    | empty => change HasCompactSupport (0 : Space3 → ℂ); exact HasCompactSupport.zero
    | insert j t hjt iht =>
      have hj : HasCompactSupport (c j T • f j) :=
        HasCompactSupport.comp_left (g := (c j T • ·))
          (hf_cs j (Finset.mem_insert_self j t)) (smul_zero _)
      have ht := iht (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf_cd i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf_cs i (Finset.mem_insert_of_mem hi))
      simpa only [Finset.sum_insert hjt] using hj.add ht
  set Q := (s ×ˢ s) ×ˢ (Finset.univ : Finset Bool)
  let a : ((ι × ι) × Bool) → ℝ → ℝ := fun q T ↦
    if q.2 then (c q.1.1 T * star (c q.1.2 T)).re else -(c q.1.1 T * star (c q.1.2 T)).im
  let ρ : ((ι × ι) × Bool) → Space3 → ℝ := fun q y ↦
    if q.2 then (f q.1.1 y * star (f q.1.2 y)).re else (f q.1.1 y * star (f q.1.2 y)).im
  have ha_cd : ∀ q ∈ Q, ContDiff ℝ 2 (a q) := fun q hq ↦ by
    rcases Finset.mem_product.mp (Finset.mem_product.mp hq).1 with ⟨h1, h2⟩
    have hmul : ContDiff ℝ 2 (fun T ↦ c q.1.1 T * star (c q.1.2 T)) :=
      (hc q.1.1 h1).mul (Complex.conjCLE.contDiff.comp (hc q.1.2 h2))
    by_cases hb : q.2 <;> simp only [a, hb, ↓reduceIte, Bool.false_eq_true]
    · exact Complex.reCLM.contDiff.comp hmul
    · exact (Complex.imCLM.contDiff.comp hmul).neg
  have hρ_cont : ∀ q ∈ Q, Continuous (ρ q) := fun q hq ↦ by
    rcases Finset.mem_product.mp (Finset.mem_product.mp hq).1 with ⟨h1, h2⟩
    have hmul : Continuous (fun y ↦ f q.1.1 y * star (f q.1.2 y)) :=
      (hf_cd q.1.1 h1).continuous.mul (continuous_star.comp (hf_cd q.1.2 h2).continuous)
    by_cases hb : q.2 <;> simp only [ρ, hb, ↓reduceIte, Bool.false_eq_true]
    · exact Complex.continuous_re.comp hmul
    · exact Complex.continuous_im.comp hmul
  have hρ_cs : ∀ q ∈ Q, HasCompactSupport (ρ q) := fun q hq ↦ by
    rcases Finset.mem_product.mp (Finset.mem_product.mp hq).1 with ⟨h1, _⟩
    refine HasCompactSupport.of_support_subset_isCompact (hf_cs q.1.1 h1) fun y hy ↦
      subset_tsupport _ fun hfy ↦ hy ?_
    by_cases hb : q.2 <;> simp [ρ, hb, hfy]
  have hnorm_sum : ∀ r y, ‖Ψ r y‖ ^ 2 = ∑ q ∈ Q, a q r * ρ q y := fun r y ↦ by
    simpa [Ψ, Q, a, ρ] using norm_sq_finsetSum_decomp s c f r y
  have hV_sum : ∀ T x, spPoissonPotential (Ψ T) x =
      ∑ q ∈ Q, a q T * KineticTransport.newtonianPotential 3 (ρ q) x := fun T x ↦ by
    rw [spPoissonPotential_apply, show (fun y ↦ ‖Ψ T y‖ ^ 2) = fun y ↦ ∑ q ∈ Q, a q T * ρ q y from
      funext (hnorm_sum T)]
    exact (newtonianPotential_finsetSum_three Q (fun q ↦ a q T) ρ hρ_cont hρ_cs).2.2 x
  have hd_lin : ∀ (w : ((ι × ι) × Bool) → ℝ) (T : ℝ),
      HasDerivAt (fun r ↦ ∑ q ∈ Q, a q r * w q) (∑ q ∈ Q, deriv (a q) T * w q) T ∧
      HasDerivAt (fun t ↦ deriv (fun r ↦ ∑ q ∈ Q, a q r * w q) t)
        (∑ q ∈ Q, deriv (deriv (a q)) T * w q) T := fun w T ↦ by
    have hd1 : ∀ t, HasDerivAt (fun r ↦ ∑ q ∈ Q, a q r * w q)
        (∑ q ∈ Q, deriv (a q) t * w q) t := fun t ↦
      HasDerivAt.fun_sum fun q hq ↦
        (((ha_cd q hq).differentiable (by norm_num) t).hasDerivAt).mul_const (w q)
    have hfn1 : (fun t ↦ deriv (fun r ↦ ∑ q ∈ Q, a q r * w q) t) =
        fun t ↦ ∑ q ∈ Q, deriv (a q) t * w q := funext fun t ↦ (hd1 t).deriv
    exact ⟨hd1 T, hfn1 ▸ HasDerivAt.fun_sum fun q hq ↦
      (((ha_cd q hq).deriv'.differentiable one_ne_zero T).hasDerivAt).mul_const (w q)⟩
  refine ⟨fun T ↦ contDiff_spPoissonPotential (hΨ_cd T) (hΨ_cs T),
    fun T x ↦ congrFun (laplacian_spPoissonPotential (hΨ_cd T) (hΨ_cs T)) x,
    fun T x ↦ (funext fun r ↦ hV_sum r x) ▸ (hd_lin _ T).1.differentiableAt,
    fun T x ↦ (funext fun r ↦ hV_sum r x) ▸ (hd_lin _ T).2.differentiableAt, fun T x ↦ ?_⟩
  have hd2_norm : (fun y ↦ deriv (deriv (fun r ↦ ‖Ψ r y‖ ^ 2)) T) =
      fun y ↦ ∑ q ∈ Q, deriv (deriv (a q)) T * ρ q y :=
    funext fun y ↦ (funext fun r ↦ hnorm_sum r y) ▸ (hd_lin (fun q ↦ ρ q y) T).2.deriv
  rw [funext fun r ↦ hV_sum r x, (hd_lin _ T).2.deriv, hd2_norm,
    (newtonianPotential_finsetSum_three Q (fun q ↦ deriv (deriv (a q)) T) ρ hρ_cont hρ_cs).2.2 x]

/-- Automatic verification of all hypotheses of `isSWSystem_iff_radiativeDecomp` on any standing
wave `Ψ(T, x) = e^{-i ω T} χ(x)` with `χ ∈ C_c^2(Space3, ℂ)`, together with time-invariance
`spPoissonPotential (Ψ T) = spPoissonPotential χ`. -/
theorem spPoissonPotential_standingWave (ω : ℝ) {χ : Space3 → ℂ}
    (hχ_cd : ContDiff ℝ 2 χ) (hχ_cs : HasCompactSupport χ) :
    let Ψ : ℝ → Space3 → ℂ := fun T ↦ Complex.exp (-Complex.I * ((ω * T : ℝ) : ℂ)) • χ
    (∀ T, spPoissonPotential (Ψ T) = spPoissonPotential χ) ∧
      (∀ T, ContDiff ℝ 2 (spPoissonPotential (Ψ T))) ∧
      (∀ T x, Δ (spPoissonPotential (Ψ T)) x = ‖Ψ T x‖ ^ 2) ∧
      (∀ T x, DifferentiableAt ℝ (fun r ↦ spPoissonPotential (Ψ r) x) T) ∧
      (∀ T x, DifferentiableAt ℝ (fun t ↦ deriv (fun r ↦ spPoissonPotential (Ψ r) x) t) T) ∧
      (∀ T x, deriv (fun t ↦ deriv (fun r ↦ spPoissonPotential (Ψ r) x) t) T =
        KineticTransport.newtonianPotential 3
          (fun y ↦ deriv (deriv (fun r ↦ ‖Ψ r y‖ ^ 2)) T) x) := by
  intro Ψ
  have hnorm : ∀ T x, ‖Ψ T x‖ ^ 2 = ‖χ x‖ ^ 2 := fun T x ↦ by
    dsimp only [Ψ]
    rw [Pi.smul_apply, smul_eq_mul, norm_mul,
      show -Complex.I * ((ω * T : ℝ) : ℂ) = ((-(ω * T) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hpot : ∀ T, spPoissonPotential (Ψ T) = spPoissonPotential χ := fun T ↦ by
    ext x; simp only [spPoissonPotential_apply, hnorm T]
  refine ⟨hpot, fun T ↦ by rw [hpot T]; exact contDiff_spPoissonPotential hχ_cd hχ_cs,
    fun T x ↦ by rw [hpot T, congrFun (laplacian_spPoissonPotential hχ_cd hχ_cs) x, hnorm T x],
    fun T x ↦ by simp_rw [hpot]; exact differentiableAt_const _,
    fun T x ↦ by simp_rw [hpot, deriv_const']; exact differentiableAt_const _,
    fun T x ↦ by simp_rw [hpot, hnorm, deriv_const']; simp⟩

/-- Causal retarded inverse `□_ε⁻¹ g` of the rescaled wave operator `□_ε = Δ - ε ∂_T²` on `Space3`
with zero Cauchy data at `T = 0`, defined via Duhamel spherical means. -/
def retardedWaveBoxInv (ε : ℝ) (g : ℝ → Space3 → ℝ) (T : ℝ) (x : Space3) : ℝ :=
  -(ε⁻¹) * ∫ s in (0 : ℝ)..T, (T - s) * TauCeti.sphericalMean (g s) ((T - s) / Real.sqrt ε) x

theorem retardedWaveBoxInv_def (ε : ℝ) (g : ℝ → Space3 → ℝ) (T : ℝ) (x : Space3) :
    retardedWaveBoxInv ε g T x =
      -(ε⁻¹) * ∫ s in (0 : ℝ)..T,
        (T - s) * TauCeti.sphericalMean (g s) ((T - s) / Real.sqrt ε) x := by rfl

/-- Retarded light-cone radius integral representation (`u = (T - s) / √ε`) of
`retardedWaveBoxInv ε g` for `ε > 0`. -/
theorem retardedWaveBoxInv_eq_radius_integral {ε : ℝ} (hε : 0 < ε)
    (g : ℝ → Space3 → ℝ) (T : ℝ) (x : Space3) :
    retardedWaveBoxInv ε g T x =
      -∫ u in (0 : ℝ)..(T / Real.sqrt ε),
        u * TauCeti.sphericalMean (g (T - Real.sqrt ε * u)) u x := by
  have hsq_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun s ↦ (T - s) * TauCeti.sphericalMean (g s) ((T - s) / Real.sqrt ε) x) T (a := 0) (b := T)
  simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
  have hmul := intervalIntegral.integral_comp_mul_left
    (fun r ↦ r * TauCeti.sphericalMean (g (T - r)) (r / Real.sqrt ε) x) hsq_ne
    (a := 0) (b := T / Real.sqrt ε)
  rw [mul_zero, mul_div_cancel₀ T hsq_ne, smul_eq_mul] at hmul
  have hpull : (∫ u in (0 : ℝ)..(T / Real.sqrt ε),
      (Real.sqrt ε * u) * TauCeti.sphericalMean (g (T - Real.sqrt ε * u))
        ((Real.sqrt ε * u) / Real.sqrt ε) x) =
      Real.sqrt ε * ∫ u in (0 : ℝ)..(T / Real.sqrt ε),
        u * TauCeti.sphericalMean (g (T - Real.sqrt ε * u)) u x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [mul_div_cancel_left₀ u hsq_ne, mul_assoc]
  rw [hpull] at hmul
  have hint_eq : (∫ r in (0 : ℝ)..T,
      r * TauCeti.sphericalMean (g (T - r)) (r / Real.sqrt ε) x) =
      ε * ∫ u in (0 : ℝ)..(T / Real.sqrt ε),
        u * TauCeti.sphericalMean (g (T - Real.sqrt ε * u)) u x := by
    calc (∫ r in (0 : ℝ)..T, r * TauCeti.sphericalMean (g (T - r)) (r / Real.sqrt ε) x)
        = Real.sqrt ε * ((Real.sqrt ε)⁻¹ * ∫ r in (0 : ℝ)..T,
            r * TauCeti.sphericalMean (g (T - r)) (r / Real.sqrt ε) x) := by
          rw [← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul]
      _ = Real.sqrt ε * (Real.sqrt ε * ∫ u in (0 : ℝ)..(T / Real.sqrt ε),
            u * TauCeti.sphericalMean (g (T - Real.sqrt ε * u)) u x) := by rw [← hmul]
      _ = _ := by rw [← mul_assoc, Real.mul_self_sqrt hε.le]
  rw [retardedWaveBoxInv_def, ← hsub, hint_eq, neg_mul, ← mul_assoc, inv_mul_cancel₀ hε_ne,
    one_mul]

/-- Zero initial value at `T = 0` (`φ(0, x) = 0`) for `retardedWaveBoxInv`. -/
@[simp]
theorem retardedWaveBoxInv_zero_time (ε : ℝ) (g : ℝ → Space3 → ℝ) (x : Space3) :
    retardedWaveBoxInv ε g 0 x = 0 := by
  simp [retardedWaveBoxInv_def]

/-- Identical vanishing of `retardedWaveBoxInv` for zero source. -/
@[simp]
theorem retardedWaveBoxInv_zero_source (ε : ℝ) (T : ℝ) (x : Space3) :
    retardedWaveBoxInv ε (fun _ _ ↦ 0) T x = 0 := by
  change retardedWaveBoxInv ε (fun _ ↦ (0 : Space3 → ℝ)) T x = 0
  simp [retardedWaveBoxInv_def, TauCeti.sphericalMean_zero]

private lemma contDiff_sphericalMean_uncurry {k : ℕ∞} {g : ℝ → Space3 → ℝ}
    (hg : ContDiff ℝ k (Function.uncurry g)) :
    ContDiff ℝ k (fun p : ℝ × ℝ × Space3 ↦ TauCeti.sphericalMean (g p.1) p.2.1 p.2.2) := by
  have hF : ContDiffOn ℝ k
      (fun q : (ℝ × ℝ × Space3) × Space3 ↦ Function.uncurry g (q.1.1, q.1.2.2 + q.1.2.1 • q.2))
      Set.univ :=
    (hg.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).add
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).smul
          contDiff_snd))))).contDiffOn
  have hint := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := k)
    (μ := (volume : Measure Space3).toSphere) (g := fun _ ↦ (1 : ℝ))
    (ι := (Subtype.val : Metric.sphere (0 : Space3) 1 → Space3))
    (integrable_const (1 : ℝ)) continuous_subtype_val isOpen_univ hF (U := Set.univ)
    (fun _ _ _ ↦ Set.mem_univ _)
  convert (contDiff_const (c := ((volume : Measure Space3).toSphere.real Set.univ)⁻¹)).smul
    (contDiffOn_univ.mp hint) using 1
  funext p; simp [TauCeti.sphericalMean_eq_integral]

private lemma abs_sub_le_of_mem_uIoc {a b s : ℝ} (hs : s ∈ Set.uIoc a b) :
    |s - a| ≤ |b - a| := by
  rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hs) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- Zero initial time velocity at `T = 0` (`∂_T φ(0, x) = 0`) for `retardedWaveBoxInv` whenever
`g` is jointly continuous on `ℝ × Space3`. -/
theorem hasDerivAt_retardedWaveBoxInv_zero_time (ε : ℝ) {g : ℝ → Space3 → ℝ}
    (hg : Continuous (Function.uncurry g)) (x : Space3) :
    HasDerivAt (fun T ↦ retardedWaveBoxInv ε g T x) 0 0 := by
  have hM_cont : Continuous (fun p : ℝ × ℝ ↦
      TauCeti.sphericalMean (g p.2) ((p.1 - p.2) / Real.sqrt ε) x) :=
    (contDiff_sphericalMean_uncurry (k := 0) (contDiff_zero.mpr hg)).continuous.comp
      (continuous_snd.prodMk
        (((continuous_fst.sub continuous_snd).div_const (Real.sqrt ε)).prodMk continuous_const))
  obtain ⟨B, hB⟩ := (isCompact_closedBall ((0 : ℝ), (0 : ℝ)) 1).exists_bound_of_continuousOn
    hM_cont.continuousOn
  let B' : ℝ := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  have hBp_pos : 0 < B' + 1 := by linarith
  have hI_deriv : HasDerivAt
      (fun T ↦ ∫ s in (0 : ℝ)..T,
        (T - s) * TauCeti.sphericalMean (g s) ((T - s) / Real.sqrt ε) x) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [intervalIntegral.integral_same, smul_zero, sub_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let δ : ℝ := min 1 (c / (B' + 1))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one (div_pos hc hBp_pos))]
      with T hT
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hT
    have hT1 : |T| ≤ 1 := hT.le.trans (min_le_left _ _)
    have hT_c : |T| * B' ≤ c :=
      (mul_le_mul (hT.le.trans (min_le_right _ _)) (by linarith) hB'_nn
        (div_nonneg hc.le hBp_pos.le)).trans_eq (div_mul_cancel₀ c hBp_pos.ne')
    have hdom : ∀ s ∈ Set.uIoc 0 T,
        ‖(T - s) * TauCeti.sphericalMean (g s) ((T - s) / Real.sqrt ε) x‖ ≤ |T| * B' := by
      intro s hs
      have hs_abs : |s| ≤ |T| := by simpa using abs_sub_le_of_mem_uIoc hs
      have hTs : |T - s| ≤ |T| := by
        rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hs) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hmem : (T, s) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) 1 := by
        rw [Metric.mem_closedBall, Prod.dist_eq]
        simp only [Real.dist_eq, sub_zero]; exact max_le hT1 (hs_abs.trans hT1)
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul hTs ((hB (T, s) hmem).trans (le_max_left B 0)) (norm_nonneg _) (abs_nonneg T)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hdom
    rw [sub_zero, Real.norm_eq_abs] at hint_le
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hint_le.trans (mul_le_mul_of_nonneg_right hT_c (abs_nonneg T))
  simpa [retardedWaveBoxInv_def] using hI_deriv.const_mul (-(ε⁻¹))

/-- Zero initial time derivative `deriv (fun T ↦ retardedWaveBoxInv ε g T x) 0 = 0` for jointly
continuous `g`. -/
theorem deriv_retardedWaveBoxInv_zero_time (ε : ℝ) {g : ℝ → Space3 → ℝ}
    (hg : Continuous (Function.uncurry g)) (x : Space3) :
    deriv (fun T ↦ retardedWaveBoxInv ε g T x) 0 = 0 :=
  (hasDerivAt_retardedWaveBoxInv_zero_time ε hg x).deriv

private lemma hasDerivAt_intervalIntegral_diag {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (T₀ : ℝ) :
    HasDerivAt (fun T ↦ ∫ s in (0 : ℝ)..T, F (T, s))
      (F (T₀, T₀) + ∫ s in (0 : ℝ)..T₀, fderiv ℝ F (T₀, s) (1, 0)) T₀ := by
  have hslice : ∀ T, Continuous (fun s ↦ F (T, s)) :=
    fun T ↦ hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hsplit : ∀ T, (∫ s in (0 : ℝ)..T, F (T, s)) =
      (∫ s in (0 : ℝ)..T₀, F (T, s)) +
        ((∫ s in T₀..T, F (T₀, s)) + ∫ s in T₀..T, (F (T, s) - F (T₀, s))) := fun T ↦ by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hslice T).intervalIntegrable 0 T₀) ((hslice T).intervalIntegrable T₀ T)]
    congr 1
    exact ((intervalIntegral.integral_congr fun s _ ↦ (add_sub_cancel (F (T₀, s)) (F (T, s))).symm
      ).trans (intervalIntegral.integral_add ((hslice T₀).intervalIntegrable T₀ T)
        (((hslice T).sub (hslice T₀)).intervalIntegrable T₀ T)))
  have hd1 : HasDerivAt (fun T ↦ ∫ s in (0 : ℝ)..T₀, F (T, s))
      (∫ s in (0 : ℝ)..T₀, fderiv ℝ F (T₀, s) (1, 0)) T₀ :=
    (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hF.contDiffOn
      (Set.subset_univ _)).2
  have hd2 : HasDerivAt (fun T ↦ ∫ s in T₀..T, F (T₀, s)) (F (T₀, T₀)) T₀ :=
    intervalIntegral.integral_hasDerivAt_right ((hslice T₀).intervalIntegrable T₀ T₀)
      ((hslice T₀).stronglyMeasurableAtFilter volume (𝓝 T₀)) (hslice T₀).continuousAt
  have hd3 : HasDerivAt (fun T ↦ ∫ s in T₀..T, (F (T, s) - F (T₀, s))) 0 T₀ := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [intervalIntegral.integral_same, smul_zero, sub_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hdist⟩ :=
      Metric.continuousAt_iff.mp (hF.continuous.continuousAt (x := (T₀, T₀))) (c / 2) (half_pos hc)
    filter_upwards [Metric.ball_mem_nhds T₀ hδ] with T hT
    have hT_lt : |T - T₀| < δ := by simpa [Real.dist_eq] using hT
    have hdom : ∀ s ∈ Set.uIoc T₀ T, ‖F (T, s) - F (T₀, s)‖ ≤ c := fun s hs ↦ by
      have hs_le : |s - T₀| ≤ |T - T₀| := abs_sub_le_of_mem_uIoc hs
      have h1 := hdist (show dist (T, s) (T₀, T₀) < δ by
        rw [Prod.dist_eq]; simp only [Real.dist_eq]; exact max_lt hT_lt (hs_le.trans_lt hT_lt))
      have h2 := hdist (show dist (T₀, s) (T₀, T₀) < δ by
        rw [Prod.dist_eq]; simp only [Real.dist_eq, sub_self, abs_zero]
        exact max_lt hδ (hs_le.trans_lt hT_lt))
      rw [Real.dist_eq] at h1 h2; rw [Real.norm_eq_abs]
      linarith [abs_sub_le (F (T, s)) (F (T₀, T₀)) (F (T₀, s)),
        abs_sub_comm (F (T₀, T₀)) (F (T₀, s))]
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hdom
  exact ((hd1.add (hd2.add hd3)).congr_of_eventuallyEq
    (Eventually.of_forall hsplit)).congr_deriv (by ring)

private lemma intervalIntegral_eq_mul_subtype_Icc (h : ℝ → ℝ) (T : ℝ) :
    (∫ s in (0 : ℝ)..T, h s) =
      T * ∫ t : Set.Icc (0 : ℝ) 1, h (t.1 * T)
        ∂(Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) := by
  rw [MeasureTheory.integral_subtype_comap isClosed_Icc.measurableSet (fun t ↦ h (t * T)),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hT : T = 0
  · subst hT; simp
  · have hmul := intervalIntegral.integral_comp_mul_right h hT (a := 0) (b := 1)
    rw [zero_mul, one_mul, smul_eq_mul] at hmul
    rw [hmul, ← mul_assoc, mul_inv_cancel₀ hT, one_mul]

private lemma integrable_const_one_subtype_Icc :
    Integrable (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ))
      (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) := by
  have : IsFiniteMeasure (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) :=
    ⟨by
      rw [Measure.comap_apply _ Subtype.val_injective
        (fun _ hs ↦ isClosed_Icc.measurableSet.subtype_image hs) _ MeasurableSet.univ,
        Subtype.coe_image_univ]
      exact measure_Icc_lt_top⟩
  exact integrable_const (1 : ℝ)

/-- Joint `C^2` regularity of `(T, x) ↦ retardedWaveBoxInv ε g T x` when `g` is jointly `C^2` on
`ℝ × Space3`. -/
theorem contDiff_uncurry_retardedWaveBoxInv (ε : ℝ) {g : ℝ → Space3 → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    ContDiff ℝ 2 (fun p : ℝ × Space3 ↦ retardedWaveBoxInv ε g p.1 p.2) := by
  have hM := contDiff_sphericalMean_uncurry hg
  have hT : ContDiff ℝ 2 (fun q : (ℝ × Space3) × ℝ ↦ q.1.1) := contDiff_fst.comp contDiff_fst
  have hs : ContDiff ℝ 2 (fun q : (ℝ × Space3) × ℝ ↦ q.2 * q.1.1) := contDiff_snd.mul hT
  have hx : ContDiff ℝ 2 (fun q : (ℝ × Space3) × ℝ ↦ q.1.2) := contDiff_snd.comp contDiff_fst
  have hF : ContDiffOn ℝ 2 (fun q : (ℝ × Space3) × ℝ ↦
      (q.1.1 - q.2 * q.1.1) *
        TauCeti.sphericalMean (g (q.2 * q.1.1)) ((q.1.1 - q.2 * q.1.1) / Real.sqrt ε) q.1.2)
      Set.univ :=
    ((hT.sub hs).mul
      (hM.comp (hs.prodMk (((hT.sub hs).div_const (Real.sqrt ε)).prodMk hx)))).contDiffOn
  have hint := contDiffOn_univ.mp (TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := 2)
    (μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)
    (g := fun _ ↦ (1 : ℝ)) (ι := (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
    integrable_const_one_subtype_Icc continuous_subtype_val isOpen_univ hF (U := Set.univ)
    (fun _ _ _ ↦ Set.mem_univ _))
  have hrew : (fun p : ℝ × Space3 ↦ retardedWaveBoxInv ε g p.1 p.2) =
      fun p : ℝ × Space3 ↦ -(ε⁻¹) * (p.1 * ∫ t : Set.Icc (0 : ℝ) 1,
        (1 : ℝ) • ((p.1 - t.1 * p.1) *
          TauCeti.sphericalMean (g (t.1 * p.1)) ((p.1 - t.1 * p.1) / Real.sqrt ε) p.2)
        ∂(Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) :=
    funext fun p ↦ by simp only [smul_eq_mul, one_mul, retardedWaveBoxInv_def,
      intervalIntegral_eq_mul_subtype_Icc _ p.1]
  rw [hrew]
  exact (contDiff_const (c := -(ε⁻¹))).mul (contDiff_fst.mul hint)

/-- Spatial `C^2` regularity of `retardedWaveBoxInv ε g T` for `g ∈ C^2(ℝ × Space3, ℝ)`. -/
theorem contDiff_retardedWaveBoxInv (ε : ℝ) {g : ℝ → Space3 → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (T : ℝ) :
    ContDiff ℝ 2 (retardedWaveBoxInv ε g T) :=
  (contDiff_uncurry_retardedWaveBoxInv ε hg).comp (contDiff_const.prodMk contDiff_id)

/-- Twice `T`-differentiability of `s ↦ retardedWaveBoxInv ε g s x` for `g ∈ C^2(ℝ × Space3, ℝ)`.
-/
theorem differentiableAt_retardedWaveBoxInv (ε : ℝ) {g : ℝ → Space3 → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (T : ℝ) (x : Space3) :
    DifferentiableAt ℝ (fun s ↦ retardedWaveBoxInv ε g s x) T ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ retardedWaveBoxInv ε g r x) s) T := by
  have hT2 : ContDiff ℝ 2 (fun s ↦ retardedWaveBoxInv ε g s x) :=
    (contDiff_uncurry_retardedWaveBoxInv ε hg).comp (contDiff_id.prodMk contDiff_const)
  exact ⟨hT2.differentiable (by norm_num) T, hT2.deriv'.differentiable one_ne_zero T⟩

private lemma laplacian_retardedWaveBoxInv_eq (ε : ℝ) {g : ℝ → Space3 → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (T : ℝ) (x : Space3) :
    Δ (retardedWaveBoxInv ε g T) x =
      -(ε⁻¹) * ∫ s in (0 : ℝ)..T,
        (T - s) * TauCeti.sphericalMean (Δ (g s)) ((T - s) / Real.sqrt ε) x := by
  have hM := contDiff_sphericalMean_uncurry hg
  have hTc : ContDiff ℝ 2 (fun _ : Space3 × ℝ ↦ T) := contDiff_const
  have hs : ContDiff ℝ 2 (fun q : Space3 × ℝ ↦ q.2 * T) := contDiff_snd.mul hTc
  have hF : ContDiffOn ℝ 2 (fun q : Space3 × ℝ ↦
      (T - q.2 * T) *
        TauCeti.sphericalMean (g (q.2 * T)) ((T - q.2 * T) / Real.sqrt ε) q.1)
      Set.univ :=
    ((hTc.sub hs).mul
      (hM.comp (hs.prodMk (((hTc.sub hs).div_const (Real.sqrt ε)).prodMk contDiff_fst)))).contDiffOn
  let μI := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
  let J : Space3 → ℝ := fun y ↦ ∫ t : Set.Icc (0 : ℝ) 1,
    (1 : ℝ) • ((T - t.1 * T) *
      TauCeti.sphericalMean (g (t.1 * T)) ((T - t.1 * T) / Real.sqrt ε) y) ∂μI
  have hJ_cd : ContDiff ℝ 2 J := contDiffOn_univ.mp
    (TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := 2) (μ := μI)
      (g := fun _ ↦ (1 : ℝ)) (ι := (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
      integrable_const_one_subtype_Icc continuous_subtype_val isOpen_univ hF (U := Set.univ)
      (fun _ _ _ ↦ Set.mem_univ _))
  have hfn : retardedWaveBoxInv ε g T = (-(ε⁻¹) * T) • J := funext fun y ↦ by
    simp only [J, μI, Pi.smul_apply, smul_eq_mul, one_mul, retardedWaveBoxInv_def,
      intervalIntegral_eq_mul_subtype_Icc _ T, mul_assoc]
  have hgs_cd : ∀ s, ContDiff ℝ 2 (g s) := fun s ↦ hg.comp (contDiff_const.prodMk contDiff_id)
  rw [hfn, InnerProductSpace.laplacian_smul _ hJ_cd.contDiffAt, smul_eq_mul,
    TauCeti.laplacian_integral_smul_of_contDiffOn (μ := μI) (g := fun _ ↦ (1 : ℝ))
      (ι := (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) integrable_const_one_subtype_Icc
      continuous_subtype_val isOpen_univ hF (fun _ ↦ Set.mem_univ _),
    intervalIntegral_eq_mul_subtype_Icc _ T]
  have hslice_lap : ∀ t : Set.Icc (0 : ℝ) 1,
      Δ (fun y ↦ (T - t.1 * T) *
        TauCeti.sphericalMean (g (t.1 * T)) ((T - t.1 * T) / Real.sqrt ε) y) x =
      (T - t.1 * T) *
        TauCeti.sphericalMean (Δ (g (t.1 * T))) ((T - t.1 * T) / Real.sqrt ε) x := fun t ↦ by
    have hM_cd : ContDiff ℝ 2 (fun y ↦
        TauCeti.sphericalMean (g (t.1 * T)) ((T - t.1 * T) / Real.sqrt ε) y) :=
      (TauCeti.contDiff_sphericalMean (hgs_cd (t.1 * T))).comp (contDiff_const.prodMk contDiff_id)
    rw [show (fun y ↦ (T - t.1 * T) *
          TauCeti.sphericalMean (g (t.1 * T)) ((T - t.1 * T) / Real.sqrt ε) y) =
        (T - t.1 * T) • fun y ↦
          TauCeti.sphericalMean (g (t.1 * T)) ((T - t.1 * T) / Real.sqrt ε) y from rfl,
      InnerProductSpace.laplacian_smul _ hM_cd.contDiffAt, smul_eq_mul,
      TauCeti.laplacian_sphericalMean (hgs_cd (t.1 * T))]
  simp only [smul_eq_mul, one_mul, μI, hslice_lap, mul_assoc]

/-- **Exact causal retarded wave inversion on `Space3`**: for `ε > 0` and any `C^2` spacetime
source `g : ℝ → Space3 → ℝ`, `φ := retardedWaveBoxInv ε g` solves the inhomogeneous rescaled wave
equation `rescaledWaveBox ε φ T x = g T x` everywhere on `ℝ × Space3`. -/
theorem rescaledWaveBox_retardedWaveBoxInv {ε : ℝ} (hε : 0 < ε) {g : ℝ → Space3 → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (T : ℝ) (x : Space3) :
    rescaledWaveBox ε (retardedWaveBoxInv ε g) T x = g T x := by
  have : Nontrivial Space3 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have hdim : Module.finrank ℝ Space3 = 3 := finrank_euclideanSpace_fin
  have hsq_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  have hgs_cd : ∀ s, ContDiff ℝ 2 (g s) := fun s ↦ hg.comp (contDiff_const.prodMk contDiff_id)
  have hM := contDiff_sphericalMean_uncurry hg
  let F₁ : ℝ × ℝ → ℝ := fun p ↦
    (p.1 - p.2) * TauCeti.sphericalMean (g p.2) ((p.1 - p.2) / Real.sqrt ε) x
  have hF₁_cd : ContDiff ℝ 2 F₁ :=
    (contDiff_fst.sub contDiff_snd).mul
      (hM.comp (contDiff_snd.prodMk
        (((contDiff_fst.sub contDiff_snd).div_const (Real.sqrt ε)).prodMk contDiff_const)))
  let F₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F₁ p (1, 0)
  have hF₂_cd : ContDiff ℝ 1 F₂ := (hF₁_cd.fderiv_right le_rfl).clm_apply contDiff_const
  let H : ℝ → ℝ → ℝ := fun s r ↦ r • TauCeti.sphericalMean (g s) r x
  have hH_d1 : ∀ s r, HasDerivAt (H s)
      (TauCeti.sphericalMean (g s) r x +
        r * deriv (fun u ↦ TauCeti.sphericalMean (g s) u x) r) r := fun s r ↦ by
    have hMr : ContDiff ℝ 1 (fun u ↦ TauCeti.sphericalMean (g s) u x) :=
      ((TauCeti.contDiff_sphericalMean (hgs_cd s)).comp
        (contDiff_id.prodMk contDiff_const)).of_le (by norm_num)
    exact (((hasDerivAt_id' r).mul ((hMr.differentiable one_ne_zero r).hasDerivAt)
      ).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp [H, smul_eq_mul])).congr_deriv
        (by ring)
  have hF₁_slice : ∀ t s, F₁ (t, s) = Real.sqrt ε * H s ((t - s) / Real.sqrt ε) := fun t s ↦ by
    dsimp only [F₁, H]; rw [smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hsq_ne]
  have hslice_d : ∀ {G : ℝ × ℝ → ℝ} {t s : ℝ}, DifferentiableAt ℝ G (t, s) →
      HasDerivAt (fun τ ↦ G (τ, s)) (fderiv ℝ G (t, s) (1, 0)) t := fun {G t s} hG ↦
    HasFDerivAt.comp_hasDerivAt t hG.hasFDerivAt
      (((hasFDerivAt_id t).prodMk (hasFDerivAt_const s t)).hasDerivAt.congr_deriv (by simp))
  have hF₂_eq : ∀ t s, F₂ (t, s) = deriv (H s) ((t - s) / Real.sqrt ε) := fun t s ↦ by
    have h1 : HasDerivAt (fun τ ↦ F₁ (τ, s)) (F₂ (t, s)) t :=
      hslice_d (hF₁_cd.differentiable (by norm_num) (t, s))
    have hu : HasDerivAt (fun τ ↦ (τ - s) / Real.sqrt ε) ((Real.sqrt ε)⁻¹) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const s).div_const (Real.sqrt ε)
    have h2 : HasDerivAt (fun τ ↦ F₁ (τ, s))
        (Real.sqrt ε * (deriv (H s) ((t - s) / Real.sqrt ε) * (Real.sqrt ε)⁻¹)) t := by
      rw [show (fun τ ↦ F₁ (τ, s)) = fun τ ↦ Real.sqrt ε * H s ((τ - s) / Real.sqrt ε) from
        funext fun τ ↦ hF₁_slice τ s]
      exact (((hH_d1 s _).differentiableAt.hasDerivAt.comp t hu).const_mul (Real.sqrt ε))
    rw [h1.unique h2]; field_simp [hsq_ne]
  have hF₂_diag : F₂ (T, T) = g T x := by
    rw [hF₂_eq T T, sub_self, zero_div, (hH_d1 T 0).deriv, zero_mul, add_zero,
      TauCeti.sphericalMean_zero_radius]
  have hF₂_part : ∀ s, fderiv ℝ F₂ (T, s) (1, 0) =
      ε⁻¹ * ((T - s) * TauCeti.sphericalMean (Δ (g s)) ((T - s) / Real.sqrt ε) x) := fun s ↦ by
    have h1 : HasDerivAt (fun τ ↦ F₂ (τ, s)) (fderiv ℝ F₂ (T, s) (1, 0)) T :=
      hslice_d (hF₂_cd.differentiable one_ne_zero (T, s))
    have hu : HasDerivAt (fun τ ↦ (τ - s) / Real.sqrt ε) ((Real.sqrt ε)⁻¹) T := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id T).sub_const s).div_const (Real.sqrt ε)
    have hdarb := TauCeti.hasDerivAt_deriv_mul_sphericalMean_three hdim (hgs_cd s) x
      ((T - s) / Real.sqrt ε)
    have h2 : HasDerivAt (fun τ ↦ F₂ (τ, s))
        ((((T - s) / Real.sqrt ε) • TauCeti.sphericalMean (Δ (g s)) ((T - s) / Real.sqrt ε) x) *
          (Real.sqrt ε)⁻¹) T := by
      rw [show (fun τ ↦ F₂ (τ, s)) = fun τ ↦ deriv (H s) ((τ - s) / Real.sqrt ε) from
        funext fun τ ↦ hF₂_eq τ s]
      exact hdarb.comp T hu
    rw [h1.unique h2, smul_eq_mul]
    calc ((T - s) / Real.sqrt ε) * TauCeti.sphericalMean (Δ (g s)) ((T - s) / Real.sqrt ε) x *
          (Real.sqrt ε)⁻¹
        = (Real.sqrt ε * Real.sqrt ε)⁻¹ *
            ((T - s) * TauCeti.sphericalMean (Δ (g s)) ((T - s) / Real.sqrt ε) x) := by
          field_simp [hsq_ne]
      _ = _ := by rw [Real.mul_self_sqrt hε.le]
  have hd_phi1 : ∀ t, HasDerivAt (fun r ↦ retardedWaveBoxInv ε g r x)
      (-(ε⁻¹) * ∫ s in (0 : ℝ)..t, F₂ (t, s)) t := fun t ↦ by
    have h := hasDerivAt_intervalIntegral_diag (hF₁_cd.of_le (by norm_num)) t
    have h0 : F₁ (t, t) = 0 := by simp [F₁]
    exact (by simpa only [h0, zero_add] using h : HasDerivAt _ _ t).const_mul (-(ε⁻¹))
  have hfn_d1 : (fun t ↦ deriv (fun r ↦ retardedWaveBoxInv ε g r x) t) =
      fun t ↦ -(ε⁻¹) * ∫ s in (0 : ℝ)..t, F₂ (t, s) := funext fun t ↦ (hd_phi1 t).deriv
  have hdI2 := hasDerivAt_intervalIntegral_diag hF₂_cd T
  have hd_phi2 : deriv (fun t ↦ deriv (fun r ↦ retardedWaveBoxInv ε g r x) t) T =
      -(ε⁻¹) * (g T x + ε⁻¹ * ∫ s in (0 : ℝ)..T,
        (T - s) * TauCeti.sphericalMean (Δ (g s)) ((T - s) / Real.sqrt ε) x) := by
    rw [hfn_d1, (hdI2.const_mul (-(ε⁻¹))).deriv, hF₂_diag]
    simp_rw [hF₂_part, intervalIntegral.integral_const_mul]
  rw [rescaledWaveBox_def, laplacian_retardedWaveBoxInv_eq ε hg T x, hd_phi2]
  field_simp [hε_ne]; ring

/-- Nonlocal effective Schrödinger--Poisson equation with `O(ε)` causal radiative correction
obtained by substituting `ϕ = Δ⁻¹ ‖Ψ‖² + ε □_ε⁻¹ (Δ⁻¹ ∂_T² ‖Ψ‖²)` into `IsSWSystem`. -/
theorem sw_schrodinger_eq_of_retarded (ε : ℝ) {Ψ : ℝ → Space3 → ℂ} {ϕ : ℝ → Space3 → ℝ}
    (hsys : IsSWSystem ε Ψ ϕ)
    (hϕ : ∀ T x, ϕ T x = spPoissonPotential (Ψ T) x +
      ε * retardedWaveBoxInv ε
        (fun t y ↦ KineticTransport.newtonianPotential 3
          (fun z ↦ deriv (deriv (fun s ↦ ‖Ψ s z‖ ^ 2)) t) y) T x)
    (T : ℝ) (x : Space3) :
    Complex.I * deriv (fun s ↦ Ψ s x) T =
      -(1 / 2 : ℂ) * Δ (Ψ T) x + (spPoissonPotential (Ψ T) x : ℂ) * Ψ T x +
        (ε : ℂ) * (retardedWaveBoxInv ε
          (fun t y ↦ KineticTransport.newtonianPotential 3
            (fun z ↦ deriv (deriv (fun s ↦ ‖Ψ s z‖ ^ 2)) t) y) T x : ℂ) * Ψ T x := by
  rw [isSWSystem_def] at hsys
  have heq := hsys.2.2.2.1 T x
  rw [hϕ T x] at heq
  push_cast at heq
  linear_combination heq

/-- Converse causal reconstruction: for `ε > 0`, if `Ψ` satisfies the nonlocal radiative
Schrödinger--Poisson equation and its radiative source `g := Δ⁻¹ ∂_T² ‖Ψ‖²` is `C^2` on
`ℝ × Space3`, then `ϕ := Δ⁻¹ ‖Ψ‖² + ε □_ε⁻¹ g` solves `IsSWSystem ε Ψ ϕ` with zero homogeneous
initial wave component at `T = 0`. -/
theorem isSWSystem_of_retarded_schrodinger_eq {ε : ℝ} (hε : 0 < ε) (Ψ : ℝ → Space3 → ℂ)
    (hΨ_cd : ∀ T, ContDiff ℝ 2 (Ψ T))
    (hΨ_d : ∀ T x, DifferentiableAt ℝ (fun s ↦ Ψ s x) T)
    (hV_cd : ∀ T, ContDiff ℝ 2 (spPoissonPotential (Ψ T)))
    (hV_lap : ∀ T x, Δ (spPoissonPotential (Ψ T)) x = ‖Ψ T x‖ ^ 2)
    (hV_d1 : ∀ T x, DifferentiableAt ℝ (fun s ↦ spPoissonPotential (Ψ s) x) T)
    (hV_d2 : ∀ T x,
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ spPoissonPotential (Ψ r) x) s) T)
    (hV_comm : ∀ T x,
      deriv (fun s ↦ deriv (fun r ↦ spPoissonPotential (Ψ r) x) s) T =
        KineticTransport.newtonianPotential 3
          (fun y ↦ deriv (deriv (fun s ↦ ‖Ψ s y‖ ^ 2)) T) x)
    (hg_cd : ContDiff ℝ 2 (Function.uncurry fun t y ↦
      KineticTransport.newtonianPotential 3
        (fun z ↦ deriv (deriv (fun s ↦ ‖Ψ s z‖ ^ 2)) t) y))
    (hschr : ∀ T x, Complex.I * deriv (fun s ↦ Ψ s x) T =
      -(1 / 2 : ℂ) * Δ (Ψ T) x + (spPoissonPotential (Ψ T) x : ℂ) * Ψ T x +
        (ε : ℂ) * (retardedWaveBoxInv ε
          (fun t y ↦ KineticTransport.newtonianPotential 3
            (fun z ↦ deriv (deriv (fun s ↦ ‖Ψ s z‖ ^ 2)) t) y) T x : ℂ) * Ψ T x) :
    let g : ℝ → Space3 → ℝ := fun t y ↦
      KineticTransport.newtonianPotential 3
        (fun z ↦ deriv (deriv (fun s ↦ ‖Ψ s z‖ ^ 2)) t) y
    let φ : ℝ → Space3 → ℝ := fun T x ↦ ε * retardedWaveBoxInv ε g T x
    let ϕ : ℝ → Space3 → ℝ := fun T x ↦ spPoissonPotential (Ψ T) x + φ T x
    IsSWSystem ε Ψ ϕ ∧ (∀ x, φ 0 x = 0) ∧ (∀ x, deriv (fun T ↦ φ T x) 0 = 0) := by
  intro g φ ϕ
  have hsub_eq : (fun T x ↦ ϕ T x - spPoissonPotential (Ψ T) x) = φ :=
    funext fun T ↦ funext fun x ↦ by simp [ϕ]
  have hiff := isSWSystem_iff_radiativeDecomp ε Ψ ϕ hV_cd hV_lap hV_d1 hV_d2 hV_comm
  change IsSWSystem ε Ψ ϕ ↔ _ at hiff
  rw [hsub_eq] at hiff
  refine ⟨hiff.mpr ⟨fun T ↦ ⟨hΨ_cd T, (contDiff_const (c := ε)).mul
      (contDiff_retardedWaveBoxInv ε hg_cd T)⟩,
    hΨ_d, fun T x ↦ ?_, fun T x ↦ ?_, fun T x ↦ ?_⟩,
    fun x ↦ by simp [φ],
    fun x ↦ by simpa [φ] using
      ((hasDerivAt_retardedWaveBoxInv_zero_time ε hg_cd.continuous x).const_mul ε).deriv⟩
  · obtain ⟨hd1, hd2⟩ := differentiableAt_retardedWaveBoxInv ε hg_cd T x
    refine ⟨hd1.const_mul ε, ?_⟩
    have hfn : (fun s ↦ deriv (fun r ↦ φ r x) s) =
        fun s ↦ ε * deriv (fun r ↦ retardedWaveBoxInv ε g r x) s :=
      funext fun s ↦ deriv_const_mul ε (differentiableAt_retardedWaveBoxInv ε hg_cd s x).1
    rw [hfn]; exact hd2.const_mul ε
  · rw [hschr T x]; dsimp only [φ, g]; push_cast; ring
  · have hlap_φ : Δ (φ T) x = ε * Δ (retardedWaveBoxInv ε g T) x := by
      rw [show φ T = ε • retardedWaveBoxInv ε g T from rfl,
        InnerProductSpace.laplacian_smul ε (contDiff_retardedWaveBoxInv ε hg_cd T).contDiffAt,
        smul_eq_mul]
    have hd2_φ : deriv (fun s ↦ deriv (fun r ↦ φ r x) s) T =
        ε * deriv (fun s ↦ deriv (fun r ↦ retardedWaveBoxInv ε g r x) s) T := by
      have hfn : (fun s ↦ deriv (fun r ↦ φ r x) s) =
          fun s ↦ ε * deriv (fun r ↦ retardedWaveBoxInv ε g r x) s :=
        funext fun s ↦ deriv_const_mul ε (differentiableAt_retardedWaveBoxInv ε hg_cd s x).1
      rw [hfn]; exact deriv_const_mul ε (differentiableAt_retardedWaveBoxInv ε hg_cd T x).2
    rw [rescaledWaveBox_def, hlap_φ, hd2_φ,
      show ε * Δ (retardedWaveBoxInv ε g T) x -
          ε * (ε * deriv (fun s ↦ deriv (fun r ↦ retardedWaveBoxInv ε g r x) s) T) =
        ε * rescaledWaveBox ε (retardedWaveBoxInv ε g) T x by rw [rescaledWaveBox_def]; ring,
      rescaledWaveBox_retardedWaveBoxInv hε hg_cd T x]

/-- Exact vanishing of the density second time derivative `∂_T² ‖Ψ‖²`, the Poisson radiative source
`Δ⁻¹ ∂_T² ‖Ψ‖²`, and the causal retarded wave potential `□_ε⁻¹ (Δ⁻¹ ∂_T² ‖Ψ‖²)` on any standing
wave `Ψ(T, x) = e^{-i ω T} χ(x)` on `Space3`. -/
theorem standingWave_radiative_correction_eq_zero (ε ω : ℝ) (χ : Space3 → ℂ)
    (T : ℝ) (x : Space3) :
    let Ψ : ℝ → Space3 → ℂ := fun t ↦ Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ)) • χ
    deriv (deriv (fun s ↦ ‖Ψ s x‖ ^ 2)) T = 0 ∧
      KineticTransport.newtonianPotential 3
        (fun z ↦ deriv (deriv (fun s ↦ ‖Ψ s z‖ ^ 2)) T) x = 0 ∧
      retardedWaveBoxInv ε
        (fun t y ↦ KineticTransport.newtonianPotential 3
          (fun z ↦ deriv (deriv (fun s ↦ ‖Ψ s z‖ ^ 2)) t) y) T x = 0 := by
  intro Ψ
  have hnorm : ∀ z : Space3, (fun s : ℝ ↦ ‖Ψ s z‖ ^ 2) = fun _ ↦ ‖χ z‖ ^ 2 := fun z ↦
    funext fun s ↦ by
      dsimp only [Ψ]
      rw [Pi.smul_apply, smul_eq_mul, norm_mul,
        show -Complex.I * ((ω * s : ℝ) : ℂ) = ((-(ω * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
  have hd2 : ∀ t (z : Space3), deriv (deriv (fun s ↦ ‖Ψ s z‖ ^ 2)) t = 0 := fun t z ↦ by
    rw [hnorm z, deriv_const', deriv_const']
  have hpot : ∀ t (y : Space3),
      KineticTransport.newtonianPotential 3
        (fun z ↦ deriv (deriv (fun s ↦ ‖Ψ s z‖ ^ 2)) t) y = 0 := fun t y ↦ by
    simp_rw [hd2 t]; exact KineticTransport.newtonianPotential_zero 3 y
  refine ⟨hd2 T x, hpot T x, ?_⟩
  simp_rw [hpot]; exact retardedWaveBoxInv_zero_source ε T x

end SWtoSPRadiative

end Papers.arxiv_2504_20576

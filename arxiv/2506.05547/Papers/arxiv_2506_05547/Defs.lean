module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Lonardoni, F. Natali, "On the orbital
   stability of periodic snoidal waves for the $\phi^4$-equation", arXiv:2506.05547v4,
   https://arxiv.org/abs/2506.05547v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings
public import PaperLib.Analysis.Fourier.PeriodicSobolev.NegativeOrder
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import Mathlib.LinearAlgebra.LinearPMap
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Definitions, Spaces, Functionals, and Linearized Operators for `arXiv:2506.05547`

This module defines the periodic Sobolev spaces $H^m_{\mathrm{per}}([0, L])$ and zero-mean subspaces
$H^m_{\mathrm{per}, m}([0, L])$, the spatial derivative $\partial_x$ and zero-mean antiderivative
$\partial_x^{-1}$, the Poincaré–Wirtinger inequality, the conserved energy $\mathcal{E}$ and
momentum $\mathcal{F}$, the translation group action $\mathrm{T}_s$, the weak solution and
orbital stability definitions, the semigroup generator $A$, and the linearized operators
$\mathcal{L}_1$, $\mathcal{L}$, and $\mathcal{L}_\Pi$.

## Main declarations

* `Papers.«arxiv-2506.05547».HPer`, `L2Per`, `HPerM`, `L2PerM`, `EnergySpace`, `PhaseSpace`,
  `DomainSpace`, `HMinusOneM`, `HPerOdd`, `OddEnergySpace`: periodic Sobolev and zero-mean Hilbert
  spaces (`Notation`, lines 289–309).
* `Papers.«arxiv-2506.05547».dxCLM`, `dxZeroMeanCLM`, `dxInvCLM`: first-order spatial derivative
  $\partial_x$ and zero-mean antiderivative $\partial_x^{-1}$ with exact two-sided inverse
  identities and skew-symmetry.
* `Papers.«arxiv-2506.05547».poincare_wirtinger_dx`: Poincaré–Wirtinger inequality `\eqref{PW1}` /
  `\eqref{PWineq}` on $H^1_{\mathrm{per}, m}([0, L])$.
* `Papers.«arxiv-2506.05547».energyFunctional`, `momentumFunctional`, `actionFunctional`,
  `energyFunctional_nonneg_on_zeroMean`: conserved functionals `\eqref{E}`, `\eqref{F}`, and
  $\mathcal{G}_c = \mathcal{E} - c\mathcal{F}$.
* `Papers.«arxiv-2506.05547».translateHPer`, `translateEnergySpace`, `IsWeakSolutionPhi4`,
  `IsOrbitallyStable`: translation action, global weak solution notion (Remark 2.5,
  `\label{remweaksol}`), and orbital stability in $Y$ (Definition 4.1, `\label{stadef}`).
* `Papers.«arxiv-2506.05547».semigroupGeneratorA`, `linearizedOpL1`, `linearizedOpL`,
  `constrainedOpLPi`: semigroup generator $A$ (`\label{lemmaC0}`) and linearized operators
  `\eqref{opL1}`, `\eqref{matrixop313}`, and `\eqref{opconstrained2}`.

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Section 1 (`Notation`, lines 289–309): `HPer`, `L2Per`, `HPerM`, `L2PerM`, `EnergySpace`,
    `PhaseSpace`, `DomainSpace`, `HMinusOneM`.
  * Equations `\eqref{E}`, `\eqref{F}`, `\eqref{PW1}`: `energyFunctional`, `momentumFunctional`,
    `poincare_wirtinger_dx`, `energyFunctional_nonneg_on_zeroMean`.
  * Lemma 2.1 (`\label{lemmaC0}`): `semigroupGeneratorA`.
  * Remark 2.5 (`\label{remweaksol}`): `IsWeakSolutionPhi4`.
  * Equations `\eqref{opL1}`, `\eqref{matrixop313}`, `\eqref{opconstrained2}`: `linearizedOpL1`,
    `linearizedOpL`, `constrainedOpLPi`.
  * Definition 4.1 (`\label{stadef}`): `translateEnergySpace`, `IsOrbitallyStable`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 1. Periodic Sobolev Spaces and Zero-Mean Subspaces -/

/-- Periodic Sobolev space $H^m_{\mathrm{per}}([0, L])$ of real-valued $L$-periodic functions. -/
abbrev HPer (L : ℝ) (m : ℕ) : Type :=
  PeriodicSobolev 1 L m

/-- Periodic Lebesgue space $L^2_{\mathrm{per}}([0, L]) = H^0_{\mathrm{per}}([0, L])$. -/
abbrev L2Per (L : ℝ) : Type :=
  PeriodicSobolev 1 L 0

/-- Closed zero-mean periodic Sobolev subspace $H^m_{\mathrm{per}, m}([0, L])$. -/
abbrev HPerM (L : ℝ) [Fact (0 < L)] (m : ℕ) : Type :=
  periodicZeroMeanSubspace 1 L m

/-- Closed zero-mean periodic Lebesgue space $L^2_{\mathrm{per}, m}([0, L])$. -/
abbrev L2PerM (L : ℝ) [Fact (0 < L)] : Type :=
  HPerM L 0

/-- Energy phase space $Y = H^1_{\mathrm{per}, m}([0, L]) \times L^2_{\mathrm{per}, m}([0, L])$. -/
abbrev EnergySpace (L : ℝ) [Fact (0 < L)] : Type :=
  HPerM L 1 × L2PerM L

/-- Semigroup phase space
$X = H^2_{\mathrm{per}, m}([0, L]) \times L^2_{\mathrm{per}, m}([0, L])$. -/
abbrev PhaseSpace (L : ℝ) [Fact (0 < L)] : Type :=
  HPerM L 2 × L2PerM L

/-- Semigroup generator domain
$D(A) = H^3_{\mathrm{per}, m}([0, L]) \times H^1_{\mathrm{per}, m}([0, L])$. -/
abbrev DomainSpace (L : ℝ) [Fact (0 < L)] : Type :=
  HPerM L 3 × HPerM L 1

/-- Negative-order zero-mean periodic Sobolev space
$H^{-1}_{\mathrm{per}, m}([0, L]) = (H^1_{\mathrm{per}, m}([0, L]))'$. -/
abbrev HMinusOneM (L : ℝ) : Type :=
  PeriodicNegSobolev 1 L 1

/-- Closed odd periodic Sobolev subspace $H^m_{\mathrm{per}, \mathrm{odd}}([0, L])$ characterized
by vanishing cosine Fourier coefficients. -/
def HPerOdd (L : ℝ) [Fact (0 < L)] (m : ℕ) : Submodule ℝ (HPer L m) where
  carrier := {u | ∀ k : Fin 1 → ℤ, torusCosCoeff u.val k = 0}
  zero_mem' k := by
    rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic (Fact.out : 0 < L)]
  add_mem' {u v} hu hv k := by
    rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic (Fact.out : 0 < L), hu k, hv k,
      add_zero]
  smul_mem' c {u} hu k := by
    rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic (Fact.out : 0 < L), hu k, mul_zero]

/-- Membership characterization for `HPerOdd`. -/
@[simp]
theorem mem_HPerOdd_iff {L : ℝ} [Fact (0 < L)] {m : ℕ} (u : HPer L m) :
    u ∈ HPerOdd L m ↔ ∀ k : Fin 1 → ℤ, torusCosCoeff u.val k = 0 := by rfl

/-- Odd energy space $H^1_{\mathrm{per}, \mathrm{odd}} \times L^2_{\mathrm{per}, \mathrm{odd}}$. -/
abbrev OddEnergySpace (L : ℝ) [Fact (0 < L)] : Type :=
  HPerOdd L 1 × HPerOdd L 0

/-! ### 2. Spatial Derivative $\partial_x$ and Antiderivative $\partial_x^{-1}$ -/

section Derivatives

private def mkSkewSpectralCLM {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ}
    (τ : (Fin 1 → ℤ) → ℝ) (hOdd : ∀ k, τ (-k) = -τ k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * τ k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁) :
    HPer L m₁ →L[ℝ] HPer L m₂ :=
  have hterm (u : HPer L m₁) (k : Fin 1 → ℤ) :
      (1 + periodicFreqSq L k) ^ m₂ *
          ((-τ k * torusSinCoeff u.val k) ^ 2 + (τ k * torusCosCoeff u.val k) ^ 2) ≤
        C ^ 2 * ((1 + periodicFreqSq L k) ^ m₁ *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by
    have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
    calc
      (1 + periodicFreqSq L k) ^ m₂ *
          ((-τ k * torusSinCoeff u.val k) ^ 2 + (τ k * torusCosCoeff u.val k) ^ 2)
        = (1 + periodicFreqSq L k) ^ m₂ * τ k ^ 2 *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
      _ ≤ C ^ 2 * (1 + periodicFreqSq L k) ^ m₁ *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
          mul_le_mul_of_nonneg_right (hBound k) hcs
      _ = C ^ 2 * ((1 + periodicFreqSq L k) ^ m₁ *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by ring
  have hsum_u (u : HPer L m₁) :
      Summable fun k : Fin 1 → ℤ ↦
        (1 + periodicFreqSq L k) ^ m₂ *
          ((-τ k * torusSinCoeff u.val k) ^ 2 + (τ k * torusCosCoeff u.val k) ^ 2) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos L m₂ k).le (by positivity))
      (hterm u) (((memPeriodicSobolev_iff L m₁ u.val).1 u.mem).mul_left (C ^ 2))
  let f : HPer L m₁ → HPer L m₂ := fun u ↦
    PeriodicSobolev.ofRealFourierCoeffs
      (fun k ↦ -τ k * torusSinCoeff u.val k)
      (fun k ↦ τ k * torusCosCoeff u.val k)
      (fun k ↦ by rw [hOdd k, torusSinCoeff_neg]; ring)
      (fun k ↦ by rw [hOdd k, torusCosCoeff_neg]; ring)
      (hsum_u u)
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
        · simp only [f, PeriodicSobolev.val_add, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
            torusCosCoeff_add_periodic hL.out, torusSinCoeff_add_periodic hL.out]
          ring
        · simp only [f, PeriodicSobolev.val_add, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
            torusCosCoeff_add_periodic hL.out, torusSinCoeff_add_periodic hL.out]
          ring
      map_smul' := fun c u ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
        · simp only [f, RingHom.id_apply, PeriodicSobolev.val_smul,
            PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs, torusCosCoeff_smul_periodic hL.out,
            torusSinCoeff_smul_periodic hL.out]
          ring
        · simp only [f, RingHom.id_apply, PeriodicSobolev.val_smul,
            PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, torusCosCoeff_smul_periodic hL.out,
            torusSinCoeff_smul_periodic hL.out]
          ring }
    C fun u ↦ by
      change ‖f u‖ ≤ C * ‖u‖
      have hsq : ‖f u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        rw [mul_pow]
        have hhs := (PeriodicSobolev.hasSum_norm_sq u).mul_left (C ^ 2)
        refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq (f u)) hhs
        simp only [f, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
        have hLd : 0 ≤ L ^ 1 := pow_nonneg hL.out.le 1
        calc
          L ^ 1 * (1 + periodicFreqSq L k) ^ m₂ *
              ((-τ k * torusSinCoeff u.val k) ^ 2 + (τ k * torusCosCoeff u.val k) ^ 2)
            = L ^ 1 * ((1 + periodicFreqSq L k) ^ m₂ *
                ((-τ k * torusSinCoeff u.val k) ^ 2 + (τ k * torusCosCoeff u.val k) ^ 2)) := by
              ring
          _ ≤ L ^ 1 * (C ^ 2 * ((1 + periodicFreqSq L k) ^ m₁ *
                (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))) :=
              mul_le_mul_of_nonneg_left (hterm u k) hLd
          _ = C ^ 2 * (L ^ 1 * (1 + periodicFreqSq L k) ^ m₁ *
                (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by ring
      nlinarith [norm_nonneg (f u), mul_nonneg hC0 (norm_nonneg u)]

private theorem torusCosCoeff_mkSkewSpectralCLM {L : ℝ} [Fact (0 < L)] {m₁ m₂ : ℕ}
    (τ : (Fin 1 → ℤ) → ℝ) (hOdd : ∀ k, τ (-k) = -τ k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * τ k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (u : HPer L m₁) (k : Fin 1 → ℤ) :
    torusCosCoeff (mkSkewSpectralCLM τ hOdd hC0 hBound u).val k =
      -τ k * torusSinCoeff u.val k := by
  unfold mkSkewSpectralCLM
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

private theorem torusSinCoeff_mkSkewSpectralCLM {L : ℝ} [Fact (0 < L)] {m₁ m₂ : ℕ}
    (τ : (Fin 1 → ℤ) → ℝ) (hOdd : ∀ k, τ (-k) = -τ k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * τ k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (u : HPer L m₁) (k : Fin 1 → ℤ) :
    torusSinCoeff (mkSkewSpectralCLM τ hOdd hC0 hBound u).val k =
      τ k * torusCosCoeff u.val k := by
  unfold mkSkewSpectralCLM
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

private def modeFreq1 (L : ℝ) (k : Fin 1 → ℤ) : ℝ :=
  2 * Real.pi * (k 0 : ℝ) / L

private theorem modeFreq1_neg (L : ℝ) (k : Fin 1 → ℤ) :
    modeFreq1 L (-k) = -modeFreq1 L k := by
  simp only [modeFreq1, Pi.neg_apply, Int.cast_neg]
  ring

private theorem modeFreq1_sq_eq (L : ℝ) (k : Fin 1 → ℤ) :
    modeFreq1 L k ^ 2 = periodicFreqSq L k := by
  rw [modeFreq1, periodicFreqSq_def, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]

private theorem dx_symbol_bound (L : ℝ) (m : ℕ) (k : Fin 1 → ℤ) :
    (1 + periodicFreqSq L k) ^ m * modeFreq1 L k ^ 2 ≤
      1 ^ 2 * (1 + periodicFreqSq L k) ^ (m + 1) := by
  have hfreq : modeFreq1 L k ^ 2 ≤ 1 + periodicFreqSq L k := by
    rw [modeFreq1_sq_eq]; linarith
  have hpow : 0 ≤ (1 + periodicFreqSq L k) ^ m := (one_add_periodicFreqSq_pow_pos L m k).le
  calc
    (1 + periodicFreqSq L k) ^ m * modeFreq1 L k ^ 2
      ≤ (1 + periodicFreqSq L k) ^ m * (1 + periodicFreqSq L k) :=
        mul_le_mul_of_nonneg_left hfreq hpow
    _ = 1 ^ 2 * (1 + periodicFreqSq L k) ^ (m + 1) := by
        rw [one_pow, one_mul, pow_succ]

/-- First-order periodic spatial derivative $\partial_x : H^{m+1}_{\mathrm{per}}([0, L]) \to
H^m_{\mathrm{per}}([0, L])$ as a bounded linear operator of norm $\le 1$. -/
def dxCLM (L : ℝ) [Fact (0 < L)] (m : ℕ) : HPer L (m + 1) →L[ℝ] HPer L m :=
  mkSkewSpectralCLM (modeFreq1 L) (modeFreq1_neg L) zero_le_one (dx_symbol_bound L m)

/-- Cosine Fourier coefficient of `dxCLM L m u`. -/
@[simp]
theorem torusCosCoeff_dxCLM {L : ℝ} [Fact (0 < L)] {m : ℕ} (u : HPer L (m + 1)) (k : Fin 1 → ℤ) :
    torusCosCoeff (dxCLM L m u).val k =
      -(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff u.val k :=
  torusCosCoeff_mkSkewSpectralCLM (modeFreq1 L) (modeFreq1_neg L) zero_le_one
    (dx_symbol_bound L m) u k

/-- Sine Fourier coefficient of `dxCLM L m u`. -/
@[simp]
theorem torusSinCoeff_dxCLM {L : ℝ} [Fact (0 < L)] {m : ℕ} (u : HPer L (m + 1)) (k : Fin 1 → ℤ) :
    torusSinCoeff (dxCLM L m u).val k =
      (2 * Real.pi * (k 0 : ℝ) / L) * torusCosCoeff u.val k :=
  torusSinCoeff_mkSkewSpectralCLM (modeFreq1 L) (modeFreq1_neg L) zero_le_one
    (dx_symbol_bound L m) u k

/-- The derivative `dxCLM L m u` of any periodic function always has zero spatial mean. -/
theorem isPeriodicZeroMean_dxCLM {L : ℝ} [Fact (0 < L)] {m : ℕ} (u : HPer L (m + 1)) :
    IsPeriodicZeroMean (PeriodicSobolev.toL2 (dxCLM L m u)) := by
  rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply, torusCosCoeff_dxCLM]
  simp

/-- Second spatial derivative equals the positive periodic Laplacian $-\Delta = -\partial_x^2$:
`dxCLM L m (dxCLM L (m + 1) u) = periodicLaplacianL 1 L m u`. -/
theorem dxCLM_dxCLM_eq_periodicLaplacianL {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (u : HPer L (m + 2)) :
    dxCLM L m (dxCLM L (m + 1) u) = periodicLaplacianL 1 L m u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [torusCosCoeff_dxCLM, torusSinCoeff_dxCLM, torusCosCoeff_periodicLaplacianL]
    have hsq := modeFreq1_sq_eq L k
    rw [modeFreq1] at hsq
    calc
      -(2 * Real.pi * (k 0 : ℝ) / L) * ((2 * Real.pi * (k 0 : ℝ) / L) * torusCosCoeff u.val k)
        = -((2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * torusCosCoeff u.val k) := by ring
      _ = -(periodicFreqSq L k * torusCosCoeff u.val k) := by rw [hsq]
  · simp only [torusSinCoeff_dxCLM, torusCosCoeff_dxCLM, torusSinCoeff_periodicLaplacianL]
    have hsq := modeFreq1_sq_eq L k
    rw [modeFreq1] at hsq
    calc
      (2 * Real.pi * (k 0 : ℝ) / L) * (-(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff u.val k)
        = -((2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * torusSinCoeff u.val k) := by ring
      _ = -(periodicFreqSq L k * torusSinCoeff u.val k) := by rw [hsq]

/-- Skew-symmetry of `dxCLM` in $L^2_{\mathrm{per}}([0, L])$:
`⟪toL2 (dxCLM L 0 u), toL2 v⟫_ℝ = -⟪toL2 u, toL2 (dxCLM L 0 v)⟫_ℝ`. -/
theorem inner_toL2_dxCLM_skew {L : ℝ} [hL : Fact (0 < L)] (u v : HPer L 1) :
    ⟪PeriodicSobolev.toL2 (dxCLM L 0 u), PeriodicSobolev.toL2 v⟫_ℝ =
      -⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 (dxCLM L 0 v)⟫_ℝ := by
  have h1 := hasSum_inner_periodicBoxMeasure hL.out (dxCLM L 0 u).val v.val
  have h2 := (hasSum_inner_periodicBoxMeasure hL.out u.val (dxCLM L 0 v).val).neg
  simp only [PeriodicSobolev.toL2_apply]
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  rw [torusCosCoeff_dxCLM, torusSinCoeff_dxCLM, torusCosCoeff_dxCLM, torusSinCoeff_dxCLM]
  ring

/-- The $L^2$ norm squared of `dxCLM L 0 u` equals `periodicGradEnergy 1 L u`. -/
theorem norm_toL2_dxCLM_sq_eq_periodicGradEnergy {L : ℝ} [hL : Fact (0 < L)] (u : HPer L 1) :
    ‖PeriodicSobolev.toL2 (dxCLM L 0 u)‖ ^ 2 = periodicGradEnergy 1 L u := by
  have h1 := hasSum_norm_sq_periodicBoxMeasure hL.out (dxCLM L 0 u).val
  have h2 := hasSum_periodicGradEnergy u
  simp only [PeriodicSobolev.toL2_apply]
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  rw [torusCosCoeff_dxCLM, torusSinCoeff_dxCLM, ← modeFreq1_sq_eq L k, modeFreq1]
  ring

/-- **Poincaré–Wirtinger inequality** (`\eqref{PW1}` and `\eqref{PWineq}`):
for every zero-mean function $\phi \in H^1_{\mathrm{per}, m}([0, L])$,
$$\|\phi\|_{L^2_{\mathrm{per}}}^2 \le \left(\frac{L}{2\pi}\right)^2
\|\partial_x \phi\|_{L^2_{\mathrm{per}}}^2.$$ -/
theorem poincare_wirtinger_dx {L : ℝ} [hL : Fact (0 < L)] (u : HPerM L 1) :
    ‖PeriodicSobolev.toL2 u.1‖ ^ 2 ≤
      (L / (2 * Real.pi)) ^ 2 * ‖PeriodicSobolev.toL2 (dxCLM L 0 u.1)‖ ^ 2 := by
  have hp := periodicPoincare_le (d := 1) (L := L) ((mem_periodicZeroMeanSubspace_iff u.1).1 u.2)
  rw [← norm_toL2_dxCLM_sq_eq_periodicGradEnergy u.1] at hp
  have hpi : 0 < 2 * Real.pi / L := div_pos (by positivity) hL.out
  have hsq : (2 * Real.pi / L) ^ 2 * (L / (2 * Real.pi)) ^ 2 = 1 := by
    field_simp [hL.out.ne', Real.pi_ne_zero]
  nlinarith

/-- Spatial derivative restricted to zero-mean periodic Sobolev spaces
$\partial_x : H^{m+1}_{\mathrm{per}, m}([0, L]) \to H^m_{\mathrm{per}, m}([0, L])$. -/
def dxZeroMeanCLM (L : ℝ) [Fact (0 < L)] (m : ℕ) : HPerM L (m + 1) →L[ℝ] HPerM L m :=
  (dxCLM L m).codRestrict (periodicZeroMeanSubspace 1 L m)
    (fun u ↦ (mem_periodicZeroMeanSubspace_iff _).2 (isPeriodicZeroMean_dxCLM u)) ∘L
    (periodicZeroMeanSubspace 1 L (m + 1)).subtypeL

/-- Evaluation of `dxZeroMeanCLM`. -/
@[simp]
theorem coe_dxZeroMeanCLM {L : ℝ} [Fact (0 < L)] {m : ℕ} (u : HPerM L (m + 1)) :
    (dxZeroMeanCLM L m u : HPer L m) = dxCLM L m u.1 := by rfl

private def negInvModeFreq1 (L : ℝ) (k : Fin 1 → ℤ) : ℝ :=
  if k = 0 then 0 else -(L / (2 * Real.pi * (k 0 : ℝ)))

private theorem negInvModeFreq1_neg (L : ℝ) (k : Fin 1 → ℤ) :
    negInvModeFreq1 L (-k) = -negInvModeFreq1 L k := by
  by_cases hk : k = 0
  · subst hk; simp [negInvModeFreq1]
  · have hnk : -k ≠ 0 := neg_ne_zero.2 hk
    simp only [negInvModeFreq1, hk, hnk, ↓reduceIte, Pi.neg_apply, Int.cast_neg]
    ring

private theorem negInvModeFreq1_mul_modeFreq1 {L : ℝ} (hL : 0 < L) {k : Fin 1 → ℤ} (hk : k ≠ 0) :
    negInvModeFreq1 L k * modeFreq1 L k = -1 := by
  have hk0 : (k 0 : ℝ) ≠ 0 := by
    intro h
    apply hk
    ext i
    fin_cases i
    exact Int.cast_eq_zero.1 h
  simp only [negInvModeFreq1, hk, ↓reduceIte, modeFreq1]
  field_simp [hL.ne', Real.pi_ne_zero, hk0]

private theorem negInvModeFreq1_sq_le {L : ℝ} (hL : 0 < L) (k : Fin 1 → ℤ) :
    negInvModeFreq1 L k ^ 2 ≤ (L / (2 * Real.pi)) ^ 2 := by
  by_cases hk : k = 0
  · subst hk; simp only [negInvModeFreq1, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]; positivity
  · have hk0 : (k 0 : ℝ) ≠ 0 := by
      intro h; apply hk; ext i; fin_cases i; exact Int.cast_eq_zero.1 h
    have habs : (1 : ℝ) ≤ |(k 0 : ℝ)| := by
      have hkint : (1 : ℤ) ≤ |k 0| := Int.one_le_abs (Int.cast_ne_zero.1 hk0)
      exact_mod_cast hkint
    simp only [negInvModeFreq1, hk, ↓reduceIte, neg_sq]
    rw [div_pow, div_pow, div_le_div_iff₀ (sq_pos_of_ne_zero (mul_ne_zero (by positivity) hk0))
      (sq_pos_of_pos (by positivity : 0 < 2 * Real.pi))]
    have hmul : 2 * Real.pi * 1 ≤ 2 * Real.pi * |(k 0 : ℝ)| :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    have hsq1 : (2 * Real.pi) ^ 2 ≤ (2 * Real.pi * (k 0 : ℝ)) ^ 2 := by
      rw [← sq_abs (2 * Real.pi * (k 0 : ℝ)), abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    nlinarith [sq_nonneg L]

private theorem dxInv_symbol_bound {L : ℝ} (hL : 0 < L) (m : ℕ) (k : Fin 1 → ℤ) :
    (1 + periodicFreqSq L k) ^ (m + 1) * negInvModeFreq1 L k ^ 2 ≤
      (Real.sqrt ((L / (2 * Real.pi)) ^ 2 + 1)) ^ 2 * (1 + periodicFreqSq L k) ^ m := by
  rw [Real.sq_sqrt (by positivity)]
  have hpow : 0 ≤ (1 + periodicFreqSq L k) ^ m := (one_add_periodicFreqSq_pow_pos L m k).le
  have hbound : (1 + periodicFreqSq L k) * negInvModeFreq1 L k ^ 2 ≤
      (L / (2 * Real.pi)) ^ 2 + 1 := by
    by_cases hk : k = 0
    · subst hk; simp only [negInvModeFreq1, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero]; positivity
    · have hinv := negInvModeFreq1_mul_modeFreq1 hL hk
      have hsq := modeFreq1_sq_eq L k
      have h1 : periodicFreqSq L k * negInvModeFreq1 L k ^ 2 = 1 := by
        rw [← hsq]; linear_combination (modeFreq1 L k * negInvModeFreq1 L k - 1) * hinv
      have h2 := negInvModeFreq1_sq_le hL k
      linarith
  calc
    (1 + periodicFreqSq L k) ^ (m + 1) * negInvModeFreq1 L k ^ 2
      = (1 + periodicFreqSq L k) ^ m * ((1 + periodicFreqSq L k) * negInvModeFreq1 L k ^ 2) := by
        rw [pow_succ]; ring
    _ ≤ (1 + periodicFreqSq L k) ^ m * ((L / (2 * Real.pi)) ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left hbound hpow
    _ = ((L / (2 * Real.pi)) ^ 2 + 1) * (1 + periodicFreqSq L k) ^ m := by ring

private def dxInvRawCLM (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) : HPer L m →L[ℝ] HPer L (m + 1) :=
  mkSkewSpectralCLM (negInvModeFreq1 L) (negInvModeFreq1_neg L) (Real.sqrt_nonneg _)
    (dxInv_symbol_bound hL.out m)

/-- Zero-mean periodic antiderivative operator
$\partial_x^{-1} : H^m_{\mathrm{per}, m}([0, L]) \to H^{m+1}_{\mathrm{per}, m}([0, L])$. -/
def dxInvCLM (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) : HPerM L m →L[ℝ] HPerM L (m + 1) :=
  (dxInvRawCLM L m).codRestrict (periodicZeroMeanSubspace 1 L (m + 1))
    (fun u ↦ by
      rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]
      unfold dxInvRawCLM
      rw [torusCosCoeff_mkSkewSpectralCLM]
      simp [negInvModeFreq1]) ∘L
    (periodicZeroMeanSubspace 1 L m).subtypeL

/-- Cosine Fourier coefficient of `dxInvCLM L m u`. -/
@[simp]
theorem torusCosCoeff_dxInvCLM {L : ℝ} [hL : Fact (0 < L)] {m : ℕ} (u : HPerM L m)
    (k : Fin 1 → ℤ) :
    torusCosCoeff (dxInvCLM L m u).1.val k =
      (if k = 0 then 0 else L / (2 * Real.pi * (k 0 : ℝ))) * torusSinCoeff u.1.val k := by
  have h := torusCosCoeff_mkSkewSpectralCLM (negInvModeFreq1 L) (negInvModeFreq1_neg L)
    (Real.sqrt_nonneg _) (dxInv_symbol_bound hL.out m) u.1 k
  change torusCosCoeff (dxInvRawCLM L m u.1).val k = _
  rw [dxInvRawCLM, h, negInvModeFreq1]
  by_cases hk : k = 0 <;> simp [hk]

/-- Sine Fourier coefficient of `dxInvCLM L m u`. -/
@[simp]
theorem torusSinCoeff_dxInvCLM {L : ℝ} [hL : Fact (0 < L)] {m : ℕ} (u : HPerM L m)
    (k : Fin 1 → ℤ) :
    torusSinCoeff (dxInvCLM L m u).1.val k =
      -(if k = 0 then 0 else L / (2 * Real.pi * (k 0 : ℝ))) * torusCosCoeff u.1.val k := by
  have h := torusSinCoeff_mkSkewSpectralCLM (negInvModeFreq1 L) (negInvModeFreq1_neg L)
    (Real.sqrt_nonneg _) (dxInv_symbol_bound hL.out m) u.1 k
  change torusSinCoeff (dxInvRawCLM L m u.1).val k = _
  rw [dxInvRawCLM, h, negInvModeFreq1]
  by_cases hk : k = 0 <;> simp [hk]

/-- Right-inverse identity $\partial_x (\partial_x^{-1} u) = u$ on
$H^m_{\mathrm{per}, m}([0, L])$. -/
@[simp]
theorem dxZeroMeanCLM_dxInvCLM {L : ℝ} [hL : Fact (0 < L)] {m : ℕ} (u : HPerM L m) :
    dxZeroMeanCLM L m (dxInvCLM L m u) = u := by
  ext1
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [coe_dxZeroMeanCLM, torusCosCoeff_dxCLM, torusSinCoeff_dxInvCLM]
    by_cases hk : k = 0
    · subst hk
      have h0 : torusCosCoeff u.1.val 0 = 0 := by
        have hm := (mem_periodicZeroMeanSubspace_iff u.1).1 u.2
        rwa [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at hm
      simp [h0]
    · simp only [hk, ↓reduceIte]
      have hinv := negInvModeFreq1_mul_modeFreq1 hL.out hk
      simp only [negInvModeFreq1, hk, ↓reduceIte, modeFreq1] at hinv
      calc
        -(2 * Real.pi * (k 0 : ℝ) / L) *
            (-(L / (2 * Real.pi * (k 0 : ℝ))) * torusCosCoeff u.1.val k)
          = -(-(L / (2 * Real.pi * (k 0 : ℝ))) * (2 * Real.pi * (k 0 : ℝ) / L)) *
              torusCosCoeff u.1.val k := by ring
        _ = torusCosCoeff u.1.val k := by rw [hinv]; ring
  · simp only [coe_dxZeroMeanCLM, torusSinCoeff_dxCLM, torusCosCoeff_dxInvCLM]
    by_cases hk : k = 0
    · subst hk; simp [torusSinCoeff_zero]
    · simp only [hk, ↓reduceIte]
      have hinv := negInvModeFreq1_mul_modeFreq1 hL.out hk
      simp only [negInvModeFreq1, hk, ↓reduceIte, modeFreq1] at hinv
      calc
        (2 * Real.pi * (k 0 : ℝ) / L) * ((L / (2 * Real.pi * (k 0 : ℝ))) * torusSinCoeff u.1.val k)
          = -(-(L / (2 * Real.pi * (k 0 : ℝ))) * (2 * Real.pi * (k 0 : ℝ) / L)) *
              torusSinCoeff u.1.val k := by ring
        _ = torusSinCoeff u.1.val k := by rw [hinv]; ring

/-- Left-inverse identity $\partial_x^{-1} (\partial_x u) = u$ on
$H^{m+1}_{\mathrm{per}, m}([0, L])$. -/
@[simp]
theorem dxInvCLM_dxZeroMeanCLM {L : ℝ} [hL : Fact (0 < L)] {m : ℕ} (u : HPerM L (m + 1)) :
    dxInvCLM L m (dxZeroMeanCLM L m u) = u := by
  ext1
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [torusCosCoeff_dxInvCLM, coe_dxZeroMeanCLM, torusSinCoeff_dxCLM]
    by_cases hk : k = 0
    · subst hk
      have h0 : torusCosCoeff u.1.val 0 = 0 := by
        have hm := (mem_periodicZeroMeanSubspace_iff u.1).1 u.2
        rwa [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at hm
      simp [h0]
    · simp only [hk, ↓reduceIte]
      have hinv := negInvModeFreq1_mul_modeFreq1 hL.out hk
      simp only [negInvModeFreq1, hk, ↓reduceIte, modeFreq1] at hinv
      calc
        L / (2 * Real.pi * (k 0 : ℝ)) * ((2 * Real.pi * (k 0 : ℝ) / L) * torusCosCoeff u.1.val k)
          = -(-(L / (2 * Real.pi * (k 0 : ℝ))) * (2 * Real.pi * (k 0 : ℝ) / L)) *
              torusCosCoeff u.1.val k := by ring
        _ = torusCosCoeff u.1.val k := by rw [hinv]; ring
  · simp only [torusSinCoeff_dxInvCLM, coe_dxZeroMeanCLM, torusCosCoeff_dxCLM]
    by_cases hk : k = 0
    · subst hk; simp [torusSinCoeff_zero]
    · simp only [hk, ↓reduceIte]
      have hinv := negInvModeFreq1_mul_modeFreq1 hL.out hk
      simp only [negInvModeFreq1, hk, ↓reduceIte, modeFreq1] at hinv
      calc
        -(L / (2 * Real.pi * (k 0 : ℝ))) *
            (-(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff u.1.val k)
          = -(-(L / (2 * Real.pi * (k 0 : ℝ))) * (2 * Real.pi * (k 0 : ℝ) / L)) *
              torusSinCoeff u.1.val k := by ring
        _ = torusSinCoeff u.1.val k := by rw [hinv]; ring

end Derivatives

/-! ### 3. Energy $\mathcal{E}$, Momentum $\mathcal{F}$, Action $\mathcal{G}_c$, and Translation -/

section Functionals

/-- $L^2_{\mathrm{per}}([0, L])$ inner product $\int_0^L u(x) v(x)\,dx$. -/
def l2Inner (L : ℝ) [Fact (0 < L)] (u v : L2Per L) : ℝ :=
  ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ

/-- Definitional unfolding of `l2Inner`. -/
theorem l2Inner_def {L : ℝ} [Fact (0 < L)] (u v : L2Per L) :
    l2Inner L u v = ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ := by rfl

/-- Quartic integral $\int_0^L \phi(x)^4\,dx$ for $\phi \in H^1_{\mathrm{per}}([0, L])$. -/
def l4Integral (L : ℝ) (u : HPer L 1) : ℝ :=
  ∫ x, ((u.val : UnitAddTorus (Fin 1) → ℝ) x) ^ 4 ∂(periodicBoxMeasure 1 L)

/-- Definitional unfolding of `l4Integral`. -/
theorem l4Integral_def {L : ℝ} (u : HPer L 1) :
    l4Integral L u =
      ∫ x, ((u.val : UnitAddTorus (Fin 1) → ℝ) x) ^ 4 ∂(periodicBoxMeasure 1 L) := by rfl

/-- `l4Integral` is nonnegative. -/
theorem l4Integral_nonneg {L : ℝ} (u : HPer L 1) : 0 ≤ l4Integral L u :=
  integral_nonneg fun x ↦ by positivity

/-- Conserved energy functional `\eqref{E}` on
$H^1_{\mathrm{per}}([0, L]) \times L^2_{\mathrm{per}}([0, L])$:
$$\mathcal{E}(\phi, \psi) = \frac{1}{2} \int_0^L \left[\phi_x^2 + \psi^2 - \phi^2 +
\frac{\phi^4}{2}\right] dx.$$ -/
def energyFunctional (L : ℝ) [Fact (0 < L)] (U : HPer L 1 × L2Per L) : ℝ :=
  (1 / 2 : ℝ) *
    (‖PeriodicSobolev.toL2 (dxCLM L 0 U.1)‖ ^ 2 +
      ‖PeriodicSobolev.toL2 U.2‖ ^ 2 -
      ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) U.1)‖ ^ 2 +
      (1 / 2 : ℝ) * l4Integral L U.1)

/-- Definitional unfolding of `energyFunctional`. -/
theorem energyFunctional_def {L : ℝ} [Fact (0 < L)] (U : HPer L 1 × L2Per L) :
    energyFunctional L U =
      (1 / 2 : ℝ) *
        (‖PeriodicSobolev.toL2 (dxCLM L 0 U.1)‖ ^ 2 +
          ‖PeriodicSobolev.toL2 U.2‖ ^ 2 -
          ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) U.1)‖ ^ 2 +
          (1 / 2 : ℝ) * l4Integral L U.1) := by rfl

/-- Conserved momentum functional `\eqref{F}` on
$H^1_{\mathrm{per}}([0, L]) \times L^2_{\mathrm{per}}([0, L])$:
$$\mathcal{F}(\phi, \psi) = \int_0^L \phi_x \psi\,dx.$$ -/
def momentumFunctional (L : ℝ) [Fact (0 < L)] (U : HPer L 1 × L2Per L) : ℝ :=
  l2Inner L (dxCLM L 0 U.1) U.2

/-- Definitional unfolding of `momentumFunctional`. -/
theorem momentumFunctional_def {L : ℝ} [Fact (0 < L)] (U : HPer L 1 × L2Per L) :
    momentumFunctional L U = l2Inner L (dxCLM L 0 U.1) U.2 := by rfl

/-- Action functional $\mathcal{G}_c(\phi, \psi) =
\mathcal{E}(\phi, \psi) - c\mathcal{F}(\phi, \psi)$ (Section 1, line 194). -/
def actionFunctional (L c : ℝ) [Fact (0 < L)] (U : HPer L 1 × L2Per L) : ℝ :=
  energyFunctional L U - c * momentumFunctional L U

/-- Definitional unfolding of `actionFunctional`. -/
theorem actionFunctional_def {L : ℝ} [Fact (0 < L)] (c : ℝ) (U : HPer L 1 × L2Per L) :
    actionFunctional L c U = energyFunctional L U - c * momentumFunctional L U := by rfl

/-- Nonnegativity of $\mathcal{E}(\phi, \psi)$ on
$Y = H^1_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m}$ when $L \in (0, 2\pi)$
(Section 1, line 187, via `\eqref{PW1}`). -/
theorem energyFunctional_nonneg_on_zeroMean {L : ℝ} [hL : Fact (0 < L)] (hL2pi : L < 2 * Real.pi)
    (U : EnergySpace L) :
    0 ≤ energyFunctional L (U.1.1, U.2.1) := by
  rw [energyFunctional_def]
  have hp := poincare_wirtinger_dx U.1
  have hratio : (L / (2 * Real.pi)) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos (by positivity))]
    nlinarith [hL2pi, hL.out, Real.pi_pos]
  have h1 : ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) U.1.1)‖ ^ 2 ≤
      ‖PeriodicSobolev.toL2 (dxCLM L 0 U.1.1)‖ ^ 2 := by
    have heq : PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) U.1.1) =
        PeriodicSobolev.toL2 U.1.1 := PeriodicSobolev.toL2_toLower _ U.1.1
    rw [heq]
    nlinarith [sq_nonneg ‖PeriodicSobolev.toL2 (dxCLM L 0 U.1.1)‖]
  have h2 : 0 ≤ ‖PeriodicSobolev.toL2 U.2.1‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ l4Integral L U.1.1 := l4Integral_nonneg U.1.1
  linarith

/-! ### 4. Translation Action and Orbital Stability Definition -/

private def translateAngle (L s : ℝ) (k : Fin 1 → ℤ) : ℝ :=
  2 * Real.pi * (k 0 : ℝ) * s / L

private theorem translateAngle_neg (L s : ℝ) (k : Fin 1 → ℤ) :
    translateAngle L s (-k) = -translateAngle L s k := by
  simp only [translateAngle, Pi.neg_apply, Int.cast_neg]
  ring

private theorem translate_coeffs_summable {L : ℝ} {m : ℕ} (s : ℝ) (u : HPer L m) :
    Summable fun k : Fin 1 → ℤ ↦
      (1 + periodicFreqSq L k) ^ m *
        ((Real.cos (translateAngle L s k) * torusCosCoeff u.val k -
            Real.sin (translateAngle L s k) * torusSinCoeff u.val k) ^ 2 +
          (Real.sin (translateAngle L s k) * torusCosCoeff u.val k +
            Real.cos (translateAngle L s k) * torusSinCoeff u.val k) ^ 2) := by
  have hu := (memPeriodicSobolev_iff L m u.val).1 u.mem
  refine hu.congr fun k ↦ ?_
  have hcs : Real.cos (translateAngle L s k) ^ 2 + Real.sin (translateAngle L s k) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  congr 1
  have hid :
      (Real.cos (translateAngle L s k) * torusCosCoeff u.val k -
          Real.sin (translateAngle L s k) * torusSinCoeff u.val k) ^ 2 +
        (Real.sin (translateAngle L s k) * torusCosCoeff u.val k +
          Real.cos (translateAngle L s k) * torusSinCoeff u.val k) ^ 2 =
      (Real.cos (translateAngle L s k) ^ 2 + Real.sin (translateAngle L s k) ^ 2) *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
  rw [hid, hcs, one_mul]

/-- Spatial translation operator $u \mapsto u(\cdot + s)$ on $H^m_{\mathrm{per}}([0, L])$ as a
contractive (in fact isometric) linear operator. -/
def translateHPer (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) (s : ℝ) : HPer L m →L[ℝ] HPer L m :=
  let f : HPer L m → HPer L m := fun u ↦
    PeriodicSobolev.ofRealFourierCoeffs
      (fun k ↦ Real.cos (translateAngle L s k) * torusCosCoeff u.val k -
        Real.sin (translateAngle L s k) * torusSinCoeff u.val k)
      (fun k ↦ Real.sin (translateAngle L s k) * torusCosCoeff u.val k +
        Real.cos (translateAngle L s k) * torusSinCoeff u.val k)
      (fun k ↦ by
        rw [translateAngle_neg, Real.cos_neg, Real.sin_neg, torusCosCoeff_neg, torusSinCoeff_neg]
        ring)
      (fun k ↦ by
        rw [translateAngle_neg, Real.cos_neg, Real.sin_neg, torusCosCoeff_neg, torusSinCoeff_neg]
        ring)
      (translate_coeffs_summable s u)
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
        · simp only [f, PeriodicSobolev.val_add, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
            torusCosCoeff_add_periodic hL.out, torusSinCoeff_add_periodic hL.out]
          ring
        · simp only [f, PeriodicSobolev.val_add, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
            torusCosCoeff_add_periodic hL.out, torusSinCoeff_add_periodic hL.out]
          ring
      map_smul' := fun c u ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
        · simp only [f, RingHom.id_apply, PeriodicSobolev.val_smul,
            PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs, torusCosCoeff_smul_periodic hL.out,
            torusSinCoeff_smul_periodic hL.out]
          ring
        · simp only [f, RingHom.id_apply, PeriodicSobolev.val_smul,
            PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, torusCosCoeff_smul_periodic hL.out,
            torusSinCoeff_smul_periodic hL.out]
          ring }
    1
    (fun u ↦ by
      change ‖f u‖ ≤ 1 * ‖u‖
      rw [one_mul]
      have hsq : ‖f u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq (f u))
          (PeriodicSobolev.hasSum_norm_sq u)
        simp only [f, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
        have hcs : Real.cos (translateAngle L s k) ^ 2 + Real.sin (translateAngle L s k) ^ 2 = 1 :=
          Real.cos_sq_add_sin_sq _
        have hid :
            (Real.cos (translateAngle L s k) * torusCosCoeff u.val k -
                Real.sin (translateAngle L s k) * torusSinCoeff u.val k) ^ 2 +
              (Real.sin (translateAngle L s k) * torusCosCoeff u.val k +
                Real.cos (translateAngle L s k) * torusSinCoeff u.val k) ^ 2 =
            (Real.cos (translateAngle L s k) ^ 2 + Real.sin (translateAngle L s k) ^ 2) *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
        rw [hid, hcs, one_mul]
      nlinarith [norm_nonneg (f u), norm_nonneg u])

/-- Cosine Fourier coefficient of `translateHPer L m s u`. -/
theorem torusCosCoeff_translateHPer {L : ℝ} [Fact (0 < L)] {m : ℕ} (s : ℝ)
    (u : HPer L m) (k : Fin 1 → ℤ) :
    torusCosCoeff (translateHPer L m s u).val k =
      Real.cos (2 * Real.pi * (k 0 : ℝ) * s / L) * torusCosCoeff u.val k -
        Real.sin (2 * Real.pi * (k 0 : ℝ) * s / L) * torusSinCoeff u.val k := by
  unfold translateHPer
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Sine Fourier coefficient of `translateHPer L m s u`. -/
theorem torusSinCoeff_translateHPer {L : ℝ} [Fact (0 < L)] {m : ℕ} (s : ℝ)
    (u : HPer L m) (k : Fin 1 → ℤ) :
    torusSinCoeff (translateHPer L m s u).val k =
      Real.sin (2 * Real.pi * (k 0 : ℝ) * s / L) * torusCosCoeff u.val k +
        Real.cos (2 * Real.pi * (k 0 : ℝ) * s / L) * torusSinCoeff u.val k := by
  unfold translateHPer
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Operator norm bound `‖translateHPer L m s‖ ≤ 1`. -/
theorem opNorm_translateHPer_le {L : ℝ} [Fact (0 < L)] {m : ℕ} (s : ℝ) :
    ‖translateHPer L m s‖ ≤ 1 := by
  unfold translateHPer
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Translation preserves zero spatial mean. -/
theorem isPeriodicZeroMean_translateHPer {L : ℝ} [Fact (0 < L)] {m : ℕ} (s : ℝ) {u : HPer L m}
    (hu : IsPeriodicZeroMean (PeriodicSobolev.toL2 u)) :
    IsPeriodicZeroMean (PeriodicSobolev.toL2 (translateHPer L m s u)) := by
  rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]
  have h0 : torusCosCoeff u.val 0 = 0 := by
    rwa [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at hu
  unfold translateHPer
  change torusCosCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val 0 = 0
  rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
  simp [translateAngle, h0]

/-- Translation action $\mathrm{T}_s(u, v)(x) = (u(x + s), v(x + s))$ on the zero-mean energy
space $Y = H^1_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m}$ (Section 4, line 796). -/
def translateEnergySpace (L : ℝ) [Fact (0 < L)] (s : ℝ) : EnergySpace L →L[ℝ] EnergySpace L :=
  ((translateHPer L 1 s ∘L (periodicZeroMeanSubspace 1 L 1).subtypeL).codRestrict
    (periodicZeroMeanSubspace 1 L 1)
    (fun u ↦ (mem_periodicZeroMeanSubspace_iff _).2
      (isPeriodicZeroMean_translateHPer s ((mem_periodicZeroMeanSubspace_iff u.1).1 u.2)))).prodMap
  ((translateHPer L 0 s ∘L (periodicZeroMeanSubspace 1 L 0).subtypeL).codRestrict
    (periodicZeroMeanSubspace 1 L 0)
    (fun v ↦ (mem_periodicZeroMeanSubspace_iff _).2
      (isPeriodicZeroMean_translateHPer s ((mem_periodicZeroMeanSubspace_iff v.1).1 v.2))))

/-- Componentwise evaluation of `translateEnergySpace`. -/
theorem translateEnergySpace_apply {L : ℝ} [Fact (0 < L)] (s : ℝ) (U : EnergySpace L) :
    (translateEnergySpace L s U).1.1 = translateHPer L 1 s U.1.1 ∧
      (translateEnergySpace L s U).2.1 = translateHPer L 0 s U.2.1 :=
  ⟨rfl, rfl⟩

open scoped ContDiff in
/-- Global weak solution predicate for the $\phi^4$-equation `\eqref{CPKG}` in
$C([0, +\infty), Y)$ (Remark 2.5, `\label{remweaksol}`, lines 538–543): continuity, initial
condition, energy and momentum conservation, weak PDE formulation, and weak kinematic equation
$\partial_t \phi = \phi_t$. -/
def IsWeakSolutionPhi4 (L : ℝ) [Fact (0 < L)] (U₀ : EnergySpace L)
    (Φ : ℝ → EnergySpace L) : Prop :=
  ContinuousOn Φ (Set.Ici 0) ∧
  Φ 0 = U₀ ∧
  (∀ t : ℝ, 0 ≤ t → energyFunctional L ((Φ t).1.1, (Φ t).2.1) =
    energyFunctional L (U₀.1.1, U₀.2.1)) ∧
  (∀ t : ℝ, 0 ≤ t → momentumFunctional L ((Φ t).1.1, (Φ t).2.1) =
    momentumFunctional L (U₀.1.1, U₀.2.1)) ∧
  (∀ (p : HPerM L 1) (ψ : ℝ → ℝ),
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ → Function.support ψ ⊆ Set.Ioi 0 →
      ∫ t in Set.Ioi (0 : ℝ),
        (l2Inner L (Φ t).2.1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) * (-deriv ψ t) +
          ψ t * (l2Inner L (dxCLM L 0 (Φ t).1.1) (dxCLM L 0 p.1) -
            l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1)
              (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) +
            ∫ x, ((Φ t).1.1.val : UnitAddTorus (Fin 1) → ℝ) x ^ 3 *
              (p.1.val : UnitAddTorus (Fin 1) → ℝ) x ∂(periodicBoxMeasure 1 L))) = 0) ∧
  (∀ (p : HPerM L 1) (ψ : ℝ → ℝ),
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ → Function.support ψ ⊆ Set.Ioi 0 →
      ∫ t in Set.Ioi (0 : ℝ),
        (l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1)
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) * (-deriv ψ t) -
          ψ t * l2Inner L (Φ t).2.1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1)) = 0)

open scoped ContDiff in
/-- Definitional characterization of `IsWeakSolutionPhi4`. -/
theorem IsWeakSolutionPhi4_def {L : ℝ} [Fact (0 < L)] (U₀ : EnergySpace L)
    (Φ : ℝ → EnergySpace L) :
    IsWeakSolutionPhi4 L U₀ Φ ↔
      ContinuousOn Φ (Set.Ici 0) ∧
      Φ 0 = U₀ ∧
      (∀ t : ℝ, 0 ≤ t → energyFunctional L ((Φ t).1.1, (Φ t).2.1) =
        energyFunctional L (U₀.1.1, U₀.2.1)) ∧
      (∀ t : ℝ, 0 ≤ t → momentumFunctional L ((Φ t).1.1, (Φ t).2.1) =
        momentumFunctional L (U₀.1.1, U₀.2.1)) ∧
      (∀ (p : HPerM L 1) (ψ : ℝ → ℝ),
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ → Function.support ψ ⊆ Set.Ioi 0 →
          ∫ t in Set.Ioi (0 : ℝ),
            (l2Inner L (Φ t).2.1
                (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) * (-deriv ψ t) +
              ψ t * (l2Inner L (dxCLM L 0 (Φ t).1.1) (dxCLM L 0 p.1) -
                l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1)
                  (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) +
                ∫ x, ((Φ t).1.1.val : UnitAddTorus (Fin 1) → ℝ) x ^ 3 *
                  (p.1.val : UnitAddTorus (Fin 1) → ℝ) x ∂(periodicBoxMeasure 1 L))) = 0) ∧
      (∀ (p : HPerM L 1) (ψ : ℝ → ℝ),
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ → Function.support ψ ⊆ Set.Ioi 0 →
          ∫ t in Set.Ioi (0 : ℝ),
            (l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1)
                (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) * (-deriv ψ t) -
              ψ t * l2Inner L (Φ t).2.1
                (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1)) = 0) :=
  Iff.rfl

/-- Orbital stability of a periodic traveling wave $(h, c h')$ in
$Y = H^1_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m}$ (Definition 4.1, `\label{stadef}`,
lines 802–813): for every $\varepsilon > 0$ there exists $\delta > 0$ such that any
$U_0 \in Y$ within $\delta$ of $(h, c h')$ admits a unique global weak solution on $[0, +\infty)$,
and every global weak solution stays within distance $\varepsilon$ of the translation orbit of
$(h, c h')$ for all $t \ge 0$. -/
def IsOrbitallyStable (L : ℝ) [Fact (0 < L)] (c : ℝ) (h : HPerM L 1) : Prop :=
  let wave : EnergySpace L := (h, c • dxZeroMeanCLM L 0 h)
  ∀ ε > 0, ∃ δ > 0, ∀ U₀ : EnergySpace L, dist U₀ wave < δ →
    (∃ Φ : ℝ → EnergySpace L, IsWeakSolutionPhi4 L U₀ Φ ∧
      ∀ Φ' : ℝ → EnergySpace L, IsWeakSolutionPhi4 L U₀ Φ' → Set.EqOn Φ Φ' (Set.Ici 0)) ∧
    ∀ Φ : ℝ → EnergySpace L, IsWeakSolutionPhi4 L U₀ Φ →
      ∀ t : ℝ, 0 ≤ t →
        sInf (Set.range fun s : ℝ ↦ dist (Φ t) (translateEnergySpace L s wave)) < ε

/-- Definitional characterization of `IsOrbitallyStable`. -/
theorem IsOrbitallyStable_def {L : ℝ} [Fact (0 < L)] (c : ℝ) (h : HPerM L 1) :
    IsOrbitallyStable L c h ↔
      let wave : EnergySpace L := (h, c • dxZeroMeanCLM L 0 h)
      ∀ ε > 0, ∃ δ > 0, ∀ U₀ : EnergySpace L, dist U₀ wave < δ →
        (∃ Φ : ℝ → EnergySpace L, IsWeakSolutionPhi4 L U₀ Φ ∧
          ∀ Φ' : ℝ → EnergySpace L, IsWeakSolutionPhi4 L U₀ Φ' → Set.EqOn Φ Φ' (Set.Ici 0)) ∧
        ∀ Φ : ℝ → EnergySpace L, IsWeakSolutionPhi4 L U₀ Φ →
          ∀ t : ℝ, 0 ≤ t →
            sInf (Set.range fun s : ℝ ↦ dist (Φ t) (translateEnergySpace L s wave)) < ε :=
  Iff.rfl

/-! ### 5. Semigroup Generator $A$ and Linearized Operators $\mathcal{L}_1, \mathcal{L},
$\mathcal{L}_\Pi$ -/

private def generatorDomainSubmodule (L : ℝ) [Fact (0 < L)] : Submodule ℝ (PhaseSpace L) where
  carrier := {U | MemPeriodicSobolev L 3 U.1.1.val ∧ MemPeriodicSobolev L 1 U.2.1.val}
  zero_mem' := ⟨memPeriodicSobolev_zero Fact.out 3, memPeriodicSobolev_zero Fact.out 1⟩
  add_mem' hU hV := ⟨hU.1.add Fact.out hV.1, hU.2.add Fact.out hV.2⟩
  smul_mem' r _ hU := ⟨hU.1.smul Fact.out r, hU.2.smul Fact.out r⟩

private def domainToFst3 {L : ℝ} [Fact (0 < L)] (U : generatorDomainSubmodule L) : HPerM L 3 :=
  ⟨⟨U.1.1.1.val, U.2.1⟩, by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]
    have hm := (mem_periodicZeroMeanSubspace_iff U.1.1.1).1 U.1.1.2
    rwa [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at hm⟩

private def domainToSnd1 {L : ℝ} [Fact (0 < L)] (U : generatorDomainSubmodule L) : HPerM L 1 :=
  ⟨⟨U.1.2.1.val, U.2.2⟩, by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]
    have hm := (mem_periodicZeroMeanSubspace_iff U.1.2.1).1 U.1.2.2
    rwa [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at hm⟩

/-- Unbounded linear operator $A(\phi, \psi) = (\partial_x^{-1}\psi, \partial_x^3 \phi)$ on
$X = H^2_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m}$ with domain
$D(A) = H^3_{\mathrm{per}, m} \times H^1_{\mathrm{per}, m}$ (Lemma 2.1, `\label{lemmaC0}`). -/
def semigroupGeneratorA (L : ℝ) [Fact (0 < L)] : PhaseSpace L →ₗ.[ℝ] PhaseSpace L where
  domain := generatorDomainSubmodule L
  toFun :=
    { toFun := fun U ↦
        (dxInvCLM L 1 (domainToSnd1 U),
          dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (dxZeroMeanCLM L 2 (domainToFst3 U))))
      map_add' := fun U V ↦ by
        have h1 : domainToSnd1 (U + V) = domainToSnd1 U + domainToSnd1 V := by
          ext1; apply PeriodicSobolev.ext; rfl
        have h2 : domainToFst3 (U + V) = domainToFst3 U + domainToFst3 V := by
          ext1; apply PeriodicSobolev.ext; rfl
        rw [h1, h2, map_add, map_add, map_add, map_add]
        rfl
      map_smul' := fun r U ↦ by
        have h1 : domainToSnd1 (r • U) = r • domainToSnd1 U := by
          ext1; apply PeriodicSobolev.ext; rfl
        have h2 : domainToFst3 (r • U) = r • domainToFst3 U := by
          ext1; apply PeriodicSobolev.ext; rfl
        rw [h1, h2, map_smul, map_smul, map_smul, map_smul, RingHom.id_apply]
        rfl }

/-- Domain membership characterization for `semigroupGeneratorA`. -/
@[simp]
theorem mem_semigroupGeneratorA_domain_iff {L : ℝ} [Fact (0 < L)] (U : PhaseSpace L) :
    U ∈ (semigroupGeneratorA L).domain ↔
      MemPeriodicSobolev L 3 U.1.1.val ∧ MemPeriodicSobolev L 1 U.2.1.val := by rfl

/-- Action of `semigroupGeneratorA` on `U ∈ D(A)` in terms of `HPerM L 3` and `HPerM L 1`. -/
theorem semigroupGeneratorA_apply {L : ℝ} [Fact (0 < L)] (U : (semigroupGeneratorA L).domain)
    (φ3 : HPerM L 3) (ψ1 : HPerM L 1)
    (hφ : (φ3 : HPer L 3).val = U.1.1.1.val) (hψ : (ψ1 : HPer L 1).val = U.1.2.1.val) :
    semigroupGeneratorA L U =
      (dxInvCLM L 1 ψ1, dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (dxZeroMeanCLM L 2 φ3))) := by
  have h1 : domainToSnd1 U = ψ1 := by
    ext1; apply PeriodicSobolev.ext; exact hψ.symm
  have h2 : domainToFst3 U = φ3 := by
    ext1; apply PeriodicSobolev.ext; exact hφ.symm
  change (dxInvCLM L 1 (domainToSnd1 U),
    dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (dxZeroMeanCLM L 2 (domainToFst3 U)))) = _
  rw [h1, h2]

/-- Scalar Sturm–Liouville / Lamé operator $\mathcal{L}_1 = -\omega \partial_x^2 - 1 + 3h^2$
acting on $H^2_{\mathrm{per}}([0, L]) \to L^2_{\mathrm{per}}([0, L])$ (`\eqref{opL1}`, line 637),
represented via its action on continuous periodic potentials $h \in C(\mathbb{T}_1, \mathbb{R})$. -/
def linearizedOpL1 (L ω : ℝ) [Fact (0 < L)] (h : C(UnitAddTorus (Fin 1), ℝ))
    (p : HPer L 2) : L2Per L :=
  let potentialMul : L2Per L :=
    ⟨(((Lp.memLp p.val).norm.const_mul (3 * ‖h‖ ^ 2)).mono'
      ((by fun_prop : Continuous (fun x ↦ 3 * h x ^ 2)).aestronglyMeasurable.mul
        (Lp.memLp p.val).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 3 * h x ^ 2), Real.norm_eq_abs, ← sq_abs (h x)]
        have hx : |h x| ≤ ‖h‖ := ContinuousMap.norm_coe_le_norm h x
        have hxsq : |h x| ^ 2 ≤ ‖h‖ ^ 2 := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hx
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hxsq (by norm_num : (0 : ℝ) ≤ 3)) (abs_nonneg _))).toLp
        (fun x ↦ (3 * h x ^ 2) * (p.val : UnitAddTorus (Fin 1) → ℝ) x),
      memPeriodicSobolev_zero_order Fact.out _⟩
  (-ω) • dxCLM L 0 (dxCLM L 1 p) - PeriodicSobolev.toLower (by omega : 0 ≤ 2) p + potentialMul

/-- Evaluation of `linearizedOpL1` on `p : HPer L 2`. -/
@[simp]
theorem linearizedOpL1_apply {L : ℝ} [Fact (0 < L)] (ω : ℝ) (h : C(UnitAddTorus (Fin 1), ℝ))
    (p : HPer L 2) :
    linearizedOpL1 L ω h p =
      (-ω) • dxCLM L 0 (dxCLM L 1 p) - PeriodicSobolev.toLower (by omega : 0 ≤ 2) p +
        ⟨(((Lp.memLp p.val).norm.const_mul (3 * ‖h‖ ^ 2)).mono'
          ((by fun_prop : Continuous (fun x ↦ 3 * h x ^ 2)).aestronglyMeasurable.mul
            (Lp.memLp p.val).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (by positivity : 0 ≤ 3 * h x ^ 2), Real.norm_eq_abs, ← sq_abs (h x)]
            have hx : |h x| ≤ ‖h‖ := ContinuousMap.norm_coe_le_norm h x
            have hxsq : |h x| ^ 2 ≤ ‖h‖ ^ 2 := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hx
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hxsq (by norm_num : (0 : ℝ) ≤ 3)) (abs_nonneg _))).toLp
            (fun x ↦ (3 * h x ^ 2) * (p.val : UnitAddTorus (Fin 1) → ℝ) x),
          memPeriodicSobolev_zero_order Fact.out _⟩ := by
  simp only [linearizedOpL1]

/-- Matrix linearized operator `\eqref{matrixop313}`:
$$\mathcal{L}(p, q) = \begin{pmatrix} -\partial_x^2 - 1 + 3h^2 & c\partial_x \\
-c\partial_x & 1 \end{pmatrix}\begin{pmatrix} p \\ q \end{pmatrix}$$
on $H^2_{\mathrm{per}}([0, L]) \times H^1_{\mathrm{per}}([0, L]) \to
\mathbb{L}^2_{\mathrm{per}}([0, L])$. -/
def linearizedOpL (L c : ℝ) [Fact (0 < L)] (h : C(UnitAddTorus (Fin 1), ℝ))
    (pq : HPer L 2 × HPer L 1) : L2Per L × L2Per L :=
  (linearizedOpL1 L 1 h pq.1 + c • dxCLM L 0 pq.2,
    (-c) • dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1) +
      PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2)

/-- Evaluation of `linearizedOpL`. -/
@[simp]
theorem linearizedOpL_apply {L : ℝ} [Fact (0 < L)] (c : ℝ) (h : C(UnitAddTorus (Fin 1), ℝ))
    (pq : HPer L 2 × HPer L 1) :
    linearizedOpL L c h pq =
      (linearizedOpL1 L 1 h pq.1 + c • dxCLM L 0 pq.2,
        (-c) • dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1) +
          PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2) := by
  simp only [linearizedOpL]

/-- Constrained linearized operator $\mathcal{L}_\Pi$ on
$H^2_{\mathrm{per}, m} \times H^1_{\mathrm{per}, m}$ (`\eqref{opconstrained2}`, lines 195–203),
obtained by projecting the first component of $\mathcal{L}(p, q)$ onto zero-mean functions. -/
def constrainedOpLPi (L c : ℝ) [hL : Fact (0 < L)] (h : C(UnitAddTorus (Fin 1), ℝ))
    (pq : HPerM L 2 × HPerM L 1) : L2PerM L × L2PerM L :=
  (⟨periodicFluctProj 1 L 0 (linearizedOpL L c h (pq.1.1, pq.2.1)).1,
      (mem_periodicZeroMeanSubspace_iff _).2
        (isPeriodicZeroMean_periodicFluctProj (linearizedOpL L c h (pq.1.1, pq.2.1)).1)⟩,
    ⟨(linearizedOpL L c h (pq.1.1, pq.2.1)).2, by
      rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]
      dsimp only [linearizedOpL]
      rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic hL.out,
        PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out, torusCosCoeff_dxCLM]
      have hq0 : torusCosCoeff (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1).val 0 = 0 := by
        have hq := (mem_periodicZeroMeanSubspace_iff pq.2.1).1 pq.2.2
        rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at hq
        rwa [PeriodicSobolev.val_toLower]
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_div, neg_zero, zero_mul,
        zero_add, hq0]⟩)

/-- Evaluation of `constrainedOpLPi`. -/
@[simp]
theorem constrainedOpLPi_apply {L : ℝ} [Fact (0 < L)] (c : ℝ) (h : C(UnitAddTorus (Fin 1), ℝ))
    (pq : HPerM L 2 × HPerM L 1) :
    ((constrainedOpLPi L c h pq).1 : L2Per L) =
      periodicFluctProj 1 L 0 (linearizedOpL L c h (pq.1.1, pq.2.1)).1 ∧
    ((constrainedOpLPi L c h pq).2 : L2Per L) = (linearizedOpL L c h (pq.1.1, pq.2.1)).2 :=
  ⟨rfl, rfl⟩

end Functionals

end Papers.arxiv_2506_05547

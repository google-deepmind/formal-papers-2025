module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Luo, "PDESpectralRefiner: Achieving More
   Accurate Long Rollouts with Spectral Adjustment", arXiv:2506.10711 (v2),
   https://arxiv.org/abs/2506.10711. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import PaperLib.Analysis.Fourier.RectangularDFT
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal

/-!
# Complex Gaussian Spectral Noise Equivalence and Incompressible Navier–Stokes Equations

Formalizes the spectral Gaussian noise sampling theorem from Section 4.1.1 (`aaai25.tex:577-585`)
and the incompressible Navier–Stokes continuity and momentum equations from Section 5.1
(`aaai25.tex:629-633, 718-719`) of Li Luo, *PDESpectralRefiner: Achieving More Accurate Long
Rollouts with Spectral Adjustment* (`arXiv:2506.10711v2`).

## Main declarations

* `Papers.arxiv_2506_10711.unitaryDft1D`, `Papers.arxiv_2506_10711.unitaryDft2D`: unitary 1D
  and 2D discrete Fourier transforms of real noise fields on `ZMod N` and `ZMod N₁ × ZMod N₂`.
* `Papers.arxiv_2506_10711.complexStdGaussian`: standard circularly symmetric complex normal
  measure $\mathcal{CN}(0, 1)$ on $\mathbb{C}$ (independent $\mathcal{N}(0, 1/2)$ real and
  imaginary parts).
* `Papers.arxiv_2506_10711.hasLaw_sum_mul_gaussianReal`: law of a finite linear combination of
  independent standard real Gaussian random variables (`ProbabilityTheory.gaussianReal 0 1`).
* `Papers.arxiv_2506_10711.unitaryDft1D_re_law_of_two_mul_eq_zero`,
  `Papers.arxiv_2506_10711.unitaryDft1D_im_eq_zero_of_two_mul_eq_zero`,
  `Papers.arxiv_2506_10711.unitaryDft1D_re_law_of_two_mul_ne_zero`,
  `Papers.arxiv_2506_10711.unitaryDft1D_im_law_of_two_mul_ne_zero`,
  `Papers.arxiv_2506_10711.unitaryDft1D_cov_re_im_eq_zero`,
  `Papers.arxiv_2506_10711.unitaryDft1D_covariance_re_im_eq_zero`,
  `Papers.arxiv_2506_10711.unitaryDft1D_re_im_hasGaussianLaw`,
  `Papers.arxiv_2506_10711.unitaryDft1D_hasGaussianLaw`,
  `Papers.arxiv_2506_10711.unitaryDft1D_indepFun_re_im`,
  `Papers.arxiv_2506_10711.unitaryDft1D_re_im_hasLaw_of_two_mul_ne_zero`,
  `Papers.arxiv_2506_10711.unitaryDft1D_hasLaw_complexStdGaussian_of_two_mul_ne_zero`,
  `Papers.arxiv_2506_10711.unitaryDft1D_integral_norm_sq`: proof that the unitary DFT of
  i.i.d. $\mathcal{N}(0, 1)$ real noise obeys standard real $\mathcal{N}(0, 1)$ at self-conjugate
  modes ($2k = 0$, including DC mode $0$) and standard complex Gaussian $\mathcal{CN}(0, 1)$
  (jointly Gaussian, independent $\mathcal{N}(0, 1/2)$ real and imaginary parts, zero covariance,
  unit expected squared modulus) at all other modes ($2k \neq 0$).
* `Papers.arxiv_2506_10711.unitaryDft2D_re_law_of_two_mul_eq_zero`,
  `Papers.arxiv_2506_10711.unitaryDft2D_im_eq_zero_of_two_mul_eq_zero`,
  `Papers.arxiv_2506_10711.unitaryDft2D_re_law_of_two_mul_ne_zero`,
  `Papers.arxiv_2506_10711.unitaryDft2D_im_law_of_two_mul_ne_zero`,
  `Papers.arxiv_2506_10711.unitaryDft2D_cov_re_im_eq_zero`,
  `Papers.arxiv_2506_10711.unitaryDft2D_covariance_re_im_eq_zero`,
  `Papers.arxiv_2506_10711.unitaryDft2D_re_im_hasGaussianLaw`,
  `Papers.arxiv_2506_10711.unitaryDft2D_hasGaussianLaw`,
  `Papers.arxiv_2506_10711.unitaryDft2D_indepFun_re_im`,
  `Papers.arxiv_2506_10711.unitaryDft2D_re_im_hasLaw_of_two_mul_ne_zero`,
  `Papers.arxiv_2506_10711.unitaryDft2D_hasLaw_complexStdGaussian_of_two_mul_ne_zero`,
  `Papers.arxiv_2506_10711.unitaryDft2D_integral_norm_sq`: two-dimensional extension on
  `ZMod N₁ × ZMod N₂`, separating the self-conjugate modes ($2q = 0$, including $[0, 0]$) from
  generic modes ($2q \neq 0$).
* `Papers.arxiv_2506_10711.spatialDiv`,
  `Papers.arxiv_2506_10711.spatialDiv_eq_zero_of_const_density`,
  `Papers.arxiv_2506_10711.IsIncompressibleNavierStokes`: derivation of
  $\nabla \cdot \mathbf{v} = 0$ from mass conservation
  $\partial_t \rho + \nabla \cdot (\rho \mathbf{v}) = 0$ for constant nonzero density $\rho$,
  and the incompressible Navier–Stokes PDE system.

## Source correspondence

* `aaai25.tex` (Section 4.1.1, lines 577–585): `unitaryDft1D`,
  `unitaryDft2D`, `complexStdGaussian`, `unitaryDft1D_re_law_of_two_mul_eq_zero`,
  `unitaryDft1D_im_eq_zero_of_two_mul_eq_zero`, `unitaryDft1D_re_law_of_two_mul_ne_zero`,
  `unitaryDft1D_im_law_of_two_mul_ne_zero`, `unitaryDft1D_cov_re_im_eq_zero`,
  `unitaryDft1D_covariance_re_im_eq_zero`, `unitaryDft1D_re_im_hasGaussianLaw`,
  `unitaryDft1D_hasGaussianLaw`, `unitaryDft1D_indepFun_re_im`,
  `unitaryDft1D_re_im_hasLaw_of_two_mul_ne_zero`,
  `unitaryDft1D_hasLaw_complexStdGaussian_of_two_mul_ne_zero`,
  `unitaryDft1D_integral_norm_sq`, and the 2D counterparts on `ZMod N₁ × ZMod N₂`.
* `aaai25.tex` (Section 5.1, lines 629–633, 718–719):
  `spatialDiv`, `spatialDiv_eq_zero_of_const_density`, `IsIncompressibleNavierStokes`.

## Formalization Notes

* In `aaai25.tex:582`, the paper writes that the real and imaginary parts of
  $\tilde{\boldsymbol{\epsilon}}_k$ both obey $\mathcal{N}(0, 1/2)$ "except for the $[0, 0]$ case."
  On even-sized grids (including the $128 \times 128$ Navier–Stokes grid in `aaai25.tex:720`),
  this fails at all non-DC self-conjugate Nyquist modes satisfying $2q = 0$ (e.g., $(N_1/2, 0)$,
  $(0, N_2/2)$, $(N_1/2, N_2/2)$ in 2D, and $k = N/2$ in 1D), where
  $\mathrm{Im}(\tilde{\boldsymbol{\epsilon}}_q) = 0$ and
  $\mathrm{Re}(\tilde{\boldsymbol{\epsilon}}_q) \sim \mathcal{N}(0, 1)$. The 1D and 2D theorems
  tighten the generic-mode hypothesis from $k \neq 0$ / $q \neq (0, 0)$ to $2k \neq 0$ /
  $2q \neq 0$ and prove the real $\mathcal{N}(0, 1)$ law for all $2k = 0$ / $2q = 0$ modes.
-/

public section

namespace Papers.arxiv_2506_10711

open MeasureTheory ProbabilityTheory ZMod AddChar Finset
open scoped BigOperators NNReal

/-! ### Unitary 1D and 2D Discrete Fourier Transforms -/

section UnitaryDFT

/-- Unitary 1D discrete Fourier transform of a real signal `ε : ZMod N → ℝ`, scaled by
$N^{-1/2}$ so white noise of unit variance maps to unit-variance spectral noise. -/
noncomputable def unitaryDft1D {N : ℕ} [NeZero N] (ε : ZMod N → ℝ) (k : ZMod N) : ℂ :=
  ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹ * ZMod.dft (fun j ↦ (ε j : ℂ)) k

theorem unitaryDft1D_def {N : ℕ} [NeZero N] (ε : ZMod N → ℝ) (k : ZMod N) :
    unitaryDft1D ε k = ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹ * ZMod.dft (fun j ↦ (ε j : ℂ)) k := by rfl

/-- Unitary 2D discrete Fourier transform of a real grid `ε : ZMod N₁ × ZMod N₂ → ℝ`, scaled by
$(N_1 N_2)^{-1/2}$. -/
noncomputable def unitaryDft2D {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (ε : ZMod N₁ × ZMod N₂ → ℝ) (q : ZMod N₁ × ZMod N₂) : ℂ :=
  ((Real.sqrt ((N₁ * N₂ : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ * ZMod.dft2D (fun p ↦ (ε p : ℂ)) q

theorem unitaryDft2D_def {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (ε : ZMod N₁ × ZMod N₂ → ℝ) (q : ZMod N₁ × ZMod N₂) :
    unitaryDft2D ε q =
      ((Real.sqrt ((N₁ * N₂ : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ * ZMod.dft2D (fun p ↦ (ε p : ℂ)) q := by rfl

private noncomputable def phaseAngle1D (N : ℕ) (a : ZMod N) : ℝ :=
  2 * Real.pi * (a.val : ℝ) / (N : ℝ)

private lemma stdAddChar_eq_cos_add_sin_I {N : ℕ} [NeZero N] (a : ZMod N) :
    (stdAddChar a : ℂ) =
      (Real.cos (phaseAngle1D N a) : ℂ) + (Real.sin (phaseAngle1D N a) : ℂ) * Complex.I := by
  rw [stdAddChar_apply, toCircle_apply]
  have h : (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (N : ℂ)) =
      (phaseAngle1D N a : ℂ) * Complex.I := by
    simp only [phaseAngle1D, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
    ring
  rw [h, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma stdAddChar_neg_eq_cos_sub_sin_I {N : ℕ} [NeZero N] (a : ZMod N) :
    (stdAddChar (-a) : ℂ) =
      (Real.cos (phaseAngle1D N a) : ℂ) - (Real.sin (phaseAngle1D N a) : ℂ) * Complex.I := by
  have hmul : (stdAddChar (-a) : ℂ) * (stdAddChar a : ℂ) = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  rw [stdAddChar_eq_cos_add_sin_I a] at hmul
  have hsc : ((Real.cos (phaseAngle1D N a) : ℂ) ^ 2 +
      (Real.sin (phaseAngle1D N a) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (phaseAngle1D N a)
  apply mul_right_cancel₀ (b := (Real.cos (phaseAngle1D N a) : ℂ) +
    (Real.sin (phaseAngle1D N a) : ℂ) * Complex.I)
  · intro h0
    rw [h0] at hmul
    simp at hmul
  · rw [hmul]
    symm
    calc
      ((Real.cos (phaseAngle1D N a) : ℂ) - (Real.sin (phaseAngle1D N a) : ℂ) * Complex.I) *
          ((Real.cos (phaseAngle1D N a) : ℂ) + (Real.sin (phaseAngle1D N a) : ℂ) * Complex.I)
          = (Real.cos (phaseAngle1D N a) : ℂ) ^ 2 -
              (Real.sin (phaseAngle1D N a) : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (Real.cos (phaseAngle1D N a) : ℂ) ^ 2 +
            (Real.sin (phaseAngle1D N a) : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = 1 := hsc

private lemma unitaryDft1D_re {N : ℕ} [NeZero N] (ε : ZMod N → ℝ) (k : ZMod N) :
    (unitaryDft1D ε k).re =
      ∑ j : ZMod N, (Real.sqrt (N : ℝ))⁻¹ * Real.cos (phaseAngle1D N (j * k)) * ε j := by
  rw [unitaryDft1D_def, ZMod.dft_apply, Complex.mul_re]
  have him : (((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_inv, Complex.ofReal_im]
  have hre : (((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹).re = (Real.sqrt (N : ℝ))⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hre, him, zero_mul, sub_zero, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, stdAddChar_neg_eq_cos_sub_sin_I]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma unitaryDft1D_im {N : ℕ} [NeZero N] (ε : ZMod N → ℝ) (k : ZMod N) :
    (unitaryDft1D ε k).im =
      ∑ j : ZMod N, (-(Real.sqrt (N : ℝ))⁻¹ * Real.sin (phaseAngle1D N (j * k))) * ε j := by
  rw [unitaryDft1D_def, ZMod.dft_apply, Complex.mul_im]
  have him : (((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_inv, Complex.ofReal_im]
  have hre : (((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹).re = (Real.sqrt (N : ℝ))⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hre, him, zero_mul, add_zero, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, stdAddChar_neg_eq_cos_sub_sin_I]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma unitaryDft2D_re {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (ε : ZMod N₁ × ZMod N₂ → ℝ) (q : ZMod N₁ × ZMod N₂) :
    (unitaryDft2D ε q).re =
      ∑ p : ZMod N₁ × ZMod N₂,
        (Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ *
          Real.cos (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) * ε p := by
  rw [unitaryDft2D_def, ZMod.dft2D_apply, Complex.mul_re]
  have him : (((Real.sqrt ((N₁ * N₂ : ℕ) : ℝ) : ℝ) : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_inv, Complex.ofReal_im]
  have hre : (((Real.sqrt ((N₁ * N₂ : ℕ) : ℝ) : ℝ) : ℂ)⁻¹).re =
      (Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hre, him, zero_mul, sub_zero, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_eq_mul, stdAddChar_neg_eq_cos_sub_sin_I, stdAddChar_neg_eq_cos_sub_sin_I]
  have hprod :
      (((Real.cos (phaseAngle1D N₁ (p.1 * q.1)) : ℂ) -
          (Real.sin (phaseAngle1D N₁ (p.1 * q.1)) : ℂ) * Complex.I) *
        ((Real.cos (phaseAngle1D N₂ (p.2 * q.2)) : ℂ) -
          (Real.sin (phaseAngle1D N₂ (p.2 * q.2)) : ℂ) * Complex.I) * (ε p : ℂ)).re =
        Real.cos (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) * ε p := by
    rw [Real.cos_add]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hprod, mul_assoc]

private lemma unitaryDft2D_im {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (ε : ZMod N₁ × ZMod N₂ → ℝ) (q : ZMod N₁ × ZMod N₂) :
    (unitaryDft2D ε q).im =
      ∑ p : ZMod N₁ × ZMod N₂,
        (-(Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ *
          Real.sin (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))) * ε p := by
  rw [unitaryDft2D_def, ZMod.dft2D_apply, Complex.mul_im]
  have him : (((Real.sqrt ((N₁ * N₂ : ℕ) : ℝ) : ℝ) : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_inv, Complex.ofReal_im]
  have hre : (((Real.sqrt ((N₁ * N₂ : ℕ) : ℝ) : ℝ) : ℂ)⁻¹).re =
      (Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hre, him, zero_mul, add_zero, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_eq_mul, stdAddChar_neg_eq_cos_sub_sin_I, stdAddChar_neg_eq_cos_sub_sin_I]
  have hprod :
      (((Real.cos (phaseAngle1D N₁ (p.1 * q.1)) : ℂ) -
          (Real.sin (phaseAngle1D N₁ (p.1 * q.1)) : ℂ) * Complex.I) *
        ((Real.cos (phaseAngle1D N₂ (p.2 * q.2)) : ℂ) -
          (Real.sin (phaseAngle1D N₂ (p.2 * q.2)) : ℂ) * Complex.I) * (ε p : ℂ)).im =
        -Real.sin (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) * ε p := by
    rw [Real.sin_add]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hprod]
  ring

private lemma unitaryDft2D_re_fun {Ω : Type*} {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (ε : ZMod N₁ × ZMod N₂ → Ω → ℝ) (q : ZMod N₁ × ZMod N₂) :
    (fun ω ↦ (unitaryDft2D (fun p ↦ ε p ω) q).re) =
      fun ω ↦ ∑ p : ZMod N₁ × ZMod N₂,
        ((Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ *
          Real.cos (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))) * ε p ω :=
  funext fun ω ↦ unitaryDft2D_re (fun p ↦ ε p ω) q

private lemma unitaryDft2D_im_fun {Ω : Type*} {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (ε : ZMod N₁ × ZMod N₂ → Ω → ℝ) (q : ZMod N₁ × ZMod N₂) :
    (fun ω ↦ (unitaryDft2D (fun p ↦ ε p ω) q).im) =
      fun ω ↦ ∑ p : ZMod N₁ × ZMod N₂,
        (-(Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ *
          Real.sin (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))) * ε p ω :=
  funext fun ω ↦ unitaryDft2D_im (fun p ↦ ε p ω) q

/-! ### Discrete Orthogonality of Trigonometric Modes on `ZMod N` and `ZMod N₁ × ZMod N₂` -/

private lemma sum_stdAddChar_mul {N : ℕ} [NeZero N] (t : ZMod N) :
    ∑ j : ZMod N, (stdAddChar (t * j) : ℂ) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with ht
  · simp [ht, card_univ, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N ht)

private lemma sum_cos_phaseAngle1D {N : ℕ} [NeZero N] (t : ZMod N) :
    ∑ j : ZMod N, Real.cos (phaseAngle1D N (t * j)) = if t = 0 then (N : ℝ) else 0 := by
  have h := congrArg Complex.re (sum_stdAddChar_mul t)
  rw [Complex.re_sum] at h
  have hre : (∑ j : ZMod N, (stdAddChar (t * j) : ℂ).re) =
      ∑ j : ZMod N, Real.cos (phaseAngle1D N (t * j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [stdAddChar_eq_cos_add_sin_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hre] at h
  split_ifs at h ⊢ with ht
  · simpa using h
  · simpa using h

private lemma sum_sin_phaseAngle1D {N : ℕ} [NeZero N] (t : ZMod N) :
    ∑ j : ZMod N, Real.sin (phaseAngle1D N (t * j)) = 0 := by
  have h := congrArg Complex.im (sum_stdAddChar_mul t)
  rw [Complex.im_sum] at h
  have him : (∑ j : ZMod N, (stdAddChar (t * j) : ℂ).im) =
      ∑ j : ZMod N, Real.sin (phaseAngle1D N (t * j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [stdAddChar_eq_cos_add_sin_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [him] at h
  split_ifs at h with ht
  · simpa using h
  · simpa using h

private lemma two_mul_phaseAngle1D_eq {N : ℕ} [NeZero N] (a : ZMod N) :
    ∃ m : ℤ, 2 * phaseAngle1D N a = phaseAngle1D N (2 * a) + (m : ℝ) * (2 * Real.pi) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hval : ((2 * a).val : ℤ) ≡ (2 : ℤ) * (a.val : ℤ) [ZMOD N] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simp
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hval
  refine ⟨k, ?_⟩
  have hk_real : 2 * (a.val : ℝ) - ((2 * a).val : ℝ) = (N : ℝ) * (k : ℝ) := by
    exact_mod_cast hk
  have hk' : (2 : ℝ) * (a.val : ℝ) = ((2 * a).val : ℝ) + (N : ℝ) * (k : ℝ) := by
    linarith
  simp only [phaseAngle1D]
  calc
    2 * (2 * Real.pi * (a.val : ℝ) / (N : ℝ))
        = 2 * Real.pi * (2 * (a.val : ℝ)) / (N : ℝ) := by ring
    _ = 2 * Real.pi * (((2 * a).val : ℝ) + (N : ℝ) * (k : ℝ)) / (N : ℝ) := by rw [hk']
    _ = 2 * Real.pi * ((2 * a).val : ℝ) / (N : ℝ) + (k : ℝ) * (2 * Real.pi) := by
          field_simp [hN]

private lemma cos_two_mul_phaseAngle1D {N : ℕ} [NeZero N] (a : ZMod N) :
    Real.cos (2 * phaseAngle1D N a) = Real.cos (phaseAngle1D N (2 * a)) := by
  obtain ⟨m, hm⟩ := two_mul_phaseAngle1D_eq a
  rw [hm, Real.cos_add_int_mul_two_pi]

private lemma sin_two_mul_phaseAngle1D {N : ℕ} [NeZero N] (a : ZMod N) :
    Real.sin (2 * phaseAngle1D N a) = Real.sin (phaseAngle1D N (2 * a)) := by
  obtain ⟨m, hm⟩ := two_mul_phaseAngle1D_eq a
  rw [hm, Real.sin_add_int_mul_two_pi]

private lemma sum_cos_sq_phaseAngle1D {N : ℕ} [NeZero N] (k : ZMod N) :
    ∑ j : ZMod N, Real.cos (phaseAngle1D N (j * k)) ^ 2 =
      if 2 * k = 0 then (N : ℝ) else (N : ℝ) / 2 := by
  have hcos2 : ∀ j : ZMod N,
      Real.cos (phaseAngle1D N (j * k)) ^ 2 =
        (1 + Real.cos (phaseAngle1D N ((2 * k) * j))) / 2 := by
    intro j
    have h1 := Real.cos_two_mul (phaseAngle1D N (j * k))
    have h2 : Real.cos (2 * phaseAngle1D N (j * k)) = Real.cos (phaseAngle1D N ((2 * k) * j)) := by
      rw [cos_two_mul_phaseAngle1D]
      ring_nf
    linarith
  simp_rw [hcos2, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, mul_one, sum_cos_phaseAngle1D]
  split_ifs <;> ring

private lemma sum_sin_sq_phaseAngle1D {N : ℕ} [NeZero N] (k : ZMod N) :
    ∑ j : ZMod N, Real.sin (phaseAngle1D N (j * k)) ^ 2 =
      if 2 * k = 0 then 0 else (N : ℝ) / 2 := by
  have hsin2 : ∀ j : ZMod N,
      Real.sin (phaseAngle1D N (j * k)) ^ 2 =
        (1 - Real.cos (phaseAngle1D N ((2 * k) * j))) / 2 := by
    intro j
    have h1 := Real.cos_two_mul (phaseAngle1D N (j * k))
    have hsc := Real.sin_sq_add_cos_sq (phaseAngle1D N (j * k))
    have h2 : Real.cos (2 * phaseAngle1D N (j * k)) = Real.cos (phaseAngle1D N ((2 * k) * j)) := by
      rw [cos_two_mul_phaseAngle1D]
      ring_nf
    linarith
  simp_rw [hsin2, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, mul_one, sum_cos_phaseAngle1D]
  split_ifs <;> ring

private lemma sum_cos_mul_sin_phaseAngle1D {N : ℕ} [NeZero N] (k : ZMod N) :
    ∑ j : ZMod N, Real.cos (phaseAngle1D N (j * k)) * Real.sin (phaseAngle1D N (j * k)) = 0 := by
  have hcs : ∀ j : ZMod N,
      Real.cos (phaseAngle1D N (j * k)) * Real.sin (phaseAngle1D N (j * k)) =
        Real.sin (phaseAngle1D N ((2 * k) * j)) / 2 := by
    intro j
    have h1 := Real.sin_two_mul (phaseAngle1D N (j * k))
    have h2 : Real.sin (2 * phaseAngle1D N (j * k)) = Real.sin (phaseAngle1D N ((2 * k) * j)) := by
      rw [sin_two_mul_phaseAngle1D]
      ring_nf
    linarith
  simp_rw [hcs, ← Finset.sum_div, sum_sin_phaseAngle1D, zero_div]

private lemma sum_cos_sq_phaseAngle2D {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (q : ZMod N₁ × ZMod N₂) :
    ∑ p : ZMod N₁ × ZMod N₂,
      Real.cos (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) ^ 2 =
      if 2 * q = 0 then ((N₁ * N₂ : ℕ) : ℝ) else ((N₁ * N₂ : ℕ) : ℝ) / 2 := by
  have hcos_sum :
      ∑ p : ZMod N₁ × ZMod N₂,
        Real.cos (2 * (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))) =
        if 2 * q = 0 then ((N₁ * N₂ : ℕ) : ℝ) else 0 := by
    have hterm : ∀ p : ZMod N₁ × ZMod N₂,
        Real.cos (2 * (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))) =
          Real.cos (phaseAngle1D N₁ ((2 * q.1) * p.1)) *
            Real.cos (phaseAngle1D N₂ ((2 * q.2) * p.2)) -
          Real.sin (phaseAngle1D N₁ ((2 * q.1) * p.1)) *
            Real.sin (phaseAngle1D N₂ ((2 * q.2) * p.2)) := by
      intro p
      have harg : 2 * (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) =
          2 * phaseAngle1D N₁ (p.1 * q.1) + 2 * phaseAngle1D N₂ (p.2 * q.2) := by ring
      rw [harg, Real.cos_add, cos_two_mul_phaseAngle1D, cos_two_mul_phaseAngle1D,
        sin_two_mul_phaseAngle1D, sin_two_mul_phaseAngle1D]
      ring_nf
    simp_rw [hterm, Finset.sum_sub_distrib, Fintype.sum_prod_type, ← Finset.mul_sum,
      ← Finset.sum_mul, sum_cos_phaseAngle1D, sum_sin_phaseAngle1D]
    have hq_iff : (2 * q = 0) ↔ (2 * q.1 = 0 ∧ 2 * q.2 = 0) := Prod.eq_iff_fst_eq_snd_eq
    simp only [hq_iff]
    by_cases h1 : 2 * q.1 = 0 <;> by_cases h2 : 2 * q.2 = 0 <;> simp [h1, h2, Nat.cast_mul]
  have hsq : ∀ p : ZMod N₁ × ZMod N₂,
      Real.cos (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) ^ 2 =
        (1 + Real.cos (2 * (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)))) / 2 := by
    intro p
    linarith [Real.cos_two_mul (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))]
  simp_rw [hsq, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, ZMod.card, nsmul_eq_mul, mul_one, hcos_sum]
  split_ifs <;> ring

private lemma sum_sin_sq_phaseAngle2D {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (q : ZMod N₁ × ZMod N₂) :
    ∑ p : ZMod N₁ × ZMod N₂,
      Real.sin (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) ^ 2 =
      if 2 * q = 0 then 0 else ((N₁ * N₂ : ℕ) : ℝ) / 2 := by
  have htotal : ∀ p : ZMod N₁ × ZMod N₂,
      Real.sin (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) ^ 2 =
        1 - Real.cos (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) ^ 2 := by
    intro p
    linarith [Real.sin_sq_add_cos_sq
      (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))]
  simp_rw [htotal, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    ZMod.card, nsmul_eq_mul, mul_one, sum_cos_sq_phaseAngle2D]
  split_ifs <;> ring

private lemma sum_cos_mul_sin_phaseAngle2D {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (q : ZMod N₁ × ZMod N₂) :
    ∑ p : ZMod N₁ × ZMod N₂,
      Real.cos (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) *
        Real.sin (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) = 0 := by
  have hterm : ∀ p : ZMod N₁ × ZMod N₂,
      Real.cos (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) *
        Real.sin (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) =
        (Real.sin (phaseAngle1D N₁ ((2 * q.1) * p.1)) *
          Real.cos (phaseAngle1D N₂ ((2 * q.2) * p.2)) +
          Real.cos (phaseAngle1D N₁ ((2 * q.1) * p.1)) *
            Real.sin (phaseAngle1D N₂ ((2 * q.2) * p.2))) / 2 := by
    intro p
    have h1 := Real.sin_two_mul (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))
    have harg : 2 * (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) =
        2 * phaseAngle1D N₁ (p.1 * q.1) + 2 * phaseAngle1D N₂ (p.2 * q.2) := by ring
    rw [harg, Real.sin_add, sin_two_mul_phaseAngle1D, sin_two_mul_phaseAngle1D,
      cos_two_mul_phaseAngle1D, cos_two_mul_phaseAngle1D] at h1
    rw [show 2 * (p.1 * q.1) = (2 * q.1) * p.1 by ring,
      show 2 * (p.2 * q.2) = (2 * q.2) * p.2 by ring] at h1
    linarith
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_sin_phaseAngle1D, sum_cos_phaseAngle1D]
  simp

/-! ### Gaussian Law of Finite Linear Combinations & Spectral Noise Distribution -/

section GaussianDFT

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A finite weighted sum $\sum_{i \in s} c_i X_i$ of mutually independent standard Gaussian
random variables $X_i \sim \mathcal{N}(0, 1)$ has law
$\mathcal{N}(0, \sum_{i \in s} c_i^2)$. -/
theorem hasLaw_sum_mul_gaussianReal {ι : Type*} {X : ι → Ω → ℝ}
    (hind : iIndepFun X P) (s : Finset ι)
    (hlaw : ∀ i ∈ s, HasLaw (X i) (gaussianReal 0 1) P) (c : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i ∈ s, c i * X i ω)
      (gaussianReal 0 (∑ i ∈ s, NNReal.mk (c i ^ 2) (sq_nonneg (c i)))) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨aemeasurable_const, ?_⟩
    rw [Finset.sum_empty, gaussianReal_zero_var]
    simp [Measure.map_const]
  | insert a s ha ih =>
    have hlaw' : ∀ i ∈ s, HasLaw (X i) (gaussianReal 0 1) P :=
      fun i hi ↦ hlaw i (Finset.mem_insert_of_mem hi)
    have ihs := ih hlaw'
    have ha_law : HasLaw (fun ω ↦ c a * X a ω)
        (gaussianReal 0 (NNReal.mk (c a ^ 2) (sq_nonneg (c a)))) P := by
      simpa using gaussianReal_const_mul (hlaw a (Finset.mem_insert_self a s)) (c a)
    let Y : { x : ι // x ∈ insert a s } → Ω → ℝ := fun u ω ↦ c u.1 * X u.1 ω
    have hX_sub : iIndepFun (fun (u : { x : ι // x ∈ insert a s }) ↦ X u.1) P :=
      ProbabilityTheory.iIndepFun.precomp Subtype.val_injective hind
    have hY_ind : iIndepFun Y P :=
      hX_sub.comp (γ := fun _ ↦ ℝ)
        (fun (u : { x : ι // x ∈ insert a s }) (x : ℝ) ↦ c u.1 * x)
        (fun _ ↦ measurable_const.mul measurable_id)
    have hY_meas : ∀ u : { x : ι // x ∈ insert a s }, AEMeasurable (Y u) P := fun u ↦
      aemeasurable_const.mul (hlaw u.1 u.2).aemeasurable
    let tSub : Finset { x : ι // x ∈ insert a s } :=
      s.attach.image fun u ↦ ⟨u.1, Finset.mem_insert_of_mem u.2⟩
    let aSub : { x : ι // x ∈ insert a s } := ⟨a, Finset.mem_insert_self a s⟩
    have haSub : aSub ∉ tSub := by
      simp only [tSub, aSub, Finset.mem_image, Finset.mem_attach, true_and, Subtype.mk.injEq,
        Subtype.exists, not_exists]
      intro x hx hxa
      exact ha (hxa ▸ hx)
    have hsum_tSub : (fun ω ↦ ∑ u ∈ tSub, Y u ω) = fun ω ↦ ∑ i ∈ s, c i * X i ω := by
      funext ω
      simp only [tSub, Y]
      rw [Finset.sum_image (by
        intro u _ v _ huv
        exact Subtype.ext (Subtype.mk.inj huv))]
      exact Finset.sum_attach s fun i ↦ c i * X i ω
    have hind_pair : IndepFun (fun ω ↦ c a * X a ω) (fun ω ↦ ∑ i ∈ s, c i * X i ω) P := by
      have h1 := PaperLib.ProbabilityTheory.indepFun_finset_sum_of_notMem hY_ind hY_meas haSub
      rw [hsum_tSub] at h1
      exact h1.symm
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_pair ha_law ihs
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, c i * X i ω) =
        (fun ω ↦ c a * X a ω) + (fun ω ↦ ∑ i ∈ s, c i * X i ω) :=
      funext fun ω ↦ Finset.sum_insert ha
    have hv : (∑ i ∈ insert a s, NNReal.mk (c i ^ 2) (sq_nonneg (c i))) =
        NNReal.mk (c a ^ 2) (sq_nonneg (c a)) +
          ∑ i ∈ s, NNReal.mk (c i ^ 2) (sq_nonneg (c i)) :=
      Finset.sum_insert ha
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact ha_law.aemeasurable.add ihs.aemeasurable
    · rw [hfun, hv, ← zero_add (0 : ℝ)]
      exact hmap

omit [IsProbabilityMeasure P] in
private lemma integrable_mul_of_hasLaw_gaussianReal {Y Z : Ω → ℝ}
    {vY vZ : ℝ≥0} (hY : HasLaw Y (gaussianReal 0 vY) P)
    (hZ : HasLaw Z (gaussianReal 0 vZ) P) :
    Integrable (fun ω ↦ Y ω * Z ω) P := by
  have hY2 : MemLp Y 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hY.aemeasurable).mp
      (hY.map_eq.symm ▸ memLp_id_gaussianReal 2)
  have hZ2 : MemLp Z 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hZ.aemeasurable).mp
      (hZ.map_eq.symm ▸ memLp_id_gaussianReal 2)
  exact hY2.integrable_mul hZ2

omit [IsProbabilityMeasure P] in
private lemma integrable_finset_sum_real {ι : Type*} (u : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ j ∈ u, Integrable (f j) P) :
    Integrable (fun ω ↦ ∑ j ∈ u, f j ω) P := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert b t hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

omit [IsProbabilityMeasure P] in
private lemma integral_finset_sum_real {ι : Type*} (u : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ j ∈ u, Integrable (f j) P) :
    ∫ ω, ∑ j ∈ u, f j ω ∂P = ∑ j ∈ u, ∫ ω, f j ω ∂P := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert b t hb ih =>
    have hf' : ∀ j ∈ t, Integrable (f j) P := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hb]
    rw [integral_add (hf b (Finset.mem_insert_self b t)) (integrable_finset_sum_real t hf'), ih hf']

omit [IsProbabilityMeasure P] in
private lemma integral_sum_mul_eq_zero {ι : Type*} {X : ι → Ω → ℝ}
    (hind : iIndepFun X P) (s : Finset ι)
    (hlaw : ∀ i ∈ s, HasLaw (X i) (gaussianReal 0 1) P) (a b : ι → ℝ)
    (horth : ∑ i ∈ s, a i * b i = 0) :
    ∫ ω, (∑ i ∈ s, a i * X i ω) * (∑ j ∈ s, b j * X j ω) ∂P = 0 := by
  classical
  have hmean0 : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0 := by
    intro i hi
    have hmap_int : ∫ x, x ∂(P.map (X i)) = ∫ ω, X i ω ∂P :=
      integral_map (hlaw i hi).aemeasurable aestronglyMeasurable_id
    rw [← integral_id_gaussianReal (μ := 0) (v := 1), ← (hlaw i hi).map_eq, hmap_int]
  have hvar1 : ∀ i ∈ s, ∫ ω, X i ω * X i ω ∂P = 1 := by
    intro i hi
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [← (hlaw i hi).map_eq, variance_id_map (hlaw i hi).aemeasurable,
      variance_eq_integral (hlaw i hi).aemeasurable] at hv
    simp only [hmean0 i hi, sub_zero, sq, NNReal.coe_one] at hv
    exact hv
  have hcross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, X i ω * X j ω ∂P = 0 := by
    intro i hi j hj hij
    change ∫ ω, (X i * X j) ω ∂P = 0
    rw [(ProbabilityTheory.iIndepFun.indepFun hind hij).integral_mul_eq_mul_integral
      (hlaw i hi).aemeasurable.aestronglyMeasurable
      (hlaw j hj).aemeasurable.aestronglyMeasurable, hmean0 i hi, zero_mul]
  have hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ (a i * b j) * (X i ω * X j ω)) P := by
    intro i hi j hj
    exact (integrable_mul_of_hasLaw_gaussianReal (hlaw i hi) (hlaw j hj)).const_mul _
  have hexpand : ∀ ω, (∑ i ∈ s, a i * X i ω) * (∑ j ∈ s, b j * X j ω) =
      ∑ i ∈ s, ∑ j ∈ s, (a i * b j) * (X i ω * X j ω) := by
    intro ω
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_finset_sum_real s
    (fun i hi ↦ integrable_finset_sum_real s (fun j hj ↦ hint i hi j hj))]
  have hinner : ∀ i ∈ s,
      (∫ ω, ∑ j ∈ s, (a i * b j) * (X i ω * X j ω) ∂P) = a i * b i := by
    intro i hi
    rw [integral_finset_sum_real s (fun j hj ↦ hint i hi j hj)]
    simp_rw [integral_const_mul]
    rw [Finset.sum_eq_single i]
    · rw [hvar1 i hi, mul_one]
    · intro j hj hji
      rw [hcross i hi j hj hji.symm, mul_zero]
    · intro hni
      exact False.elim (hni hi)
  rw [Finset.sum_congr rfl hinner]
  exact horth

/-- Standard circularly symmetric complex Gaussian measure $\mathcal{CN}(0, 1)$ on $\mathbb{C}$,
defined as the pushforward of $\mathcal{N}(0, 1/2) \otimes \mathcal{N}(0, 1/2)$ along
$(x, y) \mapsto x + i y$ (`aaai25.tex:581-583`). -/
noncomputable def complexStdGaussian : Measure ℂ :=
  ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map
    Complex.equivRealProdCLM.symm

theorem complexStdGaussian_def :
    complexStdGaussian =
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map
        Complex.equivRealProdCLM.symm := by rfl

omit [IsProbabilityMeasure P] in
private lemma hasGaussianLaw_sum_mul_pair_gaussianReal {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ i : ι, HasLaw (X i) (gaussianReal 0 1) P) (a b : ι → ℝ) :
    HasGaussianLaw (fun ω ↦ (∑ i : ι, a i * X i ω, ∑ i : ι, b i * X i ω)) P := by
  have hG : ∀ i : ι, HasGaussianLaw (X i) P := fun i ↦ (hlaw i).hasGaussianLaw
  have hvec : HasGaussianLaw (fun ω i ↦ X i ω) P := hind.hasGaussianLaw hG
  let L : (ι → ℝ) →L[ℝ] ℝ × ℝ :=
    ContinuousLinearMap.prod
      (∑ i : ι, a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
      (∑ i : ι, b i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
  have hL : HasGaussianLaw (L ∘ (fun ω i ↦ X i ω)) P := hvec.map L
  have hfun : (L ∘ (fun ω i ↦ X i ω)) =
      fun ω ↦ (∑ i : ι, a i * X i ω, ∑ i : ι, b i * X i ω) := by
    funext ω
    simp [L, ContinuousLinearMap.prod_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
  rwa [hfun] at hL

private lemma integral_sum_mul_gaussianReal_eq_zero {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ i : ι, HasLaw (X i) (gaussianReal 0 1) P) (c : ι → ℝ) :
    ∫ ω, ∑ i : ι, c i * X i ω ∂P = 0 := by
  have hS := hasLaw_sum_mul_gaussianReal hind Finset.univ (fun i _ ↦ hlaw i) c
  have hmap_int : ∫ x, x ∂(P.map (fun ω ↦ ∑ i : ι, c i * X i ω)) =
      ∫ ω, ∑ i : ι, c i * X i ω ∂P :=
    integral_map hS.aemeasurable aestronglyMeasurable_id
  rw [← integral_id_gaussianReal (μ := 0)
    (v := ∑ i : ι, NNReal.mk (c i ^ 2) (sq_nonneg (c i))), ← hS.map_eq, hmap_int]

private lemma covariance_sum_mul_eq_zero {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ i : ι, HasLaw (X i) (gaussianReal 0 1) P) (a b : ι → ℝ)
    (horth : ∑ i : ι, a i * b i = 0) :
    cov[fun ω ↦ ∑ i : ι, a i * X i ω, fun ω ↦ ∑ i : ι, b i * X i ω; P] = 0 := by
  have hA := integral_sum_mul_gaussianReal_eq_zero hind hlaw a
  have hB := integral_sum_mul_gaussianReal_eq_zero hind hlaw b
  simp only [covariance, hA, hB, sub_zero]
  exact integral_sum_mul_eq_zero hind Finset.univ (fun i _ ↦ hlaw i) a b horth

private lemma indepFun_sum_mul_of_orth {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ i : ι, HasLaw (X i) (gaussianReal 0 1) P) (a b : ι → ℝ)
    (horth : ∑ i : ι, a i * b i = 0) :
    IndepFun (fun ω ↦ ∑ i : ι, a i * X i ω) (fun ω ↦ ∑ i : ι, b i * X i ω) P :=
  (hasGaussianLaw_sum_mul_pair_gaussianReal hind hlaw a b).indepFun_of_covariance_eq_zero
    (covariance_sum_mul_eq_zero hind hlaw a b horth)

/-- **1D Spectral Gaussian Equivalence (Self-Conjugate Modes, `aaai25.tex:582-583`)**:
For i.i.d. standard Gaussian noise $\epsilon_0, \dots, \epsilon_{N-1} \sim \mathcal{N}(0, 1)$,
at every self-conjugate frequency $k \in \mathbb{Z}/N\mathbb{Z}$ with $2k = 0$ (including the
zero frequency $k = 0$ and the Nyquist mode $k = N/2$ for even $N$), the real part of the
unitary DFT $\tilde{\epsilon}_k$ obeys $\mathcal{N}(0, 1)$. -/
theorem unitaryDft1D_re_law_of_two_mul_eq_zero {N : ℕ} [NeZero N]
    {ε : ZMod N → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ j : ZMod N, HasLaw (ε j) (gaussianReal 0 1) P)
    {k : ZMod N} (hk : 2 * k = 0) :
    HasLaw (fun ω ↦ (unitaryDft1D (fun j ↦ ε j ω) k).re) (gaussianReal 0 1) P := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hre : (fun ω ↦ (unitaryDft1D (fun j ↦ ε j ω) k).re) =
      fun ω ↦ ∑ j : ZMod N, ((Real.sqrt (N : ℝ))⁻¹ * Real.cos (phaseAngle1D N (j * k))) * ε j ω :=
    funext fun ω ↦ unitaryDft1D_re (fun j ↦ ε j ω) k
  have hv :
      (∑ j : ZMod N,
        NNReal.mk (((Real.sqrt (N : ℝ))⁻¹ * Real.cos (phaseAngle1D N (j * k))) ^ 2)
          (sq_nonneg _)) = 1 := by
    ext
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mk, mul_pow, inv_pow, Real.sq_sqrt hN_pos.le,
      ← Finset.mul_sum, sum_cos_sq_phaseAngle1D, hk, ↓reduceIte, NNReal.coe_one]
    exact inv_mul_cancel₀ hN_pos.ne'
  rw [hre]
  exact hv ▸ hasLaw_sum_mul_gaussianReal hind Finset.univ (fun j _ ↦ hlaw j) _

/-- At every self-conjugate frequency $k$ with $2k = 0$ (including $k = 0$), the imaginary part
of $\tilde{\epsilon}_k$ vanishes identically (`aaai25.tex:582`). -/
theorem unitaryDft1D_im_eq_zero_of_two_mul_eq_zero {N : ℕ} [NeZero N]
    (ε : ZMod N → ℝ) {k : ZMod N} (hk : 2 * k = 0) :
    (unitaryDft1D ε k).im = 0 := by
  rw [unitaryDft1D_im]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hsin_sq : Real.sin (phaseAngle1D N (j * k)) ^ 2 = 0 := by
    have hsum := sum_sin_sq_phaseAngle1D k
    simp only [hk, ↓reduceIte] at hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum j (Finset.mem_univ j)
  simp [sq_eq_zero_iff.mp hsin_sq]

/-- **1D Spectral Gaussian Equivalence (Generic Modes, `aaai25.tex:581-583`)**:
For every non-self-conjugate frequency $k \in \mathbb{Z}/N\mathbb{Z}$ ($2k \neq 0$), the real
part of the unitary DFT $\tilde{\epsilon}_k$ obeys $\mathcal{N}(0, 1/2)$. -/
theorem unitaryDft1D_re_law_of_two_mul_ne_zero {N : ℕ} [NeZero N]
    {ε : ZMod N → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ j : ZMod N, HasLaw (ε j) (gaussianReal 0 1) P)
    {k : ZMod N} (hk : 2 * k ≠ 0) :
    HasLaw (fun ω ↦ (unitaryDft1D (fun j ↦ ε j ω) k).re) (gaussianReal 0 (1 / 2)) P := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hre : (fun ω ↦ (unitaryDft1D (fun j ↦ ε j ω) k).re) =
      fun ω ↦ ∑ j : ZMod N, ((Real.sqrt (N : ℝ))⁻¹ * Real.cos (phaseAngle1D N (j * k))) * ε j ω :=
    funext fun ω ↦ unitaryDft1D_re (fun j ↦ ε j ω) k
  have hv :
      (∑ j : ZMod N,
        NNReal.mk (((Real.sqrt (N : ℝ))⁻¹ * Real.cos (phaseAngle1D N (j * k))) ^ 2)
          (sq_nonneg _)) = 1 / 2 := by
    ext
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mk, mul_pow, inv_pow, Real.sq_sqrt hN_pos.le,
      ← Finset.mul_sum, sum_cos_sq_phaseAngle1D, hk, ↓reduceIte,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    field_simp [hN_pos.ne']
  rw [hre]
  exact hv ▸ hasLaw_sum_mul_gaussianReal hind Finset.univ (fun j _ ↦ hlaw j) _

/-- For every non-self-conjugate frequency $k \in \mathbb{Z}/N\mathbb{Z}$ ($2k \neq 0$), the
imaginary part of the unitary DFT $\tilde{\epsilon}_k$ obeys $\mathcal{N}(0, 1/2)$. -/
theorem unitaryDft1D_im_law_of_two_mul_ne_zero {N : ℕ} [NeZero N]
    {ε : ZMod N → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ j : ZMod N, HasLaw (ε j) (gaussianReal 0 1) P)
    {k : ZMod N} (hk : 2 * k ≠ 0) :
    HasLaw (fun ω ↦ (unitaryDft1D (fun j ↦ ε j ω) k).im) (gaussianReal 0 (1 / 2)) P := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have him : (fun ω ↦ (unitaryDft1D (fun j ↦ ε j ω) k).im) =
      fun ω ↦ ∑ j : ZMod N, (-(Real.sqrt (N : ℝ))⁻¹ * Real.sin (phaseAngle1D N (j * k))) * ε j ω :=
    funext fun ω ↦ unitaryDft1D_im (fun j ↦ ε j ω) k
  have hv :
      (∑ j : ZMod N,
        NNReal.mk ((-(Real.sqrt (N : ℝ))⁻¹ * Real.sin (phaseAngle1D N (j * k))) ^ 2)
          (sq_nonneg _)) = 1 / 2 := by
    ext
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mk, mul_pow, neg_sq, inv_pow, Real.sq_sqrt hN_pos.le,
      ← Finset.mul_sum, sum_sin_sq_phaseAngle1D, hk, ↓reduceIte,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    field_simp [hN_pos.ne']
  rw [him]
  exact hv ▸ hasLaw_sum_mul_gaussianReal hind Finset.univ (fun j _ ↦ hlaw j) _

omit [IsProbabilityMeasure P] in
/-- Zero covariance between real and imaginary parts of $\tilde{\epsilon}_k$ across all
frequencies $k \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem unitaryDft1D_cov_re_im_eq_zero {N : ℕ} [NeZero N]
    {ε : ZMod N → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ j : ZMod N, HasLaw (ε j) (gaussianReal 0 1) P)
    (k : ZMod N) :
    ∫ ω, (unitaryDft1D (fun j ↦ ε j ω) k).re * (unitaryDft1D (fun j ↦ ε j ω) k).im ∂P = 0 := by
  simp_rw [unitaryDft1D_re, unitaryDft1D_im]
  refine integral_sum_mul_eq_zero hind Finset.univ (fun j _ ↦ hlaw j) _ _ ?_
  have hterm : ∀ j : ZMod N,
      ((Real.sqrt (N : ℝ))⁻¹ * Real.cos (phaseAngle1D N (j * k))) *
        (-(Real.sqrt (N : ℝ))⁻¹ * Real.sin (phaseAngle1D N (j * k))) =
        -((Real.sqrt (N : ℝ))⁻¹ ^ 2) *
          (Real.cos (phaseAngle1D N (j * k)) * Real.sin (phaseAngle1D N (j * k))) := by
    intro j; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_cos_mul_sin_phaseAngle1D, mul_zero]

omit [IsProbabilityMeasure P] in
private lemma integral_sq_of_hasLaw_gaussianReal_zero {v : ℝ≥0} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ^ 2 ∂P = (v : ℝ) := by
  have hv := variance_id_gaussianReal (μ := 0) (v := v)
  rw [← hX.map_eq, variance_id_map hX.aemeasurable,
    variance_eq_integral hX.aemeasurable] at hv
  have hmap_int : ∫ x, x ∂(P.map X) = ∫ ω, X ω ∂P :=
    integral_map hX.aemeasurable aestronglyMeasurable_id
  have hm : ∫ ω, X ω ∂P = 0 := by
    rw [← integral_id_gaussianReal (μ := 0) (v := v), ← hX.map_eq, hmap_int]
  simpa [hm] using hv

/-- Unit expected squared modulus $\mathbb{E}[\|\tilde{\epsilon}_k\|^2] = 1$ ($\mathcal{CN}(0, 1)$
total variance) across every frequency $k \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem unitaryDft1D_integral_norm_sq {N : ℕ} [NeZero N]
    {ε : ZMod N → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ j : ZMod N, HasLaw (ε j) (gaussianReal 0 1) P)
    (k : ZMod N) :
    ∫ ω, ‖unitaryDft1D (fun j ↦ ε j ω) k‖ ^ 2 ∂P = 1 := by
  have hnorm : ∀ ω, ‖unitaryDft1D (fun j ↦ ε j ω) k‖ ^ 2 =
      (unitaryDft1D (fun j ↦ ε j ω) k).re ^ 2 +
        (unitaryDft1D (fun j ↦ ε j ω) k).im ^ 2 := fun ω ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp_rw [hnorm]
  by_cases hk : 2 * k = 0
  · have him0 : ∀ ω, (unitaryDft1D (fun j ↦ ε j ω) k).im ^ 2 = 0 := fun ω ↦ by
      rw [unitaryDft1D_im_eq_zero_of_two_mul_eq_zero _ hk]; ring
    simp_rw [him0, add_zero]
    simpa using integral_sq_of_hasLaw_gaussianReal_zero
      (unitaryDft1D_re_law_of_two_mul_eq_zero hind hlaw hk)
  · have hre_law := unitaryDft1D_re_law_of_two_mul_ne_zero hind hlaw hk
    have him_law := unitaryDft1D_im_law_of_two_mul_ne_zero hind hlaw hk
    rw [integral_add
      (by simpa [sq] using integrable_mul_of_hasLaw_gaussianReal hre_law hre_law)
      (by simpa [sq] using integrable_mul_of_hasLaw_gaussianReal him_law him_law),
      integral_sq_of_hasLaw_gaussianReal_zero hre_law,
      integral_sq_of_hasLaw_gaussianReal_zero him_law]
    norm_num

omit [IsProbabilityMeasure P] in
/-- Joint Gaussianity of the real and imaginary parts
$(\mathrm{Re}(\tilde{\epsilon}_k), \mathrm{Im}(\tilde{\epsilon}_k))$ of the 1D unitary DFT
across every frequency $k \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem unitaryDft1D_re_im_hasGaussianLaw {N : ℕ} [NeZero N]
    {ε : ZMod N → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ j : ZMod N, HasLaw (ε j) (gaussianReal 0 1) P)
    (k : ZMod N) :
    HasGaussianLaw (fun ω ↦
      ((unitaryDft1D (fun j ↦ ε j ω) k).re, (unitaryDft1D (fun j ↦ ε j ω) k).im)) P := by
  have hpair := hasGaussianLaw_sum_mul_pair_gaussianReal hind hlaw
    (fun j ↦ (Real.sqrt (N : ℝ))⁻¹ * Real.cos (phaseAngle1D N (j * k)))
    (fun j ↦ -(Real.sqrt (N : ℝ))⁻¹ * Real.sin (phaseAngle1D N (j * k)))
  have hfun :
      (fun ω ↦
        (∑ j : ZMod N, ((Real.sqrt (N : ℝ))⁻¹ * Real.cos (phaseAngle1D N (j * k))) * ε j ω,
          ∑ j : ZMod N, (-(Real.sqrt (N : ℝ))⁻¹ * Real.sin (phaseAngle1D N (j * k))) * ε j ω)) =
      fun ω ↦ ((unitaryDft1D (fun j ↦ ε j ω) k).re, (unitaryDft1D (fun j ↦ ε j ω) k).im) := by
    funext ω
    rw [unitaryDft1D_re, unitaryDft1D_im]
  rwa [hfun] at hpair

omit [IsProbabilityMeasure P] in
/-- Joint Gaussianity of the complex 1D unitary DFT mode $\tilde{\epsilon}_k \in \mathbb{C}$
across every frequency $k \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem unitaryDft1D_hasGaussianLaw {N : ℕ} [NeZero N]
    {ε : ZMod N → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ j : ZMod N, HasLaw (ε j) (gaussianReal 0 1) P)
    (k : ZMod N) :
    HasGaussianLaw (fun ω ↦ unitaryDft1D (fun j ↦ ε j ω) k) P := by
  have h := (unitaryDft1D_re_im_hasGaussianLaw hind hlaw k).map
    Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hfun :
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘
        fun ω ↦ ((unitaryDft1D (fun j ↦ ε j ω) k).re,
          (unitaryDft1D (fun j ↦ ε j ω) k).im)) =
      fun ω ↦ unitaryDft1D (fun j ↦ ε j ω) k := by
    funext ω
    simp [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im]
  rwa [hfun] at h

/-- Zero covariance
$\mathrm{Cov}(\mathrm{Re}(\tilde{\epsilon}_k), \mathrm{Im}(\tilde{\epsilon}_k)) = 0$
across all frequencies $k \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem unitaryDft1D_covariance_re_im_eq_zero {N : ℕ} [NeZero N]
    {ε : ZMod N → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ j : ZMod N, HasLaw (ε j) (gaussianReal 0 1) P)
    (k : ZMod N) :
    cov[fun ω ↦ (unitaryDft1D (fun j ↦ ε j ω) k).re,
      fun ω ↦ (unitaryDft1D (fun j ↦ ε j ω) k).im; P] = 0 := by
  have hre : (fun ω ↦ (unitaryDft1D (fun j ↦ ε j ω) k).re) =
      fun ω ↦ ∑ j : ZMod N, ((Real.sqrt (N : ℝ))⁻¹ * Real.cos (phaseAngle1D N (j * k))) * ε j ω :=
    funext fun ω ↦ unitaryDft1D_re (fun j ↦ ε j ω) k
  have him : (fun ω ↦ (unitaryDft1D (fun j ↦ ε j ω) k).im) =
      fun ω ↦ ∑ j : ZMod N, (-(Real.sqrt (N : ℝ))⁻¹ * Real.sin (phaseAngle1D N (j * k))) * ε j ω :=
    funext fun ω ↦ unitaryDft1D_im (fun j ↦ ε j ω) k
  rw [hre, him]
  refine covariance_sum_mul_eq_zero hind hlaw _ _ ?_
  have hterm : ∀ j : ZMod N,
      ((Real.sqrt (N : ℝ))⁻¹ * Real.cos (phaseAngle1D N (j * k))) *
        (-(Real.sqrt (N : ℝ))⁻¹ * Real.sin (phaseAngle1D N (j * k))) =
        -((Real.sqrt (N : ℝ))⁻¹ ^ 2) *
          (Real.cos (phaseAngle1D N (j * k)) * Real.sin (phaseAngle1D N (j * k))) := by
    intro j; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_cos_mul_sin_phaseAngle1D, mul_zero]

/-- Independence of the real and imaginary parts of $\tilde{\epsilon}_k$ (`IndepFun`) across
every frequency $k \in \mathbb{Z}/N\mathbb{Z}$, proved from joint Gaussianity and zero covariance
(`aaai25.tex:581-583`). -/
theorem unitaryDft1D_indepFun_re_im {N : ℕ} [NeZero N]
    {ε : ZMod N → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ j : ZMod N, HasLaw (ε j) (gaussianReal 0 1) P)
    (k : ZMod N) :
    IndepFun (fun ω ↦ (unitaryDft1D (fun j ↦ ε j ω) k).re)
      (fun ω ↦ (unitaryDft1D (fun j ↦ ε j ω) k).im) P :=
  (unitaryDft1D_re_im_hasGaussianLaw hind hlaw k).indepFun_of_covariance_eq_zero
    (unitaryDft1D_covariance_re_im_eq_zero hind hlaw k)

/-- **1D Full Joint Complex Normal Law (`aaai25.tex:581-583`)**:
For every non-self-conjugate frequency $k \in \mathbb{Z}/N\mathbb{Z}$ ($2k \neq 0$), the pair
$(\mathrm{Re}(\tilde{\epsilon}_k), \mathrm{Im}(\tilde{\epsilon}_k))$ has product law
$\mathcal{N}(0, 1/2) \otimes \mathcal{N}(0, 1/2)$. -/
theorem unitaryDft1D_re_im_hasLaw_of_two_mul_ne_zero {N : ℕ} [NeZero N]
    {ε : ZMod N → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ j : ZMod N, HasLaw (ε j) (gaussianReal 0 1) P)
    {k : ZMod N} (hk : 2 * k ≠ 0) :
    HasLaw (fun ω ↦
        ((unitaryDft1D (fun j ↦ ε j ω) k).re, (unitaryDft1D (fun j ↦ ε j ω) k).im))
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) P :=
  (unitaryDft1D_indepFun_re_im hind hlaw k).hasLaw_prod
    (unitaryDft1D_re_law_of_two_mul_ne_zero hind hlaw hk)
    (unitaryDft1D_im_law_of_two_mul_ne_zero hind hlaw hk)

/-- For every non-self-conjugate frequency $k \in \mathbb{Z}/N\mathbb{Z}$ ($2k \neq 0$),
$\tilde{\epsilon}_k$ has the standard circularly symmetric complex Gaussian distribution
$\mathcal{CN}(0, 1)$ (`aaai25.tex:581-583`). -/
theorem unitaryDft1D_hasLaw_complexStdGaussian_of_two_mul_ne_zero {N : ℕ} [NeZero N]
    {ε : ZMod N → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ j : ZMod N, HasLaw (ε j) (gaussianReal 0 1) P)
    {k : ZMod N} (hk : 2 * k ≠ 0) :
    HasLaw (fun ω ↦ unitaryDft1D (fun j ↦ ε j ω) k) complexStdGaussian P := by
  have hpair := unitaryDft1D_re_im_hasLaw_of_two_mul_ne_zero hind hlaw hk
  have hmap : HasLaw (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ) complexStdGaussian
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) :=
    hasLaw_map Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable
  simpa [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im] using hmap.fun_comp hpair

/-- **2D Spectral Gaussian Equivalence (`aaai25.tex:581-584`)**:
For i.i.d. $\mathcal{N}(0, 1)$ real noise on a 2D periodic grid `ZMod N₁ × ZMod N₂`, at every
self-conjugate frequency $q$ with $2q = 0$ (including the DC $[0, 0]$ mode `q = (0, 0)`), the
real part of `unitaryDft2D ε q` obeys $\mathcal{N}(0, 1)$ and the imaginary part vanishes. -/
theorem unitaryDft2D_re_law_of_two_mul_eq_zero {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {ε : ZMod N₁ × ZMod N₂ → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ p : ZMod N₁ × ZMod N₂, HasLaw (ε p) (gaussianReal 0 1) P)
    {q : ZMod N₁ × ZMod N₂} (hq : 2 * q = 0) :
    HasLaw (fun ω ↦ (unitaryDft2D (fun p ↦ ε p ω) q).re) (gaussianReal 0 1) P := by
  have hN_pos : (0 : ℝ) < ((N₁ * N₂ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (mul_pos (NeZero.pos N₁) (NeZero.pos N₂))
  have hv :
      (∑ p : ZMod N₁ × ZMod N₂,
        NNReal.mk (((Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ *
          Real.cos (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))) ^ 2)
          (sq_nonneg _)) = 1 := by
    ext
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mk, mul_pow, inv_pow, Real.sq_sqrt hN_pos.le,
      ← Finset.mul_sum, sum_cos_sq_phaseAngle2D, hq, ↓reduceIte, NNReal.coe_one]
    exact inv_mul_cancel₀ hN_pos.ne'
  rw [unitaryDft2D_re_fun]
  exact hv ▸ hasLaw_sum_mul_gaussianReal hind Finset.univ (fun p _ ↦ hlaw p) _

theorem unitaryDft2D_im_eq_zero_of_two_mul_eq_zero {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (ε : ZMod N₁ × ZMod N₂ → ℝ) {q : ZMod N₁ × ZMod N₂} (hq : 2 * q = 0) :
    (unitaryDft2D ε q).im = 0 := by
  rw [unitaryDft2D_im]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hsin_sq :
      Real.sin (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) ^ 2 = 0 := by
    have hsum := sum_sin_sq_phaseAngle2D q
    simp only [hq, ↓reduceIte] at hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _).mp hsum p (Finset.mem_univ p)
  simp [sq_eq_zero_iff.mp hsin_sq]

/-- For every non-self-conjugate 2D frequency
$q \in \mathbb{Z}/N_1\mathbb{Z} \times \mathbb{Z}/N_2\mathbb{Z}$
($2q \neq 0$), the real and imaginary parts of `unitaryDft2D ε q` each obey $\mathcal{N}(0, 1/2)$
with zero covariance and unit expected squared modulus ($\mathcal{CN}(0, 1)$). -/
theorem unitaryDft2D_re_law_of_two_mul_ne_zero {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {ε : ZMod N₁ × ZMod N₂ → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ p : ZMod N₁ × ZMod N₂, HasLaw (ε p) (gaussianReal 0 1) P)
    {q : ZMod N₁ × ZMod N₂} (hq : 2 * q ≠ 0) :
    HasLaw (fun ω ↦ (unitaryDft2D (fun p ↦ ε p ω) q).re) (gaussianReal 0 (1 / 2)) P := by
  have hN_pos : (0 : ℝ) < ((N₁ * N₂ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (mul_pos (NeZero.pos N₁) (NeZero.pos N₂))
  have hv :
      (∑ p : ZMod N₁ × ZMod N₂,
        NNReal.mk (((Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ *
          Real.cos (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))) ^ 2)
          (sq_nonneg _)) = 1 / 2 := by
    ext
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mk, mul_pow, inv_pow, Real.sq_sqrt hN_pos.le,
      ← Finset.mul_sum, sum_cos_sq_phaseAngle2D, hq, ↓reduceIte,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    field_simp [hN_pos.ne']
  rw [unitaryDft2D_re_fun]
  exact hv ▸ hasLaw_sum_mul_gaussianReal hind Finset.univ (fun p _ ↦ hlaw p) _

theorem unitaryDft2D_im_law_of_two_mul_ne_zero {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {ε : ZMod N₁ × ZMod N₂ → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ p : ZMod N₁ × ZMod N₂, HasLaw (ε p) (gaussianReal 0 1) P)
    {q : ZMod N₁ × ZMod N₂} (hq : 2 * q ≠ 0) :
    HasLaw (fun ω ↦ (unitaryDft2D (fun p ↦ ε p ω) q).im) (gaussianReal 0 (1 / 2)) P := by
  have hN_pos : (0 : ℝ) < ((N₁ * N₂ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (mul_pos (NeZero.pos N₁) (NeZero.pos N₂))
  have hv :
      (∑ p : ZMod N₁ × ZMod N₂,
        NNReal.mk ((-(Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ *
          Real.sin (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))) ^ 2)
          (sq_nonneg _)) = 1 / 2 := by
    ext
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mk, mul_pow, neg_sq, inv_pow, Real.sq_sqrt hN_pos.le,
      ← Finset.mul_sum, sum_sin_sq_phaseAngle2D, hq, ↓reduceIte,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    field_simp [hN_pos.ne']
  rw [unitaryDft2D_im_fun]
  exact hv ▸ hasLaw_sum_mul_gaussianReal hind Finset.univ (fun p _ ↦ hlaw p) _

omit [IsProbabilityMeasure P] in
theorem unitaryDft2D_cov_re_im_eq_zero {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {ε : ZMod N₁ × ZMod N₂ → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ p : ZMod N₁ × ZMod N₂, HasLaw (ε p) (gaussianReal 0 1) P)
    (q : ZMod N₁ × ZMod N₂) :
    ∫ ω, (unitaryDft2D (fun p ↦ ε p ω) q).re * (unitaryDft2D (fun p ↦ ε p ω) q).im ∂P = 0 := by
  simp_rw [unitaryDft2D_re, unitaryDft2D_im]
  refine integral_sum_mul_eq_zero hind Finset.univ (fun p _ ↦ hlaw p) _ _ ?_
  have hterm : ∀ p : ZMod N₁ × ZMod N₂,
      ((Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ *
        Real.cos (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))) *
      (-(Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ *
        Real.sin (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))) =
      -((Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ ^ 2) *
        (Real.cos (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) *
          Real.sin (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))) := by
    intro p; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_cos_mul_sin_phaseAngle2D, mul_zero]

/-- Unit expected squared modulus $\mathbb{E}[\|\tilde{\epsilon}_q\|^2] = 1$ ($\mathcal{CN}(0, 1)$
total variance) across every 2D frequency
$q \in \mathbb{Z}/N_1\mathbb{Z} \times \mathbb{Z}/N_2\mathbb{Z}$. -/
theorem unitaryDft2D_integral_norm_sq {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {ε : ZMod N₁ × ZMod N₂ → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ p : ZMod N₁ × ZMod N₂, HasLaw (ε p) (gaussianReal 0 1) P)
    (q : ZMod N₁ × ZMod N₂) :
    ∫ ω, ‖unitaryDft2D (fun p ↦ ε p ω) q‖ ^ 2 ∂P = 1 := by
  have hnorm : ∀ ω, ‖unitaryDft2D (fun p ↦ ε p ω) q‖ ^ 2 =
      (unitaryDft2D (fun p ↦ ε p ω) q).re ^ 2 +
        (unitaryDft2D (fun p ↦ ε p ω) q).im ^ 2 := fun ω ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp_rw [hnorm]
  by_cases hq : 2 * q = 0
  · have him0 : ∀ ω, (unitaryDft2D (fun p ↦ ε p ω) q).im ^ 2 = 0 := fun ω ↦ by
      rw [unitaryDft2D_im_eq_zero_of_two_mul_eq_zero _ hq]; ring
    simp_rw [him0, add_zero]
    simpa using integral_sq_of_hasLaw_gaussianReal_zero
      (unitaryDft2D_re_law_of_two_mul_eq_zero hind hlaw hq)
  · have hre_law := unitaryDft2D_re_law_of_two_mul_ne_zero hind hlaw hq
    have him_law := unitaryDft2D_im_law_of_two_mul_ne_zero hind hlaw hq
    rw [integral_add
      (by simpa [sq] using integrable_mul_of_hasLaw_gaussianReal hre_law hre_law)
      (by simpa [sq] using integrable_mul_of_hasLaw_gaussianReal him_law him_law),
      integral_sq_of_hasLaw_gaussianReal_zero hre_law,
      integral_sq_of_hasLaw_gaussianReal_zero him_law]
    norm_num

omit [IsProbabilityMeasure P] in
/-- Joint Gaussianity of the real and imaginary parts
$(\mathrm{Re}(\tilde{\epsilon}_q), \mathrm{Im}(\tilde{\epsilon}_q))$ of the 2D unitary DFT
across every frequency $q \in \mathbb{Z}/N_1\mathbb{Z} \times \mathbb{Z}/N_2\mathbb{Z}$. -/
theorem unitaryDft2D_re_im_hasGaussianLaw {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {ε : ZMod N₁ × ZMod N₂ → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ p : ZMod N₁ × ZMod N₂, HasLaw (ε p) (gaussianReal 0 1) P)
    (q : ZMod N₁ × ZMod N₂) :
    HasGaussianLaw (fun ω ↦
      ((unitaryDft2D (fun p ↦ ε p ω) q).re, (unitaryDft2D (fun p ↦ ε p ω) q).im)) P := by
  have hpair := hasGaussianLaw_sum_mul_pair_gaussianReal hind hlaw
    (fun p ↦ (Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ *
      Real.cos (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)))
    (fun p ↦ -(Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ *
      Real.sin (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)))
  have hfun :
      (fun ω ↦
        (∑ p : ZMod N₁ × ZMod N₂, ((Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ *
            Real.cos (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))) * ε p ω,
          ∑ p : ZMod N₁ × ZMod N₂, (-(Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ *
            Real.sin (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))) * ε p ω)) =
      fun ω ↦ ((unitaryDft2D (fun p ↦ ε p ω) q).re, (unitaryDft2D (fun p ↦ ε p ω) q).im) := by
    funext ω
    rw [unitaryDft2D_re, unitaryDft2D_im]
  rwa [hfun] at hpair

omit [IsProbabilityMeasure P] in
/-- Joint Gaussianity of the complex 2D unitary DFT mode $\tilde{\epsilon}_q \in \mathbb{C}$
across every frequency $q \in \mathbb{Z}/N_1\mathbb{Z} \times \mathbb{Z}/N_2\mathbb{Z}$. -/
theorem unitaryDft2D_hasGaussianLaw {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {ε : ZMod N₁ × ZMod N₂ → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ p : ZMod N₁ × ZMod N₂, HasLaw (ε p) (gaussianReal 0 1) P)
    (q : ZMod N₁ × ZMod N₂) :
    HasGaussianLaw (fun ω ↦ unitaryDft2D (fun p ↦ ε p ω) q) P := by
  have h := (unitaryDft2D_re_im_hasGaussianLaw hind hlaw q).map
    Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hfun :
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘
        fun ω ↦ ((unitaryDft2D (fun p ↦ ε p ω) q).re,
          (unitaryDft2D (fun p ↦ ε p ω) q).im)) =
      fun ω ↦ unitaryDft2D (fun p ↦ ε p ω) q := by
    funext ω
    simp [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im]
  rwa [hfun] at h

/-- Zero covariance
$\mathrm{Cov}(\mathrm{Re}(\tilde{\epsilon}_q), \mathrm{Im}(\tilde{\epsilon}_q)) = 0$
across all 2D frequencies $q \in \mathbb{Z}/N_1\mathbb{Z} \times \mathbb{Z}/N_2\mathbb{Z}$. -/
theorem unitaryDft2D_covariance_re_im_eq_zero {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {ε : ZMod N₁ × ZMod N₂ → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ p : ZMod N₁ × ZMod N₂, HasLaw (ε p) (gaussianReal 0 1) P)
    (q : ZMod N₁ × ZMod N₂) :
    cov[fun ω ↦ (unitaryDft2D (fun p ↦ ε p ω) q).re,
      fun ω ↦ (unitaryDft2D (fun p ↦ ε p ω) q).im; P] = 0 := by
  rw [unitaryDft2D_re_fun, unitaryDft2D_im_fun]
  refine covariance_sum_mul_eq_zero hind hlaw _ _ ?_
  have hterm : ∀ p : ZMod N₁ × ZMod N₂,
      ((Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ *
        Real.cos (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))) *
      (-(Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ *
        Real.sin (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))) =
      -((Real.sqrt ((N₁ * N₂ : ℕ) : ℝ))⁻¹ ^ 2) *
        (Real.cos (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2)) *
          Real.sin (phaseAngle1D N₁ (p.1 * q.1) + phaseAngle1D N₂ (p.2 * q.2))) := by
    intro p; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_cos_mul_sin_phaseAngle2D, mul_zero]

/-- Independence of the real and imaginary parts of $\tilde{\epsilon}_q$ (`IndepFun`) across
every 2D frequency $q \in \mathbb{Z}/N_1\mathbb{Z} \times \mathbb{Z}/N_2\mathbb{Z}$, proved
from joint Gaussianity and zero covariance (`aaai25.tex:581-584`). -/
theorem unitaryDft2D_indepFun_re_im {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {ε : ZMod N₁ × ZMod N₂ → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ p : ZMod N₁ × ZMod N₂, HasLaw (ε p) (gaussianReal 0 1) P)
    (q : ZMod N₁ × ZMod N₂) :
    IndepFun (fun ω ↦ (unitaryDft2D (fun p ↦ ε p ω) q).re)
      (fun ω ↦ (unitaryDft2D (fun p ↦ ε p ω) q).im) P :=
  (unitaryDft2D_re_im_hasGaussianLaw hind hlaw q).indepFun_of_covariance_eq_zero
    (unitaryDft2D_covariance_re_im_eq_zero hind hlaw q)

/-- **2D Full Joint Complex Normal Law (`aaai25.tex:581-584`)**:
For every non-self-conjugate 2D frequency
$q \in \mathbb{Z}/N_1\mathbb{Z} \times \mathbb{Z}/N_2\mathbb{Z}$ ($2q \neq 0$), the pair
$(\mathrm{Re}(\tilde{\epsilon}_q), \mathrm{Im}(\tilde{\epsilon}_q))$ has product law
$\mathcal{N}(0, 1/2) \otimes \mathcal{N}(0, 1/2)$. -/
theorem unitaryDft2D_re_im_hasLaw_of_two_mul_ne_zero {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {ε : ZMod N₁ × ZMod N₂ → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ p : ZMod N₁ × ZMod N₂, HasLaw (ε p) (gaussianReal 0 1) P)
    {q : ZMod N₁ × ZMod N₂} (hq : 2 * q ≠ 0) :
    HasLaw (fun ω ↦
        ((unitaryDft2D (fun p ↦ ε p ω) q).re, (unitaryDft2D (fun p ↦ ε p ω) q).im))
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) P :=
  (unitaryDft2D_indepFun_re_im hind hlaw q).hasLaw_prod
    (unitaryDft2D_re_law_of_two_mul_ne_zero hind hlaw hq)
    (unitaryDft2D_im_law_of_two_mul_ne_zero hind hlaw hq)

/-- For every non-self-conjugate 2D frequency
$q \in \mathbb{Z}/N_1\mathbb{Z} \times \mathbb{Z}/N_2\mathbb{Z}$ ($2q \neq 0$),
$\tilde{\epsilon}_q$ has the standard circularly symmetric complex Gaussian distribution
$\mathcal{CN}(0, 1)$ (`aaai25.tex:581-584`). -/
theorem unitaryDft2D_hasLaw_complexStdGaussian_of_two_mul_ne_zero {N₁ N₂ : ℕ}
    [NeZero N₁] [NeZero N₂]
    {ε : ZMod N₁ × ZMod N₂ → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ p : ZMod N₁ × ZMod N₂, HasLaw (ε p) (gaussianReal 0 1) P)
    {q : ZMod N₁ × ZMod N₂} (hq : 2 * q ≠ 0) :
    HasLaw (fun ω ↦ unitaryDft2D (fun p ↦ ε p ω) q) complexStdGaussian P := by
  have hpair := unitaryDft2D_re_im_hasLaw_of_two_mul_ne_zero hind hlaw hq
  have hmap : HasLaw (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ) complexStdGaussian
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) :=
    hasLaw_map Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable
  simpa [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im] using hmap.fun_comp hpair

end GaussianDFT

end UnitaryDFT

/-! ### Incompressible Navier–Stokes Continuity & Momentum Equations (Section 5.1) -/

section IncompressibleNavierStokes

/-- Spatial divergence
$\nabla \cdot \mathbf{v}(x) = \sum_{i=1}^d \frac{\partial v_i}{\partial x_i}(x)$
of a vector field $\mathbf{v} : \mathbb{R}^d \to \mathbb{R}^d$. -/
@[expose]
noncomputable def spatialDiv {d : ℕ} (v : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ v y i) x (Pi.single i 1)

theorem spatialDiv_def {d : ℕ} (v : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    spatialDiv v x = ∑ i : Fin d, fderiv ℝ (fun y ↦ v y i) x (Pi.single i 1) := by rfl

/-- Continuity-to-incompressibility derivation (`aaai25.tex:719`): if mass conservation
$\partial_t \rho + \nabla \cdot (\rho \mathbf{v}) = 0$ holds and density $\rho(t, x) = \rho_0$
is constant with $\rho_0 \neq 0$, then the velocity field is divergence-free
($\nabla \cdot \mathbf{v} = 0$). -/
theorem spatialDiv_eq_zero_of_const_density {d : ℕ}
    {ρ : ℝ → (Fin d → ℝ) → ℝ} {v : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    {ρ₀ : ℝ} (hρ_const : ∀ t x, ρ t x = ρ₀) (hρ_ne : ρ₀ ≠ 0)
    (hv_diff : ∀ t x i, DifferentiableAt ℝ (fun y ↦ v t y i) x)
    (hcont : ∀ t x, deriv (fun s ↦ ρ s x) t +
      spatialDiv (fun y ↦ ρ t y • v t y) x = 0)
    (t : ℝ) (x : Fin d → ℝ) :
    spatialDiv (v t) x = 0 := by
  have h1 := hcont t x
  have hdt : deriv (fun s ↦ ρ s x) t = 0 := by
    have : (fun s ↦ ρ s x) = fun _ ↦ ρ₀ := funext fun s ↦ hρ_const s x
    rw [this, deriv_const]
  have hdiv : spatialDiv (fun y ↦ ρ t y • v t y) x = ρ₀ * spatialDiv (v t) x := by
    simp only [spatialDiv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfn : (fun y ↦ ρ t y * v t y i) = fun y ↦ ρ₀ * v t y i :=
      funext fun y ↦ by rw [hρ_const t y]
    rw [hfn, fderiv_const_mul (hv_diff t x i), smul_apply, smul_eq_mul]
  rw [hdt, zero_add, hdiv, mul_eq_zero] at h1
  exact h1.resolve_left hρ_ne

/-- Classical incompressible Navier–Stokes system (`aaai25.tex:632`):
$\partial_t \mathbf{v} + (\mathbf{v} \cdot \nabla)\mathbf{v} =
\mu \nabla^2 \mathbf{v} - \nabla p + \mathbf{f}$
and $\nabla \cdot \mathbf{v} = 0$, together with temporal differentiability of $\mathbf{v}$,
first and second spatial differentiability of $\mathbf{v}$, and spatial differentiability of
$p$. -/
@[expose]
noncomputable def IsIncompressibleNavierStokes {d : ℕ} (μ : ℝ)
    (v f : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (p : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  (∀ t x i, DifferentiableAt ℝ (fun s ↦ v s x i) t) ∧
  (∀ t x i, DifferentiableAt ℝ (fun y ↦ v t y i) x) ∧
  (∀ t x i, DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun y ↦ v t y i) z) x) ∧
  (∀ t x, DifferentiableAt ℝ (p t) x) ∧
  (∀ t x, spatialDiv (v t) x = 0) ∧
  (∀ t x i,
    deriv (fun s ↦ v s x i) t +
      (∑ j : Fin d, v t x j * fderiv ℝ (fun y ↦ v t y i) x (Pi.single j 1)) =
      μ * (∑ j : Fin d,
        fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ v t y i) z (Pi.single j 1)) x (Pi.single j 1)) -
        fderiv ℝ (p t) x (Pi.single i 1) + f t x i)

theorem isIncompressibleNavierStokes_iff {d : ℕ} (μ : ℝ)
    (v f : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (p : ℝ → (Fin d → ℝ) → ℝ) :
    IsIncompressibleNavierStokes μ v f p ↔
      (∀ t x i, DifferentiableAt ℝ (fun s ↦ v s x i) t) ∧
      (∀ t x i, DifferentiableAt ℝ (fun y ↦ v t y i) x) ∧
      (∀ t x i, DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun y ↦ v t y i) z) x) ∧
      (∀ t x, DifferentiableAt ℝ (p t) x) ∧
      (∀ t x, spatialDiv (v t) x = 0) ∧
      (∀ t x i,
        deriv (fun s ↦ v s x i) t +
          (∑ j : Fin d, v t x j * fderiv ℝ (fun y ↦ v t y i) x (Pi.single j 1)) =
          μ * (∑ j : Fin d,
            fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ v t y i) z (Pi.single j 1)) x (Pi.single j 1)) -
            fderiv ℝ (p t) x (Pi.single i 1) + f t x i) :=
  Iff.rfl

end IncompressibleNavierStokes

end Papers.arxiv_2506_10711

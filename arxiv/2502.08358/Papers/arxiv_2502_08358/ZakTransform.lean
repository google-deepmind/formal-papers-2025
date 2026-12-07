module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Faulhuber, "Operator-isomorphism
   pairs and Zak transform methods for the study of Gabor systems", arXiv:2502.08358 (v2),
   https://arxiv.org/abs/2502.08358. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.GaussianWindow
public import PaperLib.Analysis.Gabor.ZakTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import PaperLib.Analysis.Gabor.ZibulskiZeevi
import Mathlib.Analysis.Fourier.PoissonSummation
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# The Zak Transform and Multi-Window Gabor Frame Characterization

Formalization of Sections 4 and 5 of Markus Faulhuber, *Operator-isomorphism pairs and Zak
transform methods for the study of Gabor systems* (`arXiv:2502.08358v2`): the pointwise Zak
transform $\mathcal{Z}f(x,\omega) = \sum_{k \in \mathbb{Z}} f(k-x) e^{2\pi i \omega k}$, the
lattice Zak transform $\mathcal{Z}_a$, the continuous Wiener space $W_0(\mathbb{R})$, joint
continuity, quasi-periodicity, time-frequency shift covariance, parity zeros for even and odd
windows, Poisson summation for $\mathcal{Z}f$, the unitary $L^2$ Zak transform diagonalizing the
$\mathbb{Z}^2$ Gabor frame operator, and the multi-window and single-window $\mathbb{Z}^2$ Gabor
frame criteria.

## Main declarations

- Pointwise and lattice Zak transforms: `zak`, `zak_eq_gaborZakTransform_neg`,
  `zak_eq_gaborZakTransform_of_even`, `zak_eq_exp_mul_gaborZakTransform`, `latticeZak`,
  `latticeZak_eq_zak_dilateInv`.
- Continuous Wiener space and continuity: `InWienerSpace`, `InWienerSpace.of_schwartz`,
  `InWienerSpace.continuous_zak`.
- Quasi-periodicity, covariance, and parity zeros: `zak_add_int_left`, `zak_add_one_left`,
  `zak_add_int_right`, `zak_add_one_right`, `zak_timeFreqShiftFun`,
  `zak_half_half_eq_zero_of_even`, `zak_eq_zero_of_even`, `zak_eq_zero_of_even_mem`,
  `zak_eq_zero_of_odd`, `zak_eq_zero_of_odd_mem`.
- Poisson summation for `zak`: `zak_fourier`, `zak_fourier_schwartz`,
  `zak_zero_zero_eq_zak_fourier`.
- Unitary `L²` Zak transform and `ℤ²` Gabor frame criteria: `zakLp`, `coeFn_zakLp_toLp`,
  `coeFn_zakLp_timeFreqShiftLp_int`, `zakTransformLp_frameOp_z2_ae`, `zakLp_frameOp_z2_ae`,
  `isHilbertFrame_multiZ2_iff_zak`, `not_isHilbertFrame_multiZ2_of_common_zero`,
  `isGaborFrame_one_one_iff_zak`, `not_isGaborFrame_one_one_of_zero`,
  `not_isGaborFrame_gaussianWindow_one_one`, `not_zak_add_one_left_neg_sign`.

## Source correspondence

From `Zak_SampTA_Faulhuber.tex` (`arXiv:2502.08358v2`, Sections 4–5):
- `eq:Zak` (line 214): `zak`, `zak_eq_gaborZakTransform_neg`, `zak_eq_gaborZakTransform_of_even`.
- Equations (218), (220), and (224) (lines 218–224): `zakLp`, `zakLp_frameOp_z2_ae`,
  `zakTransformLp_frameOp_z2_ae`, `isHilbertFrame_multiZ2_iff_zak`,
  `not_isHilbertFrame_multiZ2_of_common_zero`, `isGaborFrame_one_one_iff_zak`,
  `not_isGaborFrame_one_one_of_zero`.
- Equation (228) (line 228): `latticeZak`, `latticeZak_eq_zak_dilateInv`.
- Equations (236)–(238) (lines 236–238): `InWienerSpace`, `InWienerSpace.continuous_zak`.
- Equations (242)–(243) (lines 242–243): `zak_add_one_left`, `zak_add_int_left`,
  `zak_add_one_right`, `zak_add_int_right`.
- Equation (247) (line 247): `zak_timeFreqShiftFun`.
- `eq:zero_even` (line 253): `zak_half_half_eq_zero_of_even`, `zak_eq_zero_of_even`,
  `zak_eq_zero_of_even_mem`.
- `eq:zero_odd` (line 258): `zak_eq_zero_of_odd`, `zak_eq_zero_of_odd_mem`.
- `eq:Zak_PSF` (line 266): `zak_fourier`, `zak_fourier_schwartz`, `zak_zero_zero_eq_zak_fourier`.

## Formalization Notes

Two sign conventions in `Zak_SampTA_Faulhuber.tex`
(`arXiv:2502.08358v2`) are corrected to match the defining formula `eq:Zak`
($\mathcal{Z}f(x,\omega) = \sum_{k \in \mathbb{Z}} f(k-x) e^{2\pi i \omega k}$):
1. Equation (242) writes $\mathcal{Z}f(x+1,\omega) = e^{-2\pi i \omega}\mathcal{Z}f(x,\omega)$.
   Substituting $k - (x+1) = (k-1) - x$ in `eq:Zak` produces the positive phase factor
   $e^{+2\pi i \omega}\mathcal{Z}f(x,\omega)$ (`zak_add_one_left`; refuted for the negative sign
   by `not_zak_add_one_left_neg_sign`).
2. Equation (`\label{eq:Zak_PSF}`, line 266) writes
   $\mathcal{Z}f(x,\omega) = e^{-2\pi i x\omega}\mathcal{Z}\widehat{f}(-\omega,x)$. Applying Poisson
   summation to $t \mapsto f(t-x) e^{2\pi i \omega t}$ yields
   $\mathcal{Z}f(x,\omega) = e^{+2\pi i x\omega}\mathcal{Z}\widehat{f}(\omega,-x)$ (`zak_fourier`).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate SchwartzMap

namespace Papers.arxiv_2502_08358

private lemma norm_exp_two_pi_I_mul (a b : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ) =
    ((2 * Real.pi * a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma exp_two_pi_I_int_mul (n : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma sub_floor_mem_Ico (x : ℝ) : x - (⌊x⌋ : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩

/-! ### Pointwise Zak transform and bridge to `Gabor.zakTransform` -/

/-- Pointwise Zak transform `(Z f)(x, ω) = ∑' k : ℤ, f (k - x) * exp (2π i ω k)`. -/
def zak (f : ℝ → ℂ) (x ω : ℝ) : ℂ :=
  ∑' k : ℤ, f (k - x) * Complex.exp (2 * Real.pi * Complex.I * ω * k)

/-- Definitional equation for `zak`. -/
theorem zak_def (f : ℝ → ℂ) (x ω : ℝ) :
    zak f x ω = ∑' k : ℤ, f (k - x) * Complex.exp (2 * Real.pi * Complex.I * ω * k) := by rfl

/-- Evaluation formula for `zak`. -/
@[simp, grind =]
theorem zak_apply (f : ℝ → ℂ) (x ω : ℝ) :
    zak f x ω = ∑' k : ℤ, f (k - x) * Complex.exp (2 * Real.pi * Complex.I * ω * k) := by rfl

/-- Bridge to `Gabor.zakTransform`: `zak f x ω = Gabor.zakTransform f (-x) (-ω)`. -/
theorem zak_eq_gaborZakTransform_neg (f : ℝ → ℂ) (x ω : ℝ) :
    zak f x ω = Gabor.zakTransform f (-x) (-ω) := by
  rw [zak_def, Gabor.zakTransform_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg, Complex.ofReal_neg]
  congr 1 <;> (congr 1; ring)

/-- For even functions `f (-t) = f t`, `zak` agrees identically with `Gabor.zakTransform`. -/
theorem zak_eq_gaborZakTransform_of_even {f : ℝ → ℂ} (heven : ∀ t : ℝ, f (-t) = f t)
    (x ω : ℝ) : zak f x ω = Gabor.zakTransform f x ω := by
  rw [zak_eq_gaborZakTransform_neg, Gabor.zakTransform_neg_left_of_even heven, neg_neg]

/-- Unit-square shift identity relating `zak f x ω` to `Gabor.zakTransform f (1 - x) (1 - ω)`. -/
theorem zak_eq_exp_mul_gaborZakTransform (f : ℝ → ℂ) (x ω : ℝ) :
    zak f x ω = Complex.exp (2 * Real.pi * Complex.I * ω) *
      Gabor.zakTransform f (1 - x) (1 - ω) := by
  rw [zak_eq_gaborZakTransform_neg,
    show (-ω : ℝ) = (1 - ω) + ((-1 : ℤ) : ℝ) by push_cast; ring,
    Gabor.zakTransform_add_int_right,
    show (-x : ℝ) = (1 - x) + ((-1 : ℤ) : ℝ) by push_cast; ring,
    Gabor.zakTransform_add_int_left]
  congr 1
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * ((1 - ω : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) by push_cast; ring,
    Complex.exp_add, exp_two_pi_I_int_mul (-1), mul_one]

/-- The Zak transform of the zero function vanishes identically. -/
theorem zak_zero (x ω : ℝ) : zak (0 : ℝ → ℂ) x ω = 0 := by simp

/-- Scalar homogeneity of the pointwise Zak transform. -/
theorem zak_const_mul (c : ℂ) (f : ℝ → ℂ) (x ω : ℝ) :
    zak (fun t ↦ c * f t) x ω = c * zak f x ω := by
  simp only [zak_def, mul_assoc, tsum_mul_left]

/-- For `f ∈ W(L∞, ℓ¹)`, the defining series of `zak f x ω` is summable everywhere. -/
theorem summable_zakTerm {f : ℝ → ℂ} (hf : Gabor.MemWienerShiftSpace f) (x ω : ℝ) :
    Summable (fun k : ℤ ↦ f (k - x) * Complex.exp (2 * Real.pi * Complex.I * ω * k)) := by
  refine (hf.summable_zakTerm (-x) (-ω)).comp_injective neg_injective |>.congr fun k ↦ ?_
  simp only [Function.comp_apply, Int.cast_neg, Complex.ofReal_neg]
  congr 1 <;> (congr 1; ring)

/-- Additivity of the pointwise Zak transform under summability of both Zak series. -/
theorem zak_add {f₁ f₂ : ℝ → ℂ} {x ω : ℝ}
    (h₁ : Summable (fun k : ℤ ↦ f₁ (k - x) * Complex.exp (2 * Real.pi * Complex.I * ω * k)))
    (h₂ : Summable (fun k : ℤ ↦ f₂ (k - x) * Complex.exp (2 * Real.pi * Complex.I * ω * k))) :
    zak (fun t ↦ f₁ t + f₂ t) x ω = zak f₁ x ω + zak f₂ x ω := by
  simp only [zak_def, add_mul]
  exact h₁.tsum_add h₂

/-! ### Lattice Zak transform -/

/-- Lattice Zak transform `(Z_a f)(x, ω) = √a * ∑' k : ℤ, f (a * k - x) * exp (2π i a k ω)`. -/
def latticeZak (a : ℝ) (f : ℝ → ℂ) (x ω : ℝ) : ℂ :=
  (Real.sqrt a : ℂ) * ∑' k : ℤ, f (a * k - x) * Complex.exp (2 * Real.pi * Complex.I * a * k * ω)

/-- Definitional equation for `latticeZak`. -/
theorem latticeZak_def (a : ℝ) (f : ℝ → ℂ) (x ω : ℝ) :
    latticeZak a f x ω =
      (Real.sqrt a : ℂ) * ∑' k : ℤ,
        f (a * k - x) * Complex.exp (2 * Real.pi * Complex.I * a * k * ω) := by rfl

/-- Evaluation formula for `latticeZak`. -/
@[simp, grind =]
theorem latticeZak_apply (a : ℝ) (f : ℝ → ℂ) (x ω : ℝ) :
    latticeZak a f x ω =
      (Real.sqrt a : ℂ) * ∑' k : ℤ,
        f (a * k - x) * Complex.exp (2 * Real.pi * Complex.I * a * k * ω) := by rfl

/-- Reduction of the lattice Zak transform for `a > 0` to the standard Zak transform of the
inverse-dilated window `D_{a⁻¹} f`. -/
theorem latticeZak_eq_zak_dilateInv {a : ℝ} (ha : 0 < a) (f : ℝ → ℂ) (x ω : ℝ) :
    latticeZak a f x ω = zak (Gabor.dilateFun a⁻¹ f) (x / a) (a * ω) := by
  rw [latticeZak_def, zak_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [Gabor.dilateFun_apply, Real.sqrt_inv, Complex.ofReal_inv, inv_inv,
    div_inv_eq_mul, sub_mul, div_mul_cancel₀ _ ha.ne', mul_comm _ a,
    mul_assoc (Real.sqrt a : ℂ) (f (a * k - x))]
  refine congrArg (fun z ↦ (Real.sqrt a : ℂ) * (f (a * k - x) * Complex.exp z)) ?_
  push_cast
  ring

/-- At `a = 1`, `latticeZak 1 f x ω` coincides with `zak f x ω`. -/
theorem latticeZak_one (f : ℝ → ℂ) (x ω : ℝ) : latticeZak 1 f x ω = zak f x ω := by
  simpa using latticeZak_eq_zak_dilateInv zero_lt_one f x ω

/-! ### Continuous Wiener space `W₀(ℝ)` and joint continuity -/

/-- Continuous Wiener space `W₀(ℝ) = C(ℝ, ℂ) ∩ W(L∞, ℓ¹)`. -/
def InWienerSpace (f : ℝ → ℂ) : Prop :=
  Continuous f ∧ Gabor.MemWienerShiftSpace f

/-- Definitional equation for `InWienerSpace`. -/
theorem inWienerSpace_def (f : ℝ → ℂ) :
    InWienerSpace f = (Continuous f ∧ Gabor.MemWienerShiftSpace f) := by rfl

/-- Characterization of `InWienerSpace`. -/
@[simp, grind =]
theorem inWienerSpace_iff {f : ℝ → ℂ} :
    InWienerSpace f ↔ Continuous f ∧ Gabor.MemWienerShiftSpace f := by rfl

/-- Functions in `W₀(ℝ)` are continuous. -/
theorem InWienerSpace.continuous {f : ℝ → ℂ} (hf : InWienerSpace f) : Continuous f := hf.1

/-- Functions in `W₀(ℝ)` belong to the Wiener shift space `W(L∞, ℓ¹)`. -/
theorem InWienerSpace.memWienerShiftSpace {f : ℝ → ℂ} (hf : InWienerSpace f) :
    Gabor.MemWienerShiftSpace f := hf.2

/-- Every Schwartz function `φ : 𝓢(ℝ, ℂ)` belongs to `W₀(ℝ)`. -/
theorem InWienerSpace.of_schwartz (φ : 𝓢(ℝ, ℂ)) : InWienerSpace (φ : ℝ → ℂ) := by
  refine ⟨φ.continuous, Gabor.memWienerShiftSpace_of_inv_one_add_sq
    φ.continuous.aestronglyMeasurable
    (C := (SchwartzMap.seminorm ℝ 0 0) φ + (SchwartzMap.seminorm ℝ 2 0) φ)
    (by positivity) fun x ↦ ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have h0 : ‖φ x‖ ≤ (SchwartzMap.seminorm ℝ 0 0) φ := by
    simpa using φ.le_seminorm ℝ 0 0 x
  have h2 : |x| ^ 2 * ‖φ x‖ ≤ (SchwartzMap.seminorm ℝ 2 0) φ := by
    simpa [Real.norm_eq_abs] using φ.le_seminorm ℝ 2 0 x
  have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  nlinarith [norm_nonneg (φ x)]

/-- Joint continuity of `zak f` on `ℝ × ℝ` for every `f ∈ W₀(ℝ)`. -/
theorem InWienerSpace.continuous_zak {f : ℝ → ℂ} (hf : InWienerSpace f) :
    Continuous (fun p : ℝ × ℝ ↦ zak f p.1 p.2) := by
  have h := (hf.memWienerShiftSpace.continuous_zakTransform hf.continuous).comp
    (continuous_fst.neg.prodMk continuous_snd.neg)
  refine h.congr fun p ↦ ?_
  exact (zak_eq_gaborZakTransform_neg f p.1 p.2).symm

/-! ### Quasi-periodicity, time-frequency covariance, and parity zeros -/

/-- Integer quasi-periodicity of `zak` in the time variable:
`(Z f)(x + n, ω) = exp (2π i n ω) * (Z f)(x, ω)`. -/
theorem zak_add_int_left (f : ℝ → ℂ) (x ω : ℝ) (n : ℤ) :
    zak f (x + n) ω = Complex.exp (2 * Real.pi * Complex.I * n * ω) * zak f x ω := by
  rw [zak_eq_gaborZakTransform_neg, zak_eq_gaborZakTransform_neg,
    show -(x + (n : ℝ)) = (-x) + ((-n : ℤ) : ℝ) by push_cast; ring,
    Gabor.zakTransform_add_int_left]
  congr 2
  push_cast
  ring

/-- Unit quasi-periodicity of `zak` in the time variable:
`(Z f)(x + 1, ω) = exp (2π i ω) * (Z f)(x, ω)`. -/
theorem zak_add_one_left (f : ℝ → ℂ) (x ω : ℝ) :
    zak f (x + 1) ω = Complex.exp (2 * Real.pi * Complex.I * ω) * zak f x ω := by
  simpa using zak_add_int_left f x ω 1

/-- Integer periodicity of `zak` in the frequency variable: `(Z f)(x, ω + n) = (Z f)(x, ω)`. -/
theorem zak_add_int_right (f : ℝ → ℂ) (x ω : ℝ) (n : ℤ) :
    zak f x (ω + n) = zak f x ω := by
  rw [zak_eq_gaborZakTransform_neg, zak_eq_gaborZakTransform_neg,
    show -(ω + (n : ℝ)) = (-ω) + ((-n : ℤ) : ℝ) by push_cast; ring,
    Gabor.zakTransform_add_int_right]

/-- Unit periodicity of `zak` in the frequency variable: `(Z f)(x, ω + 1) = (Z f)(x, ω)`. -/
theorem zak_add_one_right (f : ℝ → ℂ) (x ω : ℝ) :
    zak f x (ω + 1) = zak f x ω := by
  simpa using zak_add_int_right f x ω 1

/-- Time-frequency shift covariance of `zak`:
`(Z (M_η T_ξ f))(x, ω) = exp (-2π i x η) * (Z f)(x + ξ, ω + η)`. -/
theorem zak_timeFreqShiftFun (ξ η : ℝ) (f : ℝ → ℂ) (x ω : ℝ) :
    zak (Gabor.timeFreqShiftFun ξ η f) x ω =
      Complex.exp (-2 * Real.pi * Complex.I * x * η) * zak f (x + ξ) (ω + η) := by
  simp only [zak_def, Gabor.timeFreqShiftFun_apply, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [show (k : ℝ) - x - ξ = (k : ℝ) - (x + ξ) by ring,
    mul_right_comm _ (f ((k : ℝ) - (x + ξ))),
    ← Complex.exp_add,
    show 2 * (Real.pi : ℂ) * Complex.I * (η : ℂ) * (((k : ℝ) - x : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (k : ℂ) =
      -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (η : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((ω + η : ℝ) : ℂ) * (k : ℂ) by
      push_cast; ring,
    Complex.exp_add]
  ring

/-- Every even function `f (-t) = f t` satisfies `(Z f)(1/2, 1/2) = 0`. -/
theorem zak_half_half_eq_zero_of_even {f : ℝ → ℂ} (heven : ∀ t : ℝ, f (-t) = f t) :
    zak f (1 / 2) (1 / 2) = 0 := by
  have h1 : zak f (1 / 2) (1 / 2) = -zak f (1 / 2) (1 / 2) := by
    calc zak f (1 / 2) (1 / 2)
        = zak f (-(1 / 2) + 1) (1 / 2) := by norm_num
      _ = Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℝ)) *
            zak f (-(1 / 2)) (1 / 2) := zak_add_one_left f (-(1 / 2)) (1 / 2)
      _ = -zak f (-(1 / 2)) (1 / 2) := by
            rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
              push_cast; ring, Complex.exp_pi_mul_I, neg_one_mul]
      _ = -zak f (1 / 2) (1 / 2) := by
            congr 1
            rw [zak_eq_gaborZakTransform_of_even heven, zak_eq_gaborZakTransform_of_even heven]
            exact Gabor.zakTransform_neg_left_half_of_even heven (1 / 2)
  exact CharZero.eq_neg_self_iff.mp h1

/-- Vanishing of `zak f` on `(ℤ + 1/2)²` for every even function `f (-t) = f t`. -/
theorem zak_eq_zero_of_even {f : ℝ → ℂ} (heven : ∀ t : ℝ, f (-t) = f t) (m n : ℤ) :
    zak f (m + 1 / 2) (n + 1 / 2) = 0 := by
  rw [add_comm (m : ℝ) (1 / 2), zak_add_int_left, add_comm (n : ℝ) (1 / 2), zak_add_int_right,
    zak_half_half_eq_zero_of_even heven, mul_zero]

/-- Set-membership form of `zak_eq_zero_of_even` on `(ℤ + 1/2)²`. -/
theorem zak_eq_zero_of_even_mem {f : ℝ → ℂ} (heven : ∀ t : ℝ, f (-t) = f t) {x ω : ℝ}
    (hx : ∃ m : ℤ, x = (m : ℝ) + 1 / 2) (hω : ∃ n : ℤ, ω = (n : ℝ) + 1 / 2) :
    zak f x ω = 0 := by
  rcases hx with ⟨m, rfl⟩
  rcases hω with ⟨n, rfl⟩
  exact zak_eq_zero_of_even heven m n

private lemma zak_neg_self_of_odd {f : ℝ → ℂ} (hodd : ∀ t : ℝ, f (-t) = -f t) (x ω : ℝ) :
    zak f (-x) (-ω) = -zak f x ω := by
  have h1 : zak (fun t ↦ f (-t)) x ω = -zak f x ω := by
    simp_rw [hodd]
    simpa only [neg_one_mul] using zak_const_mul (-1) f x ω
  rw [← h1, zak_eq_gaborZakTransform_neg (fun t ↦ f (-t)), Gabor.zakTransform_comp_neg,
    zak_eq_gaborZakTransform_neg]

/-- Vanishing of `zak f` on `(1/2 ℤ)² \ (ℤ + 1/2)²` for every odd function `f (-t) = -f t`. -/
theorem zak_eq_zero_of_odd {f : ℝ → ℂ} (hodd : ∀ t : ℝ, f (-t) = -f t) {a b : ℤ}
    (hab : ¬ (Odd a ∧ Odd b)) :
    zak f ((a : ℝ) / 2) ((b : ℝ) / 2) = 0 := by
  have h00 : zak f 0 0 = 0 := by
    have hneg0 := zak_neg_self_of_odd hodd 0 0
    simp only [neg_zero] at hneg0
    exact CharZero.eq_neg_self_iff.mp hneg0
  have h10 : zak f (1 / 2) 0 = 0 := by
    have hneg := zak_neg_self_of_odd hodd (1 / 2) 0
    simp only [neg_zero] at hneg
    have hshift := zak_add_one_left f (-(1 / 2)) 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hshift
    exact CharZero.eq_neg_self_iff.mp (hshift.trans hneg)
  have h01 : zak f 0 (1 / 2) = 0 := by
    have hneg := zak_neg_self_of_odd hodd 0 (1 / 2)
    simp only [neg_zero] at hneg
    have hshift := zak_add_one_right f 0 (-(1 / 2))
    simp only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hshift
    exact CharZero.eq_neg_self_iff.mp (hshift.trans hneg)
  rcases Int.even_or_odd a with ⟨m, rfl⟩ | ha_odd
  · rcases Int.even_or_odd b with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hx : ((m + m : ℤ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
      have hω : ((n + n : ℤ) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
      rw [hx, hω, show (m : ℝ) = 0 + (m : ℝ) by ring, show (n : ℝ) = 0 + (n : ℝ) by ring,
        zak_add_int_left, zak_add_int_right, h00, mul_zero]
    · have hx : ((m + m : ℤ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
      have hω : ((2 * n + 1 : ℤ) : ℝ) / 2 = (1 / 2 : ℝ) + (n : ℝ) := by push_cast; ring
      rw [hx, hω, show (m : ℝ) = 0 + (m : ℝ) by ring,
        zak_add_int_left, zak_add_int_right, h01, mul_zero]
  · have hb_even : Even b := by
      rcases Int.even_or_odd b with he | ho
      · exact he
      · exact absurd ⟨ha_odd, ho⟩ hab
    rcases ha_odd with ⟨m, rfl⟩
    rcases hb_even with ⟨n, rfl⟩
    have hx : ((2 * m + 1 : ℤ) : ℝ) / 2 = (1 / 2 : ℝ) + (m : ℝ) := by push_cast; ring
    have hω : ((n + n : ℤ) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
    rw [hx, hω, show (n : ℝ) = 0 + (n : ℝ) by ring,
      zak_add_int_left, zak_add_int_right, h10, mul_zero]

/-- Set-membership form of `zak_eq_zero_of_odd` on `(1/2 ℤ)² \ (ℤ + 1/2)²`. -/
theorem zak_eq_zero_of_odd_mem {f : ℝ → ℂ} (hodd : ∀ t : ℝ, f (-t) = -f t) {x ω : ℝ}
    (hx : ∃ a : ℤ, x = (a : ℝ) / 2) (hω : ∃ b : ℤ, ω = (b : ℝ) / 2)
    (hnot : ¬ ((∃ m : ℤ, x = (m : ℝ) + 1 / 2) ∧ (∃ n : ℤ, ω = (n : ℝ) + 1 / 2))) :
    zak f x ω = 0 := by
  rcases hx with ⟨a, rfl⟩
  rcases hω with ⟨b, rfl⟩
  refine zak_eq_zero_of_odd hodd fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ hnot ⟨⟨m, ?_⟩, ⟨n, ?_⟩⟩
  · subst hm; push_cast; ring
  · subst hn; push_cast; ring

/-! ### Poisson summation formula for the Zak transform -/

private lemma fourier_timeFreqShiftFun_pt (x ω : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (Gabor.timeFreqShiftFun x ω f) ξ =
      Complex.exp (2 * Real.pi * Complex.I * x * ω) *
        Gabor.timeFreqShiftFun ω (-x) (𝓕 f) ξ := by
  simp only [Real.fourier_eq', Gabor.timeFreqShiftFun_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial]
  rw [← integral_add_right_eq_self _ x, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [add_sub_cancel_right]
  rw [← mul_assoc, ← Complex.exp_add,
    show (↑(-2 * Real.pi * (ξ * (y + x))) * Complex.I +
      2 * Real.pi * Complex.I * ω * ↑(y + x) : ℂ) =
      2 * Real.pi * Complex.I * x * ω + (2 * Real.pi * Complex.I * ↑(-x : ℝ) * ξ +
        ↑(-2 * Real.pi * ((ξ - ω) * y)) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_add]
  ring

private lemma memWienerShiftSpace_translateFun {f : ℝ → ℂ} (hf : Gabor.MemWienerShiftSpace f)
    (a : ℝ) : Gabor.MemWienerShiftSpace (Gabor.translateFun a f) := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := Gabor.memWienerShiftSpace_iff.mp hf
  let k₀ : ℤ := ⌊a⌋
  let frac : ℝ := a - (k₀ : ℝ)
  have hfrac0 : 0 ≤ frac := sub_nonneg.mpr (Int.floor_le a)
  have hfrac1 : frac < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one a)
  refine Gabor.memWienerShiftSpace_iff.mpr ⟨by
      rw [show Gabor.translateFun a f = f ∘ (fun x : ℝ ↦ x - a) from
        funext fun _ ↦ Gabor.translateFun_apply a f _]
      exact hmeas.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume a).quasiMeasurePreserving,
    fun k ↦ w (k - k₀) + w (k - k₀ - 1), fun _ ↦ add_nonneg (hw0 _) (hw0 _),
    ((Equiv.subRight k₀).summable_iff.mpr hwsum).add
      (((Equiv.subRight (k₀ + 1)).summable_iff.mpr hwsum).congr fun _ ↦ by simp [sub_sub]),
    fun k x hx ↦ ?_⟩
  rw [Gabor.translateFun_apply]
  by_cases hle : frac ≤ x
  · rw [show x + (k : ℝ) - a = (x - frac) + ((k - k₀ : ℤ) : ℝ) by dsimp [frac]; push_cast; ring]
    exact (hbound (k - k₀) (x - frac) ⟨sub_nonneg.mpr hle, by linarith [hx.2]⟩).trans
      (le_add_of_nonneg_right (hw0 _))
  · rw [show x + (k : ℝ) - a = (x - frac + 1) + ((k - k₀ - 1 : ℤ) : ℝ) by
      dsimp [frac]; push_cast; ring]
    exact (hbound (k - k₀ - 1) (x - frac + 1) ⟨by linarith [hx.1], by linarith⟩).trans
      (le_add_of_nonneg_left (hw0 _))

private lemma summable_compacts_of_memWienerShiftSpace {g : C(ℝ, ℂ)}
    (hg : Gabor.MemWienerShiftSpace g) (K : TopologicalSpace.Compacts ℝ) :
    Summable (fun n : ℤ ↦ ‖(g.comp (ContinuousMap.addRight n)).restrict K‖) := by
  obtain ⟨_, w, hw0, hwsum, hbound⟩ := Gabor.memWienerShiftSpace_iff.mp hg
  obtain ⟨r, hr⟩ := K.isCompact.isBounded.subset_closedBall 0
  rw [Real.closedBall_eq_Icc, zero_add, zero_sub] at hr
  let N : ℤ := ⌈max r 1⌉ + 1
  let u : ℤ → ℝ := fun n ↦ ∑ j ∈ Finset.Ico (-N) N, w (j + n)
  have hu_sum : Summable u :=
    summable_sum fun j _ ↦ (Equiv.addLeft j).summable_iff.mpr hwsum
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hu_sum
  rw [ContinuousMap.norm_le _ (Finset.sum_nonneg fun _ _ ↦ hw0 _)]
  rintro ⟨y, hy⟩
  simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addRight]
  have hy_mem := hr hy
  have h1 : (1 : ℝ) ≤ (⌈max r 1⌉ : ℝ) := (le_max_right r 1).trans (Int.le_ceil _)
  have h2 : r ≤ (⌈max r 1⌉ : ℝ) := (le_max_left r 1).trans (Int.le_ceil _)
  have hfl_mem : ⌊y⌋ ∈ Finset.Ico (-N) N := by
    refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
    · exact_mod_cast (show ((-N : ℤ) : ℝ) ≤ (⌊y⌋ : ℝ) by
        dsimp only [N]; push_cast; linarith [hy_mem.1, Int.sub_one_lt_floor y])
    · exact_mod_cast (show (⌊y⌋ : ℝ) < (N : ℝ) by
        dsimp only [N]; push_cast; linarith [hy_mem.2, Int.floor_le y])
  have hgn : ‖g (y + (n : ℝ))‖ ≤ w (⌊y⌋ + n) := by
    simpa only [show (y - (⌊y⌋ : ℝ)) + ((⌊y⌋ + n : ℤ) : ℝ) = y + (n : ℝ) by push_cast; ring] using
      hbound (⌊y⌋ + n) (y - ⌊y⌋) (sub_floor_mem_Ico y)
  exact hgn.trans (Finset.single_le_sum (f := fun j ↦ w (j + n)) (fun j _ ↦ hw0 (j + n)) hfl_mem)

/-- **Poisson summation formula for the Zak transform**: for `f, 𝓕 f ∈ W₀(ℝ)`,
`(Z f)(x, ω) = exp (2π i x ω) * (Z (𝓕 f))(ω, -x)`. -/
theorem zak_fourier {f : ℝ → ℂ} (hf : InWienerSpace f) (hFf : InWienerSpace (𝓕 f))
    (x ω : ℝ) :
    zak f x ω = Complex.exp (2 * Real.pi * Complex.I * x * ω) * zak (𝓕 f) ω (-x) := by
  let gFun : ℝ → ℂ := Gabor.timeFreqShiftFun x ω f
  have hg_cont : Continuous gFun := by
    have hf_cont : Continuous f := hf.continuous
    dsimp only [gFun]
    simp only [Gabor.timeFreqShiftFun_def, Gabor.modulateFun_def, Gabor.translateFun_def]
    fun_prop
  let gC : C(ℝ, ℂ) := ⟨gFun, hg_cont⟩
  have hg_wiener : Gabor.MemWienerShiftSpace gFun := by
    obtain ⟨_, w, hw0, hwsum, hbound⟩ := Gabor.memWienerShiftSpace_iff.mp
      (memWienerShiftSpace_translateFun hf.memWienerShiftSpace x)
    refine Gabor.memWienerShiftSpace_iff.mpr ⟨hg_cont.aestronglyMeasurable, w, hw0, hwsum,
      fun k t ht ↦ ?_⟩
    dsimp only [gFun]
    rw [Gabor.timeFreqShiftFun_apply, norm_mul, norm_exp_two_pi_I_mul, one_mul]
    simpa only [Gabor.translateFun_apply] using hbound k t ht
  have hFg_sum : Summable (fun n : ℤ ↦ 𝓕 (gC : ℝ → ℂ) n) := by
    have hnorm : Summable (fun n : ℤ ↦ ‖𝓕 (gC : ℝ → ℂ) n‖) := by
      refine ((hFf.memWienerShiftSpace.summable_norm_shift (-ω)).comp_injective
        neg_injective).congr fun n ↦ ?_
      simp only [Function.comp_apply, gC, ContinuousMap.coe_mk, gFun, fourier_timeFreqShiftFun_pt,
        Gabor.timeFreqShiftFun_apply, norm_mul, norm_exp_two_pi_I_mul, one_mul]
      refine congrArg (fun z : ℝ ↦ ‖𝓕 f z‖) ?_
      push_cast
      ring
    exact hnorm.of_norm
  have hpois := Real.tsum_eq_tsum_fourier
    (summable_compacts_of_memWienerShiftSpace hg_wiener) hFg_sum 0
  have hlhs : ∑' n : ℤ, (gC : ℝ → ℂ) (0 + n) = zak f x ω := by
    rw [zak_def]
    refine tsum_congr fun n ↦ ?_
    simp only [gC, ContinuousMap.coe_mk, gFun, Gabor.timeFreqShiftFun_apply, zero_add,
      Complex.ofReal_intCast]
    ring
  have hrhs : ∑' n : ℤ, 𝓕 (gC : ℝ → ℂ) n * fourier n ((0 : ℝ) : UnitAddCircle) =
      Complex.exp (2 * Real.pi * Complex.I * x * ω) * zak (𝓕 f) ω (-x) := by
    rw [zak_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [fourier_coe_apply, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero,
      mul_one, gC, ContinuousMap.coe_mk, gFun, fourier_timeFreqShiftFun_pt,
      Gabor.timeFreqShiftFun_apply, Complex.ofReal_intCast]
    ring
  rw [← hlhs, ← hrhs]
  exact hpois

/-- Poisson summation for the Zak transform of a Schwartz function `φ : 𝓢(ℝ, ℂ)`. -/
theorem zak_fourier_schwartz (φ : 𝓢(ℝ, ℂ)) (x ω : ℝ) :
    zak (φ : ℝ → ℂ) x ω =
      Complex.exp (2 * Real.pi * Complex.I * x * ω) * zak (𝓕 (φ : ℝ → ℂ)) ω (-x) := by
  have hF : (𝓕 (φ : ℝ → ℂ)) = (𝓕 φ : 𝓢(ℝ, ℂ)) := rfl
  rw [hF]
  exact zak_fourier (InWienerSpace.of_schwartz φ) (InWienerSpace.of_schwartz (𝓕 φ)) x ω

/-- At the origin `(0, 0)`, `(Z f)(0, 0) = (Z (𝓕 f))(0, 0)` for `f, 𝓕 f ∈ W₀(ℝ)`. -/
theorem zak_zero_zero_eq_zak_fourier {f : ℝ → ℂ} (hf : InWienerSpace f)
    (hFf : InWienerSpace (𝓕 f)) :
    zak f 0 0 = zak (𝓕 f) 0 0 := by
  simpa using zak_fourier hf hFf 0 0

/-! ### Unitary `L²` Zak transform and multi-window `ℤ²` Gabor frame criterion -/

private lemma isFiniteMeasure_unitSquare : IsFiniteMeasure Gabor.unitSquareMeasure := by
  have h1 : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  rw [Gabor.unitSquareMeasure_def]
  infer_instance

private lemma measurePreserving_unitSquareReflect :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (1 - p.1, 1 - p.2))
      Gabor.unitSquareMeasure Gabor.unitSquareMeasure := by
  have h1 : MeasurePreserving (fun x : ℝ ↦ 1 - x)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
    have hmp : MeasurePreserving (fun x : ℝ ↦ 1 - x) volume volume := by
      have hcomp : MeasurePreserving (fun x : ℝ ↦ 1 + -x) volume volume :=
        (measurePreserving_add_left (volume : Measure ℝ) 1).comp
          (Measure.measurePreserving_neg (volume : Measure ℝ))
      simpa only [sub_eq_add_neg] using hcomp
    have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext x
      simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hres := hmp.restrict_preimage_emb (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
      (Set.Ioo (0 : ℝ) 1)
    rwa [hpre] at hres
  rw [Gabor.unitSquareMeasure_def]
  exact h1.prod h1

private def unitSquareReflectLp :
    Lp ℂ 2 Gabor.unitSquareMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 Gabor.unitSquareMeasure :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_unitSquareReflect
    measurePreserving_unitSquareReflect (.of_eq (funext fun p ↦ by simp))

private def unitSquarePhaseSym : Lp ℂ ∞ Gabor.unitSquareMeasure :=
  (memLp_top_of_bound (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * p.2)).aestronglyMeasurable 1
    (.of_forall fun p ↦ by
      simpa [mul_one] using (norm_exp_two_pi_I_mul 1 p.2).le)).toLp
    (fun p : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * p.2))

private def unitSquareNegPhaseSym : Lp ℂ ∞ Gabor.unitSquareMeasure :=
  (memLp_top_of_bound (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (-(2 * Real.pi * Complex.I * p.2))).aestronglyMeasurable 1
    (.of_forall fun p ↦ by
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) * ((-p.2 : ℝ) : ℂ) by push_cast; ring]
      exact (norm_exp_two_pi_I_mul 1 (-p.2)).le)).toLp
    (fun p : ℝ × ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * p.2)))

private lemma coeFn_unitSquarePhaseSym :
    (⇑unitSquarePhaseSym : ℝ × ℝ → ℂ) =ᵐ[Gabor.unitSquareMeasure]
      fun p : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * p.2) :=
  MemLp.coeFn_toLp _

private lemma coeFn_unitSquareNegPhaseSym :
    (⇑unitSquareNegPhaseSym : ℝ × ℝ → ℂ) =ᵐ[Gabor.unitSquareMeasure]
      fun p : ℝ × ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * p.2)) :=
  MemLp.coeFn_toLp _

private def unitSquarePhaseLp :
    Lp ℂ 2 Gabor.unitSquareMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 Gabor.unitSquareMeasure :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := (Lp.multiplicationOperator (E := ℂ) unitSquarePhaseSym).toLinearMap
      norm_map' := Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
        (coeFn_unitSquarePhaseSym.mono fun p hp ↦ by
          rw [hp]
          simpa [mul_one] using norm_exp_two_pi_I_mul 1 p.2) }
    (Lp.multiplicationOperator (E := ℂ) unitSquareNegPhaseSym).toLinearMap
    (LinearMap.ext fun F ↦ Lp.ext (by
      filter_upwards [Lp.multiplicationOperator_ae unitSquarePhaseSym
          (Lp.multiplicationOperator (E := ℂ) unitSquareNegPhaseSym F),
        Lp.multiplicationOperator_ae unitSquareNegPhaseSym F,
        coeFn_unitSquarePhaseSym, coeFn_unitSquareNegPhaseSym] with p h1 h2 hp hnp
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply,
        smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2, hp, hnp, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
        one_mul]))
    (LinearMap.ext fun F ↦ Lp.ext (by
      filter_upwards [Lp.multiplicationOperator_ae unitSquareNegPhaseSym
          (Lp.multiplicationOperator (E := ℂ) unitSquarePhaseSym F),
        Lp.multiplicationOperator_ae unitSquarePhaseSym F,
        coeFn_unitSquarePhaseSym, coeFn_unitSquareNegPhaseSym] with p h1 h2 hp hnp
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply,
        smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2, hp, hnp, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
        one_mul]))

/-- Unitary `L²` Zak transform `Z : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²([0, 1) × [0, 1), ℂ)` associated with
`zak f x ω = ∑' k : ℤ, f (k - x) * exp (2π i ω k)`. -/
def zakLp : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 Gabor.unitSquareMeasure :=
  Gabor.zakTransformLp.trans (unitSquareReflectLp.trans unitSquarePhaseLp)

private lemma coeFn_zakLp_eq_exp_mul_zakTransformLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(zakLp f) : ℝ × ℝ → ℂ) =ᵐ[Gabor.unitSquareMeasure]
      fun p : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * p.2) *
        (⇑(Gabor.zakTransformLp f) : ℝ × ℝ → ℂ) (1 - p.1, 1 - p.2) := by
  have href :
      (⇑(unitSquareReflectLp (Gabor.zakTransformLp f)) : ℝ × ℝ → ℂ) =ᵐ[Gabor.unitSquareMeasure]
        fun p : ℝ × ℝ ↦ (⇑(Gabor.zakTransformLp f) : ℝ × ℝ → ℂ) (1 - p.1, 1 - p.2) := by
    simpa [unitSquareReflectLp, Function.comp_def] using
      Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ measurePreserving_unitSquareReflect
        measurePreserving_unitSquareReflect (.of_eq (funext fun p ↦ by simp))
        (Gabor.zakTransformLp f)
  filter_upwards [Lp.multiplicationOperator_ae unitSquarePhaseSym
      (unitSquareReflectLp (Gabor.zakTransformLp f)),
    coeFn_unitSquarePhaseSym, href] with p h1 hp h2
  simp only [zakLp, LinearIsometryEquiv.trans_apply, unitSquarePhaseLp,
    LinearIsometryEquiv.coe_ofLinearIsometry, LinearIsometry.coe_mk,
    ContinuousLinearMap.coe_coe, smul_eq_mul] at h1 ⊢
  rw [h1, hp, h2]

/-- Almost-everywhere agreement of `zakLp` with the pointwise Zak transform `zak` on `W(L∞, ℓ¹)`. -/
theorem coeFn_zakLp_toLp {g : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace g) :
    (⇑(zakLp (hg.memLp_two.toLp g)) : ℝ × ℝ → ℂ) =ᵐ[Gabor.unitSquareMeasure]
      fun p ↦ zak g p.1 p.2 := by
  have href := measurePreserving_unitSquareReflect.quasiMeasurePreserving.ae_eq_comp
    (Gabor.coeFn_zakTransformLp_toLp hg)
  filter_upwards [coeFn_zakLp_eq_exp_mul_zakTransformLp (hg.memLp_two.toLp g), href] with p h1 h2
  simp only [Function.comp_apply] at h2
  rw [h1, h2, zak_eq_exp_mul_gaborZakTransform]

/-- Almost-everywhere intertwining of integer time-frequency shifts under `zakLp`:
`Z (M_m T_k f)(x, ω) = exp (2π i (k ω - m x)) * (Z f)(x, ω)`. -/
theorem coeFn_zakLp_timeFreqShiftLp_int (k m : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(zakLp (Gabor.timeFreqShiftLp (k : ℝ) (m : ℝ) f)) : ℝ × ℝ → ℂ) =ᵐ[Gabor.unitSquareMeasure]
      fun p ↦ Complex.exp (2 * Real.pi * Complex.I * (k * p.2 - m * p.1)) * zakLp f p := by
  have href := measurePreserving_unitSquareReflect.quasiMeasurePreserving.ae_eq_comp
    (Gabor.coeFn_zakTransformLp_timeFreqShiftLp_int k m f)
  filter_upwards [coeFn_zakLp_eq_exp_mul_zakTransformLp (Gabor.timeFreqShiftLp (k : ℝ) (m : ℝ) f),
    coeFn_zakLp_eq_exp_mul_zakTransformLp f, href] with p h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1, h3, h2, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hint : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m - k : ℤ) : ℂ)) = 1 :=
    exp_two_pi_I_int_mul (m - k)
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * ((1 - p.1 : ℝ) : ℂ) -
        (k : ℂ) * ((1 - p.2 : ℝ) : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * (p.2 : ℂ) - (m : ℂ) * (p.1 : ℂ)) +
        2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) +
      2 * (Real.pi : ℂ) * Complex.I * ((m - k : ℤ) : ℂ) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, hint, mul_one]

private lemma integrable_norm_sq_zakTransform_mul {g : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace g)
    (w : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun p : ℝ × ℝ ↦ ‖Gabor.zakTransform g p.1 p.2‖ ^ 2 *
      ‖(⇑(Gabor.zakTransformLp w) : ℝ × ℝ → ℂ) p‖ ^ 2) Gabor.unitSquareMeasure := by
  obtain ⟨_, b, hb0, hbsum, hbound⟩ := Gabor.memWienerShiftSpace_iff.mp hg
  have hmeas_z : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ‖Gabor.zakTransform g p.1 p.2‖ ^ 2) Gabor.unitSquareMeasure := by
    refine ((Lp.aestronglyMeasurable
      (Gabor.zakTransformLp (hg.memLp_two.toLp g))).norm.pow 2).congr ?_
    exact (Gabor.coeFn_zakTransformLp_toLp hg).mono fun p hp ↦ by simp [hp]
  have hIco : ∀ᵐ p ∂Gabor.unitSquareMeasure, p.1 ∈ Set.Ico (0 : ℝ) 1 := by
    rw [Gabor.unitSquareMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)
  refine ((Lp.memLp (Gabor.zakTransformLp w)).norm.integrable_sq.const_mul
    ((∑' m : ℤ, b m) ^ 2)).mono'
    (hmeas_z.mul ((Lp.aestronglyMeasurable (Gabor.zakTransformLp w)).norm.pow 2))
    (hIco.mono fun p hp ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hle : ‖Gabor.zakTransform g p.1 p.2‖ ≤ ∑' m : ℤ, b m := by
    rw [Gabor.zakTransform_def]
    have hnorm_sum : Summable (fun m : ℤ ↦
        ‖g (p.1 - m) * Complex.exp (2 * Real.pi * Complex.I * m * p.2)‖) :=
      (hg.summable_norm_shift p.1).congr fun m ↦ by
        rw [norm_mul, ← Complex.ofReal_intCast, norm_exp_two_pi_I_mul, mul_one]
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans ((hnorm_sum.tsum_le_tsum (fun m ↦ ?_)
      ((Equiv.neg ℤ).summable_iff.mpr hbsum)).trans_eq ((Equiv.neg ℤ).tsum_eq b))
    rw [norm_mul, ← Complex.ofReal_intCast, norm_exp_two_pi_I_mul, mul_one, Function.comp_apply,
      Equiv.neg_apply]
    simpa only [show p.1 + ((-m : ℤ) : ℝ) = p.1 - (m : ℝ) by push_cast; ring] using
      hbound (-m) p.1 hp
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma hasSum_norm_inner_z2_eq_integral {g : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace g)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun km : ℤ × ℤ ↦
        ‖⟪Gabor.timeFreqShiftLp (km.1 : ℝ) (km.2 : ℝ) (hg.memLp_two.toLp g), f⟫_ℂ‖ ^ 2)
      (∫ p : ℝ × ℝ, ‖Gabor.zakTransform g p.1 p.2‖ ^ 2 *
        ‖(⇑(Gabor.zakTransformLp f) : ℝ × ℝ → ℂ) p‖ ^ 2 ∂Gabor.unitSquareMeasure) := by
  have h := Gabor.hasSum_norm_inner_gaborSystemLp_rat_one_zibulskiZeevi hg zero_lt_one zero_lt_one f
  simp only [Nat.cast_one, div_one, one_mul, Finset.univ_unique,
    Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, CharP.cast_eq_zero,
    add_zero, Gabor.zibulskiZeeviMatrix_apply, sub_zero, norm_mul, norm_star, mul_pow,
    Gabor.gaborSystemLp_apply] at h
  have hset :
      (∫ p : ℝ × ℝ, ‖Gabor.zakTransform g p.1 p.2‖ ^ 2 *
        ‖(⇑(Gabor.zakTransformLp f) : ℝ × ℝ → ℂ) p‖ ^ 2 ∂Gabor.unitSquareMeasure) =
      ∫ u in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
        ‖Gabor.zakTransform g u.1 u.2‖ ^ 2 *
          ‖(⇑(Gabor.zakTransformLp f) : ℝ × ℝ → ℂ) (u.1, u.2)‖ ^ 2 := by
    rw [← setIntegral_univ]
    congr 1
    rw [Gabor.unitSquareMeasure_def, Measure.prod_restrict, Measure.restrict_univ,
      ← Measure.volume_eq_prod ℝ ℝ]
  exact hset ▸ h

private lemma hasSum_sesqui_inner_z2_eq_integral {g : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace g)
    (h f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun km : ℤ × ℤ ↦
        star ⟪Gabor.timeFreqShiftLp (km.1 : ℝ) (km.2 : ℝ) (hg.memLp_two.toLp g), h⟫_ℂ *
          ⟪Gabor.timeFreqShiftLp (km.1 : ℝ) (km.2 : ℝ) (hg.memLp_two.toLp g), f⟫_ℂ)
      (∫ p : ℝ × ℝ, ((‖Gabor.zakTransform g p.1 p.2‖ ^ 2 : ℝ) : ℂ) *
        (star ((⇑(Gabor.zakTransformLp h) : ℝ × ℝ → ℂ) p) *
          (⇑(Gabor.zakTransformLp f) : ℝ × ℝ → ℂ) p) ∂Gabor.unitSquareMeasure) := by
  let u : ℤ × ℤ → Lp ℂ 2 (volume : Measure ℝ) := fun km ↦
    Gabor.timeFreqShiftLp (km.1 : ℝ) (km.2 : ℝ) (hg.memLp_two.toLp g)
  let Z : Lp ℂ 2 (volume : Measure ℝ) → ℝ × ℝ → ℂ := fun w p ↦
    (⇑(Gabor.zakTransformLp w) : ℝ × ℝ → ℂ) p
  let Q : Lp ℂ 2 (volume : Measure ℝ) := h + f
  let R : Lp ℂ 2 (volume : Measure ℝ) := h - f
  let S : Lp ℂ 2 (volume : Measure ℝ) := h + Complex.I • f
  let T : Lp ℂ 2 (volume : Measure ℝ) := h - Complex.I • f
  have hQ := hasSum_norm_inner_z2_eq_integral hg Q
  have hR := hasSum_norm_inner_z2_eq_integral hg R
  have hS := hasSum_norm_inner_z2_eq_integral hg S
  have hT := hasSum_norm_inner_z2_eq_integral hg T
  have hpol_c : ∀ a b : ℂ, star a * b =
      (((‖a + b‖ ^ 2 - ‖a - b‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖a + Complex.I * b‖ ^ 2 - ‖a - Complex.I * b‖ ^ 2 : ℝ) : ℂ)) / 4 := by
    intro a b
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.star_def]
    apply Complex.ext <;> simp <;> ring
  have hterm : ∀ km : ℤ × ℤ,
      star ⟪u km, h⟫_ℂ * ⟪u km, f⟫_ℂ =
        (((‖⟪u km, Q⟫_ℂ‖ ^ 2 - ‖⟪u km, R⟫_ℂ‖ ^ 2 : ℝ) : ℂ) -
          Complex.I * ((‖⟪u km, S⟫_ℂ‖ ^ 2 - ‖⟪u km, T⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) / 4 := by
    intro km
    rw [hpol_c ⟪u km, h⟫_ℂ ⟪u km, f⟫_ℂ]
    simp only [Q, R, S, T, inner_add_right, inner_sub_right, inner_smul_right]
  have hcomb : HasSum (fun km : ℤ × ℤ ↦
      (((‖⟪u km, Q⟫_ℂ‖ ^ 2 - ‖⟪u km, R⟫_ℂ‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖⟪u km, S⟫_ℂ‖ ^ 2 - ‖⟪u km, T⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) / 4)
      ((((∫ p, ‖Gabor.zakTransform g p.1 p.2‖ ^ 2 * ‖Z Q p‖ ^ 2 ∂Gabor.unitSquareMeasure -
          ∫ p, ‖Gabor.zakTransform g p.1 p.2‖ ^ 2 * ‖Z R p‖ ^ 2 ∂Gabor.unitSquareMeasure : ℝ) : ℂ) -
        Complex.I *
          ((∫ p, ‖Gabor.zakTransform g p.1 p.2‖ ^ 2 * ‖Z S p‖ ^ 2 ∂Gabor.unitSquareMeasure -
            ∫ p, ‖Gabor.zakTransform g p.1 p.2‖ ^ 2 * ‖Z T p‖ ^ 2
              ∂Gabor.unitSquareMeasure : ℝ) : ℂ)) /
        4) := by
    have h1 := Complex.ofRealCLM.hasSum (hQ.sub hR)
    have h2 := (Complex.ofRealCLM.hasSum (hS.sub hT)).mul_left Complex.I
    exact (h1.sub h2).div_const 4
  have hint_Q := integrable_norm_sq_zakTransform_mul hg Q
  have hint_R := integrable_norm_sq_zakTransform_mul hg R
  have hint_S := integrable_norm_sq_zakTransform_mul hg S
  have hint_T := integrable_norm_sq_zakTransform_mul hg T
  have hint_eq :
      ((((∫ p, ‖Gabor.zakTransform g p.1 p.2‖ ^ 2 * ‖Z Q p‖ ^ 2 ∂Gabor.unitSquareMeasure -
          ∫ p, ‖Gabor.zakTransform g p.1 p.2‖ ^ 2 * ‖Z R p‖ ^ 2 ∂Gabor.unitSquareMeasure : ℝ) : ℂ) -
        Complex.I *
          ((∫ p, ‖Gabor.zakTransform g p.1 p.2‖ ^ 2 * ‖Z S p‖ ^ 2 ∂Gabor.unitSquareMeasure -
            ∫ p, ‖Gabor.zakTransform g p.1 p.2‖ ^ 2 * ‖Z T p‖ ^ 2
              ∂Gabor.unitSquareMeasure : ℝ) : ℂ)) /
        4) =
      ∫ p : ℝ × ℝ, ((‖Gabor.zakTransform g p.1 p.2‖ ^ 2 : ℝ) : ℂ) *
        (star (Z h p) * Z f p) ∂Gabor.unitSquareMeasure := by
    rw [← integral_sub hint_Q hint_R, ← integral_sub hint_S hint_T,
      ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul Complex.I]
    have hsub_int :
        (∫ p : ℝ × ℝ,
          ((‖Gabor.zakTransform g p.1 p.2‖ ^ 2 * ‖Z Q p‖ ^ 2 -
            ‖Gabor.zakTransform g p.1 p.2‖ ^ 2 * ‖Z R p‖ ^ 2 : ℝ) : ℂ)
          ∂Gabor.unitSquareMeasure) -
        (∫ p : ℝ × ℝ, Complex.I *
          ((‖Gabor.zakTransform g p.1 p.2‖ ^ 2 * ‖Z S p‖ ^ 2 -
            ‖Gabor.zakTransform g p.1 p.2‖ ^ 2 * ‖Z T p‖ ^ 2 : ℝ) : ℂ)
          ∂Gabor.unitSquareMeasure) =
        ∫ p : ℝ × ℝ,
          (((‖Gabor.zakTransform g p.1 p.2‖ ^ 2 * ‖Z Q p‖ ^ 2 -
            ‖Gabor.zakTransform g p.1 p.2‖ ^ 2 * ‖Z R p‖ ^ 2 : ℝ) : ℂ) -
          Complex.I * ((‖Gabor.zakTransform g p.1 p.2‖ ^ 2 * ‖Z S p‖ ^ 2 -
            ‖Gabor.zakTransform g p.1 p.2‖ ^ 2 * ‖Z T p‖ ^ 2 : ℝ) : ℂ))
          ∂Gabor.unitSquareMeasure :=
      (integral_sub (hint_Q.sub hint_R).ofReal
        ((hint_S.sub hint_T).ofReal.const_mul Complex.I)).symm
    rw [hsub_int, ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (Gabor.zakTransformLp h) (Gabor.zakTransformLp f),
      Lp.coeFn_sub (Gabor.zakTransformLp h) (Gabor.zakTransformLp f),
      Lp.coeFn_add (Gabor.zakTransformLp h) (Complex.I • Gabor.zakTransformLp f),
      Lp.coeFn_sub (Gabor.zakTransformLp h) (Complex.I • Gabor.zakTransformLp f),
      Lp.coeFn_smul Complex.I (Gabor.zakTransformLp f)] with p hQp hRp hSp hTp hIp
    simp only [Z, Q, R, S, T, map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at *
    rw [hQp, hRp, hSp, hTp, hIp, hpol_c (Z h p) (Z f p)]
    push_cast
    ring
  rw [hint_eq] at hcomb
  exact hcomb.congr_fun fun km ↦ by simpa only [u, Q, R, S, T] using hterm km

private lemma memLp_top_norm_sq_zakTransform {g : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace g) :
    MemLp (fun p : ℝ × ℝ ↦ ((‖Gabor.zakTransform g p.1 p.2‖ ^ 2 : ℝ) : ℂ)) ⊤
      Gabor.unitSquareMeasure := by
  have := isFiniteMeasure_unitSquare
  obtain ⟨_, w, hw0, hwsum, hbound⟩ := Gabor.memWienerShiftSpace_iff.mp hg
  have hae := Gabor.coeFn_zakTransformLp_toLp hg
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ((‖Gabor.zakTransform g p.1 p.2‖ ^ 2 : ℝ) : ℂ)) Gabor.unitSquareMeasure := by
    refine (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (Gabor.zakTransformLp (hg.memLp_two.toLp g))).norm.pow 2)).congr ?_
    exact hae.mono fun p hp ↦ by simp [hp]
  have hIco : ∀ᵐ p ∂Gabor.unitSquareMeasure, p.1 ∈ Set.Ico (0 : ℝ) 1 := by
    rw [Gabor.unitSquareMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)
  refine memLp_top_of_bound hmeas ((∑' m : ℤ, w m) ^ 2) (hIco.mono fun p hp ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖Gabor.zakTransform g p.1 p.2‖ ≤ ∑' m : ℤ, w m := by
    rw [Gabor.zakTransform_def]
    have hnorm_sum : Summable (fun m : ℤ ↦
        ‖g (p.1 - m) * Complex.exp (2 * Real.pi * Complex.I * m * p.2)‖) :=
      (hg.summable_norm_shift p.1).congr fun m ↦ by
        rw [norm_mul, ← Complex.ofReal_intCast, norm_exp_two_pi_I_mul, mul_one]
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans ((hnorm_sum.tsum_le_tsum (fun m ↦ ?_)
      ((Equiv.neg ℤ).summable_iff.mpr hwsum)).trans_eq ((Equiv.neg ℤ).tsum_eq w))
    rw [norm_mul, ← Complex.ofReal_intCast, norm_exp_two_pi_I_mul, mul_one, Function.comp_apply,
      Equiv.neg_apply]
    simpa only [show p.1 + ((-m : ℤ) : ℝ) = p.1 - (m : ℝ) by push_cast; ring] using
      hbound (-m) p.1 hp
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Diagonalization of the `ℤ²` Gabor frame operator under `Gabor.zakTransformLp`:
`Gabor.zakTransformLp (S_{g, ℤ²} f) = |Gabor.zakTransform g|² * Gabor.zakTransformLp f` a.e. on
`[0, 1) × [0, 1)`. -/
theorem zakTransformLp_frameOp_z2_ae {g : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace g) {B : ℝ}
    (hb : InnerProductSpace.IsBesselFamily ℂ
      (fun km : ℤ × ℤ ↦ Gabor.timeFreqShiftLp (km.1 : ℝ) (km.2 : ℝ) (hg.memLp_two.toLp g)) B)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(Gabor.zakTransformLp (hb.frameCLM f)) : ℝ × ℝ → ℂ) =ᵐ[Gabor.unitSquareMeasure]
      fun p ↦ ((‖Gabor.zakTransform g p.1 p.2‖ ^ 2 : ℝ) : ℂ) * Gabor.zakTransformLp f p := by
  let φ : ℝ × ℝ → ℂ := fun p ↦ ((‖Gabor.zakTransform g p.1 p.2‖ ^ 2 : ℝ) : ℂ)
  have hφ_top := memLp_top_norm_sq_zakTransform hg
  let M : Lp ℂ 2 Gabor.unitSquareMeasure :=
    Lp.multiplicationOperator (E := ℂ) (hφ_top.toLp φ) (Gabor.zakTransformLp f)
  have hEq : Gabor.zakTransformLp (hb.frameCLM f) = M := by
    refine ext_inner_left ℂ fun H ↦ ?_
    let h : Lp ℂ 2 (volume : Measure ℝ) := Gabor.zakTransformLp.symm H
    have hH : Gabor.zakTransformLp h = H := Gabor.zakTransformLp.apply_symm_apply H
    rw [← hH, Gabor.zakTransformLp.inner_map_map]
    have hsum_frame : HasSum (fun km : ℤ × ℤ ↦
        ⟪Gabor.timeFreqShiftLp (km.1 : ℝ) (km.2 : ℝ) (hg.memLp_two.toLp g), f⟫_ℂ •
          Gabor.timeFreqShiftLp (km.1 : ℝ) (km.2 : ℝ) (hg.memLp_two.toLp g))
        (hb.frameCLM f) := by
      simpa only [hb.frameCLM_apply, hb.analysisCLM_apply] using
        hb.hasSum_synthesisCLM (hb.analysisCLM f)
    have hinner_sum : HasSum (fun km : ℤ × ℤ ↦
        star ⟪Gabor.timeFreqShiftLp (km.1 : ℝ) (km.2 : ℝ) (hg.memLp_two.toLp g), h⟫_ℂ *
          ⟪Gabor.timeFreqShiftLp (km.1 : ℝ) (km.2 : ℝ) (hg.memLp_two.toLp g), f⟫_ℂ)
        ⟪h, hb.frameCLM f⟫_ℂ := by
      simpa only [innerSL_apply_apply] using
        ((innerSL ℂ h).hasSum hsum_frame).congr_fun fun km ↦ by
          rw [innerSL_apply_apply, inner_smul_right, mul_comm, ← starRingEnd_apply, inner_conj_symm]
    rw [hinner_sum.unique (hasSum_sesqui_inner_z2_eq_integral hg h f), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.multiplicationOperator_ae (hφ_top.toLp φ) (Gabor.zakTransformLp f),
      hφ_top.coeFn_toLp] with p hMp hφp
    dsimp only [φ] at hMp hφp ⊢
    simp only [M, smul_eq_mul, RCLike.inner_apply, starRingEnd_apply] at hMp ⊢
    rw [hMp, hφp]
    ring
  rw [hEq]
  filter_upwards [Lp.multiplicationOperator_ae (hφ_top.toLp φ) (Gabor.zakTransformLp f),
    hφ_top.coeFn_toLp] with p hMp hφp
  simpa only [M, smul_eq_mul, hφp, φ] using hMp

/-- Diagonalization of the `ℤ²` Gabor frame operator under `zakLp` (`zak_SampTA_Faulhuber.tex`,
eq. (218)): `zakLp (S_{g, ℤ²} f) = |Z g|² * zakLp f` a.e. on `[0, 1) × [0, 1)`. -/
theorem zakLp_frameOp_z2_ae {g : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace g) {B : ℝ}
    (hb : InnerProductSpace.IsBesselFamily ℂ
      (fun km : ℤ × ℤ ↦ Gabor.timeFreqShiftLp (km.1 : ℝ) (km.2 : ℝ) (hg.memLp_two.toLp g)) B)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(zakLp (hb.frameCLM f)) : ℝ × ℝ → ℂ) =ᵐ[Gabor.unitSquareMeasure]
      fun p ↦ ((‖zak g p.1 p.2‖ ^ 2 : ℝ) : ℂ) * zakLp f p := by
  have href := measurePreserving_unitSquareReflect.quasiMeasurePreserving.ae_eq_comp
    (zakTransformLp_frameOp_z2_ae hg hb f)
  filter_upwards [coeFn_zakLp_eq_exp_mul_zakTransformLp (hb.frameCLM f),
    coeFn_zakLp_eq_exp_mul_zakTransformLp f, href] with p h1 h2 h3
  simp only [Function.comp_apply] at h3
  have hnorm_eq : ‖zak g p.1 p.2‖ = ‖Gabor.zakTransform g (1 - p.1) (1 - p.2)‖ := by
    rw [zak_eq_exp_mul_gaborZakTransform, norm_mul,
      show 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) * (p.2 : ℂ) by push_cast; ring,
      norm_exp_two_pi_I_mul, one_mul]
  rw [h1, h3, h2, hnorm_eq]
  ring

private lemma hasSum_multiZ2_eq_integral {M : ℕ} {g : Fin M → ℝ → ℂ}
    (hg : ∀ m : Fin M, Gabor.MemWienerShiftSpace (g m)) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun p : Fin M × (ℤ × ℤ) ↦
        ‖⟪Gabor.timeFreqShiftLp (p.2.1 : ℝ) (p.2.2 : ℝ) ((hg p.1).memLp_two.toLp (g p.1)),
          f⟫_ℂ‖ ^ 2)
      (∫ q : ℝ × ℝ, (∑ m : Fin M, ‖zak (g m) q.1 q.2‖ ^ 2) *
        ‖(⇑(zakLp f) : ℝ × ℝ → ℂ) q‖ ^ 2 ∂Gabor.unitSquareMeasure) := by
  have hint_m : ∀ m : Fin M, Integrable (fun q : ℝ × ℝ ↦
      ‖zak (g m) q.1 q.2‖ ^ 2 * ‖(⇑(zakLp f) : ℝ × ℝ → ℂ) q‖ ^ 2) Gabor.unitSquareMeasure := by
    intro m
    have hemb : MeasurableEmbedding (fun q : ℝ × ℝ ↦ (1 - q.1, 1 - q.2)) :=
      ((Homeomorph.subLeft (1 : ℝ)).prodCongr (Homeomorph.subLeft (1 : ℝ))).measurableEmbedding
    have h0_int := (measurePreserving_unitSquareReflect.integrable_comp_emb hemb).mpr
      (integrable_norm_sq_zakTransform_mul (hg m) f)
    refine h0_int.congr ?_
    filter_upwards [coeFn_zakLp_eq_exp_mul_zakTransformLp f] with q hq
    have h1 : ‖zak (g m) q.1 q.2‖ = ‖Gabor.zakTransform (g m) (1 - q.1) (1 - q.2)‖ := by
      rw [zak_eq_exp_mul_gaborZakTransform, norm_mul,
        show 2 * (Real.pi : ℂ) * Complex.I * (q.2 : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) * (q.2 : ℂ) by push_cast; ring,
        norm_exp_two_pi_I_mul, one_mul]
    have h2 : ‖(⇑(zakLp f) : ℝ × ℝ → ℂ) q‖ =
        ‖(⇑(Gabor.zakTransformLp f) : ℝ × ℝ → ℂ) (1 - q.1, 1 - q.2)‖ := by
      rw [hq, norm_mul,
        show 2 * (Real.pi : ℂ) * Complex.I * (q.2 : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) * (q.2 : ℂ) by push_cast; ring,
        norm_exp_two_pi_I_mul, one_mul]
    simp only [Function.comp_apply]
    rw [h1, h2]
  have hm_sum : ∀ m : Fin M, HasSum (fun km : ℤ × ℤ ↦
      ‖⟪Gabor.timeFreqShiftLp (km.1 : ℝ) (km.2 : ℝ) ((hg m).memLp_two.toLp (g m)), f⟫_ℂ‖ ^ 2)
      (∫ q : ℝ × ℝ, ‖zak (g m) q.1 q.2‖ ^ 2 *
        ‖(⇑(zakLp f) : ℝ × ℝ → ℂ) q‖ ^ 2 ∂Gabor.unitSquareMeasure) := by
    intro m
    have h0 := hasSum_norm_inner_z2_eq_integral (hg m) f
    have hemb : MeasurableEmbedding (fun q : ℝ × ℝ ↦ (1 - q.1, 1 - q.2)) :=
      ((Homeomorph.subLeft (1 : ℝ)).prodCongr (Homeomorph.subLeft (1 : ℝ))).measurableEmbedding
    have hcov := measurePreserving_unitSquareReflect.integral_comp hemb
      (fun q : ℝ × ℝ ↦ ‖Gabor.zakTransform (g m) q.1 q.2‖ ^ 2 *
        ‖(⇑(Gabor.zakTransformLp f) : ℝ × ℝ → ℂ) q‖ ^ 2)
    have hae : (fun q : ℝ × ℝ ↦ ‖Gabor.zakTransform (g m) (1 - q.1) (1 - q.2)‖ ^ 2 *
          ‖(⇑(Gabor.zakTransformLp f) : ℝ × ℝ → ℂ) (1 - q.1, 1 - q.2)‖ ^ 2) =ᵐ[
            Gabor.unitSquareMeasure]
        fun q : ℝ × ℝ ↦ ‖zak (g m) q.1 q.2‖ ^ 2 * ‖(⇑(zakLp f) : ℝ × ℝ → ℂ) q‖ ^ 2 := by
      filter_upwards [coeFn_zakLp_eq_exp_mul_zakTransformLp f] with q hq
      have h1 : ‖zak (g m) q.1 q.2‖ = ‖Gabor.zakTransform (g m) (1 - q.1) (1 - q.2)‖ := by
        rw [zak_eq_exp_mul_gaborZakTransform, norm_mul,
          show 2 * (Real.pi : ℂ) * Complex.I * (q.2 : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) * (q.2 : ℂ) by push_cast; ring,
          norm_exp_two_pi_I_mul, one_mul]
      have h2 : ‖(⇑(zakLp f) : ℝ × ℝ → ℂ) q‖ =
          ‖(⇑(Gabor.zakTransformLp f) : ℝ × ℝ → ℂ) (1 - q.1, 1 - q.2)‖ := by
        rw [hq, norm_mul,
          show 2 * (Real.pi : ℂ) * Complex.I * (q.2 : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) * (q.2 : ℂ) by push_cast; ring,
          norm_exp_two_pi_I_mul, one_mul]
      rw [h1, h2]
    rw [← hcov, integral_congr_ae hae] at h0
    exact h0
  have hprod_sum : Summable (fun p : Fin M × (ℤ × ℤ) ↦
      ‖⟪Gabor.timeFreqShiftLp (p.2.1 : ℝ) (p.2.2 : ℝ) ((hg p.1).memLp_two.toLp (g p.1)),
        f⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr
      ⟨fun m ↦ (hm_sum m).summable, Summable.of_finite⟩
  have htsum_eq : ∑' p : Fin M × (ℤ × ℤ),
      ‖⟪Gabor.timeFreqShiftLp (p.2.1 : ℝ) (p.2.2 : ℝ) ((hg p.1).memLp_two.toLp (g p.1)),
        f⟫_ℂ‖ ^ 2 =
      ∫ q : ℝ × ℝ, (∑ m : Fin M, ‖zak (g m) q.1 q.2‖ ^ 2) *
        ‖(⇑(zakLp f) : ℝ × ℝ → ℂ) q‖ ^ 2 ∂Gabor.unitSquareMeasure := by
    rw [hprod_sum.tsum_prod, tsum_fintype]
    simp_rw [fun m ↦ (hm_sum m).tsum_eq, ← integral_finsetSum Finset.univ fun m _ ↦ hint_m m,
      Finset.sum_mul]
  exact htsum_eq ▸ hprod_sum.hasSum

private lemma norm_sq_eq_integral_zakLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ q : ℝ × ℝ, ‖(⇑(zakLp f) : ℝ × ℝ → ℂ) q‖ ^ 2 ∂Gabor.unitSquareMeasure := by
  rw [← zakLp.norm_map f]
  have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (f := zakLp f) (g := zakLp f))
  rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner _ _)] at h
  simpa only [inner_self_eq_norm_sq] using h

private lemma exists_localized_zakLp_bump {x₀ x₁ ω₀ ω₁ : ℝ}
    (hx0 : 0 ≤ x₀) (hx1 : x₁ ≤ 1) (hω0 : 0 ≤ ω₀) (hω1 : ω₁ ≤ 1) :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ),
      (∀ᵐ q ∂Gabor.unitSquareMeasure,
        (⇑(zakLp f) : ℝ × ℝ → ℂ) q =
          if q ∈ Set.Ico x₀ x₁ ×ˢ Set.Ico ω₀ ω₁ then 1 else 0) ∧
      ‖f‖ ^ 2 = (volume : Measure (ℝ × ℝ)).real (Set.Ico x₀ x₁ ×ˢ Set.Ico ω₀ ω₁) := by
  have := isFiniteMeasure_unitSquare
  let E : Set (ℝ × ℝ) := Set.Ico x₀ x₁ ×ˢ Set.Ico ω₀ ω₁
  have hE_meas : MeasurableSet E := measurableSet_Ico.prod measurableSet_Ico
  have hE_sub : E ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 :=
    Set.prod_mono (fun _ ⟨h1, h2⟩ ↦ ⟨hx0.trans h1, h2.trans_le hx1⟩)
      (fun _ ⟨h1, h2⟩ ↦ ⟨hω0.trans h1, h2.trans_le hω1⟩)
  let F : Lp ℂ 2 Gabor.unitSquareMeasure :=
    indicatorConstLp 2 hE_meas (measure_ne_top Gabor.unitSquareMeasure E) (1 : ℂ)
  refine ⟨zakLp.symm F, ?_, ?_⟩
  · simp only [LinearIsometryEquiv.apply_symm_apply]
    have hF : (⇑F : ℝ × ℝ → ℂ) =ᵐ[Gabor.unitSquareMeasure] E.indicator fun _ ↦ (1 : ℂ) :=
      indicatorConstLp_coeFn
    refine hF.mono fun q hq ↦ ?_
    rw [hq]
    simp only [E, Set.indicator_apply]
  · rw [LinearIsometryEquiv.norm_map, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp only [norm_one, one_mul, ENNReal.toReal_ofNat, Measure.real,
      Gabor.unitSquareMeasure_def, Measure.prod_restrict, Measure.restrict_apply hE_meas,
      Set.inter_eq_left.mpr hE_sub, ← Measure.volume_eq_prod ℝ ℝ, E]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num

/-- **Multi-window Gabor frame characterization over `ℤ²`** (`Zak_SampTA_Faulhuber.tex`,
eq. (224)): for continuous windows `g_1, ..., g_M ∈ W₀(ℝ)`, the multi-window Gabor system
`⋃_{m=1}^M G(g_m, ℤ²)` is an `(A, B)`-Hilbert frame for `L²(ℝ, ℂ)` if and only if `0 < A ≤ B`
and `A ≤ ∑_{m=1}^M |Z g_m(x, ω)|² ≤ B` for all `(x, ω) ∈ ℝ × ℝ`. -/
theorem isHilbertFrame_multiZ2_iff_zak {M : ℕ} {g : Fin M → ℝ → ℂ}
    (hg : ∀ m : Fin M, InWienerSpace (g m)) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ
        (fun p : Fin M × (ℤ × ℤ) ↦
          Gabor.timeFreqShiftLp (p.2.1 : ℝ) (p.2.2 : ℝ)
            ((hg p.1).memWienerShiftSpace.memLp_two.toLp (g p.1))) A B ↔
      0 < A ∧ A ≤ B ∧ ∀ x ω : ℝ,
        A ≤ ∑ m : Fin M, ‖zak (g m) x ω‖ ^ 2 ∧
          ∑ m : Fin M, ‖zak (g m) x ω‖ ^ 2 ≤ B := by
  let Φ : ℝ × ℝ → ℝ := fun q ↦ ∑ m : Fin M, ‖zak (g m) q.1 q.2‖ ^ 2
  have hΦ_cont : Continuous Φ := by
    have hterm : ∀ m : Fin M, Continuous (fun q : ℝ × ℝ ↦ ‖zak (g m) q.1 q.2‖ ^ 2) :=
      fun m ↦ ((hg m).continuous_zak.norm).pow 2
    fun_prop
  constructor
  · intro hf
    obtain ⟨hA, hAB, hbound⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf
    refine ⟨hA, hAB, fun x₀ ω₀ ↦ ?_⟩
    let k₀ : ℤ := ⌊x₀⌋
    let n₀ : ℤ := ⌊ω₀⌋
    let x₁ : ℝ := x₀ - (k₀ : ℝ)
    let ω₁ : ℝ := ω₀ - (n₀ : ℝ)
    have hx₁ : x₁ ∈ Set.Ico (0 : ℝ) 1 := sub_floor_mem_Ico x₀
    have hω₁ : ω₁ ∈ Set.Ico (0 : ℝ) 1 := sub_floor_mem_Ico ω₀
    have hΦ_eq : Φ (x₀, ω₀) = Φ (x₁, ω₁) := by
      dsimp only [Φ]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show x₀ = x₁ + (k₀ : ℝ) by dsimp [x₁]; ring,
        show ω₀ = ω₁ + (n₀ : ℝ) by dsimp [ω₁]; ring,
        zak_add_int_left, zak_add_int_right, norm_mul, ← Complex.ofReal_intCast,
        norm_exp_two_pi_I_mul, one_mul]
    change A ≤ Φ (x₀, ω₀) ∧ Φ (x₀, ω₀) ≤ B
    rw [hΦ_eq]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hε : 0 < (A - Φ (x₁, ω₁)) / 2 := by linarith
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
        (hΦ_cont.continuousAt (x := (x₁, ω₁))) ((A - Φ (x₁, ω₁)) / 2) hε
      let x₂ : ℝ := min 1 (x₁ + δ)
      let ω₂ : ℝ := min 1 (ω₁ + δ)
      have hx₁₂ : x₁ < x₂ := lt_min hx₁.2 (by linarith)
      have hω₁₂ : ω₁ < ω₂ := lt_min hω₁.2 (by linarith)
      let E : Set (ℝ × ℝ) := Set.Ico x₁ x₂ ×ˢ Set.Ico ω₁ ω₂
      have hE_meas : MeasurableSet E := measurableSet_Ico.prod measurableSet_Ico
      have hE_sub : E ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 :=
        Set.prod_mono (fun _ ⟨h1, h2⟩ ↦ ⟨hx₁.1.trans h1, h2.trans_le (min_le_left _ _)⟩)
          (fun _ ⟨h1, h2⟩ ↦ ⟨hω₁.1.trans h1, h2.trans_le (min_le_left _ _)⟩)
      have hΦ_small : ∀ q ∈ E, Φ q ≤ (A + Φ (x₁, ω₁)) / 2 := fun q ⟨hx, hω⟩ ↦ by
        have hdist : dist q (x₁, ω₁) < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
          exact ⟨by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
                    linarith [hx.2, min_le_right 1 (x₁ + δ)],
            by rw [abs_of_nonneg (sub_nonneg.mpr hω.1)]
               linarith [hω.2, min_le_right 1 (ω₁ + δ)]⟩
        have hv := hδ hdist
        rw [Real.dist_eq, abs_lt] at hv
        linarith
      obtain ⟨f, hZf, hf_norm⟩ := exists_localized_zakLp_bump
        hx₁.1 (min_le_left 1 (x₁ + δ)) hω₁.1 (min_le_left 1 (ω₁ + δ))
      have hE_pos : 0 < (volume : Measure (ℝ × ℝ)).real E := by
        rw [Measure.real, show (volume : Measure (ℝ × ℝ)) E =
            volume (Set.Ico x₁ x₂) * volume (Set.Ico ω₁ ω₂) from
              Measure.volume_eq_prod ℝ ℝ ▸ Measure.prod_prod _ _,
          Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_mul (sub_nonneg.mpr hx₁₂.le),
          ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hx₁₂.le) (sub_nonneg.mpr hω₁₂.le))]
        exact mul_pos (sub_pos.mpr hx₁₂) (sub_pos.mpr hω₁₂)
      have hHS := hasSum_multiZ2_eq_integral (fun m ↦ (hg m).memWienerShiftSpace) f
      have hsum_le : ∑' p : Fin M × (ℤ × ℤ),
          ‖⟪Gabor.timeFreqShiftLp (p.2.1 : ℝ) (p.2.2 : ℝ)
            ((hg p.1).memWienerShiftSpace.memLp_two.toLp (g p.1)), f⟫_ℂ‖ ^ 2 ≤
          ((A + Φ (x₁, ω₁)) / 2) * ‖f‖ ^ 2 := by
        rw [hHS.tsum_eq,
          integral_congr_ae (g := E.indicator Φ) (hZf.mono fun q hq ↦ by
            dsimp only [Φ]
            rw [hq]
            by_cases hE : q ∈ E
            · have hE' : q ∈ Set.Ico x₁ (min 1 (x₁ + δ)) ×ˢ Set.Ico ω₁ (min 1 (ω₁ + δ)) := hE
              simp only [hE', ↓reduceIte, norm_one, one_pow, mul_one, Set.indicator_of_mem, hE]
            · have hE' : q ∉ Set.Ico x₁ (min 1 (x₁ + δ)) ×ˢ Set.Ico ω₁ (min 1 (ω₁ + δ)) := hE
              simp only [hE', ↓reduceIte, norm_zero, sq, mul_zero, Set.indicator_of_notMem, hE,
                not_false_eq_true])]
        have := isFiniteMeasure_unitSquare
        have hdom : Integrable (E.indicator fun _ ↦ (A + Φ (x₁, ω₁)) / 2)
            Gabor.unitSquareMeasure :=
          (integrable_const _).indicator hE_meas
        have hle_meas : Gabor.unitSquareMeasure ≤
            (volume : Measure (ℝ × ℝ)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
          rw [Gabor.unitSquareMeasure_def, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
          exact Measure.prod_mono (Measure.restrict_mono Ico_subset_Icc_self le_rfl)
            (Measure.restrict_mono Ico_subset_Icc_self le_rfl)
        have hint_lhs : Integrable (E.indicator Φ) Gabor.unitSquareMeasure :=
          Integrable.mono_measure
            ((hΦ_cont.continuousOn.integrableOn_compact
              ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
                (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).indicator hE_meas)
            hle_meas
        refine (integral_mono_ae hint_lhs hdom (.of_forall fun q ↦ ?_)).trans_eq ?_
        · by_cases hE : q ∈ E
          · simp only [Set.indicator_of_mem hE]
            exact hΦ_small q hE
          · simp [Set.indicator_of_notMem hE]
        · rw [integral_indicator hE_meas, integral_const, smul_eq_mul,
            Gabor.unitSquareMeasure_def, Measure.prod_restrict,
            Measure.restrict_restrict hE_meas, Set.inter_eq_left.mpr hE_sub, Measure.real,
            Measure.restrict_apply_univ, ← Measure.volume_eq_prod ℝ ℝ, hf_norm, Measure.real]
          ring
      have hlow := (hbound f).2.1
      nlinarith [hf_norm ▸ hE_pos]
    · by_contra hgt
      push Not at hgt
      have hε : 0 < (Φ (x₁, ω₁) - B) / 2 := by linarith
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
        (hΦ_cont.continuousAt (x := (x₁, ω₁))) ((Φ (x₁, ω₁) - B) / 2) hε
      let x₂ : ℝ := min 1 (x₁ + δ)
      let ω₂ : ℝ := min 1 (ω₁ + δ)
      have hx₁₂ : x₁ < x₂ := lt_min hx₁.2 (by linarith)
      have hω₁₂ : ω₁ < ω₂ := lt_min hω₁.2 (by linarith)
      let E : Set (ℝ × ℝ) := Set.Ico x₁ x₂ ×ˢ Set.Ico ω₁ ω₂
      have hE_meas : MeasurableSet E := measurableSet_Ico.prod measurableSet_Ico
      have hE_sub : E ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 :=
        Set.prod_mono (fun _ ⟨h1, h2⟩ ↦ ⟨hx₁.1.trans h1, h2.trans_le (min_le_left _ _)⟩)
          (fun _ ⟨h1, h2⟩ ↦ ⟨hω₁.1.trans h1, h2.trans_le (min_le_left _ _)⟩)
      have hΦ_large : ∀ q ∈ E, (B + Φ (x₁, ω₁)) / 2 ≤ Φ q := fun q ⟨hx, hω⟩ ↦ by
        have hdist : dist q (x₁, ω₁) < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
          exact ⟨by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
                    linarith [hx.2, min_le_right 1 (x₁ + δ)],
            by rw [abs_of_nonneg (sub_nonneg.mpr hω.1)]
               linarith [hω.2, min_le_right 1 (ω₁ + δ)]⟩
        have hv := hδ hdist
        rw [Real.dist_eq, abs_lt] at hv
        linarith
      obtain ⟨f, hZf, hf_norm⟩ := exists_localized_zakLp_bump
        hx₁.1 (min_le_left 1 (x₁ + δ)) hω₁.1 (min_le_left 1 (ω₁ + δ))
      have hE_pos : 0 < (volume : Measure (ℝ × ℝ)).real E := by
        rw [Measure.real, show (volume : Measure (ℝ × ℝ)) E =
            volume (Set.Ico x₁ x₂) * volume (Set.Ico ω₁ ω₂) from
              Measure.volume_eq_prod ℝ ℝ ▸ Measure.prod_prod _ _,
          Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_mul (sub_nonneg.mpr hx₁₂.le),
          ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hx₁₂.le) (sub_nonneg.mpr hω₁₂.le))]
        exact mul_pos (sub_pos.mpr hx₁₂) (sub_pos.mpr hω₁₂)
      have hHS := hasSum_multiZ2_eq_integral (fun m ↦ (hg m).memWienerShiftSpace) f
      have hsum_ge : ((B + Φ (x₁, ω₁)) / 2) * ‖f‖ ^ 2 ≤
          ∑' p : Fin M × (ℤ × ℤ),
            ‖⟪Gabor.timeFreqShiftLp (p.2.1 : ℝ) (p.2.2 : ℝ)
              ((hg p.1).memWienerShiftSpace.memLp_two.toLp (g p.1)), f⟫_ℂ‖ ^ 2 := by
        rw [hHS.tsum_eq,
          integral_congr_ae (g := E.indicator Φ) (hZf.mono fun q hq ↦ by
            dsimp only [Φ]
            rw [hq]
            by_cases hE : q ∈ E
            · have hE' : q ∈ Set.Ico x₁ (min 1 (x₁ + δ)) ×ˢ Set.Ico ω₁ (min 1 (ω₁ + δ)) := hE
              simp only [hE', ↓reduceIte, norm_one, one_pow, mul_one, Set.indicator_of_mem, hE]
            · have hE' : q ∉ Set.Ico x₁ (min 1 (x₁ + δ)) ×ˢ Set.Ico ω₁ (min 1 (ω₁ + δ)) := hE
              simp only [hE', ↓reduceIte, norm_zero, sq, mul_zero, Set.indicator_of_notMem, hE,
                not_false_eq_true])]
        have := isFiniteMeasure_unitSquare
        have hdom : Integrable (E.indicator fun _ ↦ (B + Φ (x₁, ω₁)) / 2)
            Gabor.unitSquareMeasure :=
          (integrable_const _).indicator hE_meas
        have hle_meas : Gabor.unitSquareMeasure ≤
            (volume : Measure (ℝ × ℝ)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
          rw [Gabor.unitSquareMeasure_def, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
          exact Measure.prod_mono (Measure.restrict_mono Ico_subset_Icc_self le_rfl)
            (Measure.restrict_mono Ico_subset_Icc_self le_rfl)
        have hint_rhs : Integrable (E.indicator Φ) Gabor.unitSquareMeasure :=
          Integrable.mono_measure
            ((hΦ_cont.continuousOn.integrableOn_compact
              ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
                (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).indicator hE_meas)
            hle_meas
        refine Eq.trans_le ?_ (integral_mono_ae hdom hint_rhs (.of_forall fun q ↦ ?_))
        · rw [integral_indicator hE_meas, integral_const, smul_eq_mul,
            Gabor.unitSquareMeasure_def, Measure.prod_restrict,
            Measure.restrict_restrict hE_meas, Set.inter_eq_left.mpr hE_sub, Measure.real,
            Measure.restrict_apply_univ, ← Measure.volume_eq_prod ℝ ℝ, hf_norm, Measure.real]
          ring
        · by_cases hE : q ∈ E
          · simp only [Set.indicator_of_mem hE]
            exact hΦ_large q hE
          · simp [Set.indicator_of_notMem hE]
      have hup := (hbound f).2.2
      nlinarith [hf_norm ▸ hE_pos]
  · rintro ⟨hA, hAB, hΦ⟩
    refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA, hAB, fun f ↦ ?_⟩
    have hHS := hasSum_multiZ2_eq_integral (fun m ↦ (hg m).memWienerShiftSpace) f
    have hint_z : Integrable (fun q : ℝ × ℝ ↦
        ‖(⇑(zakLp f) : ℝ × ℝ → ℂ) q‖ ^ 2) Gabor.unitSquareMeasure :=
      (Lp.memLp (zakLp f)).norm.integrable_sq
    have hint_mid : Integrable (fun q : ℝ × ℝ ↦
        Φ q * ‖(⇑(zakLp f) : ℝ × ℝ → ℂ) q‖ ^ 2) Gabor.unitSquareMeasure := by
      refine (hint_z.const_mul B).mono'
        (hΦ_cont.aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable (zakLp f)).norm.pow 2))
        (.of_forall fun q ↦ ?_)
      have hnn : 0 ≤ Φ q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hΦ q.1 q.2).2 (sq_nonneg _)
    refine ⟨hHS.summable, ?_, ?_⟩
    · rw [hHS.tsum_eq, norm_sq_eq_integral_zakLp f, ← integral_const_mul]
      exact integral_mono_ae (hint_z.const_mul A) hint_mid (.of_forall fun q ↦
        mul_le_mul_of_nonneg_right (hΦ q.1 q.2).1 (sq_nonneg _))
    · rw [hHS.tsum_eq, norm_sq_eq_integral_zakLp f, ← integral_const_mul]
      exact integral_mono_ae hint_mid (hint_z.const_mul B) (.of_forall fun q ↦
        mul_le_mul_of_nonneg_right (hΦ q.1 q.2).2 (sq_nonneg _))

/-- If the Zak transforms `Z g_1, ..., Z g_M` of continuous windows in `W₀(ℝ)` share a common
zero `(x₀, ω₀)`, then the multi-window Gabor system over `ℤ²` cannot be a frame. -/
theorem not_isHilbertFrame_multiZ2_of_common_zero {M : ℕ} {g : Fin M → ℝ → ℂ}
    (hg : ∀ m : Fin M, InWienerSpace (g m))
    (hzero : ∃ x₀ ω₀ : ℝ, ∀ m : Fin M, zak (g m) x₀ ω₀ = 0) (A B : ℝ) :
    ¬ InnerProductSpace.IsHilbertFrame ℂ
        (fun p : Fin M × (ℤ × ℤ) ↦
          Gabor.timeFreqShiftLp (p.2.1 : ℝ) (p.2.2 : ℝ)
            ((hg p.1).memWienerShiftSpace.memLp_two.toLp (g p.1))) A B := by
  intro hf
  obtain ⟨hA, _, hΦ⟩ := (isHilbertFrame_multiZ2_iff_zak hg A B).mp hf
  obtain ⟨x₀, ω₀, hz⟩ := hzero
  have hle := (hΦ x₀ ω₀).1
  simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hle
  linarith

/-- **Single-window Gabor frame characterization over `ℤ²`** (`Zak_SampTA_Faulhuber.tex`,
eq. (220)): for `g ∈ W₀(ℝ)`, `G(g, ℤ²)` is a Gabor frame if and only if there exist `0 < A ≤ B`
such that `A ≤ |Z g(x, ω)|² ≤ B` for all `(x, ω) ∈ ℝ × ℝ`. -/
theorem isGaborFrame_one_one_iff_zak {g : ℝ → ℂ} (hg : InWienerSpace g) :
    Gabor.IsGaborFrame g 1 1 ↔
      ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ x ω : ℝ, A ≤ ‖zak g x ω‖ ^ 2 ∧ ‖zak g x ω‖ ^ 2 ≤ B := by
  rw [Gabor.isGaborFrame_iff]
  constructor
  · rintro ⟨hg2, hframe⟩
    obtain ⟨A, B, hf⟩ := Gabor.isGaborFrameLp_iff.mp hframe
    rw [MemLp.toLp_congr hg2 hg.memWienerShiftSpace.memLp_two .rfl] at hf
    let σ : Fin 1 × (ℤ × ℤ) ≃ ℤ × ℤ :=
      { toFun := fun p ↦ p.2
        invFun := fun km ↦ (0, km)
        left_inv := fun ⟨i, km⟩ ↦ by fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    have hf' : InnerProductSpace.IsHilbertFrame ℂ
        (fun p : Fin 1 × (ℤ × ℤ) ↦
          Gabor.timeFreqShiftLp (p.2.1 : ℝ) (p.2.2 : ℝ)
            (hg.memWienerShiftSpace.memLp_two.toLp g)) A B := by
      have hcomp : (fun p : Fin 1 × (ℤ × ℤ) ↦
          Gabor.timeFreqShiftLp (p.2.1 : ℝ) (p.2.2 : ℝ)
            (hg.memWienerShiftSpace.memLp_two.toLp g)) =
          Gabor.gaborSystemLp (hg.memWienerShiftSpace.memLp_two.toLp g) 1 1 ∘ σ :=
        funext fun p ↦ by simp [σ, Gabor.gaborSystemLp_apply]
      rw [hcomp]
      exact (InnerProductSpace.isHilbertFrame_comp_equiv_iff σ).mpr hf
    obtain ⟨hA, hAB, hΦ⟩ := (isHilbertFrame_multiZ2_iff_zak (M := 1) (g := fun _ ↦ g)
      (fun _ ↦ hg) A B).mp hf'
    exact ⟨A, B, hA, hAB, fun x ω ↦ by simpa using hΦ x ω⟩
  · rintro ⟨A, B, hA, hAB, hΦ⟩
    refine ⟨hg.memWienerShiftSpace.memLp_two, Gabor.isGaborFrameLp_iff.mpr ⟨A, B, ?_⟩⟩
    have hf' := (isHilbertFrame_multiZ2_iff_zak (M := 1) (g := fun _ ↦ g)
      (fun _ ↦ hg) A B).mpr ⟨hA, hAB, fun x ω ↦ by simpa using hΦ x ω⟩
    let σ : Fin 1 × (ℤ × ℤ) ≃ ℤ × ℤ :=
      { toFun := fun p ↦ p.2
        invFun := fun km ↦ (0, km)
        left_inv := fun ⟨i, km⟩ ↦ by fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    have hcomp : (fun p : Fin 1 × (ℤ × ℤ) ↦
        Gabor.timeFreqShiftLp (p.2.1 : ℝ) (p.2.2 : ℝ)
          (hg.memWienerShiftSpace.memLp_two.toLp g)) =
        Gabor.gaborSystemLp (hg.memWienerShiftSpace.memLp_two.toLp g) 1 1 ∘ σ :=
      funext fun p ↦ by simp [σ, Gabor.gaborSystemLp_apply]
    rw [hcomp] at hf'
    exact (InnerProductSpace.isHilbertFrame_comp_equiv_iff σ).mp hf'

/-- If `g ∈ W₀(ℝ)` has a Zak zero `Z g(x₀, ω₀) = 0`, then `G(g, ℤ²)` is not a Gabor frame. -/
theorem not_isGaborFrame_one_one_of_zero {g : ℝ → ℂ} (hg : InWienerSpace g)
    (hzero : ∃ x₀ ω₀ : ℝ, zak g x₀ ω₀ = 0) : ¬ Gabor.IsGaborFrame g 1 1 := by
  intro hf
  obtain ⟨A, B, hA, _, hΦ⟩ := (isGaborFrame_one_one_iff_zak hg).mp hf
  obtain ⟨x₀, ω₀, hz⟩ := hzero
  have hle := (hΦ x₀ ω₀).1
  simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hle
  linarith

/-! ### Concrete witnesses -/

/-- Non-vacuity witness: the canonical Gaussian window `Gabor.gaussianWindow` does not generate
a Gabor frame at critical density `(1, 1)` because `zak Gabor.gaussianWindow (1/2) (1/2) = 0`. -/
theorem not_isGaborFrame_gaussianWindow_one_one : ¬ Gabor.IsGaborFrame Gabor.gaussianWindow 1 1 :=
  not_isGaborFrame_one_one_of_zero
    ⟨Gabor.continuous_gaussianWindow, Gabor.memWienerShiftSpace_gaussianWindow⟩
    ⟨1 / 2, 1 / 2, zak_half_half_eq_zero_of_even Gabor.gaussianWindow_neg⟩

/-- Concrete counterexample refuting the negative-exponent sign in eq. (242) of the source:
for `g = 1_{[0, 1)}`, `(Z g)(0 + 1, 1/4) = i ≠ -i = exp(-2π i (1/4)) * (Z g)(0, 1/4)`. -/
theorem not_zak_add_one_left_neg_sign :
    zak (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) (0 + 1) (1 / 4) ≠
      Complex.exp (-2 * Real.pi * Complex.I * (1 / 4)) *
        zak (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 0 (1 / 4) := by
  let g : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
  have hg0 : ∀ ω : ℝ, zak g 0 ω = 1 := fun ω ↦ by
    rw [zak_eq_gaborZakTransform_neg, neg_zero]
    exact Gabor.zakTransform_indicator_Ico ⟨le_rfl, zero_lt_one⟩ (-ω)
  rw [zak_add_one_left, hg0 (1 / 4), mul_one, mul_one]
  intro heq
  have hpi : Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ)) = Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 4 : ℝ) : ℂ) = Real.pi / 2 * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hnpi : Complex.exp (-2 * Real.pi * Complex.I * (1 / 4)) = -Complex.I := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (1 / 4) =
      -(2 * (Real.pi : ℂ) * Complex.I * ((1 / 4 : ℝ) : ℂ)) by push_cast; ring,
      Complex.exp_neg, hpi, Complex.inv_I]
  rw [hpi, hnpi] at heq
  have hI : Complex.I + Complex.I = 0 := by linear_combination heq
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination hI
  exact Complex.I_ne_zero ((mul_eq_zero.mp h2I).resolve_left two_ne_zero)

end Papers.arxiv_2502_08358

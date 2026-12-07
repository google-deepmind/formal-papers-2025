/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, Egor D. Shermatov,
   "Applying the Spectral Method for Modeling Linear Filters: Butterworth, Linkwitz-Riley, and
   Chebyshev filters", arXiv:2508.07206 (v2), https://arxiv.org/abs/2508.07206, DOI:
   https://doi.org/10.1016/j.fraope.2026.100508. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.IntervalCosine
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Core Definitions for Spectral Modeling of Linear Filters (`arXiv:2508.07206v2`)

Foundational types, orthonormal cosine basis on `[0, T]`, spectral transforms, transfer functions,
elementary spectral block operators, and Butterworth / Linkwitz--Riley / Chebyshev pole-zero
parametrizations for Konstantin A. Rybakov and Egor D. Shermatov, *Applying the Spectral Method
for Modeling Linear Filters: Butterworth, Linkwitz--Riley, and Chebyshev Filters*
(`arXiv:2508.07206v2`).

## Main declarations

* `L2Signal`, `L2ProdSignal`: Hilbert spaces $L_2(\mathbb{T})$ and $L_2(\mathbb{T}^2)$ on
  $\mathbb{T} = (0, T)$.
* `cosineBasisFun`, `cosineBasisLp`, `intervalCosineBasis`: cosine orthonormal basis
  $\{q(i, t)\}_{i=0}^\infty$ of $L_2(\mathbb{T})$ and its `HilbertBasis` realization via
  `FourierSeries.intervalCosineBasis`.
* `spectralTransform`, `spectralInvTransform`, `transferMatrixEntry`: spectral transform
  $\mathbb{S}$, reconstruction series, and two-dimensional non-stationary transfer matrix $W_{ij}$.
* `rationalTransferFun`, `factoredTransferFun`, `spectralRationalOp`, `spectralFactoredOp`:
  complex transfer function $H(s)$ and spectral operator $W(P)$ in rational and factored form.
* `propBlockEntry`, `intBlockEntry`, `diffBlockEntry`, `shiftBlockNaturalEntry`,
  `shiftBlockZeroExtEntry`, `shiftBlockZeroPosFormula`, `shiftBlockZeroNegFormula`: integral
  formulas and closed-form entries for elementary blocks $A$, $P^{-1}$, $P$, $S$, $S^+$, and $S^-$.
* `bwAngle`, `bwA`, `bwB`, `bwPole`, `butterworthH`, `butterworthHQuad`, `butterworthW`,
  `butterworthWQuad`: Butterworth filter poles, transfer functions, and spectral operators.
* `linkwitzRileyH`, `linkwitzRileyW`: Linkwitz--Riley cascade transfer functions and operators.
* `chebLambda`, `chebAlpha`, `chebBeta`, `chebGamma`, `chebIPole`, `chebRhoSq`, `chebyshevIH`,
  `chebyshevIHQuad`, `chebyshevIW`, `chebyshevIWQuad`: Chebyshev Type I filter parametrization.
* `chebKappa`, `chebIIZero`, `chebIIPole`, `chebyshevIIH`, `chebyshevIIHQuad`, `chebyshevIIW`,
  `chebyshevIIWQuad`: Chebyshev Type II filter parametrization.

## Source correspondence

* `Article_arXiv_v2.tex` (`\label{secFilters}`,
  `\label{secSpectral}`, `\label{secFilterExamples}`, and Appendix).
-/

public section

namespace Papers.arxiv_2508_07206

open Complex MeasureTheory Polynomial Set
open scoped Real

/-! ### Signal spaces and cosine orthonormal basis -/

/-- The Lebesgue measure restricted to `(0, T)`, modeling the continuous-time domain
$\mathbb{T} = [0, T]$ (endpoints $\{0, T\}$ are null). -/
@[expose] noncomputable def intervalMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Ioo 0 T)

theorem intervalMeasure_def (T : ℝ) :
    intervalMeasure T = volume.restrict (Ioo 0 T) := by rw [intervalMeasure]

theorem intervalMeasure_eq_Ioc (T : ℝ) :
    intervalMeasure T = volume.restrict (Ioc 0 T) := by
  rw [intervalMeasure_def]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc

/-- The Hilbert space $L_2(\mathbb{T})$ of square-integrable real signals on $[0, T]$. -/
abbrev L2Signal (T : ℝ) : Type :=
  Lp ℝ 2 (intervalMeasure T)

/-- The Hilbert space $L_2(\mathbb{T}^2)$ on $\mathbb{T} \times \mathbb{T}$. -/
abbrev L2ProdSignal (T : ℝ) : Type :=
  Lp ℝ 2 ((intervalMeasure T).prod (intervalMeasure T))

/-- Real cosine basis function $q(i, t)$ on $\mathbb{T} = [0, T]$:
$q(0, t) = \sqrt{1 / T}$ and $q(i, t) = \sqrt{2 / T} \cos(i \pi t / T)$ for $i \ge 1$, realized
via `FourierSeries.intervalCosineMode 0 T`. -/
@[expose] noncomputable def cosineBasisFun (T : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  FourierSeries.intervalCosineMode 0 T i t

theorem cosineBasisFun_def (T : ℝ) (i : ℕ) (t : ℝ) :
    cosineBasisFun T i t =
      if i = 0 then Real.sqrt (1 / T)
      else Real.sqrt (2 / T) * Real.cos ((i : ℝ) * Real.pi * t / T) := by
  by_cases hi : i = 0
  · subst hi
    simp [cosineBasisFun]
  · simp [cosineBasisFun, FourierSeries.intervalCosineMode_ne_zero hi,
      FourierSeries.intervalCosineWaveNumber_def, div_mul_eq_mul_div, hi]

@[simp]
theorem cosineBasisFun_zero (T t : ℝ) :
    cosineBasisFun T 0 t = Real.sqrt (1 / T) := by
  rw [cosineBasisFun_def]; simp

@[simp]
theorem cosineBasisFun_succ (T : ℝ) (i : ℕ) (t : ℝ) :
    cosineBasisFun T (i + 1) t =
      Real.sqrt (2 / T) * Real.cos (((i + 1 : ℕ) : ℝ) * Real.pi * t / T) := by
  rw [cosineBasisFun_def]; simp

theorem cosineBasisFun_of_ne_zero {T : ℝ} {i : ℕ} (hi : i ≠ 0) (t : ℝ) :
    cosineBasisFun T i t = Real.sqrt (2 / T) * Real.cos ((i : ℝ) * Real.pi * t / T) := by
  simp [cosineBasisFun_def, hi]

theorem continuous_cosineBasisFun (T : ℝ) (i : ℕ) :
    Continuous (cosineBasisFun T i) :=
  FourierSeries.continuous_intervalCosineMode 0 T i

theorem cosineBasisFun_abs_le {T : ℝ} (hT : 0 < T) (i : ℕ) (t : ℝ) :
    |cosineBasisFun T i t| ≤ Real.sqrt (2 / T) := by
  simpa only [cosineBasisFun, sub_zero] using FourierSeries.abs_intervalCosineMode_le hT i t

/-- Time derivative of `cosineBasisFun T i`:
$0$ for $i = 0$, and $-\sqrt{2/T} (i \pi / T) \sin(i \pi t / T)$ for $i \ge 1$. -/
noncomputable def cosineBasisDeriv (T : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  if i = 0 then 0
  else -Real.sqrt (2 / T) * ((i : ℝ) * Real.pi / T) *
    Real.sin ((i : ℝ) * Real.pi * t / T)

theorem cosineBasisDeriv_def (T : ℝ) (i : ℕ) (t : ℝ) :
    cosineBasisDeriv T i t =
      if i = 0 then 0
      else -Real.sqrt (2 / T) * ((i : ℝ) * Real.pi / T) *
        Real.sin ((i : ℝ) * Real.pi * t / T) := by
  rw [cosineBasisDeriv]

@[simp]
theorem cosineBasisDeriv_zero (T t : ℝ) : cosineBasisDeriv T 0 t = 0 := by
  simp [cosineBasisDeriv]

@[simp]
theorem cosineBasisDeriv_of_ne_zero {T : ℝ} {i : ℕ} (hi : i ≠ 0) (t : ℝ) :
    cosineBasisDeriv T i t =
      -Real.sqrt (2 / T) * ((i : ℝ) * Real.pi / T) *
        Real.sin ((i : ℝ) * Real.pi * t / T) := by
  simp [cosineBasisDeriv, hi]

theorem hasDerivAt_cosineBasisFun (T : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (cosineBasisFun T i) (cosineBasisDeriv T i t) t := by
  have hd := FourierSeries.hasDerivAt_intervalCosineMode 0 T i t
  change HasDerivAt (cosineBasisFun T i) _ t at hd
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte, neg_zero] at hd
    simpa [cosineBasisDeriv_zero] using hd
  · simp only [hi, ↓reduceIte, FourierSeries.intervalCosineWaveNumber_def,
      sub_zero, div_mul_eq_mul_div] at hd
    rw [cosineBasisDeriv_of_ne_zero hi]
    convert hd using 1
    ring

theorem memLp_cosineBasisFun (T : ℝ) (i : ℕ) :
    MemLp (cosineBasisFun T i) 2 (intervalMeasure T) :=
  FourierSeries.memLp_intervalCosineMode 0 T i

/-- Each cosine mode `cosineBasisFun T i` viewed as an element of `L2Signal T`. -/
@[expose] noncomputable def cosineBasisLp (T : ℝ) (i : ℕ) : L2Signal T :=
  FourierSeries.intervalCosineModeLp 0 T i

theorem coeFn_cosineBasisLp (T : ℝ) (i : ℕ) :
    ⇑(cosineBasisLp T i) =ᵐ[intervalMeasure T] cosineBasisFun T i :=
  FourierSeries.coeFn_intervalCosineModeLp 0 T i

theorem orthonormal_cosineBasisLp {T : ℝ} (hT : 0 < T) :
    Orthonormal ℝ (cosineBasisLp T) :=
  FourierSeries.orthonormal_intervalCosineModeLp hT

/-- The cosine `HilbertBasis` of $L_2(\mathbb{T}) = L_2((0, T))$ for $T > 0$, realized as
`FourierSeries.intervalCosineBasis hT`. -/
@[expose] noncomputable def intervalCosineBasis {T : ℝ} (hT : 0 < T) :
    HilbertBasis ℕ ℝ (L2Signal T) :=
  FourierSeries.intervalCosineBasis hT

@[simp]
theorem intervalCosineBasis_apply {T : ℝ} (hT : 0 < T) (i : ℕ) :
    intervalCosineBasis hT i = cosineBasisLp T i :=
  FourierSeries.intervalCosineBasis_apply hT i

theorem coeFn_intervalCosineBasis {T : ℝ} (hT : 0 < T) (i : ℕ) :
    ⇑(intervalCosineBasis hT i) =ᵐ[intervalMeasure T] cosineBasisFun T i := by
  rw [intervalCosineBasis_apply]
  exact coeFn_cosineBasisLp T i

/-! ### Spectral transform and two-dimensional transfer matrix -/

/-- The non-stationary spectral characteristic $G = \mathbb{S}[g]$ of a function
$g \colon \mathbb{R} \to \mathbb{R}$ relative to the cosine basis on $\mathbb{T} = [0, T]$:
$G_i = \int_0^T q(i, t) g(t)\,dt$. -/
noncomputable def spectralTransform (T : ℝ) (g : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * g t

theorem spectralTransform_def (T : ℝ) (g : ℝ → ℝ) (i : ℕ) :
    spectralTransform T g i = ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * g t := by
  rw [spectralTransform]

@[simp]
theorem spectralTransform_apply (T : ℝ) (g : ℝ → ℝ) (i : ℕ) :
    spectralTransform T g i = ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * g t := by
  rw [spectralTransform]

/-- The two-dimensional non-stationary transfer matrix entry
$W_{ij} = \int_{\mathbb{T}^2} k(t, \tau) q(i, t) q(j, \tau)\,dt\,d\tau$
of a kernel $k \colon \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
noncomputable def transferMatrixEntry (T : ℝ) (k : ℝ → ℝ → ℝ) (i j : ℕ) : ℝ :=
  ∫ p in (Ioc 0 T) ×ˢ (Ioc 0 T),
    k p.1 p.2 * cosineBasisFun T i p.1 * cosineBasisFun T j p.2

theorem transferMatrixEntry_def (T : ℝ) (k : ℝ → ℝ → ℝ) (i j : ℕ) :
    transferMatrixEntry T k i j =
      ∫ p in (Ioc 0 T) ×ˢ (Ioc 0 T),
        k p.1 p.2 * cosineBasisFun T i p.1 * cosineBasisFun T j p.2 := by
  rw [transferMatrixEntry]

@[simp]
theorem transferMatrixEntry_apply (T : ℝ) (k : ℝ → ℝ → ℝ) (i j : ℕ) :
    transferMatrixEntry T k i j =
      ∫ p in (Ioc 0 T) ×ˢ (Ioc 0 T),
        k p.1 p.2 * cosineBasisFun T i p.1 * cosineBasisFun T j p.2 := by
  rw [transferMatrixEntry]

/-- Time-invariant convolution kernel transfer matrix entry
$W_{ij} = \int_{\mathbb{T}^2} k(t - \tau) q(i, t) q(j, \tau)\,dt\,d\tau$. -/
noncomputable def ltiTransferMatrixEntry (T : ℝ) (k : ℝ → ℝ) (i j : ℕ) : ℝ :=
  transferMatrixEntry T (fun t τ ↦ k (t - τ)) i j

theorem ltiTransferMatrixEntry_def (T : ℝ) (k : ℝ → ℝ) (i j : ℕ) :
    ltiTransferMatrixEntry T k i j =
      transferMatrixEntry T (fun t τ ↦ k (t - τ)) i j := by
  rw [ltiTransferMatrixEntry]

/-- Spectral reconstruction series $\sum_{i=0}^\infty G_i q(i, t)$ in the pointwise limit
(`tsum`). -/
noncomputable def spectralInvTransform (T : ℝ) (G : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' i : ℕ, G i * cosineBasisFun T i t

theorem spectralInvTransform_def (T : ℝ) (G : ℕ → ℝ) (t : ℝ) :
    spectralInvTransform T G t = ∑' i : ℕ, G i * cosineBasisFun T i t := by
  rw [spectralInvTransform]

@[simp]
theorem spectralInvTransform_apply (T : ℝ) (G : ℕ → ℝ) (t : ℝ) :
    spectralInvTransform T G t = ∑' i : ℕ, G i * cosineBasisFun T i t := by
  rw [spectralInvTransform]

/-! ### Rational and factored transfer functions and spectral operators -/

/-- General rational transfer function of a linear ODE system:
$H(s) = (\sum_{j=0}^m b_j s^j) / (\sum_{i=0}^n a_i s^i)$. -/
noncomputable def rationalTransferFun {R : Type*} [Field R] (num den : R[X]) (s : R) : R :=
  num.eval s / den.eval s

theorem rationalTransferFun_def {R : Type*} [Field R] (num den : R[X]) (s : R) :
    rationalTransferFun num den s = num.eval s / den.eval s := by
  rw [rationalTransferFun]

@[simp]
theorem rationalTransferFun_apply {R : Type*} [Field R] (num den : R[X]) (s : R) :
    rationalTransferFun num den s = num.eval s / den.eval s := by
  rw [rationalTransferFun]

/-- Factored transfer function
$H(s) = (b_m / a_n) \frac{\prod_{k=1}^m (s - \nu_k)}{\prod_{k=1}^n (s - s_k)}$ over a field. -/
noncomputable def factoredTransferFun {R : Type*} [Field R] (leadNum leadDen : R)
    (zeros poles : List R) (s : R) : R :=
  (leadNum / leadDen) *
    ((zeros.map (fun ν ↦ s - ν)).prod / (poles.map (fun p ↦ s - p)).prod)

theorem factoredTransferFun_def {R : Type*} [Field R] (leadNum leadDen : R)
    (zeros poles : List R) (s : R) :
    factoredTransferFun leadNum leadDen zeros poles s =
      (leadNum / leadDen) *
        ((zeros.map (fun ν ↦ s - ν)).prod / (poles.map (fun p ↦ s - p)).prod) := by
  rw [factoredTransferFun]

@[simp]
theorem factoredTransferFun_apply {R : Type*} [Field R] (leadNum leadDen : R)
    (zeros poles : List R) (s : R) :
    factoredTransferFun leadNum leadDen zeros poles s =
      (leadNum / leadDen) *
        ((zeros.map (fun ν ↦ s - ν)).prod / (poles.map (fun p ↦ s - p)).prod) := by
  rw [factoredTransferFun]

/-- Spectral two-dimensional transfer operator
$W = (a_n P^n + \dots + a_0 E)^{-1} (b_m P^m + \dots + b_0 E)$
in any ring/algebra `A` with scalar ring `R` (`eval₂`-based for finite or infinite operators). -/
noncomputable def spectralRationalOp {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (num den : R[X]) (P : A) (invOp : A → A) : A :=
  invOp (aeval P den) * aeval P num

theorem spectralRationalOp_def {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (num den : R[X]) (P : A) (invOp : A → A) :
    spectralRationalOp num den P invOp = invOp (aeval P den) * aeval P num := by
  rw [spectralRationalOp]

/-- Factored spectral transfer operator
$W = (b_m / a_n) \cdot (\prod_{k=1}^n (P - s_k E))^{-1} \prod_{j=1}^m (P - \nu_j E)$. -/
noncomputable def spectralFactoredOp {R A : Type*} [Field R] [Ring A] [Algebra R A]
    (leadNum leadDen : R) (zeros poles : List R) (P : A) (invOp : A → A) : A :=
  (leadNum / leadDen) •
    ((poles.map (fun p ↦ invOp (P - algebraMap R A p))).prod *
      (zeros.map (fun ν ↦ P - algebraMap R A ν)).prod)

theorem spectralFactoredOp_def {R A : Type*} [Field R] [Ring A] [Algebra R A]
    (leadNum leadDen : R) (zeros poles : List R) (P : A) (invOp : A → A) :
    spectralFactoredOp leadNum leadDen zeros poles P invOp =
      (leadNum / leadDen) •
        ((poles.map (fun p ↦ invOp (P - algebraMap R A p))).prod *
          (zeros.map (fun ν ↦ P - algebraMap R A ν)).prod) := by
  rw [spectralFactoredOp]

/-- Low-pass cutoff frequency scaling: $\hat H(s) = H(s / \hat \Omega)$. -/
noncomputable def lowPassScaleFun {R : Type*} [Div R] (H : R → R) (cutoff s : R) : R :=
  H (s / cutoff)

theorem lowPassScaleFun_def {R : Type*} [Div R] (H : R → R) (cutoff s : R) :
    lowPassScaleFun H cutoff s = H (s / cutoff) := by
  rw [lowPassScaleFun]

@[simp]
theorem lowPassScaleFun_apply {R : Type*} [Div R] (H : R → R) (cutoff s : R) :
    lowPassScaleFun H cutoff s = H (s / cutoff) := by
  rw [lowPassScaleFun]

/-- High-pass cutoff frequency transform: $\check H(s) = H(\hat \Omega / s)$. -/
noncomputable def highPassScaleFun {R : Type*} [Div R] (H : R → R) (cutoff s : R) : R :=
  H (cutoff / s)

theorem highPassScaleFun_def {R : Type*} [Div R] (H : R → R) (cutoff s : R) :
    highPassScaleFun H cutoff s = H (cutoff / s) := by
  rw [highPassScaleFun]

@[simp]
theorem highPassScaleFun_apply {R : Type*} [Div R] (H : R → R) (cutoff s : R) :
    highPassScaleFun H cutoff s = H (cutoff / s) := by
  rw [highPassScaleFun]

/-- Spectral low-pass cutoff scaling: $\hat W(P) = W(\hat \Omega^{-1} P)$. -/
noncomputable def lowPassScaleOp {R A : Type*} [Field R] [SMul R A]
    (W : A → A) (cutoff : R) (P : A) : A :=
  W (cutoff⁻¹ • P)

theorem lowPassScaleOp_def {R A : Type*} [Field R] [SMul R A]
    (W : A → A) (cutoff : R) (P : A) :
    lowPassScaleOp W cutoff P = W (cutoff⁻¹ • P) := by
  rw [lowPassScaleOp]

/-- Spectral high-pass transform: $\check W(P) = W(\hat \Omega P^{-1})$. -/
noncomputable def highPassScaleOp {R A : Type*} [SMul R A]
    (W : A → A) (cutoff : R) (Pinv : A) : A :=
  W (cutoff • Pinv)

theorem highPassScaleOp_def {R A : Type*} [SMul R A]
    (W : A → A) (cutoff : R) (Pinv : A) :
    highPassScaleOp W cutoff Pinv = W (cutoff • Pinv) := by
  rw [highPassScaleOp]

/-- Ideal low-pass magnitude response: `1` for `ω ≤ Ω` and `0` for `ω > Ω`. -/
noncomputable def idealLowPassMag (cutoff ω : ℝ) : ℝ :=
  if ω ≤ cutoff then 1 else 0

theorem idealLowPassMag_def (cutoff ω : ℝ) :
    idealLowPassMag cutoff ω = if ω ≤ cutoff then 1 else 0 := by
  rw [idealLowPassMag]

@[simp]
theorem idealLowPassMag_of_le {cutoff ω : ℝ} (hω : ω ≤ cutoff) :
    idealLowPassMag cutoff ω = 1 := by
  rw [idealLowPassMag_def, ite_eq_left_iff]
  exact fun h ↦ absurd hω h

@[simp]
theorem idealLowPassMag_of_lt {cutoff ω : ℝ} (hω : cutoff < ω) :
    idealLowPassMag cutoff ω = 0 := by
  rw [idealLowPassMag_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_le.mpr hω)

/-- Ideal high-pass magnitude response: `1` for `ω ≥ Ω` and `0` for `ω < Ω`. -/
noncomputable def idealHighPassMag (cutoff ω : ℝ) : ℝ :=
  if cutoff ≤ ω then 1 else 0

theorem idealHighPassMag_def (cutoff ω : ℝ) :
    idealHighPassMag cutoff ω = if cutoff ≤ ω then 1 else 0 := by
  rw [idealHighPassMag]

@[simp]
theorem idealHighPassMag_of_le {cutoff ω : ℝ} (hω : cutoff ≤ ω) :
    idealHighPassMag cutoff ω = 1 := by
  rw [idealHighPassMag_def, ite_eq_left_iff]
  exact fun h ↦ absurd hω h

@[simp]
theorem idealHighPassMag_of_lt {cutoff ω : ℝ} (hω : ω < cutoff) :
    idealHighPassMag cutoff ω = 0 := by
  rw [idealHighPassMag_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_le.mpr hω)

/-! ### Four elementary spectral block operators -/

/-- Proportional block matrix entry $A_{ij} = \int_0^T a(t) q(i, t) q(j, t)\,dt$. -/
noncomputable def propBlockEntry (T : ℝ) (a : ℝ → ℝ) (i j : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..T, a t * cosineBasisFun T i t * cosineBasisFun T j t

theorem propBlockEntry_def (T : ℝ) (a : ℝ → ℝ) (i j : ℕ) :
    propBlockEntry T a i j =
      ∫ t in (0 : ℝ)..T, a t * cosineBasisFun T i t * cosineBasisFun T j t := by
  rw [propBlockEntry]

@[simp]
theorem propBlockEntry_apply (T : ℝ) (a : ℝ → ℝ) (i j : ℕ) :
    propBlockEntry T a i j =
      ∫ t in (0 : ℝ)..T, a t * cosineBasisFun T i t * cosineBasisFun T j t := by
  rw [propBlockEntry]

/-- Integral block matrix entry $P^{-1}_{ij} = \int_0^T q(i, t) \int_0^t q(j, \tau)\,d\tau\,dt$. -/
noncomputable def intBlockEntry (T : ℝ) (i j : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * ∫ τ in (0 : ℝ)..t, cosineBasisFun T j τ

theorem intBlockEntry_def (T : ℝ) (i j : ℕ) :
    intBlockEntry T i j =
      ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * ∫ τ in (0 : ℝ)..t, cosineBasisFun T j τ := by
  rw [intBlockEntry]

@[simp]
theorem intBlockEntry_apply (T : ℝ) (i j : ℕ) :
    intBlockEntry T i j =
      ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * ∫ τ in (0 : ℝ)..t, cosineBasisFun T j τ := by
  rw [intBlockEntry]

/-- Derivative block matrix entry
$P_{ij} = q(i, 0) q(j, 0) + \int_0^T q(i, t) q'(j, t)\,dt$. -/
noncomputable def diffBlockEntry (T : ℝ) (i j : ℕ) : ℝ :=
  cosineBasisFun T i 0 * cosineBasisFun T j 0 +
    ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * cosineBasisDeriv T j t

theorem diffBlockEntry_def (T : ℝ) (i j : ℕ) :
    diffBlockEntry T i j =
      cosineBasisFun T i 0 * cosineBasisFun T j 0 +
        ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * cosineBasisDeriv T j t := by
  rw [diffBlockEntry]

@[simp]
theorem diffBlockEntry_apply (T : ℝ) (i j : ℕ) :
    diffBlockEntry T i j =
      cosineBasisFun T i 0 * cosineBasisFun T j 0 +
        ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * cosineBasisDeriv T j t := by
  rw [diffBlockEntry]

/-- Pure time-shift block matrix entry with natural extension beyond $[0, T]$:
$S_{ij}(\tau) = \int_0^T q(i, t) q(j, t + \tau)\,dt$. -/
noncomputable def shiftBlockNaturalEntry (T τ : ℝ) (i j : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * cosineBasisFun T j (t + τ)

theorem shiftBlockNaturalEntry_def (T τ : ℝ) (i j : ℕ) :
    shiftBlockNaturalEntry T τ i j =
      ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * cosineBasisFun T j (t + τ) := by
  rw [shiftBlockNaturalEntry]

@[simp]
theorem shiftBlockNaturalEntry_apply (T τ : ℝ) (i j : ℕ) :
    shiftBlockNaturalEntry T τ i j =
      ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * cosineBasisFun T j (t + τ) := by
  rw [shiftBlockNaturalEntry]

/-- Zero-extended pure time-shift function $q_0(j, u) = q(j, u)$ if $u \in [0, T]$ else $0$. -/
noncomputable def cosineBasisZeroExt (T : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  if u ∈ Icc 0 T then cosineBasisFun T j u else 0

theorem cosineBasisZeroExt_def (T : ℝ) (j : ℕ) (u : ℝ) :
    cosineBasisZeroExt T j u = if u ∈ Icc 0 T then cosineBasisFun T j u else 0 := by
  rw [cosineBasisZeroExt]

/-- Zero-extended pure time-shift block entry
$\int_0^T q(i, t) q_0(j, t + \tau)\,dt$ (covers both Appendix $S^+$ and $S^-$). -/
noncomputable def shiftBlockZeroExtEntry (T τ : ℝ) (i j : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * cosineBasisZeroExt T j (t + τ)

theorem shiftBlockZeroExtEntry_def (T τ : ℝ) (i j : ℕ) :
    shiftBlockZeroExtEntry T τ i j =
      ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * cosineBasisZeroExt T j (t + τ) := by
  rw [shiftBlockZeroExtEntry]

/-- Explicit paper closed-form matrix entries for $P^{-1}_{ij}$. -/
noncomputable def intBlockFormula (T : ℝ) (i j : ℕ) : ℝ :=
  if i = 0 then
    if j = 0 then T / 2
    else Real.sqrt 2 * T * (1 - (-1 : ℝ) ^ j) / ((j : ℝ) ^ 2 * Real.pi ^ 2)
  else
    if j = 0 then -Real.sqrt 2 * T * (1 - (-1 : ℝ) ^ i) / ((i : ℝ) ^ 2 * Real.pi ^ 2)
    else if i = j then 0
    else 2 * T * ((-1 : ℝ) ^ (i + j) - 1) / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi ^ 2)

theorem intBlockFormula_def (T : ℝ) (i j : ℕ) :
    intBlockFormula T i j =
      if i = 0 then
        if j = 0 then T / 2
        else Real.sqrt 2 * T * (1 - (-1 : ℝ) ^ j) / ((j : ℝ) ^ 2 * Real.pi ^ 2)
      else
        if j = 0 then -Real.sqrt 2 * T * (1 - (-1 : ℝ) ^ i) / ((i : ℝ) ^ 2 * Real.pi ^ 2)
        else if i = j then 0
        else 2 * T * ((-1 : ℝ) ^ (i + j) - 1) / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi ^ 2) := by
  rw [intBlockFormula]

/-- Explicit paper closed-form matrix entries for $P_{ij}$. -/
noncomputable def diffBlockFormula (T : ℝ) (i j : ℕ) : ℝ :=
  if i = 0 then
    if j = 0 then 1 / T
    else (-1 : ℝ) ^ j * Real.sqrt 2 / T
  else
    if j = 0 then Real.sqrt 2 / T
    else if i = j then 2 / T
    else 2 * ((i : ℝ) ^ 2 - (-1 : ℝ) ^ (i + j) * (j : ℝ) ^ 2) /
      (T * ((i : ℝ) ^ 2 - (j : ℝ) ^ 2))

theorem diffBlockFormula_def (T : ℝ) (i j : ℕ) :
    diffBlockFormula T i j =
      if i = 0 then
        if j = 0 then 1 / T
        else (-1 : ℝ) ^ j * Real.sqrt 2 / T
      else
        if j = 0 then Real.sqrt 2 / T
        else if i = j then 2 / T
        else 2 * ((i : ℝ) ^ 2 - (-1 : ℝ) ^ (i + j) * (j : ℝ) ^ 2) /
          (T * ((i : ℝ) ^ 2 - (j : ℝ) ^ 2)) := by
  rw [diffBlockFormula]

/-- Explicit closed-form matrix entries given in lines 239--240 for parameter `τ`
(corresponding to the indicator $\chi_{[0, \tau]}$; replace `τ` by `T - τ` for
$\chi_{[0, T - \tau]}$). -/
noncomputable def propBlockIndicatorFormula (T τ : ℝ) (i j : ℕ) : ℝ :=
  if i = 0 then
    if j = 0 then τ / T
    else Real.sqrt 2 / ((j : ℝ) * Real.pi) * Real.sin ((j : ℝ) * Real.pi * τ / T)
  else
    if j = 0 then Real.sqrt 2 / ((i : ℝ) * Real.pi) * Real.sin ((i : ℝ) * Real.pi * τ / T)
    else if i = j then
      τ / T + 1 / (2 * (i : ℝ) * Real.pi) * Real.sin (2 * (i : ℝ) * Real.pi * τ / T)
    else
      2 / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi) *
        ((i : ℝ) * Real.sin ((i : ℝ) * Real.pi * τ / T) *
          Real.cos ((j : ℝ) * Real.pi * τ / T) -
         (j : ℝ) * Real.cos ((i : ℝ) * Real.pi * τ / T) *
          Real.sin ((j : ℝ) * Real.pi * τ / T))

theorem propBlockIndicatorFormula_def (T τ : ℝ) (i j : ℕ) :
    propBlockIndicatorFormula T τ i j =
      if i = 0 then
        if j = 0 then τ / T
        else Real.sqrt 2 / ((j : ℝ) * Real.pi) * Real.sin ((j : ℝ) * Real.pi * τ / T)
      else
        if j = 0 then Real.sqrt 2 / ((i : ℝ) * Real.pi) * Real.sin ((i : ℝ) * Real.pi * τ / T)
        else if i = j then
          τ / T + 1 / (2 * (i : ℝ) * Real.pi) * Real.sin (2 * (i : ℝ) * Real.pi * τ / T)
        else
          2 / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi) *
            ((i : ℝ) * Real.sin ((i : ℝ) * Real.pi * τ / T) *
              Real.cos ((j : ℝ) * Real.pi * τ / T) -
             (j : ℝ) * Real.cos ((i : ℝ) * Real.pi * τ / T) *
              Real.sin ((j : ℝ) * Real.pi * τ / T)) := by
  rw [propBlockIndicatorFormula]

/-- Explicit closed-form matrix entries for the natural-extension shift block $S_{ij}(\tau)$. -/
noncomputable def shiftBlockNaturalFormula (T τ : ℝ) (i j : ℕ) : ℝ :=
  if i = 0 then
    if j = 0 then 1
    else Real.sqrt 2 * ((-1 : ℝ) ^ j - 1) / ((j : ℝ) * Real.pi) *
      Real.sin ((j : ℝ) * Real.pi * τ / T)
  else
    if j = 0 then 0
    else if i = j then Real.cos ((i : ℝ) * Real.pi * τ / T)
    else 2 * (j : ℝ) * (1 - (-1 : ℝ) ^ (i + j)) / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi) *
      Real.sin ((j : ℝ) * Real.pi * τ / T)

theorem shiftBlockNaturalFormula_def (T τ : ℝ) (i j : ℕ) :
    shiftBlockNaturalFormula T τ i j =
      if i = 0 then
        if j = 0 then 1
        else Real.sqrt 2 * ((-1 : ℝ) ^ j - 1) / ((j : ℝ) * Real.pi) *
          Real.sin ((j : ℝ) * Real.pi * τ / T)
      else
        if j = 0 then 0
        else if i = j then Real.cos ((i : ℝ) * Real.pi * τ / T)
        else 2 * (j : ℝ) * (1 - (-1 : ℝ) ^ (i + j)) / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi) *
          Real.sin ((j : ℝ) * Real.pi * τ / T) := by
  rw [shiftBlockNaturalFormula]

/-- Explicit Appendix closed-form matrix entries $S^+_{ij}(\tau)$ for $\tau > 0$ under zero
extension. -/
noncomputable def shiftBlockZeroPosFormula (T τ : ℝ) (i j : ℕ) : ℝ :=
  if i = 0 then
    if j = 0 then (T - τ) / T
    else -Real.sqrt 2 / ((j : ℝ) * Real.pi) * Real.sin ((j : ℝ) * Real.pi * τ / T)
  else
    if j = 0 then Real.sqrt 2 / ((i : ℝ) * Real.pi) * Real.sin ((i : ℝ) * Real.pi * (T - τ) / T)
    else if i = j then
      (T - τ) / T * Real.cos ((i : ℝ) * Real.pi * τ / T) -
        1 / ((i : ℝ) * Real.pi) * Real.sin ((i : ℝ) * Real.pi * τ / T)
    else
      2 / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi) *
        ((j : ℝ) * Real.sin ((j : ℝ) * Real.pi * τ / T) -
         (i : ℝ) * (-1 : ℝ) ^ (i + j) * Real.sin ((i : ℝ) * Real.pi * τ / T))

theorem shiftBlockZeroPosFormula_def (T τ : ℝ) (i j : ℕ) :
    shiftBlockZeroPosFormula T τ i j =
      if i = 0 then
        if j = 0 then (T - τ) / T
        else -Real.sqrt 2 / ((j : ℝ) * Real.pi) * Real.sin ((j : ℝ) * Real.pi * τ / T)
      else
        if j = 0 then
          Real.sqrt 2 / ((i : ℝ) * Real.pi) * Real.sin ((i : ℝ) * Real.pi * (T - τ) / T)
        else if i = j then
          (T - τ) / T * Real.cos ((i : ℝ) * Real.pi * τ / T) -
            1 / ((i : ℝ) * Real.pi) * Real.sin ((i : ℝ) * Real.pi * τ / T)
        else
          2 / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi) *
            ((j : ℝ) * Real.sin ((j : ℝ) * Real.pi * τ / T) -
             (i : ℝ) * (-1 : ℝ) ^ (i + j) * Real.sin ((i : ℝ) * Real.pi * τ / T)) := by
  rw [shiftBlockZeroPosFormula]

/-- Explicit Appendix closed-form matrix entries $S^-_{ij}(\tau)$ for $\tau < 0$ under zero
extension. -/
noncomputable def shiftBlockZeroNegFormula (T τ : ℝ) (i j : ℕ) : ℝ :=
  if i = 0 then
    if j = 0 then (T + τ) / T
    else Real.sqrt 2 / ((j : ℝ) * Real.pi) * Real.sin ((j : ℝ) * Real.pi * (T + τ) / T)
  else
    if j = 0 then Real.sqrt 2 / ((i : ℝ) * Real.pi) * Real.sin ((i : ℝ) * Real.pi * τ / T)
    else if i = j then
      (T + τ) / T * Real.cos ((i : ℝ) * Real.pi * τ / T) +
        1 / ((i : ℝ) * Real.pi) * Real.sin ((i : ℝ) * Real.pi * τ / T)
    else
      2 / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi) *
        ((i : ℝ) * Real.sin ((i : ℝ) * Real.pi * τ / T) -
         (j : ℝ) * (-1 : ℝ) ^ (i + j) * Real.sin ((j : ℝ) * Real.pi * τ / T))

theorem shiftBlockZeroNegFormula_def (T τ : ℝ) (i j : ℕ) :
    shiftBlockZeroNegFormula T τ i j =
      if i = 0 then
        if j = 0 then (T + τ) / T
        else Real.sqrt 2 / ((j : ℝ) * Real.pi) * Real.sin ((j : ℝ) * Real.pi * (T + τ) / T)
      else
        if j = 0 then Real.sqrt 2 / ((i : ℝ) * Real.pi) * Real.sin ((i : ℝ) * Real.pi * τ / T)
        else if i = j then
          (T + τ) / T * Real.cos ((i : ℝ) * Real.pi * τ / T) +
            1 / ((i : ℝ) * Real.pi) * Real.sin ((i : ℝ) * Real.pi * τ / T)
        else
          2 / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi) *
            ((i : ℝ) * Real.sin ((i : ℝ) * Real.pi * τ / T) -
             (j : ℝ) * (-1 : ℝ) ^ (i + j) * Real.sin ((j : ℝ) * Real.pi * τ / T)) := by
  rw [shiftBlockZeroNegFormula]

/-! ### Butterworth, Linkwitz--Riley, Chebyshev Type I & Type II Filter Definitions -/

/-- Angle parameter $(-\pi + 2 \pi k) / (2 n)$ for $k \in \{1, \dots, n\}$ (1-indexed via
$k \in \mathbb{N}$). -/
noncomputable def bwAngle (n k : ℕ) : ℝ :=
  (-Real.pi + 2 * Real.pi * (k : ℝ)) / (2 * (n : ℝ))

theorem bwAngle_def (n k : ℕ) :
    bwAngle n k = (-Real.pi + 2 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) := by
  rw [bwAngle]

/-- Real coefficient $A_k = \sin((-\pi + 2 \pi k) / (2 n))$. -/
noncomputable def bwA (n k : ℕ) : ℝ :=
  Real.sin (bwAngle n k)

theorem bwA_def (n k : ℕ) : bwA n k = Real.sin (bwAngle n k) := by
  rw [bwA]

/-- Imaginary coefficient $B_k = \cos((-\pi + 2 \pi k) / (2 n))$. -/
noncomputable def bwB (n k : ℕ) : ℝ :=
  Real.cos (bwAngle n k)

theorem bwB_def (n k : ℕ) : bwB n k = Real.cos (bwAngle n k) := by
  rw [bwB]

/-- $k$-th Butterworth pole $s_k^{\mathrm{BW}} = i \exp(i (-\pi + 2 \pi k)/(2n))
= -A_k + i B_k$. -/
noncomputable def bwPole (n k : ℕ) : ℂ :=
  -(bwA n k : ℂ) + Complex.I * (bwB n k : ℂ)

theorem bwPole_def (n k : ℕ) :
    bwPole n k = -(bwA n k : ℂ) + Complex.I * (bwB n k : ℂ) := by
  rw [bwPole]

/-- Butterworth transfer function
$H^{\mathrm{BW}}(s) = [\prod_{k=1}^n (s - s_k^{\mathrm{BW}})]^{-1}$
at unit cutoff frequency $\hat \Omega = 1$. -/
noncomputable def butterworthH (n : ℕ) (s : ℂ) : ℂ :=
  (∏ k ∈ Finset.Icc 1 n, (s - bwPole n k))⁻¹

theorem butterworthH_def (n : ℕ) (s : ℂ) :
    butterworthH n s = (∏ k ∈ Finset.Icc 1 n, (s - bwPole n k))⁻¹ := by
  rw [butterworthH]

/-- Quadratic real-coefficient representation of the Butterworth transfer function
`butterworthH`. -/
noncomputable def butterworthHQuad (n : ℕ) (s : ℂ) : ℂ :=
  if Even n then
    (∏ k ∈ Finset.Icc 1 (n / 2), (s ^ 2 + 2 * (bwA n k : ℂ) * s + 1))⁻¹
  else
    ((s + 1) * ∏ k ∈ Finset.Icc 1 ((n - 1) / 2), (s ^ 2 + 2 * (bwA n k : ℂ) * s + 1))⁻¹

theorem butterworthHQuad_def (n : ℕ) (s : ℂ) :
    butterworthHQuad n s =
      if Even n then
        (∏ k ∈ Finset.Icc 1 (n / 2), (s ^ 2 + 2 * (bwA n k : ℂ) * s + 1))⁻¹
      else
        ((s + 1) * ∏ k ∈ Finset.Icc 1 ((n - 1) / 2), (s ^ 2 + 2 * (bwA n k : ℂ) * s + 1))⁻¹ := by
  rw [butterworthHQuad]

/-- Spectral Butterworth two-dimensional transfer operator $W^{\mathrm{BW}}(P)$ in any unital
`ℂ`-algebra generated by `P` (using `List.prod` in order `1..n` so noncommutative rings `A`
such as matrices are supported directly). -/
noncomputable def butterworthW {A : Type*} [Ring A] [Algebra ℂ A]
    (n : ℕ) (P : A) (invOp : A → A) : A :=
  invOp (((List.range' 1 n).map (fun k ↦ P - bwPole n k • (1 : A))).prod)

theorem butterworthW_def {A : Type*} [Ring A] [Algebra ℂ A]
    (n : ℕ) (P : A) (invOp : A → A) :
    butterworthW n P invOp =
      invOp (((List.range' 1 n).map (fun k ↦ P - bwPole n k • (1 : A))).prod) := by
  rw [butterworthW]

/-- Quadratic real-coefficient spectral Butterworth operator $W^{\mathrm{BW}}(P)$ in any unital
`ℝ`-algebra. -/
noncomputable def butterworthWQuad {A : Type*} [Ring A] [Algebra ℝ A]
    (n : ℕ) (P : A) (invOp : A → A) : A :=
  if Even n then
    invOp (((List.range' 1 (n / 2)).map
      (fun k ↦ P ^ 2 + (2 * bwA n k) • P + (1 : A))).prod)
  else
    invOp ((P + (1 : A)) * ((List.range' 1 ((n - 1) / 2)).map
      (fun k ↦ P ^ 2 + (2 * bwA n k) • P + (1 : A))).prod)

theorem butterworthWQuad_def {A : Type*} [Ring A] [Algebra ℝ A]
    (n : ℕ) (P : A) (invOp : A → A) :
    butterworthWQuad n P invOp =
      if Even n then
        invOp (((List.range' 1 (n / 2)).map
          (fun k ↦ P ^ 2 + (2 * bwA n k) • P + (1 : A))).prod)
      else
        invOp ((P + (1 : A)) * ((List.range' 1 ((n - 1) / 2)).map
          (fun k ↦ P ^ 2 + (2 * bwA n k) • P + (1 : A))).prod) := by
  rw [butterworthWQuad]

/-- $(2n)$th-order Linkwitz--Riley transfer function $H^{\mathrm{LR}}(s) = (H^{\mathrm{BW}}(s))^2$
built by cascading two $n$th-order Butterworth filters. -/
noncomputable def linkwitzRileyH (n : ℕ) (s : ℂ) : ℂ :=
  (butterworthH n s) ^ 2

theorem linkwitzRileyH_def (n : ℕ) (s : ℂ) :
    linkwitzRileyH n s = (butterworthH n s) ^ 2 := by
  rw [linkwitzRileyH]

/-- Linkwitz--Riley spectral transfer operator $W^{\mathrm{LR}}(P) = (W^{\mathrm{BW}}(P))^2$. -/
noncomputable def linkwitzRileyW {A : Type*} [Ring A] (W_bw : A) : A :=
  W_bw ^ 2

theorem linkwitzRileyW_def {A : Type*} [Ring A] (W_bw : A) :
    linkwitzRileyW W_bw = W_bw ^ 2 := by
  rw [linkwitzRileyW]

/-- Chebyshev parameter $\lambda = \frac{1}{n} \mathrm{arsinh}(1 / \varepsilon)$. -/
noncomputable def chebLambda (n : ℕ) (ε : ℝ) : ℝ :=
  Real.arsinh (1 / ε) / (n : ℝ)

theorem chebLambda_def (n : ℕ) (ε : ℝ) :
    chebLambda n ε = Real.arsinh (1 / ε) / (n : ℝ) := by
  rw [chebLambda]

/-- Chebyshev real semi-axis $\alpha = \sinh \lambda$. -/
noncomputable def chebAlpha (n : ℕ) (ε : ℝ) : ℝ :=
  Real.sinh (chebLambda n ε)

theorem chebAlpha_def (n : ℕ) (ε : ℝ) :
    chebAlpha n ε = Real.sinh (chebLambda n ε) := by
  rw [chebAlpha]

/-- Chebyshev imaginary semi-axis $\beta = \cosh \lambda$. -/
noncomputable def chebBeta (n : ℕ) (ε : ℝ) : ℝ :=
  Real.cosh (chebLambda n ε)

theorem chebBeta_def (n : ℕ) (ε : ℝ) :
    chebBeta n ε = Real.cosh (chebLambda n ε) := by
  rw [chebBeta]

/-- Chebyshev Type I normalizing factor $\gamma = 2^{n - 1} \varepsilon$. -/
noncomputable def chebGamma (n : ℕ) (ε : ℝ) : ℝ :=
  (2 : ℝ) ^ (n - 1) * ε

theorem chebGamma_def (n : ℕ) (ε : ℝ) :
    chebGamma n ε = (2 : ℝ) ^ (n - 1) * ε := by
  rw [chebGamma]

/-- $k$-th Chebyshev Type I pole $s_k^{\mathrm{CI}} = -\alpha A_k + i \beta B_k$. -/
noncomputable def chebIPole (n : ℕ) (ε : ℝ) (k : ℕ) : ℂ :=
  -(chebAlpha n ε * bwA n k : ℂ) + Complex.I * (chebBeta n ε * bwB n k : ℂ)

theorem chebIPole_def (n : ℕ) (ε : ℝ) (k : ℕ) :
    chebIPole n ε k =
      -(chebAlpha n ε * bwA n k : ℂ) + Complex.I * (chebBeta n ε * bwB n k : ℂ) := by
  rw [chebIPole]

/-- Squared modulus $\rho_k^2 = (\alpha A_k)^2 + (\beta B_k)^2$ of $s_k^{\mathrm{CI}}$. -/
noncomputable def chebRhoSq (n : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  (chebAlpha n ε * bwA n k) ^ 2 + (chebBeta n ε * bwB n k) ^ 2

theorem chebRhoSq_def (n : ℕ) (ε : ℝ) (k : ℕ) :
    chebRhoSq n ε k =
      (chebAlpha n ε * bwA n k) ^ 2 + (chebBeta n ε * bwB n k) ^ 2 := by
  rw [chebRhoSq]

/-- Chebyshev Type I transfer function
$H^{\mathrm{CI}}(s) = [\gamma \prod_{k=1}^n (s - s_k^{\mathrm{CI}})]^{-1}$. -/
noncomputable def chebyshevIH (n : ℕ) (ε : ℝ) (s : ℂ) : ℂ :=
  ((chebGamma n ε : ℂ) * ∏ k ∈ Finset.Icc 1 n, (s - chebIPole n ε k))⁻¹

theorem chebyshevIH_def (n : ℕ) (ε : ℝ) (s : ℂ) :
    chebyshevIH n ε s =
      ((chebGamma n ε : ℂ) * ∏ k ∈ Finset.Icc 1 n, (s - chebIPole n ε k))⁻¹ := by
  rw [chebyshevIH]

/-- Quadratic real-coefficient representation of `chebyshevIH`. -/
noncomputable def chebyshevIHQuad (n : ℕ) (ε : ℝ) (s : ℂ) : ℂ :=
  let α := chebAlpha n ε
  if Even n then
    ((chebGamma n ε : ℂ) *
      ∏ k ∈ Finset.Icc 1 (n / 2),
        (s ^ 2 + 2 * (α * bwA n k : ℂ) * s + (chebRhoSq n ε k : ℂ)))⁻¹
  else
    ((chebGamma n ε : ℂ) * (s + (α : ℂ)) *
      ∏ k ∈ Finset.Icc 1 ((n - 1) / 2),
        (s ^ 2 + 2 * (α * bwA n k : ℂ) * s + (chebRhoSq n ε k : ℂ)))⁻¹

theorem chebyshevIHQuad_def (n : ℕ) (ε : ℝ) (s : ℂ) :
    chebyshevIHQuad n ε s =
      let α := chebAlpha n ε
      if Even n then
        ((chebGamma n ε : ℂ) *
          ∏ k ∈ Finset.Icc 1 (n / 2),
            (s ^ 2 + 2 * (α * bwA n k : ℂ) * s + (chebRhoSq n ε k : ℂ)))⁻¹
      else
        ((chebGamma n ε : ℂ) * (s + (α : ℂ)) *
          ∏ k ∈ Finset.Icc 1 ((n - 1) / 2),
            (s ^ 2 + 2 * (α * bwA n k : ℂ) * s + (chebRhoSq n ε k : ℂ)))⁻¹ := by
  rw [chebyshevIHQuad]

/-- Spectral Chebyshev Type I transfer operator $W^{\mathrm{CI}}(P)$. -/
noncomputable def chebyshevIW {A : Type*} [Ring A] [Algebra ℂ A]
    (n : ℕ) (ε : ℝ) (P : A) (invOp : A → A) : A :=
  (chebGamma n ε : ℂ)⁻¹ •
    invOp (((List.range' 1 n).map (fun k ↦ P - chebIPole n ε k • (1 : A))).prod)

theorem chebyshevIW_def {A : Type*} [Ring A] [Algebra ℂ A]
    (n : ℕ) (ε : ℝ) (P : A) (invOp : A → A) :
    chebyshevIW n ε P invOp =
      (chebGamma n ε : ℂ)⁻¹ •
        invOp (((List.range' 1 n).map (fun k ↦ P - chebIPole n ε k • (1 : A))).prod) := by
  rw [chebyshevIW]

/-- Quadratic real-coefficient spectral Chebyshev Type I operator $W^{\mathrm{CI}}(P)$. -/
noncomputable def chebyshevIWQuad {A : Type*} [Ring A] [Algebra ℝ A]
    (n : ℕ) (ε : ℝ) (P : A) (invOp : A → A) : A :=
  let α := chebAlpha n ε
  if Even n then
    (chebGamma n ε)⁻¹ •
      invOp (((List.range' 1 (n / 2)).map
        (fun k ↦ P ^ 2 + (2 * α * bwA n k) • P + chebRhoSq n ε k • (1 : A))).prod)
  else
    (chebGamma n ε)⁻¹ •
      invOp ((P + α • (1 : A)) * ((List.range' 1 ((n - 1) / 2)).map
        (fun k ↦ P ^ 2 + (2 * α * bwA n k) • P + chebRhoSq n ε k • (1 : A))).prod)

theorem chebyshevIWQuad_def {A : Type*} [Ring A] [Algebra ℝ A]
    (n : ℕ) (ε : ℝ) (P : A) (invOp : A → A) :
    chebyshevIWQuad n ε P invOp =
      let α := chebAlpha n ε
      if Even n then
        (chebGamma n ε)⁻¹ •
          invOp (((List.range' 1 (n / 2)).map
            (fun k ↦ P ^ 2 + (2 * α * bwA n k) • P + chebRhoSq n ε k • (1 : A))).prod)
      else
        (chebGamma n ε)⁻¹ •
          invOp ((P + α • (1 : A)) * ((List.range' 1 ((n - 1) / 2)).map
            (fun k ↦ P ^ 2 + (2 * α * bwA n k) • P + chebRhoSq n ε k • (1 : A))).prod) := by
  rw [chebyshevIWQuad]

/-- Chebyshev Type II normalizing coefficient $\varkappa = n^{n \bmod 2} \varepsilon$. -/
noncomputable def chebKappa (n : ℕ) (ε : ℝ) : ℝ :=
  if Even n then ε else (n : ℝ) * ε

theorem chebKappa_def (n : ℕ) (ε : ℝ) :
    chebKappa n ε = if Even n then ε else (n : ℝ) * ε := by
  rw [chebKappa]

/-- $k$-th Chebyshev Type II zero $\nu_k^{\mathrm{CII}} = i / B_k$. -/
noncomputable def chebIIZero (n k : ℕ) : ℂ :=
  Complex.I / (bwB n k : ℂ)

theorem chebIIZero_def (n k : ℕ) : chebIIZero n k = Complex.I / (bwB n k : ℂ) := by
  rw [chebIIZero]

/-- $k$-th Chebyshev Type II pole $s_k^{\mathrm{CII}} = (s_k^{\mathrm{CI}})^{-1}$. -/
noncomputable def chebIIPole (n : ℕ) (ε : ℝ) (k : ℕ) : ℂ :=
  (chebIPole n ε k)⁻¹

theorem chebIIPole_def (n : ℕ) (ε : ℝ) (k : ℕ) :
    chebIIPole n ε k = (chebIPole n ε k)⁻¹ := by
  rw [chebIIPole]

/-- Chebyshev Type II transfer function $H^{\mathrm{CII}}(s)$. -/
noncomputable def chebyshevIIH (n : ℕ) (ε : ℝ) (s : ℂ) : ℂ :=
  (chebKappa n ε : ℂ) *
    (∏ k ∈ Finset.Icc 1 n, (s - chebIIPole n ε k))⁻¹ *
    ∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ 2 * k - 1 ≠ n), (s - chebIIZero n k)

theorem chebyshevIIH_def (n : ℕ) (ε : ℝ) (s : ℂ) :
    chebyshevIIH n ε s =
      (chebKappa n ε : ℂ) *
        (∏ k ∈ Finset.Icc 1 n, (s - chebIIPole n ε k))⁻¹ *
        ∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ 2 * k - 1 ≠ n), (s - chebIIZero n k) := by
  rw [chebyshevIIH]

/-- Quadratic real-coefficient representation of `chebyshevIIH`. -/
noncomputable def chebyshevIIHQuad (n : ℕ) (ε : ℝ) (s : ℂ) : ℂ :=
  let α := chebAlpha n ε
  if Even n then
    (chebKappa n ε : ℂ) *
      (∏ k ∈ Finset.Icc 1 (n / 2),
        (s ^ 2 + ((2 * α * bwA n k / chebRhoSq n ε k : ℝ) : ℂ) * s +
          ((1 / chebRhoSq n ε k : ℝ) : ℂ)))⁻¹ *
      ∏ k ∈ Finset.Icc 1 (n / 2), (s ^ 2 + ((1 / (bwB n k) ^ 2 : ℝ) : ℂ))
  else
    (chebKappa n ε : ℂ) *
      ((s + ((1 / α : ℝ) : ℂ)) *
        ∏ k ∈ Finset.Icc 1 ((n - 1) / 2),
          (s ^ 2 + ((2 * α * bwA n k / chebRhoSq n ε k : ℝ) : ℂ) * s +
            ((1 / chebRhoSq n ε k : ℝ) : ℂ)))⁻¹ *
      ∏ k ∈ Finset.Icc 1 ((n - 1) / 2), (s ^ 2 + ((1 / (bwB n k) ^ 2 : ℝ) : ℂ))

theorem chebyshevIIHQuad_def (n : ℕ) (ε : ℝ) (s : ℂ) :
    chebyshevIIHQuad n ε s =
      let α := chebAlpha n ε
      if Even n then
        (chebKappa n ε : ℂ) *
          (∏ k ∈ Finset.Icc 1 (n / 2),
            (s ^ 2 + ((2 * α * bwA n k / chebRhoSq n ε k : ℝ) : ℂ) * s +
              ((1 / chebRhoSq n ε k : ℝ) : ℂ)))⁻¹ *
          ∏ k ∈ Finset.Icc 1 (n / 2), (s ^ 2 + ((1 / (bwB n k) ^ 2 : ℝ) : ℂ))
      else
        (chebKappa n ε : ℂ) *
          ((s + ((1 / α : ℝ) : ℂ)) *
            ∏ k ∈ Finset.Icc 1 ((n - 1) / 2),
              (s ^ 2 + ((2 * α * bwA n k / chebRhoSq n ε k : ℝ) : ℂ) * s +
                ((1 / chebRhoSq n ε k : ℝ) : ℂ)))⁻¹ *
          ∏ k ∈ Finset.Icc 1 ((n - 1) / 2), (s ^ 2 + ((1 / (bwB n k) ^ 2 : ℝ) : ℂ)) := by
  rw [chebyshevIIHQuad]

/-- Spectral Chebyshev Type II transfer operator $W^{\mathrm{CII}}(P)$. -/
noncomputable def chebyshevIIW {A : Type*} [Ring A] [Algebra ℂ A]
    (n : ℕ) (ε : ℝ) (P : A) (invOp : A → A) : A :=
  (chebKappa n ε : ℂ) •
    (invOp (((List.range' 1 n).map (fun k ↦ P - chebIIPole n ε k • (1 : A))).prod) *
      (((List.range' 1 n).filter (fun k ↦ 2 * k - 1 ≠ n)).map
        (fun k ↦ P - chebIIZero n k • (1 : A))).prod)

theorem chebyshevIIW_def {A : Type*} [Ring A] [Algebra ℂ A]
    (n : ℕ) (ε : ℝ) (P : A) (invOp : A → A) :
    chebyshevIIW n ε P invOp =
      (chebKappa n ε : ℂ) •
        (invOp (((List.range' 1 n).map (fun k ↦ P - chebIIPole n ε k • (1 : A))).prod) *
          (((List.range' 1 n).filter (fun k ↦ 2 * k - 1 ≠ n)).map
            (fun k ↦ P - chebIIZero n k • (1 : A))).prod) := by
  rw [chebyshevIIW]

/-- Quadratic real-coefficient spectral Chebyshev Type II operator $W^{\mathrm{CII}}(P)$. -/
noncomputable def chebyshevIIWQuad {A : Type*} [Ring A] [Algebra ℝ A]
    (n : ℕ) (ε : ℝ) (P : A) (invOp : A → A) : A :=
  let α := chebAlpha n ε
  if Even n then
    (chebKappa n ε) •
      (invOp (((List.range' 1 (n / 2)).map (fun k ↦
        P ^ 2 + (2 * α * bwA n k / chebRhoSq n ε k) • P +
          (1 / chebRhoSq n ε k) • (1 : A))).prod) *
       ((List.range' 1 (n / 2)).map
         (fun k ↦ P ^ 2 + (1 / (bwB n k) ^ 2) • (1 : A))).prod)
  else
    (chebKappa n ε) •
      (invOp ((P + (1 / α) • (1 : A)) * ((List.range' 1 ((n - 1) / 2)).map (fun k ↦
        P ^ 2 + (2 * α * bwA n k / chebRhoSq n ε k) • P +
          (1 / chebRhoSq n ε k) • (1 : A))).prod) *
       ((List.range' 1 ((n - 1) / 2)).map
         (fun k ↦ P ^ 2 + (1 / (bwB n k) ^ 2) • (1 : A))).prod)

theorem chebyshevIIWQuad_def {A : Type*} [Ring A] [Algebra ℝ A]
    (n : ℕ) (ε : ℝ) (P : A) (invOp : A → A) :
    chebyshevIIWQuad n ε P invOp =
      let α := chebAlpha n ε
      if Even n then
        (chebKappa n ε) •
          (invOp (((List.range' 1 (n / 2)).map (fun k ↦
            P ^ 2 + (2 * α * bwA n k / chebRhoSq n ε k) • P +
              (1 / chebRhoSq n ε k) • (1 : A))).prod) *
           ((List.range' 1 (n / 2)).map
             (fun k ↦ P ^ 2 + (1 / (bwB n k) ^ 2) • (1 : A))).prod)
      else
        (chebKappa n ε) •
          (invOp ((P + (1 / α) • (1 : A)) * ((List.range' 1 ((n - 1) / 2)).map (fun k ↦
            P ^ 2 + (2 * α * bwA n k / chebRhoSq n ε k) • P +
              (1 / chebRhoSq n ε k) • (1 : A))).prod) *
           ((List.range' 1 ((n - 1) / 2)).map
             (fun k ↦ P ^ 2 + (1 / (bwB n k) ^ 2) • (1 : A))).prod) := by
  rw [chebyshevIIWQuad]

end Papers.arxiv_2508_07206

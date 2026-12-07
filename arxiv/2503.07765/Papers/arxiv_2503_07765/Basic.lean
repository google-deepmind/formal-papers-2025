module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Nelson, Behrouz Farhang-Boroujeny,
   "Theoretical Analysis of Multi-coding with Arbitrary Correlations Among the Codes",
   arXiv:2503.07765 (v3), https://arxiv.org/abs/2503.07765. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Foundations for Correlated Multi-Coding in AWGN Channels

This module defines the core Gaussian density and distribution functions, the additive white
Gaussian noise (AWGN) channel model, maximum-likelihood (ML) decision regions for unit-norm
linearly independent multi-code alphabets, the thin QR factorization of cyclically ordered
code matrices via Gram-Schmidt orthonormalization, and the affine integration bounds obtained
under orthogonal projection.

## Main declarations

- `Papers.arxiv_2503_07765.stdNormalPDF` and `Papers.arxiv_2503_07765.stdNormalCDF`: standard
  normal density $f(x) = (2\pi)^{-1/2} e^{-x^2/2}$ and cumulative distribution function
  $\Phi(x) = 1 - Q(x)$.
- `Papers.arxiv_2503_07765.IsUnitLinearIndepCode`: unit-norm and linear independence predicate
  for a code alphabet $\{\mathbf{s}_0, \dots, \mathbf{s}_{M-1}\} \subset \mathbb{R}^L$.
- `Papers.arxiv_2503_07765.awgnReceivedMeasure`,
  `Papers.arxiv_2503_07765.quasiOrthoDecisionRegion`,
  `Papers.arxiv_2503_07765.quasiOrthoCorrectProb`, and
  `Papers.arxiv_2503_07765.quasiOrthoErrorProb`: AWGN received vector distribution and
  symbol error probability.
- `Papers.arxiv_2503_07765.cyclicShiftIdx`, `Papers.arxiv_2503_07765.qrBasis`, and
  `Papers.arxiv_2503_07765.qrFactorR`: cyclic code ordering and thin QR decomposition
  $\mathbf{S}_i = \mathbf{Q}\mathbf{R}$ with $r_{0,0} = 1$ and $r_{j,j} > 0$.
- `Papers.arxiv_2503_07765.orthoProjCLM_map_multivariateGaussian_eq_pi`: Gaussian law of the
  projected received vector $\mathbf{y} = \mathbf{Q}^{\mathsf{T}}\mathbf{x}$.
- `Papers.arxiv_2503_07765.upperBoundY`, `Papers.arxiv_2503_07765.lowerBoundY`,
  `Papers.arxiv_2503_07765.stdNormalUpperBound`, and
  `Papers.arxiv_2503_07765.stdNormalLowerBound`: affine integration limits in $\mathbf{y}$- and
  standardized $\mathbf{v}$-coordinates.

## Source correspondence

Formalizes Section II.A (`sec:system_model`), equations (1)–(18) of Section II.B
(`sec:general_symbol_error`), and the lower integration limits in equations (34) and (40) of
Section III.B (`sec:quasi-biortho`) in `non_ortho.tex`
(`arXiv:2503.07765v3`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_07765

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace NNReal

/-! ### Standard normal density and cumulative distribution function -/

/-- The standard normal probability density function
$f(x) = \frac{1}{\sqrt{2\pi}} e^{-x^2/2}$. -/
noncomputable def stdNormalPDF (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

lemma stdNormalPDF_def (x : ℝ) :
    stdNormalPDF x = gaussianPDFReal 0 1 x := rfl

lemma stdNormalPDF_eq (x : ℝ) :
    stdNormalPDF x = (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := by
  simp [stdNormalPDF, gaussianPDFReal_def]

@[simp]
lemma stdNormalPDF_zero : stdNormalPDF 0 = (√(2 * π))⁻¹ := by
  simp [stdNormalPDF_eq]

@[simp]
lemma stdNormalPDF_neg (x : ℝ) : stdNormalPDF (-x) = stdNormalPDF x := by
  simp [stdNormalPDF_eq]

lemma stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

lemma stdNormalPDF_nonneg (x : ℝ) : 0 ≤ stdNormalPDF x :=
  gaussianPDFReal_nonneg 0 1 x

lemma measurable_stdNormalPDF : Measurable stdNormalPDF :=
  measurable_gaussianPDFReal 0 1

lemma integrable_stdNormalPDF : Integrable stdNormalPDF :=
  integrable_gaussianPDFReal 0 1

lemma integral_stdNormalPDF : ∫ x : ℝ, stdNormalPDF x = 1 :=
  integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- Derivative of the standard normal PDF: $f'(x) = -x f(x)$. -/
lemma hasDerivAt_stdNormalPDF (x : ℝ) :
    HasDerivAt stdNormalPDF (-x * stdNormalPDF x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1
    ring
  have h2 := (Real.hasDerivAt_exp (-x ^ 2 / 2)).comp x h1
  have h3 := h2.const_mul (√(2 * π))⁻¹
  convert h3 using 1
  · ext t
    exact stdNormalPDF_eq t
  · rw [stdNormalPDF_eq]
    ring

lemma continuous_stdNormalPDF : Continuous stdNormalPDF :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_stdNormalPDF x).continuousAt

/-- The standard normal cumulative distribution function $\Phi(x) = 1 - Q(x)$. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  1 - gaussianQ x

lemma stdNormalCDF_def (x : ℝ) : stdNormalCDF x = 1 - gaussianQ x := rfl

@[simp]
lemma stdNormalCDF_add_gaussianQ (x : ℝ) : stdNormalCDF x + gaussianQ x = 1 := by
  simp [stdNormalCDF]

@[simp]
lemma gaussianQ_add_stdNormalCDF (x : ℝ) : gaussianQ x + stdNormalCDF x = 1 := by
  simp [stdNormalCDF]

@[simp]
lemma stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  simp [stdNormalCDF, gaussianQ_zero]
  norm_num

@[simp]
lemma stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = gaussianQ x := by
  simp [stdNormalCDF, gaussianQ_neg]

lemma stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x := by
  rw [stdNormalCDF_def]
  linarith [gaussianQ_lt_one x]

lemma stdNormalCDF_lt_one (x : ℝ) : stdNormalCDF x < 1 := by
  rw [stdNormalCDF_def]
  linarith [gaussianQ_pos x]

/-- Derivative of the standard normal CDF: $\Phi'(x) = f(x)$. -/
lemma hasDerivAt_stdNormalCDF (x : ℝ) :
    HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
  have h1 := (hasDerivAt_gaussianQ x).const_sub 1
  rw [neg_neg] at h1
  exact h1

lemma continuous_stdNormalCDF : Continuous stdNormalCDF :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_stdNormalCDF x).continuousAt

lemma strictMono_stdNormalCDF : StrictMono stdNormalCDF :=
  fun _ _ h ↦ sub_lt_sub_left (strictAnti_gaussianQ h) 1

/-- Integral representation $\Phi(x) = \int_{-\infty}^{x} f(t)\,dt$. -/
lemma stdNormalCDF_eq_integral_Iic (x : ℝ) :
    stdNormalCDF x = ∫ t in Set.Iic x, stdNormalPDF t := by
  have h_sum : (∫ t in Set.Iic x, stdNormalPDF t) + (∫ t in Set.Ioi x, stdNormalPDF t) =
      ∫ t : ℝ, stdNormalPDF t := by
    rw [← Set.compl_Iic]
    exact MeasureTheory.integral_add_compl measurableSet_Iic integrable_stdNormalPDF
  rw [integral_stdNormalPDF] at h_sum
  have hQ : gaussianQ x = ∫ t in Set.Ioi x, stdNormalPDF t :=
    gaussianQ_eq_integral_gaussianPDFReal x
  linarith [stdNormalCDF_add_gaussianQ x]

/-- Interval integral representation $\Phi(b) - \Phi(a) = \int_a^b f(t)\,dt$. -/
lemma intervalIntegral_stdNormalPDF (a b : ℝ) :
    ∫ t in a..b, stdNormalPDF t = stdNormalCDF b - stdNormalCDF a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_stdNormalCDF x)
    (continuous_stdNormalPDF.intervalIntegrable a b)

/-! ### AWGN channel model and ML decision regions -/

/-- A multi-code alphabet $\{\mathbf{s}_0, \dots, \mathbf{s}_{M-1}\} \subset \mathbb{R}^L$
whose symbol vectors are linearly independent and have unit Euclidean norm. -/
def IsUnitLinearIndepCode {L M : ℕ} (s : Fin M → EuclideanSpace ℝ (Fin L)) : Prop :=
  (∀ i : Fin M, ‖s i‖ = 1) ∧ LinearIndependent ℝ s

/-- The Gaussian law $\mathcal{N}(\sqrt{\mathcal{E}}\mathbf{s}_i, \frac{N_0}{2}\mathbf{I}_L)$
of the received vector $\mathbf{x} = \sqrt{\mathcal{E}}\mathbf{s}_i + \mathbf{n}$ when
symbol $\mathbf{s}_i$ is transmitted over an AWGN channel with symbol energy $\mathcal{E}$
and noise power spectral density $N_0$. -/
noncomputable def awgnReceivedMeasure {L : ℕ} (energy noisePSD : ℝ)
    (s_i : EuclideanSpace ℝ (Fin L)) : Measure (EuclideanSpace ℝ (Fin L)) :=
  multivariateGaussian (√energy • s_i) ((noisePSD / 2) • (1 : Matrix (Fin L) (Fin L) ℝ))

lemma awgnReceivedMeasure_def {L : ℕ} (energy noisePSD : ℝ)
    (s_i : EuclideanSpace ℝ (Fin L)) :
    awgnReceivedMeasure energy noisePSD s_i =
      multivariateGaussian (√energy • s_i) ((noisePSD / 2) • (1 : Matrix (Fin L) (Fin L) ℝ)) :=
  rfl

/-- The strict maximum-likelihood (ML) decision region
$D_i = \{\mathbf{x} \in \mathbb{R}^L : \forall j \ne i,\, \mathbf{s}_j^{\mathsf{T}}\mathbf{x} <
\mathbf{s}_i^{\mathsf{T}}\mathbf{x}\}$ for symbol $\mathbf{s}_i$ in quasi-orthogonal
signaling. -/
def quasiOrthoDecisionRegion {L M : ℕ} (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) :
    Set (EuclideanSpace ℝ (Fin L)) :=
  {x | ∀ j : Fin M, j ≠ i → ⟪s j, x⟫_ℝ < ⟪s i, x⟫_ℝ}

lemma quasiOrthoDecisionRegion_iff {L M : ℕ} (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M)
    (x : EuclideanSpace ℝ (Fin L)) :
    x ∈ quasiOrthoDecisionRegion s i ↔ ∀ j : Fin M, j ≠ i → ⟪s j, x⟫_ℝ < ⟪s i, x⟫_ℝ :=
  Iff.rfl

lemma measurableSet_quasiOrthoDecisionRegion {L M : ℕ}
    (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) :
    MeasurableSet (quasiOrthoDecisionRegion s i) := by
  have h_eq : quasiOrthoDecisionRegion s i =
      ⋂ (j : Fin M) (_ : j ≠ i), {x | ⟪s j, x⟫_ℝ < ⟪s i, x⟫_ℝ} := by
    ext x
    simp [quasiOrthoDecisionRegion]
  rw [h_eq]
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact isOpen_lt (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    |>.measurableSet

/-- On unit-norm symbol vectors with $\mathcal{E} > 0$, maximizing the inner product
$\mathbf{s}_i^{\mathsf{T}}\mathbf{x}$ is equivalent to minimizing Euclidean distance
$\|\mathbf{x} - \sqrt{\mathcal{E}}\mathbf{s}_i\|^2$. -/
lemma inner_lt_iff_norm_sq_lt {L : ℕ} {energy : ℝ} (hE : 0 < energy)
    {s_i s_j x : EuclideanSpace ℝ (Fin L)} (hi : ‖s_i‖ = 1) (hj : ‖s_j‖ = 1) :
    ⟪s_j, x⟫_ℝ < ⟪s_i, x⟫_ℝ ↔ ‖x - √energy • s_i‖ ^ 2 < ‖x - √energy • s_j‖ ^ 2 := by
  have hsq : ‖√energy‖ ^ 2 = energy := by
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hE.le]
  have h_sq_i : ‖x - √energy • s_i‖ ^ 2 = ‖x‖ ^ 2 - 2 * √energy * ⟪s_i, x⟫_ℝ + energy := by
    rw [norm_sub_sq_real, norm_smul, hi, mul_one, real_inner_smul_right, real_inner_comm]
    linarith
  have h_sq_j : ‖x - √energy • s_j‖ ^ 2 = ‖x‖ ^ 2 - 2 * √energy * ⟪s_j, x⟫_ℝ + energy := by
    rw [norm_sub_sq_real, norm_smul, hj, mul_one, real_inner_smul_right, real_inner_comm]
    linarith
  have hsqrt : 0 < √energy := Real.sqrt_pos.mpr hE
  rw [h_sq_i, h_sq_j]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Probability $P_{c|\mathbf{s}_i}$ of correct symbol detection when $\mathbf{s}_i$ is
transmitted in a quasi-orthogonal multi-code system. -/
noncomputable def quasiOrthoCorrectProb {L M : ℕ} (energy noisePSD : ℝ)
    (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) : ℝ :=
  (awgnReceivedMeasure energy noisePSD (s i)).real (quasiOrthoDecisionRegion s i)

lemma quasiOrthoCorrectProb_def {L M : ℕ} (energy noisePSD : ℝ)
    (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) :
    quasiOrthoCorrectProb energy noisePSD s i =
      (awgnReceivedMeasure energy noisePSD (s i)).real (quasiOrthoDecisionRegion s i) :=
  rfl

/-- Average symbol error probability $P_e = 1 - \frac{1}{M}\sum_{i=0}^{M-1} P_{c|\mathbf{s}_i}$
for equiprobable quasi-orthogonal signaling. -/
noncomputable def quasiOrthoErrorProb {L M : ℕ} (energy noisePSD : ℝ)
    (s : Fin M → EuclideanSpace ℝ (Fin L)) : ℝ :=
  1 - (1 / (M : ℝ)) * ∑ i : Fin M, quasiOrthoCorrectProb energy noisePSD s i

lemma quasiOrthoErrorProb_def {L M : ℕ} (energy noisePSD : ℝ)
    (s : Fin M → EuclideanSpace ℝ (Fin L)) :
    quasiOrthoErrorProb energy noisePSD s =
      1 - (1 / (M : ℝ)) * ∑ i : Fin M, quasiOrthoCorrectProb energy noisePSD s i :=
  rfl

/-! ### Cyclic ordering and thin QR factorization via Gram-Schmidt -/

/-- The cyclic shift index $i \oplus k \pmod M$ placing $\mathbf{s}_i$ first, matching
$\mathbf{S}_i = [\mathbf{s}_i, \mathbf{s}_{i+1}, \dots, \mathbf{s}_{M-1}, \mathbf{s}_0, \dots,
\mathbf{s}_{i-1}]$. -/
def cyclicShiftIdx (M : ℕ) (i k : Fin M) : Fin M :=
  ⟨(i.1 + k.1) % M, Nat.mod_lt _ (Fin.pos i)⟩

@[simp]
lemma cyclicShiftIdx_zero {M : ℕ} [NeZero M] (i : Fin M) : cyclicShiftIdx M i 0 = i := by
  ext
  change (i.1 + 0) % M = i.1
  rw [add_zero]
  exact Nat.mod_eq_of_lt i.2

/-- The cyclically shifted sequence of code vectors starting at $\mathbf{s}_i$. -/
def cyclicCodeVectors {L M : ℕ} (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) :
    Fin M → EuclideanSpace ℝ (Fin L) :=
  fun k ↦ s (cyclicShiftIdx M i k)

lemma cyclicShiftIdx_injective {M : ℕ} (i : Fin M) : Function.Injective (cyclicShiftIdx M i) := by
  intro a b hab
  have hmod : (i.1 + a.1) ≡ (i.1 + b.1) [MOD M] := Fin.mk.inj_iff.mp hab
  have hcancel : a.1 % M = b.1 % M := Nat.ModEq.add_left_cancel' i.1 hmod
  rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hcancel
  exact Fin.ext hcancel

lemma isUnitLinearIndepCode_cyclicCodeVectors {L M : ℕ}
    {s : Fin M → EuclideanSpace ℝ (Fin L)} (hs : IsUnitLinearIndepCode s) (i : Fin M) :
    IsUnitLinearIndepCode (cyclicCodeVectors s i) :=
  ⟨fun _ ↦ hs.1 _, hs.2.comp _ (cyclicShiftIdx_injective i)⟩

/-- The $L \times M$ cyclically shifted code matrix $\mathbf{S}_i$ whose $k$-th column is
$\mathbf{s}_{i \oplus k}$. -/
def cyclicCodeMatrix {L M : ℕ} (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) :
    Matrix (Fin L) (Fin M) ℝ :=
  Matrix.of fun row col ↦ (cyclicCodeVectors s i col).ofLp row

/-- Orthonormal basis vectors $\mathbf{q}_0, \dots, \mathbf{q}_{M-1} \in \mathbb{R}^L$
obtained from Gram-Schmidt orthonormalization of $\mathbf{S}_i$. -/
noncomputable def qrBasis {L M : ℕ} (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) :
    Fin M → EuclideanSpace ℝ (Fin L) :=
  InnerProductSpace.gramSchmidtNormed ℝ (cyclicCodeVectors s i)

/-- Upper-triangular factor $\mathbf{R} \in \mathbb{R}^{M \times M}$ in the thin QR
factorization $\mathbf{S}_i = \mathbf{Q}\mathbf{R}$, with entries
$r_{k,j} = \langle \mathbf{q}_k, \mathbf{s}_{i \oplus j} \rangle$. -/
noncomputable def qrFactorR {L M : ℕ} (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun k j ↦ ⟪qrBasis s i k, cyclicCodeVectors s i j⟫_ℝ

lemma qrBasis_orthonormal {L M : ℕ} {s : Fin M → EuclideanSpace ℝ (Fin L)}
    (hs : IsUnitLinearIndepCode s) (i : Fin M) :
    Orthonormal ℝ (qrBasis s i) :=
  InnerProductSpace.gramSchmidtNormed_orthonormal (isUnitLinearIndepCode_cyclicCodeVectors hs i).2

lemma qrBasis_zero_eq {L M : ℕ} {s : Fin M → EuclideanSpace ℝ (Fin L)}
    (hs : IsUnitLinearIndepCode s) (i : Fin M) [NeZero M] :
    qrBasis s i 0 = s i := by
  have hIio : Finset.Iio (0 : Fin M) = ∅ := by
    ext x
    simp
  rw [qrBasis, InnerProductSpace.gramSchmidtNormed, InnerProductSpace.gramSchmidt_def,
    hIio, Finset.sum_empty, sub_zero, cyclicCodeVectors, cyclicShiftIdx_zero, hs.1 i]
  norm_num

lemma qrFactorR_isUpperTriangular {L M : ℕ} (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) :
    (qrFactorR s i).IsUpperTriangular := by
  intro k j hjk
  simp only [qrFactorR, Matrix.of_apply, qrBasis, InnerProductSpace.gramSchmidtNormed,
    real_inner_smul_left]
  exact mul_eq_zero_of_right _
    (InnerProductSpace.gramSchmidt_inv_triangular ℝ (cyclicCodeVectors s i) hjk)

lemma qrFactorR_zero_zero {L M : ℕ} {s : Fin M → EuclideanSpace ℝ (Fin L)}
    (hs : IsUnitLinearIndepCode s) (i : Fin M) [NeZero M] :
    qrFactorR s i 0 0 = 1 := by
  simp only [qrFactorR, Matrix.of_apply, qrBasis_zero_eq hs i, cyclicCodeVectors]
  rw [cyclicShiftIdx_zero, real_inner_self_eq_norm_sq, hs.1 i, one_pow]

lemma qrFactorR_diag_pos {L M : ℕ} {s : Fin M → EuclideanSpace ℝ (Fin L)}
    (hs : IsUnitLinearIndepCode s) (i j : Fin M) :
    0 < qrFactorR s i j j := by
  have hli := (isUnitLinearIndepCode_cyclicCodeVectors hs i).2
  set v := cyclicCodeVectors s i
  set w := InnerProductSpace.gramSchmidt ℝ v j
  have hw_ne : w ≠ 0 := InnerProductSpace.gramSchmidt_ne_zero j hli
  have hv_eq : v j = w + ∑ k ∈ Finset.Iio j,
      (⟪InnerProductSpace.gramSchmidt ℝ v k, v j⟫_ℝ /
        ‖InnerProductSpace.gramSchmidt ℝ v k‖ ^ 2) •
      InnerProductSpace.gramSchmidt ℝ v k :=
    InnerProductSpace.gramSchmidt_def'' ℝ v j
  have h_orth : ∀ k ∈ Finset.Iio j, ⟪w, InnerProductSpace.gramSchmidt ℝ v k⟫_ℝ = 0 := fun k hk ↦
    InnerProductSpace.gramSchmidt_orthogonal ℝ v (Finset.mem_Iio.mp hk).ne'
  have h_inner : ⟪w, v j⟫_ℝ = ⟪w, w⟫_ℝ := by
    rw [hv_eq, inner_add_right, inner_sum]
    have h_zero : ∑ k ∈ Finset.Iio j,
        ⟪w, (⟪InnerProductSpace.gramSchmidt ℝ v k, v j⟫_ℝ /
          ‖InnerProductSpace.gramSchmidt ℝ v k‖ ^ 2) •
          InnerProductSpace.gramSchmidt ℝ v k⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [real_inner_smul_right, h_orth k hk, mul_zero]
    rw [h_zero, add_zero]
  simp only [qrFactorR, Matrix.of_apply, qrBasis, InnerProductSpace.gramSchmidtNormed,
    real_inner_smul_left]
  change ‖w‖⁻¹ * ⟪w, v j⟫_ℝ > 0
  rw [h_inner, real_inner_self_eq_norm_sq]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw_ne)) (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))

/-- Column expansion $\mathbf{s}_{i \oplus j} = \sum_{k=0}^{j} r_{k,j}\mathbf{q}_k$ of
the thin QR factorization $\mathbf{S}_i = \mathbf{Q}\mathbf{R}$. -/
lemma cyclicCodeVectors_eq_sum_qrBasis {L M : ℕ} {s : Fin M → EuclideanSpace ℝ (Fin L)}
    (hs : IsUnitLinearIndepCode s) (i j : Fin M) :
    cyclicCodeVectors s i j = ∑ k : Fin M, qrFactorR s i k j • qrBasis s i k := by
  have hli := (isUnitLinearIndepCode_cyclicCodeVectors hs i).2
  set v := cyclicCodeVectors s i
  have hv_eq : v j = InnerProductSpace.gramSchmidt ℝ v j +
      ∑ k ∈ Finset.Iio j,
        (⟪InnerProductSpace.gramSchmidt ℝ v k, v j⟫_ℝ /
          ‖InnerProductSpace.gramSchmidt ℝ v k‖ ^ 2) •
        InnerProductSpace.gramSchmidt ℝ v k :=
    InnerProductSpace.gramSchmidt_def'' ℝ v j
  have h_term : ∀ k : Fin M,
      (⟪InnerProductSpace.gramSchmidt ℝ v k, v j⟫_ℝ /
        ‖InnerProductSpace.gramSchmidt ℝ v k‖ ^ 2) • InnerProductSpace.gramSchmidt ℝ v k =
      qrFactorR s i k j • qrBasis s i k := by
    intro k
    have hk_ne : InnerProductSpace.gramSchmidt ℝ v k ≠ 0 :=
      InnerProductSpace.gramSchmidt_ne_zero k hli
    have hnorm_ne : ‖InnerProductSpace.gramSchmidt ℝ v k‖ ≠ 0 := norm_ne_zero_iff.mpr hk_ne
    simp only [qrFactorR, Matrix.of_apply, qrBasis, InnerProductSpace.gramSchmidtNormed,
      real_inner_smul_left, smul_smul, RCLike.ofReal_real_eq_id, id_eq]
    congr 1
    dsimp only [v]
    field_simp [hnorm_ne]
  have h_sub_Iio : Finset.Iio j ⊆ Finset.univ.erase j := fun k hk ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_Iio.mp hk).ne, Finset.mem_univ k⟩
  have h_sum_split : ∑ k : Fin M, qrFactorR s i k j • qrBasis s i k =
      qrFactorR s i j j • qrBasis s i j +
      ∑ k ∈ Finset.Iio j, qrFactorR s i k j • qrBasis s i k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    refine (Finset.sum_subset h_sub_Iio fun k hk hk_not_mem ↦ ?_).symm
    have hne : k ≠ j := (Finset.mem_erase.mp hk).1
    have hlt : j < k := lt_of_le_of_ne
      (not_lt.mp fun hlt' ↦ hk_not_mem (Finset.mem_Iio.mpr hlt')) hne.symm
    rw [qrFactorR_isUpperTriangular s i hlt, zero_smul]
  rw [h_sum_split, ← h_term j]
  simp only [← h_term]
  have hj_ne : InnerProductSpace.gramSchmidt ℝ v j ≠ 0 :=
    InnerProductSpace.gramSchmidt_ne_zero j hli
  have hj_norm : ‖InnerProductSpace.gramSchmidt ℝ v j‖ ≠ 0 := norm_ne_zero_iff.mpr hj_ne
  have h_diag : (⟪InnerProductSpace.gramSchmidt ℝ v j, v j⟫_ℝ /
      ‖InnerProductSpace.gramSchmidt ℝ v j‖ ^ 2) • InnerProductSpace.gramSchmidt ℝ v j =
      InnerProductSpace.gramSchmidt ℝ v j := by
    have h_inner : ⟪InnerProductSpace.gramSchmidt ℝ v j, v j⟫_ℝ =
        ‖InnerProductSpace.gramSchmidt ℝ v j‖ ^ 2 := by
      have h_orth : ∀ k ∈ Finset.Iio j,
          ⟪InnerProductSpace.gramSchmidt ℝ v j, InnerProductSpace.gramSchmidt ℝ v k⟫_ℝ = 0 :=
        fun k hk ↦ InnerProductSpace.gramSchmidt_orthogonal ℝ v (Finset.mem_Iio.mp hk).ne'
      rw [hv_eq, inner_add_right, inner_sum]
      have h_zero : ∑ k ∈ Finset.Iio j,
          ⟪InnerProductSpace.gramSchmidt ℝ v j,
            (⟪InnerProductSpace.gramSchmidt ℝ v k, v j⟫_ℝ /
              ‖InnerProductSpace.gramSchmidt ℝ v k‖ ^ 2) •
            InnerProductSpace.gramSchmidt ℝ v k⟫_ℝ = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [real_inner_smul_right, h_orth k hk, mul_zero]
      rw [h_zero, add_zero, real_inner_self_eq_norm_sq]
    rw [h_inner, div_self (pow_ne_zero 2 hj_norm), one_smul]
  rw [h_diag]
  exact hv_eq

/-- Matrix identity $\mathbf{S}_i = \mathbf{Q}\mathbf{R}$ for the thin QR factorization. -/
lemma cyclicCodeMatrix_eq_mul_qrFactorR {L M : ℕ} {s : Fin M → EuclideanSpace ℝ (Fin L)}
    (hs : IsUnitLinearIndepCode s) (i : Fin M) :
    cyclicCodeMatrix s i =
      (Matrix.of fun row k ↦ (qrBasis s i k).ofLp row) * qrFactorR s i := by
  ext row j
  simp only [cyclicCodeMatrix, Matrix.of_apply, Matrix.mul_apply]
  rw [cyclicCodeVectors_eq_sum_qrBasis hs i j, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Each column $\mathbf{r}_j$ of $\mathbf{R}$ has unit Euclidean norm ($\sum_k r_{k,j}^2 = 1$). -/
lemma qrFactorR_col_norm_sq {L M : ℕ} {s : Fin M → EuclideanSpace ℝ (Fin L)}
    (hs : IsUnitLinearIndepCode s) (i j : Fin M) :
    ∑ k : Fin M, qrFactorR s i k j ^ 2 = 1 := by
  have horth := qrBasis_orthonormal hs i
  have h_inner : ⟪∑ k : Fin M, qrFactorR s i k j • qrBasis s i k,
      ∑ k : Fin M, qrFactorR s i k j • qrBasis s i k⟫_ℝ =
      ∑ k : Fin M, qrFactorR s i k j ^ 2 := by
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · rw [real_inner_self_eq_norm_sq, horth.1 a, one_pow, mul_one, sq]
    · intro b _ hba
      rw [horth.2 hba, mul_zero, mul_zero]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  rw [← cyclicCodeVectors_eq_sum_qrBasis hs i j, real_inner_self_eq_norm_sq,
    (isUnitLinearIndepCode_cyclicCodeVectors hs i).1 j, one_pow] at h_inner
  exact h_inner.symm

/-! ### Orthogonal projection of the AWGN received vector -/

/-- Orthogonal projection map $\mathbf{y} = \mathbf{Q}^{\mathsf{T}}\mathbf{x} \in \mathbb{R}^M$
associated with an orthonormal family $\{\mathbf{q}_0, \dots, \mathbf{q}_{M-1}\} \subset
\mathbb{R}^L$. -/
noncomputable def orthoProjCLM {L M : ℕ} (q : Fin M → EuclideanSpace ℝ (Fin L)) :
    EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun k : Fin M ↦ ⟪q k, x⟫_ℝ
      map_add' := fun x y ↦ by
        ext k
        simp [inner_add_right]
      map_smul' := fun c x ↦ by
        ext k
        simp [inner_smul_right] }

@[simp]
lemma orthoProjCLM_apply {L M : ℕ} (q : Fin M → EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin L)) (k : Fin M) :
    (orthoProjCLM q x).ofLp k = ⟪q k, x⟫_ℝ := rfl

lemma orthoProjCLM_isometry_inner {L M : ℕ} {q : Fin M → EuclideanSpace ℝ (Fin L)}
    (hq : Orthonormal ℝ q) (u v : EuclideanSpace ℝ (Fin M)) :
    ⟪∑ k : Fin M, u.ofLp k • q k, ∑ k : Fin M, v.ofLp k • q k⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · rw [real_inner_self_eq_norm_sq, hq.1 a, one_pow, mul_one, mul_comm]
  · intro b _ hba
    rw [hq.2 hba, mul_zero, mul_zero]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

private lemma pi_gaussianReal_map_toLp_eq_multivariateGaussian {M : ℕ}
    (μ : EuclideanSpace ℝ (Fin M)) (var : ℝ≥0) :
    (Measure.pi fun k : Fin M ↦ gaussianReal (μ.ofLp k) var).map
      (WithLp.toLp 2 : (Fin M → ℝ) → EuclideanSpace ℝ (Fin M)) =
      multivariateGaussian μ ((var : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ)) := by
  let toEucl : (Fin M → ℝ) → EuclideanSpace ℝ (Fin M) := WithLp.toLp 2
  set πM := Measure.pi fun k : Fin M ↦ gaussianReal (μ.ofLp k) var
  set ν : Measure (EuclideanSpace ℝ (Fin M)) := πM.map toEucl
  have hPSD_M : ((var : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul var.2
  have h_toEucl_meas : Measurable toEucl := WithLp.measurable_toLp 2 (Fin M → ℝ)
  have h_indep : iIndepFun (fun k (x : Fin M → ℝ) ↦ x k) πM :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have h_marg : ∀ k : Fin M, HasGaussianLaw (fun x : Fin M → ℝ ↦ x k) πM := fun k ↦
    (measurePreserving_eval (fun j : Fin M ↦ gaussianReal (μ.ofLp j) var) k).hasLaw.hasGaussianLaw
  have h_pi_law : HasGaussianLaw toEucl πM := by
    have h_coord : HasGaussianLaw (fun x : Fin M → ℝ ↦ (fun k ↦ x k)) πM :=
      h_indep.hasGaussianLaw h_marg
    simpa [toEucl] using h_coord.toLp_pi 2
  have hG_ν : IsGaussian ν := by
    have := h_pi_law.isGaussian_map
    simpa [ν, Function.comp_def] using this
  have h_mean : ν[id] = μ := by
    let toEuclCLM : (Fin M → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
      (WithLp.linearEquiv 2 ℝ (Fin M → ℝ)).symm.toContinuousLinearMap
    have h_eq_clm : (∫ x : Fin M → ℝ, id (toEucl x) ∂πM) = toEuclCLM (∫ x : Fin M → ℝ, x ∂πM) :=
      toEuclCLM.integral_comp_comm (h_indep.hasGaussianLaw h_marg).integrable
    rw [integral_map h_toEucl_meas.aemeasurable aestronglyMeasurable_id, h_eq_clm]
    ext k
    have h_eval := measurePreserving_eval (fun j : Fin M ↦ gaussianReal (μ.ofLp j) var) k
    have h_int : ∫ x : Fin M → ℝ, x k ∂πM = μ.ofLp k := by
      have h_map_int : ∫ y : ℝ, id y ∂(πM.map (Function.eval k)) =
          ∫ x : Fin M → ℝ, id (Function.eval k x) ∂πM :=
        integral_map (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id
      rw [h_eval.map_eq] at h_map_int
      simpa [integral_id_gaussianReal] using h_map_int.symm
    have h_proj := (ContinuousLinearMap.proj (R := ℝ) k).integral_comp_comm
      (h_indep.hasGaussianLaw h_marg).integrable
    change ContinuousLinearMap.proj (R := ℝ) k (∫ x : Fin M → ℝ, x ∂πM) = μ.ofLp k
    rw [← h_proj]
    exact h_int
  refine IsGaussian.ext ?_ ?_
  · rw [h_mean, integral_id_multivariateGaussian']
  · ext a b
    rw [covarianceBilin_multivariateGaussian hPSD_M]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [covarianceBilin_apply_eq_cov hG_ν.hasGaussianLaw_id.memLp_two a b]
    change cov[innerSL ℝ a, innerSL ℝ b; πM.map toEucl] = (var : ℝ) * a.ofLp ⬝ᵥ b.ofLp
    rw [covariance_map (innerSL ℝ a).continuous.aestronglyMeasurable
      (innerSL ℝ b).continuous.aestronglyMeasurable h_toEucl_meas.aemeasurable]
    have h_expand : ∀ w : EuclideanSpace ℝ (Fin M),
        (fun x : Fin M → ℝ ↦ ⟪w, toEucl x⟫_ℝ) =
        ∑ k : Fin M, fun x : Fin M → ℝ ↦ w.ofLp k * x k := by
      intro w
      ext x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Finset.sum_apply, toEucl]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    change cov[fun x : Fin M → ℝ ↦ ⟪a, toEucl x⟫_ℝ,
      fun x : Fin M → ℝ ↦ ⟪b, toEucl x⟫_ℝ; πM] = (var : ℝ) * a.ofLp ⬝ᵥ b.ofLp
    have h_mem_mul : ∀ (w : EuclideanSpace ℝ (Fin M)) (k : Fin M),
        MemLp (fun x : Fin M → ℝ ↦ w.ofLp k * x k) 2 πM := fun w k ↦
      (h_marg k).memLp_two.const_mul (w.ofLp k)
    have h_sum_b : MemLp (∑ l : Fin M, fun x : Fin M → ℝ ↦ b.ofLp l * x l) 2 πM :=
      Finset.sum_induction _ (fun f : (Fin M → ℝ) → ℝ ↦ MemLp f 2 πM)
        (fun _ _ hf hg ↦ hf.add hg) MemLp.zero (fun l _ ↦ h_mem_mul b l)
    rw [h_expand a, h_expand b, covariance_sum_left (fun k ↦ h_mem_mul a k) h_sum_b]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covariance_sum_right (fun l ↦ h_mem_mul b l) (h_mem_mul a k),
      Finset.sum_eq_single k]
    · have h_eval := measurePreserving_eval (fun j : Fin M ↦ gaussianReal (μ.ofLp j) var) k
      have h_var : Var[fun x : Fin M → ℝ ↦ x k; πM] = var := by
        have hv : Var[id; πM.map (Function.eval k)] = Var[fun x : Fin M → ℝ ↦ x k; πM] :=
          variance_map aemeasurable_id (measurable_pi_apply k).aemeasurable
        rw [h_eval.map_eq, variance_id_gaussianReal] at hv
        exact hv.symm
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_self (h_marg k).memLp_two.aemeasurable, h_var]
      ring
    · intro l _ hlk
      rw [covariance_const_mul_left, covariance_const_mul_right,
        (h_indep.indepFun hlk.symm).covariance_eq_zero
          (h_marg k).memLp_two (h_marg l).memLp_two,
        mul_zero, mul_zero]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))

/-- Pushing forward $\mathcal{N}(\mathbf{m}, \sigma^2 \mathbf{I}_L)$ along $\mathbf{Q}^{\mathsf{T}}$
yields $\mathcal{N}(\mathbf{Q}^{\mathsf{T}}\mathbf{m}, \sigma^2 \mathbf{I}_M)$, which equals
the product of independent 1D Gaussians
$\mathcal{N}((\mathbf{Q}^{\mathsf{T}}\mathbf{m})_k, \sigma^2)$. -/
theorem orthoProjCLM_map_multivariateGaussian_eq_pi {L M : ℕ}
    {q : Fin M → EuclideanSpace ℝ (Fin L)} (hq : Orthonormal ℝ q)
    (m : EuclideanSpace ℝ (Fin L)) (var : ℝ≥0) :
    (multivariateGaussian m ((var : ℝ) • (1 : Matrix (Fin L) (Fin L) ℝ))).map
      (orthoProjCLM q) =
    (Measure.pi fun k : Fin M ↦ gaussianReal ((orthoProjCLM q m).ofLp k) var).map
      (WithLp.toLp 2 : (Fin M → ℝ) → EuclideanSpace ℝ (Fin M)) := by
  set μL := multivariateGaussian m ((var : ℝ) • (1 : Matrix (Fin L) (Fin L) ℝ))
  set T := orthoProjCLM q
  have hPSD : ((var : ℝ) • (1 : Matrix (Fin L) (Fin L) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul var.2
  have hPSD_M : ((var : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul var.2
  have hG_L : IsGaussian μL := inferInstance
  have hT_law : HasGaussianLaw T μL := hG_L.hasGaussianLaw_id.map T
  have hG_map : IsGaussian (μL.map T) := by
    have := hT_law.isGaussian_map
    simpa [Function.comp_def] using this
  rw [pi_gaussianReal_map_toLp_eq_multivariateGaussian]
  refine IsGaussian.ext ?_ ?_
  · rw [integral_id_multivariateGaussian',
      integral_map T.measurable.aemeasurable aestronglyMeasurable_id]
    simp only [id_eq]
    rw [T.integral_comp_id_comm hG_L.hasGaussianLaw_id.integrable, integral_id_multivariateGaussian]
  · ext u v'
    rw [covarianceBilin_multivariateGaussian hPSD_M]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [covarianceBilin_apply_eq_cov hG_map.hasGaussianLaw_id.memLp_two u v']
    have h_adj : ∀ w : EuclideanSpace ℝ (Fin M), ∀ x : EuclideanSpace ℝ (Fin L),
        ⟪w, T x⟫_ℝ = ⟪∑ k : Fin M, w.ofLp k • q k, x⟫_ℝ := by
      intro w x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, T, orthoProjCLM_apply, sum_inner,
        real_inner_smul_left]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have h_cov_L : cov[fun x ↦ ⟪u, T x⟫_ℝ, fun x ↦ ⟪v', T x⟫_ℝ; μL] =
        covarianceBilin μL (∑ k : Fin M, u.ofLp k • q k) (∑ k : Fin M, v'.ofLp k • q k) := by
      rw [covarianceBilin_apply_eq_cov hG_L.hasGaussianLaw_id.memLp_two]
      congr 1 <;> ext x <;> exact h_adj _ x
    have h_map_cov : cov[fun y ↦ ⟪u, y⟫_ℝ, fun y ↦ ⟪v', y⟫_ℝ; μL.map T] =
        cov[fun x ↦ ⟪u, T x⟫_ℝ, fun x ↦ ⟪v', T x⟫_ℝ; μL] :=
      covariance_map (innerSL ℝ u).continuous.aestronglyMeasurable
        (innerSL ℝ v').continuous.aestronglyMeasurable T.measurable.aemeasurable
    have h_dot : ∀ {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)), x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫_ℝ := by
      intro n x y
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp [dotProduct]
    rw [h_map_cov, h_cov_L, covarianceBilin_multivariateGaussian hPSD]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, h_dot]
    rw [← WithLp.ofLp_smul, WithLp.toLp_ofLp, real_inner_smul_right,
      orthoProjCLM_isometry_inner hq]

/-! ### Affine integration boundaries in y- and v-coordinates -/

/-- Upper integration bound $u_{j'}(y_0, \dots, y_{j'-1}) =
\frac{y_0 - \sum_{k=0}^{j'-1} r_{k,j'} y_k}{r_{j',j'}}$ in transformed $\mathbf{y}$-space
for $1 \le j' \le M - 1$. -/
noncomputable def upperBoundY {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ)
    (j : Fin M) (hj : 0 < j.1) (y : Fin j.1 → ℝ) : ℝ :=
  (y ⟨0, hj⟩ - ∑ k : Fin j.1, R ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * y k) / R j j

/-- Lower integration bound $l_{j'}(y_0, \dots, y_{j'-1}) =
\frac{-y_0 - \sum_{k=0}^{j'-1} r_{k,j'} y_k}{r_{j',j'}}$ in transformed $\mathbf{y}$-space
for quasi-biorthogonal signaling ($1 \le j' \le M - 1$). -/
noncomputable def lowerBoundY {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ)
    (j : Fin M) (hj : 0 < j.1) (y : Fin j.1 → ℝ) : ℝ :=
  (-y ⟨0, hj⟩ - ∑ k : Fin j.1, R ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * y k) / R j j

/-- Standardized upper integration bound
$u'_j(v_0, \dots, v_{j-1}) = \frac{1}{r_{j,j}}\left[(1 - r_{0,j})\left(v_0 +
\sqrt{\frac{2\mathcal{E}}{N_0}}\right) - \sum_{k=1}^{j-1} r_{k,j} v_k\right]$. -/
noncomputable def stdNormalUpperBound {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ)
    (snr : ℝ) (j : Fin M) (hj : 0 < j.1) (v : Fin j.1 → ℝ) : ℝ :=
  (1 / R j j) * ((1 - R ⟨0, Fin.pos j⟩ j) * (v ⟨0, hj⟩ + √(2 * snr)) -
    ∑ k ∈ Finset.univ.filter (fun k : Fin j.1 ↦ k.1 ≠ 0),
      R ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * v k)

/-- Standardized lower integration bound
$l'_j(v_0, \dots, v_{j-1}) = \frac{1}{r_{j,j}}\left[-(1 + r_{0,j})\left(v_0 +
\sqrt{\frac{2\mathcal{E}}{N_0}}\right) - \sum_{k=1}^{j-1} r_{k,j} v_k\right]$. -/
noncomputable def stdNormalLowerBound {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ)
    (snr : ℝ) (j : Fin M) (hj : 0 < j.1) (v : Fin j.1 → ℝ) : ℝ :=
  (1 / R j j) * (-(1 + R ⟨0, Fin.pos j⟩ j) * (v ⟨0, hj⟩ + √(2 * snr)) -
    ∑ k ∈ Finset.univ.filter (fun k : Fin j.1 ↦ k.1 ≠ 0),
      R ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * v k)

/-- For an upper-triangular matrix $\mathbf{R}$ with $r_{0,0} = 1$ and $r_{j,j} > 0$,
$(\mathbf{r}_0 - \mathbf{r}_j)^{\mathsf{T}}\mathbf{y} > 0 \iff y_j < u_j(y_0, \dots, y_{j-1})$. -/
lemma inner_col_zero_sub_pos_iff {M : ℕ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hU : R.IsUpperTriangular) (h00 : ∀ h0 : 0 < M, R ⟨0, h0⟩ ⟨0, h0⟩ = 1)
    {j : Fin M} (hj : 0 < j.1) (hjj : 0 < R j j) (y : Fin M → ℝ) :
    0 < ∑ k : Fin M, (R k ⟨0, Fin.pos j⟩ - R k j) * y k ↔
      y j < upperBoundY R j hj (fun k : Fin j.1 ↦ y ⟨k.1, Nat.lt_trans k.2 j.2⟩) := by
  have hM : 0 < M := Fin.pos j
  have hcol0 : ∑ k : Fin M, R k ⟨0, hM⟩ * y k = y ⟨0, hM⟩ := by
    rw [Finset.sum_eq_single ⟨0, hM⟩]
    · rw [h00 hM, one_mul]
    · intro k _ hk
      have hk_gt : (⟨0, hM⟩ : Fin M) < k :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk))
      rw [hU hk_gt, zero_mul]
    · intro h_abs
      exact False.elim (h_abs (Finset.mem_univ _))
  have hcolj : ∑ k : Fin M, R k j * y k =
      (∑ k : Fin j.1, R ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * y ⟨k.1, Nat.lt_trans k.2 j.2⟩) +
        R j j * y j := by
    have h_split : ∑ k : Fin M, R k j * y k =
        ∑ k ∈ Finset.Iic j, R k j * y k := by
      refine (Finset.sum_subset (Finset.subset_univ (Finset.Iic j)) fun k _ hk ↦ ?_).symm
      have hjk : j < k := not_le.mp (fun hle ↦ hk (Finset.mem_Iic.mpr hle))
      rw [hU hjk, zero_mul]
    rw [h_split, ← Finset.insert_Iio, Finset.sum_insert Finset.notMem_Iio_self, add_comm]
    congr 1
    refine (Finset.sum_bij (fun (k : Fin j.1) _ ↦ (⟨k.1, Nat.lt_trans k.2 j.2⟩ : Fin M))
      (fun k _ ↦ Finset.mem_Iio.mpr (Fin.lt_def.mpr k.2))
      (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj_iff.mp hab))
      (fun k hk ↦ ⟨⟨k.1, Fin.lt_def.mp (Finset.mem_Iio.mp hk)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have h_sub : ∑ k : Fin M, (R k ⟨0, hM⟩ - R k j) * y k =
      y ⟨0, hM⟩ -
        (∑ k : Fin j.1, R ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * y ⟨k.1, Nat.lt_trans k.2 j.2⟩) -
        R j j * y j := by
    simp only [sub_mul, Finset.sum_sub_distrib, hcol0, hcolj]
    ring
  rw [h_sub, upperBoundY, lt_div_iff₀ hjj]
  constructor <;> intro h <;> linarith

/-- For an upper-triangular matrix $\mathbf{R}$ with $r_{0,0} = 1$ and $r_{j,j} > 0$,
$(\mathbf{r}_0 + \mathbf{r}_j)^{\mathsf{T}}\mathbf{y} > 0 \iff l_j(y_0, \dots, y_{j-1}) < y_j$. -/
lemma inner_col_zero_add_pos_iff {M : ℕ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hU : R.IsUpperTriangular) (h00 : ∀ h0 : 0 < M, R ⟨0, h0⟩ ⟨0, h0⟩ = 1)
    {j : Fin M} (hj : 0 < j.1) (hjj : 0 < R j j) (y : Fin M → ℝ) :
    0 < ∑ k : Fin M, (R k ⟨0, Fin.pos j⟩ + R k j) * y k ↔
      lowerBoundY R j hj (fun k : Fin j.1 ↦ y ⟨k.1, Nat.lt_trans k.2 j.2⟩) < y j := by
  have hM : 0 < M := Fin.pos j
  have hcol0 : ∑ k : Fin M, R k ⟨0, hM⟩ * y k = y ⟨0, hM⟩ := by
    rw [Finset.sum_eq_single ⟨0, hM⟩]
    · rw [h00 hM, one_mul]
    · intro k _ hk
      have hk_gt : (⟨0, hM⟩ : Fin M) < k :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk))
      rw [hU hk_gt, zero_mul]
    · intro h_abs
      exact False.elim (h_abs (Finset.mem_univ _))
  have hcolj : ∑ k : Fin M, R k j * y k =
      (∑ k : Fin j.1, R ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * y ⟨k.1, Nat.lt_trans k.2 j.2⟩) +
        R j j * y j := by
    have h_split : ∑ k : Fin M, R k j * y k =
        ∑ k ∈ Finset.Iic j, R k j * y k := by
      refine (Finset.sum_subset (Finset.subset_univ (Finset.Iic j)) fun k _ hk ↦ ?_).symm
      have hjk : j < k := not_le.mp (fun hle ↦ hk (Finset.mem_Iic.mpr hle))
      rw [hU hjk, zero_mul]
    rw [h_split, ← Finset.insert_Iio, Finset.sum_insert Finset.notMem_Iio_self, add_comm]
    congr 1
    refine (Finset.sum_bij (fun (k : Fin j.1) _ ↦ (⟨k.1, Nat.lt_trans k.2 j.2⟩ : Fin M))
      (fun k _ ↦ Finset.mem_Iio.mpr (Fin.lt_def.mpr k.2))
      (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj_iff.mp hab))
      (fun k hk ↦ ⟨⟨k.1, Fin.lt_def.mp (Finset.mem_Iio.mp hk)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have h_add : ∑ k : Fin M, (R k ⟨0, hM⟩ + R k j) * y k =
      y ⟨0, hM⟩ +
        (∑ k : Fin j.1, R ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * y ⟨k.1, Nat.lt_trans k.2 j.2⟩) +
        R j j * y j := by
    simp only [add_mul, Finset.sum_add_distrib, hcol0, hcolj]
    ring
  rw [h_add, lowerBoundY, div_lt_iff₀ hjj]
  constructor <;> intro h <;> linarith

/-- Standardization transformation $y_0 = \sqrt{\mathcal{E}} + \sqrt{N_0/2}\,v_0$ and
$y_k = \sqrt{N_0/2}\,v_k$ ($k \ge 1$) relates $u_j$ and $u'_j$. -/
lemma upperBoundY_standardize {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ)
    {energy noisePSD : ℝ} (hN : 0 < noisePSD)
    {j : Fin M} (hj : 0 < j.1) (v : Fin j.1 → ℝ) :
    upperBoundY R j hj (fun k : Fin j.1 ↦
      if k.1 = 0 then √energy + √(noisePSD / 2) * v k else √(noisePSD / 2) * v k) =
    √(noisePSD / 2) * stdNormalUpperBound R (energy / noisePSD) j hj v := by
  set σ := √(noisePSD / 2)
  have hE_eq : √energy = σ * √(2 * (energy / noisePSD)) := by
    rw [← Real.sqrt_mul (by linarith)]
    congr 1
    field_simp [hN.ne']
  have h_sum : (∑ k : Fin j.1, R ⟨k.1, Nat.lt_trans k.2 j.2⟩ j *
      (if k.1 = 0 then √energy + σ * v k else σ * v k)) =
      R ⟨0, Fin.pos j⟩ j * (√energy + σ * v ⟨0, hj⟩) +
      σ * ∑ k ∈ Finset.univ.filter (fun k : Fin j.1 ↦ k.1 ≠ 0),
        R ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * v k := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin j.1 ↦ k.1 = 0)]
    congr 1
    · rw [Finset.sum_eq_single ⟨0, hj⟩]
      · simp
      · intro k hk hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact False.elim (hne (Fin.ext hk))
      · intro hnot
        simp at hnot
    · have h_flt : Finset.univ.filter (fun k : Fin j.1 ↦ ¬k.1 = 0) =
          Finset.univ.filter (fun k : Fin j.1 ↦ k.1 ≠ 0) := rfl
      rw [h_flt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [hk, ↓reduceIte]
      ring
  simp only [upperBoundY, stdNormalUpperBound, ↓reduceIte]
  rw [h_sum, hE_eq]
  ring

/-- Standardization transformation relates $l_j$ and $l'_j$ for quasi-biorthogonal bounds. -/
lemma lowerBoundY_standardize {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ)
    {energy noisePSD : ℝ} (hN : 0 < noisePSD)
    {j : Fin M} (hj : 0 < j.1) (v : Fin j.1 → ℝ) :
    lowerBoundY R j hj (fun k : Fin j.1 ↦
      if k.1 = 0 then √energy + √(noisePSD / 2) * v k else √(noisePSD / 2) * v k) =
    √(noisePSD / 2) * stdNormalLowerBound R (energy / noisePSD) j hj v := by
  set σ := √(noisePSD / 2)
  have hE_eq : √energy = σ * √(2 * (energy / noisePSD)) := by
    rw [← Real.sqrt_mul (by linarith)]
    congr 1
    field_simp [hN.ne']
  have h_sum : (∑ k : Fin j.1, R ⟨k.1, Nat.lt_trans k.2 j.2⟩ j *
      (if k.1 = 0 then √energy + σ * v k else σ * v k)) =
      R ⟨0, Fin.pos j⟩ j * (√energy + σ * v ⟨0, hj⟩) +
      σ * ∑ k ∈ Finset.univ.filter (fun k : Fin j.1 ↦ k.1 ≠ 0),
        R ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * v k := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin j.1 ↦ k.1 = 0)]
    congr 1
    · rw [Finset.sum_eq_single ⟨0, hj⟩]
      · simp
      · intro k hk hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact False.elim (hne (Fin.ext hk))
      · intro hnot
        simp at hnot
    · have h_flt : Finset.univ.filter (fun k : Fin j.1 ↦ ¬k.1 = 0) =
          Finset.univ.filter (fun k : Fin j.1 ↦ k.1 ≠ 0) := rfl
      rw [h_flt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [hk, ↓reduceIte]
      ring
  simp only [lowerBoundY, stdNormalLowerBound, ↓reduceIte]
  rw [h_sum, hE_eq]
  ring

end Papers.arxiv_2503_07765

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Lattice Embeddings, Fourier Conventions, Characteristic Functions, and Convolutions

This module formalizes the lattice embeddings, uniform unit-cube measure, positive-phase Fourier
transform conventions, $2\pi$-normalized characteristic functions, and recursive $n$-fold
convolutions from Section 1.2 and Section 1.4 of
Gabriel Mastrilli, *Asymptotic fluctuations of smooth linear statistics of independently perturbed
lattices*, `arXiv:2503.02627v1`.

## Main declarations

- `Papers.arxiv_2503_02627.intLatticeVec`: canonical embedding $\mathbb{Z}^d \hookrightarrow
  \mathbb{R}^d$ into `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2503_02627.unitCube`, `Papers.arxiv_2503_02627.uniformUnitCubeMeasure`:
  the fundamental cube $[-1/2, 1/2]^d$ and its uniform probability measure.
- `Papers.arxiv_2503_02627.fourierPaper`, `Papers.arxiv_2503_02627.fourierPaperReal`,
  `Papers.arxiv_2503_02627.fourierPaper1D`, `Papers.arxiv_2503_02627.fourierPaperReal1D`:
  the paper's positive-phase Fourier transform $\mathcal{F}[f](k) = \int f(x) e^{2\pi i k \cdot x}
  \,\mathrm{d}x$ and its bridges to `Fourier.fourierIntegral` (`𝓕`) and
  `Fourier.fourierIntegralInv` (`𝓕⁻`).
- `Papers.arxiv_2503_02627.perturbationCharFun`,
  `Papers.arxiv_2503_02627.perturbationCharFun1D`: the paper's $2\pi$-normalized characteristic
  function $\varphi(t) = \mathbb{E}[e^{2\pi i t \cdot X}]$ and its coupling identity
  $1 - |\varphi(t)|^2 = 2\,\mathbb{E}[\sin^2(\pi (X - X') \cdot t)]$.
- `Papers.arxiv_2503_02627.iteratedConv`: recursive $n$-fold convolution
  $\circledast_{i=1}^n g_i$.

## Source correspondence

- `main.tex`:
  - Section 1.4, Eq. (10):
    `intLatticeVec`, `unitCube`, `uniformUnitCubeMeasure`, `fourierPaper`, `fourierPaperReal`,
    `perturbationCharFun`, `one_sub_norm_sq_perturbationCharFun`, `iteratedConv`.

## Formalization Notes

In `main.tex` Eq. (10) (line 303), under the $2\pi$-characteristic
function $\varphi(t) = \mathbb{E}[e^{2\pi i t \cdot \xi_0}]$ of Section 1.4, the identity
$1 - \cos(2\pi \theta) = 2 \sin^2(\pi \theta)$ gives
$1 - |\varphi(t)|^2 = 2\,\mathbb{E}[\sin^2(\pi (\xi - \xi') \cdot t)]$
(`one_sub_norm_sq_perturbationCharFun`), retaining the factor $\pi$ inside $\sin^2$.
See `Papers/arxiv_2503_02627/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2503_02627

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Integer Lattice Embedding and Uniform Cube Shift -/

/-- Canonical embedding of an integer lattice point $x \in \mathbb{Z}^d$ into Euclidean space
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def intLatticeVec {d : ℕ} (x : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ (x j : ℝ)

theorem intLatticeVec_def {d : ℕ} (x : Fin d → ℤ) :
    intLatticeVec x = WithLp.toLp 2 fun j ↦ (x j : ℝ) := by rfl

@[simp, grind =]
theorem intLatticeVec_apply {d : ℕ} (x : Fin d → ℤ) (j : Fin d) :
    intLatticeVec x j = (x j : ℝ) := by rfl

@[simp]
theorem intLatticeVec_zero (d : ℕ) :
    intLatticeVec (0 : Fin d → ℤ) = 0 := by
  ext j; simp

@[simp]
theorem intLatticeVec_add {d : ℕ} (x y : Fin d → ℤ) :
    intLatticeVec (x + y) = intLatticeVec x + intLatticeVec y := by
  ext j; simp

@[simp]
theorem intLatticeVec_neg {d : ℕ} (x : Fin d → ℤ) :
    intLatticeVec (-x) = -intLatticeVec x := by
  ext j; simp

@[simp]
theorem intLatticeVec_sub {d : ℕ} (x y : Fin d → ℤ) :
    intLatticeVec (x - y) = intLatticeVec x - intLatticeVec y := by
  ext j; simp

theorem intLatticeVec_injective (d : ℕ) :
    Function.Injective (intLatticeVec (d := d)) := by
  intro x y h
  ext j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) h
  exact Int.cast_injective hj

@[simp]
theorem intLatticeVec_eq_zero_iff {d : ℕ} {x : Fin d → ℤ} :
    intLatticeVec x = 0 ↔ x = 0 :=
  ⟨fun h ↦ intLatticeVec_injective d (h.trans (intLatticeVec_zero d).symm),
    fun h ↦ h ▸ intLatticeVec_zero d⟩

theorem norm_sq_intLatticeVec {d : ℕ} (x : Fin d → ℤ) :
    ‖intLatticeVec x‖ ^ 2 = ∑ j : Fin d, (x j : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- The centered unit cube $[-1/2, 1/2]^d \subseteq \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ j : Fin d, u j ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)}

theorem unitCube_def (d : ℕ) :
    unitCube d = {u | ∀ j : Fin d, u j ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)} := by rfl

@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ unitCube d ↔ ∀ j : Fin d, u j ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  rw [unitCube_def]; rfl

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  have heq : unitCube d =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    ext u
    simp only [mem_unitCube_iff, mem_preimage, mem_univ_pi, MeasurableEquiv.toLp_symm_apply]
  rw [heq]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable

theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  have heq : unitCube d =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    ext u
    simp only [mem_unitCube_iff, mem_preimage, mem_univ_pi, MeasurableEquiv.toLp_symm_apply]
  rw [heq, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp
  norm_num

/-- The uniform probability measure on $[-1/2, 1/2]^d \subseteq \mathbb{R}^d$. -/
noncomputable def uniformUnitCubeMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (unitCube d)

theorem uniformUnitCubeMeasure_def (d : ℕ) :
    uniformUnitCubeMeasure d = volume.restrict (unitCube d) := by rfl

/-- `uniformUnitCubeMeasure d` has total mass $1$. -/
instance instIsProbabilityMeasureUniformUnitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformUnitCubeMeasure d) := by
  constructor
  rw [uniformUnitCubeMeasure, Measure.restrict_apply_univ, volume_unitCube]

theorem norm_le_of_mem_unitCube {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ unitCube d) :
    ‖u‖ ≤ Real.sqrt d / 2 := by
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt d / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hcoord : ∀ j : Fin d, ‖u j‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun j ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      have hj := (mem_unitCube_iff.mp hu) j
      nlinarith [hj.1, hj.2]
    calc ∑ j : Fin d, ‖u j‖ ^ 2 ≤ ∑ _j : Fin d, (1 / 2 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (d : ℝ) / 2 ^ 2 := by simp [Finset.sum_const]; ring
  exact le_of_sq_le_sq hsq (by positivity)

private theorem integral_Icc_exp_two_pi_int (k : ℤ) :
    ∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t)) =
    if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp [Real.volume_real_Icc]
    norm_num
  · rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2)]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hk, or_self, not_false_eq_true]
    have hderiv : ∀ t ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2),
        HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := (h1.cexp).div_const c
      convert h2 using 1
      simp only [c]
      rw [mul_div_cancel_right₀ _ hc]
      congr 1; push_cast; ring
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t)))
        volume (-(1 / 2 : ℝ)) (1 / 2) :=
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) =
        Complex.exp (c * ((-(1 / 2 : ℝ)) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨k, ?_⟩
      simp only [c]
      push_cast
      ring
    rw [hper, Complex.ofReal_neg, sub_self]

/-- Orthogonality of lattice characters on $[-1/2, 1/2]^d$:
$\int_{[-1/2,1/2]^d} e^{2\pi i \langle u, x\rangle}\,\mathrm{d}u = \mathbf{1}_{\{x = 0\}}$. -/
theorem integral_unitCube_exp_intLatticeVec {d : ℕ} (x : Fin d → ℤ) :
    (∫ u, Complex.exp (2 * Real.pi * Complex.I * ⟪u, intLatticeVec x⟫)
      ∂uniformUnitCubeMeasure d) = if x = 0 then 1 else 0 := by
  have heq_set : unitCube d =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    ext u
    simp only [mem_unitCube_iff, mem_preimage, mem_univ_pi, MeasurableEquiv.toLp_symm_apply]
  rw [uniformUnitCubeMeasure_def, heq_set]
  let g : (Fin d → ℝ) → ℂ := fun v ↦
    Complex.exp (2 * Real.pi * Complex.I * ⟪WithLp.toLp 2 v, intLatticeVec x⟫)
  have hcongr :
      (∫ u in (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
          (Set.univ.pi fun _ : Fin d ↦ Icc (-(1 / 2 : ℝ)) (1 / 2)),
        Complex.exp (2 * Real.pi * Complex.I * ⟪u, intLatticeVec x⟫)) =
      ∫ u in (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
          (Set.univ.pi fun _ : Fin d ↦ Icc (-(1 / 2 : ℝ)) (1 / 2)),
        g ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm u) := by
    refine setIntegral_congr_fun
      ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable) fun u _ ↦ ?_
    simp [g]
  rw [hcongr,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding g]
  have hprod : ∀ v : Fin d → ℝ,
      g v = ∏ j : Fin d, Complex.exp (2 * Real.pi * Complex.I * ((x j : ℝ) * v j)) := by
    intro v
    have hinner : ⟪WithLp.toLp 2 v, intLatticeVec x⟫ = ∑ j : Fin d, (x j : ℝ) * v j := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm]
    simp only [g]
    rw [hinner, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast; rfl
  simp_rw [hprod, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun j (t : ℝ) ↦ Complex.exp (2 * Real.pi * Complex.I * ((x j : ℝ) * t)))]
  simp_rw [integral_Icc_exp_two_pi_int]
  split_ifs with hx
  · subst hx; simp
  · obtain ⟨j, hj⟩ : ∃ j : Fin d, x j ≠ 0 := by
      by_contra! h; exact hx (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-! ### 2. Paper Fourier Transform Conventions -/

/-- The paper's positive-phase Fourier transform on $\mathbb{R}^d$:
$\mathcal{F}[g](k) = \int_{\mathbb{R}^d} g(x) e^{2\pi i \langle k, x\rangle}\,\mathrm{d}x$. -/
noncomputable def fourierPaper {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin d), g x * Complex.exp (2 * Real.pi * Complex.I * ⟪k, x⟫)

theorem fourierPaper_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) :
    fourierPaper g k =
      ∫ x : EuclideanSpace ℝ (Fin d), g x * Complex.exp (2 * Real.pi * Complex.I * ⟪k, x⟫) := by
  rfl

/-- Paper Fourier transform of a real-valued function $f : \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def fourierPaperReal {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) : ℂ :=
  fourierPaper (fun x ↦ (f x : ℂ)) k

theorem fourierPaperReal_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) :
    fourierPaperReal f k = fourierPaper (fun x ↦ (f x : ℂ)) k := by rfl

/-- One-dimensional positive-phase Fourier transform $\mathcal{F}[g](k) = \int_{\mathbb{R}} g(x)
e^{2\pi i k x}\,\mathrm{d}x$. -/
noncomputable def fourierPaper1D (g : ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ x : ℝ, g x * Complex.exp (2 * Real.pi * Complex.I * (k * x))

theorem fourierPaper1D_def (g : ℝ → ℂ) (k : ℝ) :
    fourierPaper1D g k = ∫ x : ℝ, g x * Complex.exp (2 * Real.pi * Complex.I * (k * x)) := by rfl

/-- One-dimensional paper Fourier transform of a real-valued function $f : \mathbb{R} \to
\mathbb{R}$. -/
noncomputable def fourierPaperReal1D (f : ℝ → ℝ) (k : ℝ) : ℂ :=
  fourierPaper1D (fun x ↦ (f x : ℂ)) k

theorem fourierPaperReal1D_def (f : ℝ → ℝ) (k : ℝ) :
    fourierPaperReal1D f k = fourierPaper1D (fun x ↦ (f x : ℂ)) k := by rfl

@[simp]
theorem fourierPaper_eq_fourier_neg {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) :
    fourierPaper g k = 𝓕 g (-k) := by
  rw [fourierPaper_def, Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [inner_neg_right, neg_neg, real_inner_comm, Circle.smul_def, smul_eq_mul,
    Real.fourierChar_apply, mul_comm (g x)]
  congr 2
  push_cast
  ring

theorem fourierPaper_eq_fourierInv {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) :
    fourierPaper g k = 𝓕⁻ g k := by
  rw [fourierPaper_def, Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm (g x)]
  congr 2
  push_cast
  ring

@[simp]
theorem conj_fourierPaperReal {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) :
    starRingEnd ℂ (fourierPaperReal f k) = 𝓕 (fun x ↦ (f x : ℂ)) k := by
  rw [fourierPaperReal_def, fourierPaper_def, Real.fourier_eq, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Circle.smul_def, smul_eq_mul,
    Real.fourierChar_apply, mul_comm ((f x : ℂ))]
  congr 2
  have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (⟪k, x⟫ : ℂ)) =
      -(2 * Real.pi * Complex.I * (⟪k, x⟫ : ℂ)) := by
    simp [map_ofNat]
  rw [hconj, real_inner_comm]
  push_cast
  ring

@[simp]
theorem norm_fourierPaperReal {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) :
    ‖fourierPaperReal f k‖ = ‖𝓕 (fun x ↦ (f x : ℂ)) k‖ := by
  rw [← RCLike.norm_conj, conj_fourierPaperReal]

theorem fourierPaperReal_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    fourierPaperReal f 0 = ((∫ x, f x) : ℂ) := by
  rw [fourierPaperReal_def, fourierPaper_def]
  simp

theorem fourierPaperReal_neg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) :
    fourierPaperReal f (-k) = starRingEnd ℂ (fourierPaperReal f k) := by
  rw [conj_fourierPaperReal, fourierPaperReal_def, fourierPaper_eq_fourier_neg, neg_neg]

@[simp]
theorem fourierPaper1D_eq_fourier_neg (g : ℝ → ℂ) (k : ℝ) :
    fourierPaper1D g k = 𝓕 g (-k) := by
  rw [fourierPaper1D_def, Real.fourier_real_eq]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm (g x)]
  congr 2
  push_cast
  ring

@[simp]
theorem conj_fourierPaperReal1D (f : ℝ → ℝ) (k : ℝ) :
    starRingEnd ℂ (fourierPaperReal1D f k) = 𝓕 (fun x : ℝ ↦ (f x : ℂ)) k := by
  rw [fourierPaperReal1D_def, fourierPaper1D_def, Real.fourier_real_eq, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Circle.smul_def, smul_eq_mul,
    Real.fourierChar_apply, mul_comm ((f x : ℂ))]
  congr 2
  have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * ((k : ℂ) * (x : ℂ))) =
      -(2 * Real.pi * Complex.I * ((k : ℂ) * (x : ℂ))) := by
    simp [map_ofNat]
  rw [hconj]
  push_cast
  ring

@[simp]
theorem norm_fourierPaperReal1D (f : ℝ → ℝ) (k : ℝ) :
    ‖fourierPaperReal1D f k‖ = ‖𝓕 (fun x : ℝ ↦ (f x : ℂ)) k‖ := by
  rw [← RCLike.norm_conj, conj_fourierPaperReal1D]

theorem fourierPaperReal1D_zero (f : ℝ → ℝ) :
    fourierPaperReal1D f 0 = ((∫ x : ℝ, f x) : ℂ) := by
  rw [fourierPaperReal1D_def, fourierPaper1D_def]
  simp

/-- Embedding of real-valued Schwartz functions into complex-valued Schwartz functions. -/
noncomputable def toComplexSchwartz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : 𝓢(V, ℝ)) : 𝓢(V, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f

@[simp]
theorem toComplexSchwartz_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : 𝓢(V, ℝ)) (x : V) :
    toComplexSchwartz f x = (f x : ℂ) := by rfl

/-- Pointwise positive-integer power $f^k$ ($k \ge 1$) of a real Schwartz function as a Schwartz
function. -/
noncomputable def powSchwartz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : 𝓢(V, ℝ)) : (k : ℕ) → (hk : 1 ≤ k) → 𝓢(V, ℝ)
  | 0, hk => absurd hk (by omega)
  | 1, _ => f
  | k + 2, _ =>
      SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) (powSchwartz f (k + 1) (by omega)) f

@[simp]
theorem powSchwartz_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : 𝓢(V, ℝ)) :
    powSchwartz f 1 (le_refl 1) = f := by rfl

@[simp]
theorem powSchwartz_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : 𝓢(V, ℝ)) : ∀ (k : ℕ) (hk : 1 ≤ k) (x : V), powSchwartz f k hk x = (f x) ^ k
  | 0, hk, _ => absurd hk (by omega)
  | 1, _, x => by simp [powSchwartz]
  | k + 2, _, x => by
      simp [powSchwartz, powSchwartz_apply f (k + 1) (by omega) x, pow_succ]

/-- Dilation $f_r(x) = f(x / r)$ of a Schwartz function for $r \ne 0$. -/
noncomputable def dilateSchwartz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : 𝓢(V, ℝ)) {r : ℝ} (hr : r ≠ 0) : 𝓢(V, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)⁻¹) f

@[simp]
theorem dilateSchwartz_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : 𝓢(V, ℝ)) {r : ℝ} (hr : r ≠ 0) (x : V) :
    dilateSchwartz f hr x = f (r⁻¹ • x) := by rfl

/-- Plancherel identity for real Schwartz functions on $\mathbb{R}^d$:
$\int_{\mathbb{R}^d} |\mathcal{F}[f](k)|^2\,\mathrm{d}k =
\int_{\mathbb{R}^d} f(x)^2\,\mathrm{d}x$. -/
theorem integral_norm_sq_fourierPaperReal {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∫ k, ‖fourierPaperReal f k‖ ^ 2 = ∫ x, (f x) ^ 2 := by
  simp_rw [norm_fourierPaperReal]
  have h := SchwartzMap.integral_norm_sq_fourier (toComplexSchwartz f)
  rw [SchwartzMap.fourier_coe] at h
  have hcoe : (toComplexSchwartz f : EuclideanSpace ℝ (Fin d) → ℂ) = fun x ↦ (f x : ℂ) := by
    ext x; simp
  rw [hcoe] at h
  simpa [Complex.norm_real, sq_abs] using h

/-! ### 3. Perturbation Characteristic Function ($\varphi(t) = \mathbb{E}[e^{2\pi i t\cdot X}]$) -/

/-- The $2\pi$-normalized characteristic function $\varphi(t) = \mathbb{E}[e^{2\pi i \langle t,
X\rangle}]$ of an $\mathbb{R}^d$-valued random variable $X$. -/
noncomputable def perturbationCharFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) (t : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ ω, Complex.exp (2 * Real.pi * Complex.I * ⟪t, X ω⟫) ∂P

theorem perturbationCharFun_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) (t : EuclideanSpace ℝ (Fin d)) :
    perturbationCharFun X P t =
      ∫ ω, Complex.exp (2 * Real.pi * Complex.I * ⟪t, X ω⟫) ∂P := by rfl

/-- One-dimensional $2\pi$-normalized characteristic function
$\varphi(t) = \mathbb{E}[e^{2\pi i t X}]$. -/
noncomputable def perturbationCharFun1D {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) : ℂ :=
  ∫ ω, Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) * (X ω : ℂ))) ∂P

theorem perturbationCharFun1D_def {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) :
    perturbationCharFun1D X P t =
      ∫ ω, Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) * (X ω : ℂ))) ∂P := by rfl

theorem perturbationCharFun_eq_charFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω} (hX : AEMeasurable X P)
    (t : EuclideanSpace ℝ (Fin d)) :
    perturbationCharFun X P t = charFun (P.map X) ((2 * Real.pi) • t) := by
  rw [perturbationCharFun_def, charFun_apply, integral_map hX (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  congr 1
  rw [inner_smul_right, real_inner_comm]
  push_cast
  ring

theorem perturbationCharFun1D_eq_charFun {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (hX : AEMeasurable X P) (t : ℝ) :
    perturbationCharFun1D X P t = charFun (P.map X) (2 * Real.pi * t) := by
  rw [perturbationCharFun1D_def, charFun_apply_real, integral_map hX (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  congr 1
  push_cast
  ring

@[simp]
theorem perturbationCharFun_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) [IsProbabilityMeasure P] :
    perturbationCharFun X P 0 = 1 := by
  simp [perturbationCharFun_def]

@[simp]
theorem perturbationCharFun1D_zero {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] :
    perturbationCharFun1D X P 0 = 1 := by
  simp [perturbationCharFun1D_def]

theorem norm_perturbationCharFun_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) [IsProbabilityMeasure P]
    (t : EuclideanSpace ℝ (Fin d)) :
    ‖perturbationCharFun X P t‖ ≤ 1 := by
  calc ‖perturbationCharFun X P t‖
      ≤ ∫ ω, ‖Complex.exp (2 * Real.pi * Complex.I * ⟪t, X ω⟫)‖ ∂P := by
        rw [perturbationCharFun_def]; exact norm_integral_le_integral_norm _
    _ = 1 := by
        have hnorm : ∀ ω, ‖Complex.exp (2 * Real.pi * Complex.I * ⟪t, X ω⟫)‖ = 1 := fun ω ↦ by
          have : 2 * Real.pi * Complex.I * (⟪t, X ω⟫ : ℂ) =
              ((2 * Real.pi * ⟪t, X ω⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        simp [hnorm]

theorem norm_perturbationCharFun1D_le {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (t : ℝ) :
    ‖perturbationCharFun1D X P t‖ ≤ 1 := by
  calc ‖perturbationCharFun1D X P t‖
      ≤ ∫ ω, ‖Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) * (X ω : ℂ)))‖ ∂P := by
        rw [perturbationCharFun1D_def]; exact norm_integral_le_integral_norm _
    _ = 1 := by
        have hnorm : ∀ ω,
            ‖Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) * (X ω : ℂ)))‖ = 1 := fun ω ↦ by
          have : 2 * Real.pi * Complex.I * ((t : ℂ) * (X ω : ℂ)) =
              ((2 * Real.pi * (t * X ω) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        simp [hnorm]

theorem perturbationCharFun_neg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) (t : EuclideanSpace ℝ (Fin d)) :
    perturbationCharFun X P (-t) = starRingEnd ℂ (perturbationCharFun X P t) := by
  rw [perturbationCharFun_def, perturbationCharFun_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

theorem perturbationCharFun_congr_identDistrib {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    {P : Measure Ω} {P' : Measure Ω'} (h : IdentDistrib X Y P P') :
    perturbationCharFun X P = perturbationCharFun Y P' := by
  ext t
  rw [perturbationCharFun_eq_charFun h.aemeasurable_fst,
    perturbationCharFun_eq_charFun h.aemeasurable_snd, h.map_eq]

/-- Independent-copy coupling formula for $1 - |\varphi(t)|^2$ (Eq. (10)
with the exact $\pi$ factor): if $\xi, \xi'$ are independent with the same law as $\xi_0$, then
$1 - |\varphi(t)|^2 = 2\,\mathbb{E}[\sin^2(\pi \langle t, \xi - \xi'\rangle)]$. -/
theorem one_sub_norm_sq_perturbationCharFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ₀ ξ ξ' : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : IdentDistrib ξ ξ₀ P P) (hξ' : IdentDistrib ξ' ξ₀ P P) (hindep : ξ ⟂ᵢ[P] ξ')
    (t : EuclideanSpace ℝ (Fin d)) :
    1 - ‖perturbationCharFun ξ₀ P t‖ ^ 2 =
      2 * ∫ ω, Real.sin (Real.pi * ⟪t, ξ ω - ξ' ω⟫) ^ 2 ∂P := by
  have hφ1 : perturbationCharFun ξ₀ P t = perturbationCharFun ξ P t :=
    congrFun (perturbationCharFun_congr_identDistrib hξ.symm) t
  have hφ2 : starRingEnd ℂ (perturbationCharFun ξ₀ P t) = perturbationCharFun ξ' P (-t) := by
    rw [perturbationCharFun_neg, congrFun (perturbationCharFun_congr_identDistrib hξ'.symm) t]
  have hmul : (‖perturbationCharFun ξ₀ P t‖ ^ 2 : ℝ) =
      (perturbationCharFun ξ P t * perturbationCharFun ξ' P (-t)).re := by
    rw [← hφ1, ← hφ2, Complex.mul_conj, ← Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hind_int : perturbationCharFun ξ P t * perturbationCharFun ξ' P (-t) =
      ∫ ω, Complex.exp (2 * Real.pi * Complex.I * ⟪t, ξ ω - ξ' ω⟫) ∂P := by
    rw [perturbationCharFun_def, perturbationCharFun_def]
    let φ₁ : EuclideanSpace ℝ (Fin d) → ℂ :=
      fun v ↦ Complex.exp (2 * Real.pi * Complex.I * ⟪t, v⟫)
    let φ₂ : EuclideanSpace ℝ (Fin d) → ℂ :=
      fun v ↦ Complex.exp (2 * Real.pi * Complex.I * ⟪-t, v⟫)
    have hφ₁_meas : Measurable φ₁ := by fun_prop
    have hφ₂_meas : Measurable φ₂ := by fun_prop
    have hprod := (hindep.comp hφ₁_meas hφ₂_meas).integral_fun_mul_eq_mul_integral
      (hφ₁_meas.aestronglyMeasurable.comp_aemeasurable hξ.aemeasurable_fst)
      (hφ₂_meas.aestronglyMeasurable.comp_aemeasurable hξ'.aemeasurable_fst)
    refine hprod.symm.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))
    dsimp only [Function.comp_apply, φ₁, φ₂]
    rw [← Complex.exp_add]
    congr 1
    rw [inner_sub_right, inner_neg_left]
    push_cast
    ring
  rw [hmul, hind_int]
  have hcont_exp : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (2 * Real.pi * Complex.I * ⟪t, v⟫)) := by fun_prop
  have hre : (∫ ω, Complex.exp (2 * Real.pi * Complex.I * ⟪t, ξ ω - ξ' ω⟫) ∂P).re =
      ∫ ω, Real.cos (2 * Real.pi * ⟪t, ξ ω - ξ' ω⟫) ∂P := by
    have hint : Integrable (fun ω ↦
        Complex.exp (2 * Real.pi * Complex.I * ⟪t, ξ ω - ξ' ω⟫)) P := by
      refine Integrable.of_bound
        (hcont_exp.aestronglyMeasurable.comp_aemeasurable
          (hξ.aemeasurable_fst.sub hξ'.aemeasurable_fst)) 1 (Eventually.of_forall fun ω ↦ ?_)
      have : 2 * Real.pi * Complex.I * (⟪t, ξ ω - ξ' ω⟫ : ℂ) =
          ((2 * Real.pi * ⟪t, ξ ω - ξ' ω⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [← RCLike.re_eq_complex_re, ← RCLike.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm _ hint]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply, RCLike.reCLM_apply, RCLike.re_eq_complex_re]
    have : 2 * Real.pi * Complex.I * (⟪t, ξ ω - ξ' ω⟫ : ℂ) =
        ((2 * Real.pi * ⟪t, ξ ω - ξ' ω⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  rw [hre]
  have hcont_cos : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      Real.cos (2 * Real.pi * ⟪t, v⟫)) := by fun_prop
  have hcos_int : Integrable (fun ω ↦ Real.cos (2 * Real.pi * ⟪t, ξ ω - ξ' ω⟫)) P := by
    refine Integrable.of_bound
      (hcont_cos.aestronglyMeasurable.comp_aemeasurable
        (hξ.aemeasurable_fst.sub hξ'.aemeasurable_fst)) 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have h1 : (1 : ℝ) - ∫ ω, Real.cos (2 * Real.pi * ⟪t, ξ ω - ξ' ω⟫) ∂P =
      ∫ ω, (1 - Real.cos (2 * Real.pi * ⟪t, ξ ω - ξ' ω⟫)) ∂P := by
    rw [integral_sub (integrable_const 1) hcos_int, integral_const, probReal_univ, one_smul]
  rw [h1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have h2 := Real.cos_two_mul' (Real.pi * ⟪t, ξ ω - ξ' ω⟫)
  have hsq := Real.sin_sq_add_cos_sq (Real.pi * ⟪t, ξ ω - ξ' ω⟫)
  have h3 : 2 * (Real.pi * ⟪t, ξ ω - ξ' ω⟫) = 2 * Real.pi * ⟪t, ξ ω - ξ' ω⟫ := by ring
  rw [← h3, h2]
  linarith

/-! ### 4. Iterated Convolution $\circledast_{i=1}^n g_i$ -/

/-- Recursive $n$-fold convolution $\circledast_{i=1}^n g_i$ on an additive group $G$ with measure
`volume`, matching Section 1.4 (`iteratedConv 1 g = g 0` and
`iteratedConv (n + 2) g = g (last (n + 1)) ⋆ iteratedConv (n + 1) (init g)`). -/
noncomputable def iteratedConv {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasureSpace G]
    : (n : ℕ) → (Fin n → G → ℂ) → G → ℂ
  | 0, _, _ => 0
  | 1, g, x => g 0 x
  | n + 2, g, x =>
      MeasureTheory.convolution (g (Fin.last (n + 1))) (iteratedConv (n + 1) (Fin.init g))
        (ContinuousLinearMap.mul ℂ ℂ) volume x

@[simp]
theorem iteratedConv_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasureSpace G]
    (g : Fin 0 → G → ℂ) : iteratedConv 0 g = 0 := by
  ext x; rfl

@[simp]
theorem iteratedConv_one {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasureSpace G]
    (g : Fin 1 → G → ℂ) : iteratedConv 1 g = g 0 := by
  ext x; rfl

theorem iteratedConv_succ_succ {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasureSpace G]
    (n : ℕ) (g : Fin (n + 2) → G → ℂ) :
    iteratedConv (n + 2) g =
      MeasureTheory.convolution (g (Fin.last (n + 1))) (iteratedConv (n + 1) (Fin.init g))
        (ContinuousLinearMap.mul ℂ ℂ) volume := by
  ext x; rfl

@[simp]
theorem iteratedConv_two {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasureSpace G]
    (g : Fin 2 → G → ℂ) :
    iteratedConv 2 g =
      MeasureTheory.convolution (g 1) (g 0) (ContinuousLinearMap.mul ℂ ℂ) volume := by
  ext x
  rw [iteratedConv_succ_succ 0 g, iteratedConv_one]
  rfl

end Papers.arxiv_2503_02627

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, "Dispersive equations with
   invariant measures", arXiv:2509.23466 (v1), https://arxiv.org/abs/2509.23466. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Papers.arxiv_2509_23466.ComplexDriftTransform
public import Papers.arxiv_2509_23466.Foundations
public import Papers.arxiv_2509_23466.OrnsteinUhlenbeck

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Oscillatory Integral Kernel, Bargmann–Fourier Intertwining, and $\mathscr{K}$-Invariance

This module formalizes the explicit oscillatory integral kernel $f(x, t)$ for the
Ornstein–Uhlenbeck Schrödinger evolution on $J = J^+ \cup J^- = (0, \pi) \cup (\pi, 2\pi)$ from
Sections 1 and 2 of Nicola Garofalo, *Dispersive equations with invariant measures*
(`arXiv:2509.23466v1`), under standard Lean axioms:

1. **Complex phase quadratic form and oscillatory integral kernel (Eq. (1.23), lines
   490–503)**:
   `ouPhaseQuad` $e^{it} |y|^2 + e^{-it} |x|^2 - 2\langle x, y \rangle =
   \sum_{j=1}^m (e^{it/2} y_j - e^{-it/2} x_j)^2$, `ouSchrodingerKernel` on $J^+$ and $J^-$, and
   the half-period reflection identity $f(x, s + \pi) = f(-x, s)$.
2. **Bargmann–Fourier intertwining on $\mathscr{K}(\mathbb{R}^m)$ (Proposition 1.2,
   Eq. (1.24), lines 511–518)**:
   $e^{-|x|^2/4} f(x, t) = C_\pm(t) e^{i \cot t |x|^2 / 4} \mathscr{F}(e^{i \cot t |\cdot|^2 / 4}
   \psi)(\frac{x}{4\pi \sin t})$ for $t \in J^\pm$.
3. **Smoothness and $\mathscr{K}$-invariance (Remark 1.3)**:
   spatial $C^\infty$ smoothness, preservation of $\mathscr{K}(\mathbb{R}^m)$, and
   $L^2(\mathbb{R}^m, d\gamma)$ norm preservation.

## Main declarations

- `Papers.«arxiv-2509.23466».ouPhaseQuad`,
  `Papers.«arxiv-2509.23466».ouPhaseQuad_eq_sum_sq`
- `Papers.«arxiv-2509.23466».ouSchrodingerKernel`,
  `Papers.«arxiv-2509.23466».ouSchrodingerKernel_of_mem_JPos`,
  `Papers.«arxiv-2509.23466».ouSchrodingerKernel_of_mem_JNeg`,
  `Papers.«arxiv-2509.23466».ouSchrodingerKernel_add_pi`
- `Papers.«arxiv-2509.23466».bargmannPsi_ouSchrodingerKernel_of_mem_JPos`,
  `Papers.«arxiv-2509.23466».bargmannPsi_ouSchrodingerKernel_of_mem_JNeg`
- `Papers.«arxiv-2509.23466».contDiff_ouSchrodingerKernel_space`,
  `Papers.«arxiv-2509.23466».isInClassK_ouSchrodingerKernel`,
  `Papers.«arxiv-2509.23466».eLpNorm_ouSchrodingerKernel_two_eq`

## Source correspondence

- `Schrodinger_OU.tex`, Sections 1 and 2, lines 490–525 and
  654–716 (Proposition 1.1, Eq. (1.23), Proposition 1.2, Eq. (1.24),
  Remark 1.3, Eq. (1.25)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Laplacian
open scoped RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2509_23466

/-! ### 1. Complex Phase Quadratic Form and Oscillatory Integral Kernel -/

/-- Complex phase quadratic form
$e^{it} |y|^2 + e^{-it} |x|^2 - 2\langle x, y \rangle =
\sum_{j=1}^m (e^{it/2} y_j - e^{-it/2} x_j)^2$ appearing in the Ornstein–Uhlenbeck
Schrödinger kernel. -/
@[expose] def ouPhaseQuad {m : ℕ} (t : ℝ) (x y : EuclideanSpace ℝ (Fin m)) : ℂ :=
  Complex.exp (Complex.I * t) * (‖y‖ ^ 2 : ℝ) +
    Complex.exp (-Complex.I * t) * (‖x‖ ^ 2 : ℝ) -
    2 * (⟪x, y⟫_ℝ : ℂ)

/-- Definitional equation for `ouPhaseQuad`. -/
theorem ouPhaseQuad_def {m : ℕ} (t : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    ouPhaseQuad t x y =
      Complex.exp (Complex.I * t) * (‖y‖ ^ 2 : ℝ) +
        Complex.exp (-Complex.I * t) * (‖x‖ ^ 2 : ℝ) -
        2 * (⟪x, y⟫_ℝ : ℂ) :=
  rfl

/-- Pointwise evaluation of `ouPhaseQuad`. -/
@[simp, grind =]
theorem ouPhaseQuad_apply {m : ℕ} (t : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    ouPhaseQuad t x y =
      Complex.exp (Complex.I * t) * (‖y‖ ^ 2 : ℝ) +
        Complex.exp (-Complex.I * t) * (‖x‖ ^ 2 : ℝ) -
        2 * (⟪x, y⟫_ℝ : ℂ) :=
  rfl

/-- Coordinate sum-of-squares expansion
$e^{it} |y|^2 + e^{-it} |x|^2 - 2\langle x, y \rangle =
\sum_{j=1}^m (e^{it/2} y_j - e^{-it/2} x_j)^2$. -/
theorem ouPhaseQuad_eq_sum_sq {m : ℕ} (t : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    ouPhaseQuad t x y =
      ∑ j : Fin m,
        (Complex.exp (Complex.I * t / 2) * (y j : ℂ) -
          Complex.exp (-Complex.I * t / 2) * (x j : ℂ)) ^ 2 := by
  have hterm : ∀ j : Fin m,
      (Complex.exp (Complex.I * t / 2) * (y j : ℂ) -
        Complex.exp (-Complex.I * t / 2) * (x j : ℂ)) ^ 2 =
      Complex.exp (Complex.I * t) * ((y j : ℂ) ^ 2) +
        Complex.exp (-Complex.I * t) * ((x j : ℂ) ^ 2) -
        2 * ((x j : ℂ) * (y j : ℂ)) := fun j ↦ by
    have hp1 : Complex.exp (Complex.I * t / 2) ^ 2 = Complex.exp (Complex.I * t) := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    have hp2 : Complex.exp (-Complex.I * t / 2) ^ 2 = Complex.exp (-Complex.I * t) := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    have hp0 : Complex.exp (Complex.I * t / 2) * Complex.exp (-Complex.I * t / 2) = 1 := by
      rw [← Complex.exp_add, show Complex.I * (t : ℂ) / 2 + -Complex.I * (t : ℂ) / 2 = 0 by ring,
        Complex.exp_zero]
    calc _ = Complex.exp (Complex.I * t / 2) ^ 2 * (y j : ℂ) ^ 2 +
            Complex.exp (-Complex.I * t / 2) ^ 2 * (x j : ℂ) ^ 2 -
            2 * (Complex.exp (Complex.I * t / 2) * Complex.exp (-Complex.I * t / 2)) *
              ((x j : ℂ) * (y j : ℂ)) := by ring
      _ = _ := by rw [hp1, hp2, hp0]; ring
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin m), ((‖z‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin m, (z j : ℂ) ^ 2 :=
    fun z ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Complex.ofReal_sum, Complex.ofReal_pow]
  have hinner : ((⟪x, y⟫_ℝ : ℝ) : ℂ) = ∑ j : Fin m, (x j : ℂ) * (y j : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; push_cast
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [ouPhaseQuad_apply, hnorm y, hnorm x, hinner]

/-- Explicit oscillatory integral kernel representation of $e^{it\mathscr{L}} \varphi(x)$ on
$J = J^+ \cup J^- = (0, \pi) \cup (\pi, 2\pi)$, equal to $\varphi(x)$ outside $J$ (and in
particular at $t = 0$). -/
@[expose] def ouSchrodingerKernel {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℂ :=
  @ite _ (t ∈ timeIntervalJPos) (Classical.propDecidable _)
    (((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
        (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
          ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
      ∫ y : EuclideanSpace ℝ (Fin m),
        Complex.exp (Complex.I * ouPhaseQuad t x y / (4 * (Real.sin t : ℂ))) * φ y)
    (@ite _ (t ∈ timeIntervalJNeg) (Classical.propDecidable _)
      (((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
          (Complex.exp (Complex.I * 3 * (Real.pi : ℂ) * (m : ℂ) / 4) *
            (((abs (Real.sin t) : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
        ∫ y : EuclideanSpace ℝ (Fin m),
          Complex.exp (-Complex.I * ouPhaseQuad t x y / (4 * ((abs (Real.sin t) : ℝ) : ℂ))) * φ y)
      (φ x))

/-- Definitional equation for `ouSchrodingerKernel`. -/
theorem ouSchrodingerKernel_def {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℂ) :
    ouSchrodingerKernel φ = fun x t ↦
      @ite _ (t ∈ timeIntervalJPos) (Classical.propDecidable _)
        (((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
            (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
              ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
          ∫ y : EuclideanSpace ℝ (Fin m),
            Complex.exp (Complex.I * ouPhaseQuad t x y / (4 * (Real.sin t : ℂ))) * φ y)
        (@ite _ (t ∈ timeIntervalJNeg) (Classical.propDecidable _)
          (((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
              (Complex.exp (Complex.I * 3 * (Real.pi : ℂ) * (m : ℂ) / 4) *
                (((abs (Real.sin t) : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
            ∫ y : EuclideanSpace ℝ (Fin m),
              Complex.exp (-Complex.I * ouPhaseQuad t x y /
                (4 * ((abs (Real.sin t) : ℝ) : ℂ))) * φ y)
          (φ x)) :=
  rfl

/-- Evaluation of `ouSchrodingerKernel` on $J^+ = (0, \pi)$. -/
@[simp]
theorem ouSchrodingerKernel_of_mem_JPos {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : t ∈ timeIntervalJPos) :
    ouSchrodingerKernel φ x t =
      ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
          (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
            ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
        ∫ y : EuclideanSpace ℝ (Fin m),
          Complex.exp (Complex.I * ouPhaseQuad t x y / (4 * (Real.sin t : ℂ))) * φ y := by
  simp [ouSchrodingerKernel, ht]

/-- Evaluation of `ouSchrodingerKernel` on $J^- = (\pi, 2\pi)$. -/
@[simp]
theorem ouSchrodingerKernel_of_mem_JNeg {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : t ∈ timeIntervalJNeg) :
    ouSchrodingerKernel φ x t =
      ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
          (Complex.exp (Complex.I * 3 * (Real.pi : ℂ) * (m : ℂ) / 4) *
            (((abs (Real.sin t) : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
        ∫ y : EuclideanSpace ℝ (Fin m),
          Complex.exp (-Complex.I * ouPhaseQuad t x y /
            (4 * ((abs (Real.sin t) : ℝ) : ℂ))) * φ y := by
  have hnot : t ∉ timeIntervalJPos := fun hp ↦ by linarith [hp.2, ht.1]
  simp [ouSchrodingerKernel, hnot, ht]

/-- Evaluation of `ouSchrodingerKernel` outside $J = J^+ \cup J^-$. -/
@[simp]
theorem ouSchrodingerKernel_of_not_mem_J {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : t ∉ timeIntervalJ) :
    ouSchrodingerKernel φ x t = φ x := by
  have hnot1 : t ∉ timeIntervalJPos := fun hp ↦ ht (Or.inl hp)
  have hnot2 : t ∉ timeIntervalJNeg := fun hn ↦ ht (Or.inr hn)
  simp [ouSchrodingerKernel, hnot1, hnot2]

/-- Initial condition $f(x, 0) = \varphi(x)$ of `ouSchrodingerKernel`. -/
@[simp]
theorem ouSchrodingerKernel_zero {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ouSchrodingerKernel φ x 0 = φ x :=
  ouSchrodingerKernel_of_not_mem_J φ x fun h ↦ by
    rcases h with hp | hn
    · exact lt_irrefl 0 hp.1
    · linarith [hn.1, Real.pi_pos]

private lemma exp_half_period_pref_eq (m : ℕ) (s : ℝ) :
    ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * ((s + Real.pi : ℝ) : ℂ) / 2) /
        (Complex.exp (Complex.I * 3 * (Real.pi : ℂ) * (m : ℂ) / 4) *
          ((Real.sin s ^ ((m : ℝ) / 2) : ℝ) : ℂ))) =
    ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (s : ℂ) / 2) /
        (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
          ((Real.sin s ^ ((m : ℝ) / 2) : ℝ) : ℂ))) := by
  have hnum : Complex.exp (Complex.I * (m : ℂ) * ((s + Real.pi : ℝ) : ℂ) / 2) =
      Complex.exp (Complex.I * (m : ℂ) * (s : ℂ) / 2) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 2) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hden : Complex.exp (Complex.I * 3 * (Real.pi : ℂ) * (m : ℂ) / 4) =
      Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp : Complex.exp (Complex.I * (m : ℂ) * ((s + Real.pi : ℝ) : ℂ) / 2) /
      Complex.exp (Complex.I * 3 * (Real.pi : ℂ) * (m : ℂ) / 4) =
      Complex.exp (Complex.I * (m : ℂ) * (s : ℂ) / 2) /
        Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) := by
    rw [hnum, hden]; exact mul_div_mul_right _ _ (Complex.exp_ne_zero _)
  calc _ = ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) /
            ((Real.sin s ^ ((m : ℝ) / 2) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (m : ℂ) * ((s + Real.pi : ℝ) : ℂ) / 2) /
            Complex.exp (Complex.I * 3 * (Real.pi : ℂ) * (m : ℂ) / 4)) := by ring
    _ = _ := by rw [hexp]; ring

/-- Half-period reflection identity: for every $s \in J^+ = (0, \pi)$ and $x \in \mathbb{R}^m$,
$f(x, s + \pi) = f(-x, s)$. -/
theorem ouSchrodingerKernel_add_pi {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) {s : ℝ} (hs : s ∈ timeIntervalJPos) :
    ouSchrodingerKernel φ x (s + Real.pi) = ouSchrodingerKernel φ (-x) s := by
  have hs_pi : s + Real.pi ∈ timeIntervalJNeg := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [ouSchrodingerKernel_of_mem_JNeg φ x hs_pi, ouSchrodingerKernel_of_mem_JPos φ (-x) hs]
  have habs_sin : abs (Real.sin (s + Real.pi)) = Real.sin s := by
    rw [Real.sin_add_pi, abs_neg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)]
  rw [habs_sin, exp_half_period_pref_eq]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  congr 3
  rw [ouPhaseQuad_apply, ouPhaseQuad_apply, norm_neg, inner_neg_left]
  have he1 : Complex.exp (Complex.I * ((s + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (s : ℂ)) := by
    rw [show Complex.I * ((s + Real.pi : ℝ) : ℂ) =
        Complex.I * (s : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one]
  have he2 : Complex.exp (-Complex.I * ((s + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (-Complex.I * (s : ℂ)) := by
    rw [show -Complex.I * ((s + Real.pi : ℝ) : ℂ) =
        -Complex.I * (s : ℂ) - (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  rw [he1, he2]; push_cast; ring

/-! ### 2. Bargmann–Fourier Intertwining on $\mathscr{K}(\mathbb{R}^m)$ -/

/-- Algebraic rewriting of the oscillatory kernel integrand into Bargmann–Fourier form. -/
theorem ouKernel_integrand_eq_bargmann {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℂ)
    {t : ℝ} (ht : Real.sin t ≠ 0) (x y : EuclideanSpace ℝ (Fin m)) :
    Complex.exp (Complex.I * ouPhaseQuad t x y / (4 * (Real.sin t : ℂ))) * φ y =
      Complex.exp ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
        (Complex.exp (-2 * Real.pi * Complex.I *
          ((⟪y, (1 / (4 * Real.pi * Real.sin t)) • x⟫_ℝ : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) *
            bargmannPsi φ y)) := by
  have hsin_c : (Real.sin t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [bargmannPsi_apply, Complex.real_smul, Complex.ofReal_exp, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  rw [ouPhaseQuad_apply, Real.cot_eq_cos_div_sin,
    show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring,
    show -Complex.I * (t : ℂ) = (-(t : ℂ)) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, inner_smul_right, real_inner_comm]
  have hsin_c' : Complex.sin (t : ℂ) ≠ 0 := by rw [← Complex.ofReal_sin]; exact hsin_c
  push_cast; field_simp [hsin_c', hpi_c]
  linear_combination (Complex.sin (t : ℂ) * ((‖y‖ : ℂ) ^ 2 - (‖x‖ : ℂ) ^ 2)) * Complex.I_sq

/-- Bargmann–Fourier intertwining formula for `ouSchrodingerKernel` on $J^+ = (0, \pi)$:
$e^{-|x|^2/4} f(x, t) =
\frac{(4\pi)^{-m/2} e^{imt/2}}{e^{i\pi m/4} (\sin t)^{m/2}} e^{i \cot t |x|^2 / 4}
\mathscr{F}(e^{i \cot t |\cdot|^2 / 4} \psi)(\frac{x}{4\pi \sin t})$. -/
theorem bargmannPsi_ouSchrodingerKernel_of_mem_JPos {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (_hφ : IsInClassK φ)
    {t : ℝ} (ht : t ∈ timeIntervalJPos) (x : EuclideanSpace ℝ (Fin m)) :
    bargmannPsi (fun y ↦ ouSchrodingerKernel φ y t) x =
      ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
          (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
            ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
        𝓕 (fun z : EuclideanSpace ℝ (Fin m) ↦
          Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) *
            bargmannPsi φ z)
          ((1 / (4 * Real.pi * Real.sin t)) • x) := by
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  rw [bargmannPsi_apply, ouSchrodingerKernel_of_mem_JPos φ x ht, Complex.real_smul,
    Complex.ofReal_exp]
  simp_rw [ouKernel_integrand_eq_bargmann φ hsin x]
  rw [MeasureTheory.integral_const_mul]
  have hcancel : Complex.exp ((-‖x‖ ^ 2 / 4 : ℝ) : ℂ) *
      Complex.exp ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) = 1 := by
    rw [← Complex.exp_add, show ((-‖x‖ ^ 2 / 4 : ℝ) : ℂ) + ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) = 0 by
      push_cast; ring, Complex.exp_zero]
  have hft : (∫ y : EuclideanSpace ℝ (Fin m),
      Complex.exp (-2 * Real.pi * Complex.I *
        ((⟪y, (1 / (4 * Real.pi * Real.sin t)) • x⟫_ℝ : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) *
          bargmannPsi φ y)) =
      𝓕 (fun z : EuclideanSpace ℝ (Fin m) ↦
        Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) *
          bargmannPsi φ z)
        ((1 / (4 * Real.pi * Real.sin t)) • x) := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [smul_eq_mul]; congr 2; push_cast; ring
  rw [hft]
  calc Complex.exp ((-‖x‖ ^ 2 / 4 : ℝ) : ℂ) *
        ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
          (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
            ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ)) *
          (Complex.exp ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
            𝓕 (fun z : EuclideanSpace ℝ (Fin m) ↦
              Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) *
                bargmannPsi φ z)
              ((1 / (4 * Real.pi * Real.sin t)) • x)))
      = (Complex.exp ((-‖x‖ ^ 2 / 4 : ℝ) : ℂ) * Complex.exp ((‖x‖ ^ 2 / 4 : ℝ) : ℂ)) *
          ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
            (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
              ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
          𝓕 (fun z : EuclideanSpace ℝ (Fin m) ↦
            Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) *
              bargmannPsi φ z)
            ((1 / (4 * Real.pi * Real.sin t)) • x) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- Bargmann–Fourier intertwining formula on $J^- = (\pi, 2\pi)$. -/
theorem bargmannPsi_ouSchrodingerKernel_of_mem_JNeg {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    {t : ℝ} (ht : t ∈ timeIntervalJNeg) (x : EuclideanSpace ℝ (Fin m)) :
    bargmannPsi (fun y ↦ ouSchrodingerKernel φ y t) x =
      ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
          (Complex.exp (Complex.I * 3 * (Real.pi : ℂ) * (m : ℂ) / 4) *
            (((abs (Real.sin t) : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
        𝓕 (fun z : EuclideanSpace ℝ (Fin m) ↦
          Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) *
            bargmannPsi φ z)
          ((1 / (4 * Real.pi * Real.sin t)) • x) := by
  set s := t - Real.pi
  have hs : s ∈ timeIntervalJPos := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht_eq : t = s + Real.pi := by dsimp [s]; ring
  have hsin_t : Real.sin t = -Real.sin s := by rw [ht_eq, Real.sin_add_pi]
  have habs_sin : abs (Real.sin t) = Real.sin s := by
    rw [hsin_t, abs_neg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)]
  have hcot_t : Real.cot t = Real.cot s := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, ht_eq, Real.cos_add_pi,
      Real.sin_add_pi, neg_div_neg_eq]
  have hpsi_neg : bargmannPsi (fun y ↦ ouSchrodingerKernel φ y t) x =
      bargmannPsi (fun y ↦ ouSchrodingerKernel φ y s) (-x) := by
    rw [bargmannPsi_apply, bargmannPsi_apply, norm_neg, ht_eq, ouSchrodingerKernel_add_pi φ x hs]
  rw [hpsi_neg, bargmannPsi_ouSchrodingerKernel_of_mem_JPos hφ hs (-x), ht_eq,
    ← exp_half_period_pref_eq, ← ht_eq, habs_sin, hcot_t, norm_neg, hsin_t]
  have hsmul : (1 / (4 * Real.pi * -Real.sin s)) • x = (1 / (4 * Real.pi * Real.sin s)) • (-x) := by
    rw [smul_neg, ← neg_smul]; congr 1; ring
  rw [hsmul]

/-! ### 3. Smoothness, PDE Solution on $\mathbb{R}^m \times J$, and $\mathscr{K}$-Invariance -/

private lemma hasTemperateGrowth_cexp_I_mul_const_norm_sq {m : ℕ} (c : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (Complex.I * (c : ℂ) * (‖x‖ ^ 2 : ℝ))).HasTemperateGrowth := by
  have h1 : (fun x : EuclideanSpace ℝ (Fin m) ↦ c * ‖x‖ ^ 2).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const c).mul
      (Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin m)))
  have heq : (fun x : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (Complex.I * (c : ℂ) * (‖x‖ ^ 2 : ℝ))) =
      (fun y : ℝ ↦ Complex.exp ((y : ℂ) * Complex.I)) ∘ (fun x ↦ c * ‖x‖ ^ 2) :=
    funext fun x ↦ by simp only [Function.comp_apply]; congr 1; push_cast; ring
  rw [heq]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp h1

/-- Multiplication of a Schwartz function by the quadratic chirp $e^{i c \|x\|^2}$. -/
def chirpSchwartz {m : ℕ} (c : ℝ)
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) :
    SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ :=
  SchwartzMap.smulLeftCLM ℂ
    (fun x : EuclideanSpace ℝ (Fin m) ↦ Complex.exp (Complex.I * (c : ℂ) * (‖x‖ ^ 2 : ℝ))) ψ

/-- Pointwise evaluation of `chirpSchwartz`. -/
@[simp, grind =]
theorem chirpSchwartz_apply {m : ℕ} (c : ℝ)
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) (x : EuclideanSpace ℝ (Fin m)) :
    chirpSchwartz c ψ x = Complex.exp (Complex.I * (c : ℂ) * (‖x‖ ^ 2 : ℝ)) * ψ x := by
  rw [chirpSchwartz, SchwartzMap.smulLeftCLM_apply_apply
    (hasTemperateGrowth_cexp_I_mul_const_norm_sq c), smul_eq_mul]

/-- Identification of $e^{i \frac{\cot t}{4} \|z\|^2} \psi(z)$ with `chirpSchwartz`. -/
theorem chirpSchwartz_cot_eq {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} {ψ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ}
    (hψ : ∀ x, ψ x = bargmannPsi φ x) (t : ℝ) :
    (fun z : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) *
        bargmannPsi φ z) =
      (chirpSchwartz (Real.cot t / 4) ψ : EuclideanSpace ℝ (Fin m) → ℂ) := by
  ext z; rw [chirpSchwartz_apply, hψ z]; congr 2; push_cast; ring

/-- Fréchet derivative of $z \mapsto \mathscr{F}g(\kappa z)$ for Schwartz $g$. -/
theorem fderiv_fourier_comp_smul {m : ℕ}
    (g : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) (κ : ℝ)
    (x v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun z ↦ 𝓕 (g : EuclideanSpace ℝ (Fin m) → ℂ) (κ • z)) x v =
      𝓕 ((-(2 * Real.pi * Complex.I) •
        SchwartzMap.smulLeftCLM ℂ (inner ℝ · (κ • v)) g :
        SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) :
        EuclideanSpace ℝ (Fin m) → ℂ) (κ • x) := by
  have hd_ft := ((SchwartzMap.fourierTransformCLM ℂ g).smooth ⊤ |>.differentiable
    (by simp) (κ • x)).hasFDerivAt
  have hsc : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m) ↦ κ • u)
      (κ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) x :=
    (hasFDerivAt_id x).const_smul κ
  have hft_eq : 𝓕 (g : EuclideanSpace ℝ (Fin m) → ℂ) =
      ((SchwartzMap.fourierTransformCLM ℂ g : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) :
        EuclideanSpace ℝ (Fin m) → ℂ) := by
    ext ξ; rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
  have hcomp_diff : DifferentiableAt ℝ
      (fun z ↦ 𝓕 (g : EuclideanSpace ℝ (Fin m) → ℂ) (κ • z)) x := by
    rw [hft_eq]; exact (hd_ft.comp x hsc).differentiableAt
  rw [← hcomp_diff.lineDeriv_eq_fderiv, hft_eq]
  change lineDeriv ℝ
      ((SchwartzMap.fourierTransformCLM ℂ g : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) ∘
        fun u : EuclideanSpace ℝ (Fin m) ↦ κ • u) x v = _
  rw [DifferentiableAt.lineDeriv_eq_fderiv ((hd_ft.comp x hsc).differentiableAt),
    (hd_ft.comp x hsc).fderiv, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, ← hd_ft.differentiableAt.lineDeriv_eq_fderiv]
  have hft_line := congrFun (congrArg DFunLike.coe
    (SchwartzMap.lineDerivOp_fourier_eq g (κ • v))) (κ • x)
  rw [SchwartzMap.lineDerivOp_apply, SchwartzMap.fourier_coe] at hft_line
  exact hft_line

/-- Spatial $C^\infty$ smoothness of `ouSchrodingerKernel φ · t` for every
$\varphi \in \mathscr{K}(\mathbb{R}^m)$ and $t \in J$. -/
theorem contDiff_ouSchrodingerKernel_space {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    {t : ℝ} (ht : t ∈ timeIntervalJ) :
    ContDiff ℝ ∞ (fun x ↦ ouSchrodingerKernel φ x t) := by
  obtain ⟨hφ_sm, ψ, hψ⟩ := hφ
  let g : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ := chirpSchwartz (Real.cot t / 4) ψ
  have hg_fn := chirpSchwartz_cot_eq hψ t
  have hft_smooth : ContDiff ℝ ∞ (𝓕 (g : EuclideanSpace ℝ (Fin m) → ℂ)) := by
    have heq : 𝓕 (g : EuclideanSpace ℝ (Fin m) → ℂ) =
        ((SchwartzMap.fourierTransformCLM ℂ g : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) :
          EuclideanSpace ℝ (Fin m) → ℂ) := by
      ext ξ; rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
    rw [heq]; exact (SchwartzMap.fourierTransformCLM ℂ g).smooth ⊤
  have hexp_smooth : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (((1 / 4 : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) +
        Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4)) :=
    Complex.contDiff_exp.comp
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ))).add
        ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ))).div_const 4))
  have hsmul_smooth : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin m) ↦ (1 / (4 * Real.pi * Real.sin t)) • x) :=
    (contDiff_const (c := (1 / (4 * Real.pi * Real.sin t) : ℝ))).smul contDiff_id
  have hmain (c₀ : ℂ) : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin m) ↦
      c₀ * (Complex.exp (((1 / 4 : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) +
        Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
        𝓕 (g : EuclideanSpace ℝ (Fin m) → ℂ) ((1 / (4 * Real.pi * Real.sin t)) • x))) :=
    contDiff_const.mul (hexp_smooth.mul (hft_smooth.comp hsmul_smooth))
  rcases ht with ht_pos | ht_neg
  · have hformula : (fun x ↦ ouSchrodingerKernel φ x t) = fun x ↦
        ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
            (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
              ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
          (Complex.exp (((1 / 4 : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) +
            Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
            𝓕 (g : EuclideanSpace ℝ (Fin m) → ℂ) ((1 / (4 * Real.pi * Real.sin t)) • x)) := by
      ext x
      have hb := bargmannPsi_ouSchrodingerKernel_of_mem_JPos ⟨hφ_sm, ψ, hψ⟩ ht_pos x
      have hphi := congrFun (bargmannPhi_bargmannPsi (fun y ↦ ouSchrodingerKernel φ y t)) x
      have hg_id :
          (chirpSchwartz (Real.cot t / 4) ψ : EuclideanSpace ℝ (Fin m) → ℂ) = g := rfl
      rw [← hphi, bargmannPhi_apply, hb, hg_fn, hg_id, Complex.real_smul, Complex.ofReal_exp,
        Complex.exp_add]
      push_cast; ring
    rw [hformula]; exact hmain _
  · have hformula : (fun x ↦ ouSchrodingerKernel φ x t) = fun x ↦
        ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
            (Complex.exp (Complex.I * 3 * (Real.pi : ℂ) * (m : ℂ) / 4) *
              (((abs (Real.sin t) : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
          (Complex.exp (((1 / 4 : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) +
            Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
            𝓕 (g : EuclideanSpace ℝ (Fin m) → ℂ) ((1 / (4 * Real.pi * Real.sin t)) • x)) := by
      ext x
      have hb := bargmannPsi_ouSchrodingerKernel_of_mem_JNeg ⟨hφ_sm, ψ, hψ⟩ ht_neg x
      have hphi := congrFun (bargmannPhi_bargmannPsi (fun y ↦ ouSchrodingerKernel φ y t)) x
      have hg_id :
          (chirpSchwartz (Real.cot t / 4) ψ : EuclideanSpace ℝ (Fin m) → ℂ) = g := rfl
      rw [← hphi, bargmannPhi_apply, hb, hg_fn, hg_id, Complex.real_smul, Complex.ofReal_exp,
        Complex.exp_add]
      push_cast; ring
    rw [hformula]; exact hmain _


private def scalingCLE {m : ℕ} (κ : ℝ) (hκ : κ ≠ 0) :
    EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
  { toFun := fun x ↦ κ • x
    invFun := fun x ↦ κ⁻¹ • x
    left_inv := fun x ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hκ, one_smul]
    right_inv := fun x ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hκ, one_smul]
    map_add' := fun x y ↦ smul_add κ x y
    map_smul' := fun c x ↦ smul_comm κ c x
    continuous_toFun := (continuous_const (y := κ)).smul continuous_id
    continuous_invFun := (continuous_const (y := κ⁻¹)).smul continuous_id }

private lemma scalingCLE_apply {m : ℕ} (κ : ℝ) (hκ : κ ≠ 0) (x : EuclideanSpace ℝ (Fin m)) :
    scalingCLE κ hκ x = κ • x :=
  rfl

/-- Preservation of Garofalo's class $\mathscr{K}(\mathbb{R}^m)$ by the explicit kernel: for every
$\varphi \in \mathscr{K}(\mathbb{R}^m)$ and $t \in J$,
$x \mapsto \mathrm{ouSchrodingerKernel}\,\varphi\,x\,t$ belongs to $\mathscr{K}(\mathbb{R}^m)$. -/
theorem isInClassK_ouSchrodingerKernel {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    {t : ℝ} (ht : t ∈ timeIntervalJ) :
    IsInClassK (fun x ↦ ouSchrodingerKernel φ x t) := by
  refine ⟨contDiff_ouSchrodingerKernel_space hφ ht, ?_⟩
  obtain ⟨hφ_sm, ψ, hψ⟩ := hφ
  let g : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ := chirpSchwartz (Real.cot t / 4) ψ
  have hg_fn := chirpSchwartz_cot_eq hψ t
  set κ : ℝ := 1 / (4 * Real.pi * Real.sin t)
  have hκ_ne : κ ≠ 0 := one_div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (mem_timeIntervalJ_iff_sin_ne_zero.mp ht).2)
  let g_hat_scaled : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scalingCLE κ hκ_ne)
      (SchwartzMap.fourierTransformCLM ℂ g)
  rcases ht with ht_pos | ht_neg
  · set C : ℂ := (((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
        (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
          ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))
    refine ⟨C • chirpSchwartz (Real.cot t / 4) g_hat_scaled, fun x ↦ ?_⟩
    rw [FunLike.coe_smul, Pi.smul_apply, chirpSchwartz_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, scalingCLE_apply,
      SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe,
      bargmannPsi_ouSchrodingerKernel_of_mem_JPos ⟨hφ_sm, ψ, hψ⟩ ht_pos x, hg_fn, smul_eq_mul]
    have harg : Complex.I * ((Real.cot t / 4 : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) =
        Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4 := by push_cast; ring
    rw [harg]; dsimp only [C, κ, g]; ring
  · set C : ℂ := (((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
        (Complex.exp (Complex.I * 3 * (Real.pi : ℂ) * (m : ℂ) / 4) *
          (((abs (Real.sin t) : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ))
    refine ⟨C • chirpSchwartz (Real.cot t / 4) g_hat_scaled, fun x ↦ ?_⟩
    rw [FunLike.coe_smul, Pi.smul_apply, chirpSchwartz_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, scalingCLE_apply,
      SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe,
      bargmannPsi_ouSchrodingerKernel_of_mem_JNeg ⟨hφ_sm, ψ, hψ⟩ ht_neg x, hg_fn, smul_eq_mul]
    have harg : Complex.I * ((Real.cot t / 4 : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) =
        Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4 := by push_cast; ring
    rw [harg]; dsimp only [C, κ, g]; ring

private lemma aestronglyMeasurable_const_mul_cexp_mul_comp {m : ℕ}
    (C : ℂ) (c_phase κ : ℝ) {F : EuclideanSpace ℝ (Fin m) → ℂ} (hF : Continuous F)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hg : Continuous g) :
    AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        C * Complex.exp (Complex.I * (c_phase : ℂ) * (‖g x‖ ^ 2 : ℝ) / 4) * F (κ • g x))
      volume :=
  ((continuous_const.mul (Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (hg.norm.pow 2))).div_const 4))).mul
    (hF.comp ((continuous_const_smul κ).comp hg))).aestronglyMeasurable

private lemma eLpNorm_chirp_comp_inv_smul {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ) (hF : Continuous F) (c_phase : ℝ)
    {s_amp : ℝ} (hs_pos : 0 < s_amp) (α : ℂ) (hα : ‖α‖ = 1) :
    eLpNorm
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * α /
            ((s_amp ^ ((m : ℝ) / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (c_phase : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
          F ((4 * Real.pi * s_amp)⁻¹ • x))
      2 volume =
    eLpNorm F 2 volume := by
  have h4pi_pos : 0 < 4 * Real.pi := mul_pos four_pos Real.pi_pos
  have h4pis_pos : 0 < 4 * Real.pi * s_amp := mul_pos h4pi_pos hs_pos
  set sc : ℝ := (4 * Real.pi) ^ (-(m : ℝ) / 2) * s_amp ^ (-(m : ℝ) / 2)
  have hsc_pos : 0 < sc :=
    mul_pos (Real.rpow_pos_of_pos h4pi_pos _) (Real.rpow_pos_of_pos hs_pos _)
  have hF_comp : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ F ((4 * Real.pi * s_amp)⁻¹ • x)) :=
    hF.comp (continuous_const_smul _)
  have hmeas1 : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * α /
            ((s_amp ^ ((m : ℝ) / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (c_phase : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
          F ((4 * Real.pi * s_amp)⁻¹ • x))
      volume := by
    simpa only [id_eq] using aestronglyMeasurable_const_mul_cexp_mul_comp
      ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * α / ((s_amp ^ ((m : ℝ) / 2) : ℝ) : ℂ))
      c_phase (4 * Real.pi * s_amp)⁻¹ hF continuous_id
  have hmeas2 : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin m) ↦ sc • F ((4 * Real.pi * s_amp)⁻¹ • x))
      volume :=
    ((continuous_const_smul sc).comp hF_comp).aestronglyMeasurable
  have hnorm_pt : ∀ x : EuclideanSpace ℝ (Fin m),
      ‖((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * α /
          ((s_amp ^ ((m : ℝ) / 2) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (c_phase : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
        F ((4 * Real.pi * s_amp)⁻¹ • x)‖ =
      ‖sc • F ((4 * Real.pi * s_amp)⁻¹ • x)‖ := fun x ↦ by
    rw [norm_mul, norm_mul, norm_div, norm_mul, hα, mul_one, norm_smul, Real.norm_eq_abs,
      abs_of_pos hsc_pos]
    have he3 : ‖Complex.exp (Complex.I * (c_phase : ℂ) * (‖x‖ ^ 2 : ℝ) / 4)‖ = 1 := by
      have harg : Complex.I * (c_phase : ℂ) * (‖x‖ ^ 2 : ℝ) / 4 =
          ((c_phase * ‖x‖ ^ 2 / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [he3, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg h4pi_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _),
      div_eq_mul_inv, ← Real.rpow_neg hs_pos.le]
    dsimp [sc]; rw [neg_div]
  rw [eLpNorm_congr_norm_ae hmeas1 hmeas2 (Filter.Eventually.of_forall hnorm_pt)]
  change eLpNorm (sc • fun x : EuclideanSpace ℝ (Fin m) ↦ F ((4 * Real.pi * s_amp)⁻¹ • x))
      2 volume = eLpNorm F 2 volume
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hsc_pos.le,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF_comp.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF.aestronglyMeasurable,
    Measure.lintegral_comp_inv_smul volume
      (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖F y‖ₑ ^ (2 : ℝ≥0∞).toReal) h4pis_pos.ne',
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos h4pis_pos m),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (pow_pos h4pis_pos m),
    ← eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF.aestronglyMeasurable, ← mul_assoc, ← ENNReal.ofReal_mul hsc_pos.le]
  have hprod_one : sc * (((4 * Real.pi * s_amp) ^ m) ^ (1 / (2 : ℝ≥0∞).toReal)) = 1 := by
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← Real.rpow_natCast (4 * Real.pi * s_amp) m,
      ← Real.rpow_mul h4pis_pos.le, Real.mul_rpow h4pi_pos.le hs_pos.le]
    dsimp [sc]
    calc ((4 * Real.pi) ^ (-(m : ℝ) / 2) * s_amp ^ (-(m : ℝ) / 2)) *
          ((4 * Real.pi) ^ ((m : ℝ) * (1 / 2)) * s_amp ^ ((m : ℝ) * (1 / 2)))
        = ((4 * Real.pi) ^ (-(m : ℝ) / 2) * (4 * Real.pi) ^ ((m : ℝ) * (1 / 2))) *
          (s_amp ^ (-(m : ℝ) / 2) * s_amp ^ ((m : ℝ) * (1 / 2))) := by ring
      _ = (4 * Real.pi) ^ (0 : ℝ) * s_amp ^ (0 : ℝ) := by
          rw [← Real.rpow_add h4pi_pos, ← Real.rpow_add hs_pos,
            show -(m : ℝ) / 2 + (m : ℝ) * (1 / 2) = 0 by ring]
      _ = 1 := by simp
  rw [hprod_one, ENNReal.ofReal_one, one_mul]

/-- Gaussian $L^2(\mathbb{R}^m, d\gamma)$ norm preservation of the oscillatory integral kernel:
$\|f(\cdot, t)\|_{L^2(\mathbb{R}^m, d\gamma)} = \|\varphi\|_{L^2(\mathbb{R}^m, d\gamma)}$ for every
$\varphi \in \mathscr{K}(\mathbb{R}^m)$ and $t \in J$. -/
theorem eLpNorm_ouSchrodingerKernel_two_eq {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    {t : ℝ} (ht : t ∈ timeIntervalJ) :
    eLpNorm (fun x ↦ ouSchrodingerKernel φ x t) 2 (ouGaussianMeasure m) =
      eLpNorm φ 2 (ouGaussianMeasure m) := by
  have hpos : ENNReal.ofReal ((2 * Real.pi) ^ ((m : ℝ) / 4)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [← ENNReal.mul_right_inj hpos ENNReal.ofReal_ne_top,
    ← eLpNorm_bargmannPsi_two_eq
      (contDiff_ouSchrodingerKernel_space hφ ht).continuous.aestronglyMeasurable,
    ← eLpNorm_bargmannPsi_two_eq hφ.1.continuous.aestronglyMeasurable]
  obtain ⟨hφ_sm, ψ, hψ⟩ := hφ
  let g : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ := chirpSchwartz (Real.cot t / 4) ψ
  have hg_fn := chirpSchwartz_cot_eq hψ t
  have hbarg_eq : bargmannPsi φ = (ψ : EuclideanSpace ℝ (Fin m) → ℂ) := (funext hψ).symm
  let F : EuclideanSpace ℝ (Fin m) → ℂ := 𝓕 (g : EuclideanSpace ℝ (Fin m) → ℂ)
  have hF_cont : Continuous F := by
    change Continuous (𝓕 (g : EuclideanSpace ℝ (Fin m) → ℂ))
    exact g.integrable.continuous_fourier
  have hF_norm : eLpNorm F 2 volume = eLpNorm (bargmannPsi φ) 2 volume := by
    change eLpNorm (𝓕 (g : EuclideanSpace ℝ (Fin m) → ℂ)) 2 volume = _
    rw [MeasureTheory.Integrable.eLpNorm_fourier_two_eq g.integrable (g.memLp 2 volume)]
    refine eLpNorm_congr_norm_ae (g.memLp 2 volume).aestronglyMeasurable
      (by rw [hbarg_eq]; exact (ψ.memLp 2 volume).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [← hg_fn, norm_mul,
      show Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4 =
        ((Real.cot t * ‖z‖ ^ 2 / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← hF_norm]
  have he1 : ‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2)‖ = 1 := by
    rw [show Complex.I * (m : ℂ) * (t : ℂ) / 2 = (((m : ℝ) * t / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rcases ht with ht_pos | ht_neg
  · have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos.1 ht_pos.2
    have hα : ‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
        Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4)‖ = 1 := by
      rw [norm_div, he1,
        show Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4 =
          ((Real.pi * (m : ℝ) / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, div_one]
    have hrew : bargmannPsi (fun x ↦ ouSchrodingerKernel φ x t) =
        fun x ↦ ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
              Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4)) /
            ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
          F ((4 * Real.pi * Real.sin t)⁻¹ • x) := by
      ext x
      rw [bargmannPsi_ouSchrodingerKernel_of_mem_JPos ⟨hφ_sm, ψ, hψ⟩ ht_pos x, hg_fn, one_div]
      dsimp [F]; ring
    rw [hrew]; exact eLpNorm_chirp_comp_inv_smul F hF_cont (Real.cot t) hsin_pos _ hα
  · have habs_pos : 0 < abs (Real.sin t) :=
      abs_pos.mpr (mem_timeIntervalJ_iff_sin_ne_zero.mp (Or.inr ht_neg)).2
    have hα : ‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
        Complex.exp (Complex.I * 3 * (Real.pi : ℂ) * (m : ℂ) / 4)‖ = 1 := by
      rw [norm_div, he1,
        show Complex.I * 3 * (Real.pi : ℂ) * (m : ℂ) / 4 =
          ((3 * Real.pi * (m : ℝ) / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, div_one]
    have hsin_neg : Real.sin t < 0 := by
      have h1 : Real.sin (t - Real.pi) > 0 :=
        Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht_neg.1) (by linarith [ht_neg.2])
      have h2 : Real.sin t = -Real.sin (t - Real.pi) := by
        nth_rw 1 [show t = (t - Real.pi) + Real.pi by ring]; exact Real.sin_add_pi _
      linarith
    let Cneg : ℂ := (((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
        Complex.exp (Complex.I * 3 * (Real.pi : ℂ) * (m : ℂ) / 4)) /
      (((abs (Real.sin t) : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ)
    let g_pos : EuclideanSpace ℝ (Fin m) → ℂ := fun x ↦
      Cneg * Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
        F ((4 * Real.pi * abs (Real.sin t))⁻¹ • x)
    have hrew : bargmannPsi (fun x ↦ ouSchrodingerKernel φ x t) = g_pos ∘ Neg.neg := by
      ext x
      rw [Function.comp_apply, bargmannPsi_ouSchrodingerKernel_of_mem_JNeg ⟨hφ_sm, ψ, hψ⟩ ht_neg x,
        hg_fn]
      dsimp [g_pos, Cneg, F]
      rw [norm_neg, abs_of_neg hsin_neg, one_div,
        show (4 * Real.pi * -Real.sin t)⁻¹ • (-x) = (4 * Real.pi * Real.sin t)⁻¹ • x by
          rw [smul_neg, ← neg_smul]; congr 1; ring]; ring
    have hmeas_b : AEStronglyMeasurable g_pos volume := by
      simpa only [id_eq] using aestronglyMeasurable_const_mul_cexp_mul_comp Cneg
        (Real.cot t) (4 * Real.pi * abs (Real.sin t))⁻¹ hF_cont continuous_id
    rw [hrew, eLpNorm_comp_measurePreserving hmeas_b (Measure.measurePreserving_neg volume)]
    exact eLpNorm_chirp_comp_inv_smul F hF_cont (Real.cot t) habs_pos _ hα

end Papers.arxiv_2509_23466

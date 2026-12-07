module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Cook, "The Resonance Bias
   Framework: Resonance, Structure, and Arithmetic in Quadrature Error", arXiv:2503.12117 (v3),
   https://arxiv.org/abs/2503.12117. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Papers.arxiv_2503_12117.ResonanceFunction

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Bias Theorem for the $\sin^2(2\pi k x)$ Prototype

This module formalizes Section 3 of William Cook, *The Resonance Bias Framework: Resonance,
Structure, and Arithmetic in Quadrature Error* (`arXiv:2503.12117v3`):

1. **Quadrature and bias operators**: exact unit-interval integrals `exactIntegral`,
   `exactIntegralReal`, periodic uniform-grid composite trapezoidal rules `periodicTrapezoidal`,
   `periodicTrapezoidalReal`, quadrature biases `quadratureBias`, `quadratureBiasReal`, and bridge
   to `intervalIntegral.compositeTrapezoidal` for $1$-periodic integrands.
2. **Prototype function and continuous correction term** (Sections 3.1–3.4):
   $f(x) = \sin^2(2\pi k x) = \frac{1}{2} - \frac{1}{2}\cos(2\pi m x)$ ($m = 2k > 0$), exact
   integral $I[f] = \frac{1}{2} - C(m)$ with $C(m) = \frac{\sin(2\pi m)}{4\pi m}$, sharp root
   characterization $C(m) = 0 \iff 2m \in \mathbb{Z} \setminus \{0\}$, $O(m^{-1})$ decay,
   $\lim_{m \to 0} C(m) = 1/2$, and discrete trapezoidal evaluation
   $I_P[f] = \frac{1}{2} - \frac{1}{2}\chi_P(m/P)$.
3. **Deterministic Bias Theorem for $\sin^2$** (Theorem 3.1): exact formula
   $B_P[f] = -\frac{1}{2}\chi_P(m/P) + C(m)$, resonant specializations ($m/P \in \mathbb{Z}$ and
   $m \in \mathbb{Z}$), classical $C^2$ error bound $|B_P[f]| \le \frac{\pi^2 m^2}{3 P^2}$ via
   `intervalIntegral.abs_integral_sub_compositeTrapezoidal_le`, and zero-frequency limit
   $\lim_{k \to 0^+} B_P[f] = 0$.

## Main declarations

* `exactIntegral`, `exactIntegralReal`, `periodicTrapezoidal`, `periodicTrapezoidalReal`,
  `quadratureBias`, `quadratureBiasReal`: unit-interval quadrature and bias definitions.
* `periodicTrapezoidalReal_eq_compositeTrapezoidal`: bridge to
  `intervalIntegral.compositeTrapezoidal`.
* `sinSqPrototype`, `continuousCorrection`, `exactIntegralReal_sinSqPrototype`,
  `continuousCorrection_eq_zero_iff`, `periodicTrapezoidalReal_sinSqPrototype`: exact continuous
  and discrete evaluations.
* `quadratureBiasReal_sinSqPrototype`: Deterministic Bias Theorem for $\sin^2(2\pi k x)$
  (Theorem 3.1).
* `abs_quadratureBiasReal_sinSqPrototype_le_classical`,
  `tendsto_quadratureBiasReal_sinSqPrototype_zero`: classical $C^2$ comparison bound and
  low-frequency limit (Section 3.6).

## Source correspondence

* `main.tex` (`arXiv:2503.12117v3`, Section 3):
  * Section 3.1–3.4: `exactIntegralReal`, `periodicTrapezoidalReal`, `quadratureBiasReal`,
    `sinSqPrototype`, `continuousCorrection`, `exactIntegralReal_sinSqPrototype`,
    `periodicTrapezoidalReal_sinSqPrototype`.
  * `\label{thm:bias_sin2}`, `\label{eq:bias_sin2}`: `quadratureBiasReal_sinSqPrototype`.
  * Section 3.5 Remark: `quadratureBiasReal_sinSqPrototype_of_div_int`,
    `quadratureBiasReal_sinSqPrototype_of_int_mul`.
  * Section 3.6: `abs_quadratureBiasReal_sinSqPrototype_le_classical`,
    `tendsto_quadratureBiasReal_sinSqPrototype_zero`.

## Formalization Notes

* In Section 3.2 (line 120 of `main.tex`), the text states that $C(m) = \frac{\sin(2\pi m)}{4\pi m}$
  vanishes for $m \neq 0$ if and only if $m$ is a non-zero integer. In fact, $\sin(2\pi m) = 0$ for
  $m \neq 0$ if and only if $2m$ is a non-zero integer (`continuousCorrection_eq_zero_iff`), i.e.,
  $m$ is a non-zero half-integer (for example, $m = 1/2$ gives $C(1/2) = 0$; see
  `continuousCorrection_half` and `README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open Complex Filter Finset MeasureTheory Set
open scoped Real Topology Interval

namespace Papers.arxiv_2503_12117

/-! ### 1. Exact Integral, Periodic Trapezoidal Rule, and Quadrature Bias -/

/-- Exact integral $I[f] = \int_0^1 f(x)\,dx$ of a complex-valued function on $[0, 1]$. -/
def exactIntegral (f : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, f x

/-- Definitional unfolding of `exactIntegral`. -/
theorem exactIntegral_def (f : ℝ → ℂ) :
    exactIntegral f = ∫ x in (0 : ℝ)..1, f x :=
  rfl

/-- Exact integral $I[f] = \int_0^1 f(x)\,dx$ of a real-valued function on $[0, 1]$. -/
def exactIntegralReal (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f x

/-- Definitional unfolding of `exactIntegralReal`. -/
theorem exactIntegralReal_def (f : ℝ → ℝ) :
    exactIntegralReal f = ∫ x in (0 : ℝ)..1, f x :=
  rfl

/-- The $P$-point periodic composite trapezoidal approximation
$I_P[f] = \frac{1}{P} \sum_{j=0}^{P-1} f(j / P)$ for $f : \mathbb{R} \to \mathbb{C}$. -/
def periodicTrapezoidal (P : ℕ) (f : ℝ → ℂ) : ℂ :=
  ((P : ℂ))⁻¹ * ∑ j ∈ Finset.range P, f ((j : ℝ) / (P : ℝ))

/-- Definitional unfolding of `periodicTrapezoidal`. -/
theorem periodicTrapezoidal_def (P : ℕ) (f : ℝ → ℂ) :
    periodicTrapezoidal P f = ((P : ℂ))⁻¹ * ∑ j ∈ Finset.range P, f ((j : ℝ) / (P : ℝ)) :=
  rfl

/-- The $P$-point periodic composite trapezoidal approximation
$I_P[f] = \frac{1}{P} \sum_{j=0}^{P-1} f(j / P)$ for $f : \mathbb{R} \to \mathbb{R}$. -/
def periodicTrapezoidalReal (P : ℕ) (f : ℝ → ℝ) : ℝ :=
  ((P : ℝ))⁻¹ * ∑ j ∈ Finset.range P, f ((j : ℝ) / (P : ℝ))

/-- Definitional unfolding of `periodicTrapezoidalReal`. -/
theorem periodicTrapezoidalReal_def (P : ℕ) (f : ℝ → ℝ) :
    periodicTrapezoidalReal P f = ((P : ℝ))⁻¹ * ∑ j ∈ Finset.range P, f ((j : ℝ) / (P : ℝ)) :=
  rfl

/-- The quadrature bias $B_P[f] = I_P[f] - I[f]$ for $f : \mathbb{R} \to \mathbb{C}$. -/
def quadratureBias (P : ℕ) (f : ℝ → ℂ) : ℂ :=
  periodicTrapezoidal P f - exactIntegral f

/-- Definitional unfolding of `quadratureBias`. -/
theorem quadratureBias_def (P : ℕ) (f : ℝ → ℂ) :
    quadratureBias P f = periodicTrapezoidal P f - exactIntegral f :=
  rfl

/-- The quadrature bias $B_P[f] = I_P[f] - I[f]$ for $f : \mathbb{R} \to \mathbb{R}$. -/
def quadratureBiasReal (P : ℕ) (f : ℝ → ℝ) : ℝ :=
  periodicTrapezoidalReal P f - exactIntegralReal f

/-- Definitional unfolding of `quadratureBiasReal`. -/
theorem quadratureBiasReal_def (P : ℕ) (f : ℝ → ℝ) :
    quadratureBiasReal P f = periodicTrapezoidalReal P f - exactIntegralReal f :=
  rfl

/-- Real-to-complex compatibility for `exactIntegral`. -/
theorem exactIntegral_ofReal (f : ℝ → ℝ) :
    exactIntegral (fun x ↦ (f x : ℂ)) = (exactIntegralReal f : ℂ) := by
  simp [exactIntegral, exactIntegralReal, intervalIntegral.integral_ofReal]

/-- Real-to-complex compatibility for `periodicTrapezoidal`. -/
theorem periodicTrapezoidal_ofReal (P : ℕ) (f : ℝ → ℝ) :
    periodicTrapezoidal P (fun x ↦ (f x : ℂ)) = (periodicTrapezoidalReal P f : ℂ) := by
  simp [periodicTrapezoidal, periodicTrapezoidalReal]

/-- Real-to-complex compatibility for `quadratureBias`. -/
theorem quadratureBias_ofReal (P : ℕ) (f : ℝ → ℝ) :
    quadratureBias P (fun x ↦ (f x : ℂ)) = (quadratureBiasReal P f : ℂ) := by
  simp [quadratureBias, quadratureBiasReal, periodicTrapezoidal_ofReal, exactIntegral_ofReal]

/-- For a $1$-periodic function (`f 1 = f 0`) and `0 < P`, `periodicTrapezoidalReal P f` coincides
with `intervalIntegral.compositeTrapezoidal f 0 1 P`. -/
theorem periodicTrapezoidalReal_eq_compositeTrapezoidal {f : ℝ → ℝ} (hf : f 1 = f 0) {P : ℕ}
    (hP : 0 < P) :
    periodicTrapezoidalReal P f = intervalIntegral.compositeTrapezoidal f 0 1 P := by
  rw [periodicTrapezoidalReal_def,
    intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico f 0 1 hP.ne',
    Finset.sum_range_eq_add_Ico (fun j : ℕ ↦ f ((j : ℝ) / (P : ℝ))) hP]
  simp_rw [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]
  simp only [sub_zero, zero_add, hf, Nat.cast_zero, zero_mul, div_eq_mul_inv, one_mul]
  ring

/-! ### 2. Prototype Function and Continuous Correction Term (Sections 3.1–3.4) -/

/-- The prototype periodic test function $f(x) = \sin^2(2\pi k x)$ (Section 3.1). -/
def sinSqPrototype (k : ℝ) (x : ℝ) : ℝ :=
  (Real.sin (2 * Real.pi * k * x)) ^ 2

/-- Definitional unfolding of `sinSqPrototype`. -/
theorem sinSqPrototype_def (k x : ℝ) :
    sinSqPrototype k x = (Real.sin (2 * Real.pi * k * x)) ^ 2 :=
  rfl

/-- Half-angle cosine identity $\sin^2(2\pi k x) = \frac{1}{2} - \frac{1}{2}\cos(2\pi (2k) x)$
(Section 3.1). -/
theorem sinSqPrototype_eq_half_sub_cos (k x : ℝ) :
    sinSqPrototype k x = 1 / 2 - 1 / 2 * Real.cos (2 * Real.pi * (2 * k) * x) := by
  rw [sinSqPrototype_def]
  have harg : 2 * Real.pi * (2 * k) * x = 2 * (2 * Real.pi * k * x) := by ring
  rw [harg, Real.cos_two_mul]
  have hpyth := Real.sin_sq_add_cos_sq (2 * Real.pi * k * x)
  linarith

/-- The continuous integral correction $C(m) = \frac{\sin(2\pi m)}{4\pi m}$ (Section 3.2). -/
def continuousCorrection (m : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * m) / (4 * Real.pi * m)

/-- Definitional unfolding of `continuousCorrection`. -/
theorem continuousCorrection_def (m : ℝ) :
    continuousCorrection m = Real.sin (2 * Real.pi * m) / (4 * Real.pi * m) :=
  rfl

/-- Exact integral of the prototype function for $m = 2k \neq 0$:
$I[\sin^2(2\pi k \cdot)] = \frac{1}{2} - C(2k)$ (Section 3.2). -/
theorem exactIntegralReal_sinSqPrototype {k : ℝ} (hk : k ≠ 0) :
    exactIntegralReal (sinSqPrototype k) = 1 / 2 - continuousCorrection (2 * k) := by
  rw [exactIntegralReal_def]
  have hfn : sinSqPrototype k =
      fun x : ℝ ↦ (1 / 2 : ℝ) - 1 / 2 * Real.cos (2 * Real.pi * (2 * k) * x) :=
    funext (sinSqPrototype_eq_half_sub_cos k)
  rw [hfn]
  have hprim : ∀ x ∈ ([[(0 : ℝ), 1]] : Set ℝ),
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t -
        Real.sin (2 * Real.pi * (2 * k) * t) / (4 * Real.pi * (2 * k)))
        ((1 / 2 : ℝ) - 1 / 2 * Real.cos (2 * Real.pi * (2 * k) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
    have harg : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * (2 * k) * t) (2 * Real.pi * (2 * k)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (2 * k))
    have hsin : HasDerivAt
        (fun t : ℝ ↦ Real.sin (2 * Real.pi * (2 * k) * t) / (4 * Real.pi * (2 * k)))
        (Real.cos (2 * Real.pi * (2 * k) * x) * (2 * Real.pi * (2 * k)) / (4 * Real.pi * (2 * k)))
        x :=
      ((Real.hasDerivAt_sin (2 * Real.pi * (2 * k) * x)).comp x harg).div_const
        (4 * Real.pi * (2 * k))
    have hm : 4 * Real.pi * (2 * k) ≠ 0 := by simp [Real.pi_ne_zero, hk]
    have hcoeff : Real.cos (2 * Real.pi * (2 * k) * x) * (2 * Real.pi * (2 * k)) /
        (4 * Real.pi * (2 * k)) = 1 / 2 * Real.cos (2 * Real.pi * (2 * k) * x) := by
      field_simp
      ring
    rw [hcoeff] at hsin
    exact h1.sub hsin
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ (1 / 2 : ℝ) - 1 / 2 * Real.cos (2 * Real.pi * (2 * k) * x)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
  simp [continuousCorrection_def]

/-- Sharp characterization of the zeros of $C(m)$ for $m \neq 0$:
$C(m) = 0 \iff \exists N \in \mathbb{Z},\, 2m = N$ (Section 3.2). -/
theorem continuousCorrection_eq_zero_iff {m : ℝ} (hm : m ≠ 0) :
    continuousCorrection m = 0 ↔ ∃ N : ℤ, 2 * m = (N : ℝ) := by
  have hden : 4 * Real.pi * m ≠ 0 := by simp [Real.pi_ne_zero, hm]
  rw [continuousCorrection_def, div_eq_zero_iff, or_iff_left hden, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul : Real.pi * (2 * m) = Real.pi * (N : ℝ) := by linarith
    exact mul_left_cancel₀ hpi hmul
  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have hmul : Real.pi * (2 * m) = Real.pi * (N : ℝ) := congrArg (Real.pi * ·) hN
    linarith

/-- Non-integer half-integer counterexample at $m = 1/2$: $C(1/2) = 0$ (clarifying Section 3.2). -/
theorem continuousCorrection_half : continuousCorrection (1 / 2 : ℝ) = 0 := by
  have harg : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [continuousCorrection_def, harg, Real.sin_pi, zero_div]

/-- Vanishing of $C(m)$ at non-zero integers $m \in \mathbb{Z} \setminus \{0\}$. -/
@[simp]
theorem continuousCorrection_int {n : ℤ} (hn : n ≠ 0) :
    continuousCorrection (n : ℝ) = 0 := by
  have hnr : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  exact (continuousCorrection_eq_zero_iff hnr).mpr ⟨2 * n, by push_cast; ring⟩

/-- Decay bound $|C(m)| \le \frac{1}{4\pi m}$ for $m > 0$ (Section 3.2). -/
theorem abs_continuousCorrection_le {m : ℝ} (hm : 0 < m) :
    |continuousCorrection m| ≤ 1 / (4 * Real.pi * m) := by
  have hden : 0 < 4 * Real.pi * m := by positivity
  rw [continuousCorrection_def, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hden.le

/-- Zero-frequency limit $\lim_{m \to 0} C(m) = 1/2$ (Section 3.2). -/
theorem tendsto_continuousCorrection_zero :
    Tendsto continuousCorrection (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t)) (2 * Real.pi) 0 := by
    have harg : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
    have hcomp := (Real.hasDerivAt_sin (2 * Real.pi * 0)).comp (0 : ℝ) harg
    simpa [Function.comp_def] using hcomp
  rw [hasDerivAt_iff_tendsto_slope] at hderiv
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hscaled : Tendsto (fun t : ℝ ↦ slope (fun x : ℝ ↦ Real.sin (2 * Real.pi * x)) 0 t /
      (4 * Real.pi)) (𝓝[≠] 0) (𝓝 (2 * Real.pi / (4 * Real.pi))) :=
    hderiv.div_const (4 * Real.pi)
  have hlim : 2 * Real.pi / (4 * Real.pi) = 1 / 2 := by
    field_simp
    ring
  rw [hlim] at hscaled
  refine hscaled.congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [slope_def_field, continuousCorrection_def, mul_zero, Real.sin_zero, sub_zero]
  field_simp

/-- Discrete trapezoidal rule evaluation on the prototype function (Sections 3.3–3.4):
$I_P[\sin^2(2\pi k \cdot)] = \frac{1}{2} - \frac{1}{2}\chi_P(2k / P)$ for $P \ge 1$. -/
theorem periodicTrapezoidalReal_sinSqPrototype {P : ℕ} (hP : 0 < P) (k : ℝ) :
    periodicTrapezoidalReal P (sinSqPrototype k) =
      1 / 2 - 1 / 2 * realResonance P ((2 * k) / (P : ℝ)) := by
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  rw [periodicTrapezoidalReal_def, realResonance_eq_sum]
  simp_rw [sinSqPrototype_eq_half_sub_cos]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hsum_eq : ∑ j ∈ Finset.range P, Real.cos (2 * Real.pi * (2 * k) * ((j : ℝ) / (P : ℝ))) =
      ∑ j ∈ Finset.range P, Real.cos (2 * Real.pi * ((2 * k) / (P : ℝ)) * (j : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    ring
  rw [hsum_eq]
  field_simp

/-! ### 3. Deterministic Bias Theorem for $\sin^2(2\pi k x)$ (Theorem 3.1) -/

/-- **Theorem 3.1 (Deterministic Bias for $\sin^2$):**
For $f(x) = \sin^2(2\pi k x)$ with $m = 2k > 0$ and $P \ge 2$, the trapezoidal quadrature bias is
$B_P[f] = -\frac{1}{2} \chi_P(2k / P) + C(2k)$. -/
theorem quadratureBiasReal_sinSqPrototype {k : ℝ} (hk : 0 < k) {P : ℕ} (hP : 2 ≤ P) :
    quadratureBiasReal P (sinSqPrototype k) =
      -(1 / 2) * realResonance P ((2 * k) / (P : ℝ)) + continuousCorrection (2 * k) := by
  have hP0 : 0 < P := lt_of_lt_of_le Nat.zero_lt_two hP
  rw [quadratureBiasReal_def, periodicTrapezoidalReal_sinSqPrototype hP0 k,
    exactIntegralReal_sinSqPrototype hk.ne']
  ring

/-- Resonant specialization (Section 3.5 Remark): if $2k / P = n \in \mathbb{Z}$, then
$B_P[\sin^2(2\pi k \cdot)] = -1/2 + C(2k)$. -/
theorem quadratureBiasReal_sinSqPrototype_of_div_int {k : ℝ} (hk : 0 < k) {P : ℕ} (hP : 2 ≤ P)
    {n : ℤ} (hn : (2 * k) / (P : ℝ) = (n : ℝ)) :
    quadratureBiasReal P (sinSqPrototype k) = -(1 / 2) + continuousCorrection (2 * k) := by
  have hP0 : 0 < P := lt_of_lt_of_le Nat.zero_lt_two hP
  rw [quadratureBiasReal_sinSqPrototype hk hP, hn, realResonance_int hP0 n]
  ring

/-- Exact integer-resonant specialization (Section 3.5 Remark): if $2k = n P$ ($n \in \mathbb{Z}$),
then $B_P[\sin^2(2\pi k \cdot)] = -1/2$. -/
theorem quadratureBiasReal_sinSqPrototype_of_int_mul {k : ℝ} (hk : 0 < k) {P : ℕ} (hP : 2 ≤ P)
    {n : ℤ} (hn : 2 * k = (n : ℝ) * (P : ℝ)) :
    quadratureBiasReal P (sinSqPrototype k) = -(1 / 2) := by
  have hP0 : 0 < P := lt_of_lt_of_le Nat.zero_lt_two hP
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP0.ne'
  have hdiv : (2 * k) / (P : ℝ) = (n : ℝ) := by
    rw [hn]
    field_simp
  have hm_int : 2 * k = ((n * (P : ℤ) : ℤ) : ℝ) := by
    push_cast
    exact hn
  have hm_ne : ((n * (P : ℤ) : ℤ)) ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hm_int
    linarith
  rw [quadratureBiasReal_sinSqPrototype_of_div_int hk hP hdiv, hm_int,
    continuousCorrection_int hm_ne, add_zero]

/-! ### 4. Classical $C^2$ Bound and Low-Frequency Limit (Section 3.6) -/

/-- Classical $C^2$ composite trapezoidal bound on $[0, 1]$ for `sinSqPrototype k` (valid for all
`k : ℝ` and `0 < P`):
`|(∫ x in 0..1, sinSqPrototype k x) - compositeTrapezoidal (sinSqPrototype k) 0 1 P|`
is at most `π^2 (2k)^2 / (3 P^2)`. -/
theorem abs_integral_sub_compositeTrapezoidal_sinSqPrototype_le (k : ℝ) {P : ℕ} (hP : 0 < P) :
    |(∫ x in (0 : ℝ)..1, sinSqPrototype k x) -
        intervalIntegral.compositeTrapezoidal (sinSqPrototype k) 0 1 P| ≤
      Real.pi ^ 2 * (2 * k) ^ 2 / (3 * (P : ℝ) ^ 2) := by
  let f' : ℝ → ℝ := fun x ↦ Real.pi * (2 * k) * Real.sin (2 * Real.pi * (2 * k) * x)
  let f'' : ℝ → ℝ :=
    fun x ↦ 2 * Real.pi ^ 2 * (2 * k) ^ 2 * Real.cos (2 * Real.pi * (2 * k) * x)
  have hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (sinSqPrototype k) (f' x) x := by
    intro x _
    have hfn : sinSqPrototype k =
        fun t : ℝ ↦ (1 / 2 : ℝ) - 1 / 2 * Real.cos (2 * Real.pi * (2 * k) * t) :=
      funext (sinSqPrototype_eq_half_sub_cos k)
    rw [hfn]
    have harg : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * (2 * k) * t) (2 * Real.pi * (2 * k)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (2 * k))
    have hcos : HasDerivAt (fun t : ℝ ↦ 1 / 2 * Real.cos (2 * Real.pi * (2 * k) * t))
        (1 / 2 * (-Real.sin (2 * Real.pi * (2 * k) * x) * (2 * Real.pi * (2 * k)))) x :=
      ((Real.hasDerivAt_cos (2 * Real.pi * (2 * k) * x)).comp x harg).const_mul (1 / 2 : ℝ)
    convert (hasDerivAt_const x (1 / 2 : ℝ)).sub hcos using 1
    dsimp [f']
    ring
  have hf' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' x) x := by
    intro x _
    have harg : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * (2 * k) * t) (2 * Real.pi * (2 * k)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (2 * k))
    have hsin : HasDerivAt
        (fun t : ℝ ↦ Real.pi * (2 * k) * Real.sin (2 * Real.pi * (2 * k) * t))
        (Real.pi * (2 * k) * (Real.cos (2 * Real.pi * (2 * k) * x) * (2 * Real.pi * (2 * k)))) x :=
      ((Real.hasDerivAt_sin (2 * Real.pi * (2 * k) * x)).comp x harg).const_mul
        (Real.pi * (2 * k))
    convert hsin using 1
    dsimp [f'']
    ring
  have hf''_int : IntervalIntegrable f'' volume 0 1 :=
    Continuous.intervalIntegrable (by dsimp [f'']; fun_prop) 0 1
  have hM : ∀ x ∈ Icc (0 : ℝ) 1, |f'' x| ≤ 2 * Real.pi ^ 2 * (2 * k) ^ 2 := by
    intro x _
    dsimp [f'']
    have hnonneg : 0 ≤ 2 * Real.pi ^ 2 * (2 * k) ^ 2 := by positivity
    rw [abs_mul, abs_of_nonneg hnonneg]
    exact mul_le_of_le_one_right hnonneg (Real.abs_cos_le_one _)
  have hbound :=
    intervalIntegral.abs_integral_sub_compositeTrapezoidal_le (zero_le_one : (0 : ℝ) ≤ 1)
      hP hf hf' hf''_int hM
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  calc
    |(∫ x in (0 : ℝ)..1, sinSqPrototype k x) -
        intervalIntegral.compositeTrapezoidal (sinSqPrototype k) 0 1 P|
        ≤ 2 * Real.pi ^ 2 * (2 * k) ^ 2 * (1 - 0) ^ 3 / (12 * (P : ℝ) ^ 2) := hbound
    _ = Real.pi ^ 2 * (2 * k) ^ 2 / (6 * (P : ℝ) ^ 2) := by ring
    _ ≤ Real.pi ^ 2 * (2 * k) ^ 2 / (3 * (P : ℝ) ^ 2) := by
          have hnum : 0 ≤ Real.pi ^ 2 * (2 * k) ^ 2 := by positivity
          have hden1 : 0 < 3 * (P : ℝ) ^ 2 := by positivity
          have hden2 : 3 * (P : ℝ) ^ 2 ≤ 6 * (P : ℝ) ^ 2 := by nlinarith
          exact div_le_div_of_nonneg_left hnum hden1 hden2

/-- Classical $C^2$ trapezoidal bound $|B_P[\sin^2(2\pi k \cdot)]| \le \frac{\pi^2 (2k)^2}{3 P^2}$
when $\sin^2(2\pi k x)$ is $1$-periodic ($2k \in \mathbb{Z}$, Section 3.6). -/
theorem abs_quadratureBiasReal_sinSqPrototype_le_classical {k : ℝ} {N : ℤ}
    (hk_per : 2 * k = (N : ℝ)) {P : ℕ} (hP : 2 ≤ P) :
    |quadratureBiasReal P (sinSqPrototype k)| ≤
      Real.pi ^ 2 * (2 * k) ^ 2 / (3 * (P : ℝ) ^ 2) := by
  have hP0 : 0 < P := lt_of_lt_of_le Nat.zero_lt_two hP
  have hf_per : sinSqPrototype k 1 = sinSqPrototype k 0 := by
    rw [sinSqPrototype_def, sinSqPrototype_def]
    simp only [mul_one, mul_zero, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sq_eq_zero_iff]
    rw [Real.sin_eq_zero_iff]
    refine ⟨N, ?_⟩
    have hmul : (N : ℝ) * Real.pi = 2 * Real.pi * k := by
      have := congrArg (Real.pi * ·) hk_per
      linarith
    exact hmul
  rw [quadratureBiasReal_def, periodicTrapezoidalReal_eq_compositeTrapezoidal hf_per hP0,
    exactIntegralReal_def, abs_sub_comm]
  exact abs_integral_sub_compositeTrapezoidal_sinSqPrototype_le k hP0

/-- Low-frequency limit $\lim_{k \to 0^+} B_P[\sin^2(2\pi k \cdot)] = 0$ (Section 3.6). -/
theorem tendsto_quadratureBiasReal_sinSqPrototype_zero {P : ℕ} (hP : 2 ≤ P) :
    Tendsto (fun k : ℝ ↦ quadratureBiasReal P (sinSqPrototype k)) (𝓝[>] 0) (𝓝 0) := by
  have hP0 : 0 < P := lt_of_lt_of_le Nat.zero_lt_two hP
  have hres : Tendsto (fun k : ℝ ↦ -(1 / 2 : ℝ) * realResonance P ((2 * k) / (P : ℝ)))
      (𝓝[>] 0) (𝓝 (-(1 / 2 : ℝ))) := by
    have hcont : Continuous (fun k : ℝ ↦ -(1 / 2 : ℝ) * realResonance P ((2 * k) / (P : ℝ))) :=
      continuous_const.mul ((continuous_realResonance P).comp
        ((continuous_const.mul continuous_id).div_const (P : ℝ)))
    have ht : Tendsto (fun k : ℝ ↦ -(1 / 2 : ℝ) * realResonance P ((2 * k) / (P : ℝ)))
        (𝓝 (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ) * realResonance P ((2 * (0 : ℝ)) / (P : ℝ)))) :=
      hcont.tendsto 0
    simp only [mul_zero, zero_div, realResonance_zero hP0, mul_one] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hcorr : Tendsto (fun k : ℝ ↦ continuousCorrection (2 * k)) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_continuousCorrection_zero.comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont2 : Continuous (fun k : ℝ ↦ 2 * k) := continuous_const.mul continuous_id
      simpa using (hcont2.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k hk
      exact mul_ne_zero two_ne_zero (ne_of_gt hk)
  have hsum := hres.add hcorr
  rw [neg_add_cancel] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (quadratureBiasReal_sinSqPrototype hk hP).symm

end Papers.arxiv_2503_12117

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

public import Papers.arxiv_2503_12117.GeneralBias

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Extension and Appendix A Analytical Benchmarks

This module formalizes Section 5.6 and Appendix A (Table 1) of William Cook, *The Resonance Bias
Framework: Resonance, Structure, and Arithmetic in Quadrature Error* (`arXiv:2503.12117v3`):

1. **Two-dimensional quadrature and resonance functions** (Section 5.6):
   $P \times P$ tensor-product trapezoidal rule `periodicTrapezoidal2D`, unit-square integral
   `exactIntegral2D`, bias `quadratureBias2D`, 2D complex and real resonance functions
   `complexResonance2D` and `realResonance2D`, separable factorisation
   $\tilde{\chi}_P^{(2)}(y_1, y_2) = \tilde{\chi}_P(y_1)\tilde{\chi}_P(y_2)$, integer peaks, and
   rational cancellation lines.
2. **2D RBF bias formula and equivalence to 2D classical aliasing** (Section 5.6):
   for bivariate $1$-periodic functions with absolutely convergent Fourier series
   $f(x_1, x_2) = \sum_{\mathbf{k} \in \mathbb{Z}^2} c_{\mathbf{k}} e^{2\pi i (k_1 x_1 + k_2 x_2)}$,
   $B_P^{(2)}[f] = \sum_{\mathbf{k} \neq \mathbf{0}} c_{\mathbf{k}} \tilde{\chi}_P(k_1/P)
   \tilde{\chi}_P(k_2/P)$ and equivalence to
   $B_P^{(2)}[f] = \sum_{\mathbf{l} \neq \mathbf{0}} c_{(l_1 P, l_2 P)}$.
3. **Appendix A benchmarks and intended-domain witnesses**:
   - Case 1: $f(x) = \sin^2(2\pi (23/10) x)$ at $P = 20$.
   - Case 2: $f(x) = \cos(8\pi x)$ at $P = 4$ ($B_4[f] = 1$).
   - Case 3: $f(x_1, x_2) = \cos(8\pi x_1)\cos(8\pi x_2)$ at $P = 4$ ($B_4^{(2)}[f] = 1$).

## Main declarations

* `exactIntegral2D`, `periodicTrapezoidal2D`, `quadratureBias2D`: 2D unit-square quadrature
  and bias operators.
* `complexResonance2D`, `realResonance2D`, `complexResonance2D_eq_mul`, `realResonance2D_int`,
  `realResonance2D_eq_zero_of_left_int_div`, `realResonance2D_eq_zero_of_right_int_div`: 2D
  resonance filter factorisation and landscape properties.
* `HasAbsConvFourierSeries2D`, `quadratureBias2D_eq_tsum_complexResonance`,
  `quadratureBias2D_eq_tsum_aliasing`: 2D RBF bias formula and classical aliasing equivalence.
* `appendix_case1_bias`, `appendix_case2_hasAbsConvFourierSeries`, `appendix_case2_bias_eq_one`,
  `appendix_case3_bias2D_eq_one`: exact verification of Table 1 in Appendix A and non-vacuity
  witnesses for the 1D and 2D hypotheses.

## Source correspondence

* `main.tex` (`arXiv:2503.12117v3`, Section 5.6 & Appendix A):
  * `\label{eq:2d_resonance_factorisation}`: `complexResonance2D_eq_mul`.
  * `\label{eq:rbf_bias_2d}`: `quadratureBias2D_eq_tsum_complexResonance`.
  * `\label{eq:classical_alias_2d}`: `quadratureBias2D_eq_tsum_aliasing`.
  * `\label{tab:2d_validation_appendix}`: `appendix_case1_bias`, `appendix_case2_bias_eq_one`,
    `appendix_case3_bias2D_eq_one`.

## Formalization Notes

* In Section 5.6 (line 506 of `main.tex`), the 2D real resonance landscape is defined accurately as
  $\chi_P^{(2)}(y_1, y_2) = \mathrm{Re}[\tilde{\chi}_P(y_1)\tilde{\chi}_P(y_2)]$, whereas the
  caption of Figure 5 in Appendix A (line 620 of `main.tex`) writes
  $\chi_P^{(2)}(y_1, y_2) = \chi_P(y_1)\chi_P(y_2)$, omitting the imaginary-part product
  $-\mathrm{Im}(\tilde{\chi}_P(y_1))\mathrm{Im}(\tilde{\chi}_P(y_2))$
  (`realResonance2D_eq_sub_im` and `realResonance2D_ne_mul_witness`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset MeasureTheory Set
open scoped Real Topology Interval

namespace Papers.arxiv_2503_12117

/-! ### 1. Two-Dimensional Quadrature and Separable Resonance Filter (Section 5.6) -/

/-- Exact integral $I[f] = \int_0^1 \int_0^1 f(x_1, x_2)\,dx_2\,dx_1$ on $[0, 1]^2$. -/
def exactIntegral2D (f : ℝ × ℝ → ℂ) : ℂ :=
  ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, f (x₁, x₂)

/-- Definitional unfolding of `exactIntegral2D`. -/
theorem exactIntegral2D_def (f : ℝ × ℝ → ℂ) :
    exactIntegral2D f = ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, f (x₁, x₂) :=
  rfl

/-- The $P \times P$ tensor-product composite trapezoidal approximation
$I_P[f] = \frac{1}{P^2} \sum_{j_1=0}^{P-1} \sum_{j_2=0}^{P-1} f(j_1/P, j_2/P)$. -/
def periodicTrapezoidal2D (P : ℕ) (f : ℝ × ℝ → ℂ) : ℂ :=
  ((P : ℂ) ^ 2)⁻¹ *
    ∑ j₁ ∈ Finset.range P, ∑ j₂ ∈ Finset.range P, f ((j₁ : ℝ) / (P : ℝ), (j₂ : ℝ) / (P : ℝ))

/-- Definitional unfolding of `periodicTrapezoidal2D`. -/
theorem periodicTrapezoidal2D_def (P : ℕ) (f : ℝ × ℝ → ℂ) :
    periodicTrapezoidal2D P f =
      ((P : ℂ) ^ 2)⁻¹ *
        ∑ j₁ ∈ Finset.range P, ∑ j₂ ∈ Finset.range P, f ((j₁ : ℝ) / (P : ℝ), (j₂ : ℝ) / (P : ℝ)) :=
  rfl

/-- Two-dimensional quadrature bias $B_P[f] = I_P[f] - I[f]$. -/
def quadratureBias2D (P : ℕ) (f : ℝ × ℝ → ℂ) : ℂ :=
  periodicTrapezoidal2D P f - exactIntegral2D f

/-- Definitional unfolding of `quadratureBias2D`. -/
theorem quadratureBias2D_def (P : ℕ) (f : ℝ × ℝ → ℂ) :
    quadratureBias2D P f = periodicTrapezoidal2D P f - exactIntegral2D f :=
  rfl

/-- The 2D complex resonance function
$\tilde{\chi}_P^{(2)}(y_1, y_2) =
\frac{1}{P^2} \sum_{j_1, j_2=0}^{P-1} e^{2\pi i (y_1 j_1 + y_2 j_2)}$. -/
def complexResonance2D (P : ℕ) (y₁ y₂ : ℝ) : ℂ :=
  ((P : ℂ) ^ 2)⁻¹ *
    ∑ j₁ ∈ Finset.range P, ∑ j₂ ∈ Finset.range P,
      Complex.exp (2 * Real.pi * Complex.I * ((y₁ : ℂ) * (j₁ : ℂ) + (y₂ : ℂ) * (j₂ : ℂ)))

/-- Definitional unfolding of `complexResonance2D`. -/
theorem complexResonance2D_def (P : ℕ) (y₁ y₂ : ℝ) :
    complexResonance2D P y₁ y₂ =
      ((P : ℂ) ^ 2)⁻¹ *
        ∑ j₁ ∈ Finset.range P, ∑ j₂ ∈ Finset.range P,
          Complex.exp (2 * Real.pi * Complex.I * ((y₁ : ℂ) * (j₁ : ℂ) + (y₂ : ℂ) * (j₂ : ℂ))) :=
  rfl

/-- The 2D real resonance landscape
$\chi_P^{(2)}(y_1, y_2) = \mathrm{Re}[\tilde{\chi}_P^{(2)}(y_1, y_2)]$ (Section 5.6). -/
def realResonance2D (P : ℕ) (y₁ y₂ : ℝ) : ℝ :=
  (complexResonance2D P y₁ y₂).re

/-- Definitional unfolding of `realResonance2D`. -/
theorem realResonance2D_def (P : ℕ) (y₁ y₂ : ℝ) :
    realResonance2D P y₁ y₂ = (complexResonance2D P y₁ y₂).re :=
  rfl

/-- **Separable factorisation of the 2D resonance function:**
$\tilde{\chi}_P^{(2)}(y_1, y_2) = \tilde{\chi}_P(y_1) \tilde{\chi}_P(y_2)$. -/
theorem complexResonance2D_eq_mul (P : ℕ) (y₁ y₂ : ℝ) :
    complexResonance2D P y₁ y₂ = complexResonance P y₁ * complexResonance P y₂ := by
  rw [complexResonance2D_def, complexResonance_def, complexResonance_def]
  have hexp : ∀ j₁ j₂ : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((y₁ : ℂ) * (j₁ : ℂ) + (y₂ : ℂ) * (j₂ : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (y₁ : ℂ) * (j₁ : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (y₂ : ℂ) * (j₂ : ℂ)) := by
    intro j₁ j₂
    rw [← Complex.exp_add]
    congr 1
    ring
  simp_rw [hexp, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Expansion of the 2D real resonance function:
$\chi_P^{(2)}(y_1, y_2) = \chi_P(y_1)\chi_P(y_2) -
\mathrm{Im}(\tilde{\chi}_P(y_1))\mathrm{Im}(\tilde{\chi}_P(y_2))$. -/
theorem realResonance2D_eq_sub_im (P : ℕ) (y₁ y₂ : ℝ) :
    realResonance2D P y₁ y₂ =
      realResonance P y₁ * realResonance P y₂ -
        (complexResonance P y₁).im * (complexResonance P y₂).im := by
  rw [realResonance2D_def, complexResonance2D_eq_mul, Complex.mul_re, realResonance_def,
    realResonance_def]

/-- Concrete witness at $P = 3$, $(y_1, y_2) = (1/4, 1/4)$ showing that
$\chi_P^{(2)}(y_1, y_2) = \mathrm{Re}[\tilde{\chi}_P(y_1)\tilde{\chi}_P(y_2)]$ differs from
$\chi_P(y_1)\chi_P(y_2)$ when both imaginary parts are non-zero (clarifying Figure 5's caption). -/
theorem realResonance2D_ne_mul_witness :
    realResonance2D 3 (1 / 4 : ℝ) (1 / 4 : ℝ) ≠
      realResonance 3 (1 / 4 : ℝ) * realResonance 3 (1 / 4 : ℝ) := by
  rw [realResonance2D_eq_sub_im]
  have him : (complexResonance 3 (1 / 4 : ℝ)).im = 1 / 3 := by
    rw [complexResonance_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_add]
    have h0 : (2 : ℂ) * Real.pi * Complex.I * (1 / 4 : ℝ) * (0 : ℂ) = 0 := by ring
    have h1 : (2 : ℂ) * Real.pi * Complex.I * (1 / 4 : ℝ) * (1 : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : (2 : ℂ) * Real.pi * Complex.I * (1 / 4 : ℝ) * (2 : ℂ) =
        ((Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h0, h1, h2, Complex.exp_zero, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi]
    norm_num [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]
  rw [him]
  intro h
  linarith

/-- Integer peaks of the 2D real resonance landscape: $\chi_P^{(2)}(l_1, l_2) = 1$ for
$(l_1, l_2) \in \mathbb{Z}^2$ and $P \ge 1$ (Section 5.6). -/
@[simp]
theorem realResonance2D_int {P : ℕ} (hP : 0 < P) (l₁ l₂ : ℤ) :
    realResonance2D P (l₁ : ℝ) (l₂ : ℝ) = 1 := by
  rw [realResonance2D_def, complexResonance2D_eq_mul, complexResonance_int hP l₁,
    complexResonance_int hP l₂, mul_one, Complex.one_re]

/-- Vertical cancellation lines $\chi_P^{(2)}(n/P, y_2) = 0$ when $P \nmid n$ (Section 5.6). -/
theorem realResonance2D_eq_zero_of_left_int_div {P : ℕ} (hP : 0 < P) {n : ℤ}
    (hn : ¬ ((P : ℤ) ∣ n)) (y₂ : ℝ) :
    realResonance2D P ((n : ℝ) / (P : ℝ)) y₂ = 0 := by
  rw [realResonance2D_def, complexResonance2D_eq_mul, complexResonance_int_div_eq_zero hP hn,
    zero_mul, Complex.zero_re]

/-- Horizontal cancellation lines $\chi_P^{(2)}(y_1, n/P) = 0$ when $P \nmid n$ (Section 5.6). -/
theorem realResonance2D_eq_zero_of_right_int_div {P : ℕ} (hP : 0 < P) (y₁ : ℝ) {n : ℤ}
    (hn : ¬ ((P : ℤ) ∣ n)) :
    realResonance2D P y₁ ((n : ℝ) / (P : ℝ)) = 0 := by
  rw [realResonance2D_def, complexResonance2D_eq_mul, complexResonance_int_div_eq_zero hP hn,
    mul_zero, Complex.zero_re]

/-! ### 2. 2D General RBF Bias Formula and Classical Aliasing Equivalence (Section 5.6) -/

/-- The 2D complex Fourier mode $(x_1, x_2) \mapsto e^{2\pi i (k_1 x_1 + k_2 x_2)}$. -/
def fourierBasisMode2D (k : ℤ × ℤ) (x : ℝ × ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * (x.1 : ℂ) + (k.2 : ℂ) * (x.2 : ℂ)))

/-- Product decomposition
`fourierBasisMode2D (k₁, k₂) (x₁, x₂) = fourierBasisMode k₁ x₁ * fourierBasisMode k₂ x₂`. -/
theorem fourierBasisMode2D_eq_mul (k : ℤ × ℤ) (x : ℝ × ℝ) :
    fourierBasisMode2D k x = fourierBasisMode k.1 x.1 * fourierBasisMode k.2 x.2 := by
  rw [fourierBasisMode2D, fourierBasisMode_def, fourierBasisMode_def, ← Complex.exp_add]
  congr 1
  ring

@[simp]
theorem norm_fourierBasisMode2D (k : ℤ × ℤ) (x : ℝ × ℝ) : ‖fourierBasisMode2D k x‖ = 1 := by
  rw [fourierBasisMode2D_eq_mul, norm_mul, norm_fourierBasisMode, norm_fourierBasisMode, mul_one]

/-- A bivariate function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$ represented by an
absolutely convergent 2D Fourier series with coefficients
$c : \mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$ (Section 5.6). -/
def HasAbsConvFourierSeries2D (f : ℝ × ℝ → ℂ) (c : ℤ × ℤ → ℂ) : Prop :=
  Summable c ∧ ∀ x : ℝ × ℝ, HasSum (fun k : ℤ × ℤ ↦ c k * fourierBasisMode2D k x) (f x)

/-- Exact unit-square integral of a single 2D Fourier mode:
$\int_0^1 \int_0^1 e^{2\pi i (k_1 x_1 + k_2 x_2)}\,dx_2\,dx_1 = \delta_{\mathbf{k}, (0,0)}$. -/
theorem exactIntegral2D_fourierBasisMode2D (k : ℤ × ℤ) :
    exactIntegral2D (fourierBasisMode2D k) = if k = (0, 0) then 1 else 0 := by
  rw [exactIntegral2D_def]
  simp_rw [fourierBasisMode2D_eq_mul, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const, ← exactIntegral_def, ← exactIntegral_def,
    exactIntegral_fourierBasisMode k.1, exactIntegral_fourierBasisMode k.2]
  rcases k with ⟨k₁, k₂⟩
  by_cases hk1 : k₁ = 0 <;> by_cases hk2 : k₂ = 0 <;> simp [hk1, hk2]

/-- For an absolutely convergent 2D Fourier series, $I[f] = c_{(0, 0)}$ (Section 5.6). -/
theorem exactIntegral2D_eq_coeff_zero {f : ℝ × ℝ → ℂ} {c : ℤ × ℤ → ℂ}
    (hf : HasAbsConvFourierSeries2D f c) :
    exactIntegral2D f = c (0, 0) := by
  rcases hf with ⟨hc_sum, hf_sum⟩
  rw [exactIntegral2D_def]
  have hinner : ∀ x₁ : ℝ,
      (∫ x₂ in (0 : ℝ)..1, f (x₁, x₂)) =
        ∑' k : ℤ × ℤ, c k * fourierBasisMode k.1 x₁ * exactIntegral (fourierBasisMode k.2) := by
    intro x₁
    rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hfn : (fun x₂ : ℝ ↦ f (x₁, x₂)) =
        fun x₂ : ℝ ↦ ∑' k : ℤ × ℤ, c k * fourierBasisMode2D k (x₁, x₂) :=
      funext fun x₂ ↦ (hf_sum (x₁, x₂)).tsum_eq.symm
    rw [hfn, ← integral_tsum_of_summable_integral_norm]
    · refine tsum_congr fun k ↦ ?_
      simp_rw [fourierBasisMode2D_eq_mul]
      have hmul : ∀ x₂ : ℝ, c k * (fourierBasisMode k.1 x₁ * fourierBasisMode k.2 x₂) =
          (c k * fourierBasisMode k.1 x₁) * fourierBasisMode k.2 x₂ := fun _ ↦ by ring
      simp_rw [hmul, integral_const_mul,
        ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), ← exactIntegral_def]
    · intro k
      have hcont : Continuous (fun x₂ : ℝ ↦ c k * fourierBasisMode2D k (x₁, x₂)) := by
        unfold fourierBasisMode2D
        fun_prop
      exact hcont.integrableOn_Ioc
    · have hnorm_int : ∀ k : ℤ × ℤ,
          (∫ x₂ in Ioc (0 : ℝ) 1, ‖c k * fourierBasisMode2D k (x₁, x₂)‖) = ‖c k‖ := by
        intro k
        simp
      simp_rw [hnorm_int]
      exact hc_sum.norm
  simp_rw [hinner]
  rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ← integral_tsum_of_summable_integral_norm]
  · have hterm : ∀ k : ℤ × ℤ,
        (∫ x₁ in Ioc (0 : ℝ) 1,
          c k * fourierBasisMode k.1 x₁ * exactIntegral (fourierBasisMode k.2)) =
          if k = (0, 0) then c (0, 0) else 0 := by
      intro k
      have hmul : ∀ x₁ : ℝ, c k * fourierBasisMode k.1 x₁ * exactIntegral (fourierBasisMode k.2) =
          (c k * exactIntegral (fourierBasisMode k.2)) * fourierBasisMode k.1 x₁ := fun _ ↦ by ring
      simp_rw [hmul, integral_const_mul,
        ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        ← exactIntegral_def, exactIntegral_fourierBasisMode]
      rcases k with ⟨k₁, k₂⟩
      by_cases hk1 : k₁ = 0 <;> by_cases hk2 : k₂ = 0 <;> simp [hk1, hk2]
    simp_rw [hterm]
    rw [tsum_eq_single ((0 : ℤ), (0 : ℤ))]
    · simp
    · intro k hk
      simp [hk]
  · intro k
    have hcont : Continuous (fun x₁ : ℝ ↦
        c k * fourierBasisMode k.1 x₁ * exactIntegral (fourierBasisMode k.2)) := by
      simp_rw [fourierBasisMode_def]
      fun_prop
    exact hcont.integrableOn_Ioc
  · refine Summable.of_norm_bounded (g := fun k : ℤ × ℤ ↦ ‖c k‖) hc_sum.norm fun k ↦ ?_
    have hnorm_int :
        (∫ x₁ in Ioc (0 : ℝ) 1,
          ‖c k * fourierBasisMode k.1 x₁ * exactIntegral (fourierBasisMode k.2)‖) =
          ‖c k‖ * ‖exactIntegral (fourierBasisMode k.2)‖ := by
      simp
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_int]
    rw [exactIntegral_fourierBasisMode]
    split_ifs <;> simp

/-- **2D General RBF Bias Formula:**
For a bivariate $1$-periodic function with absolutely convergent Fourier series and $P \ge 2$,
$B_P^{(2)}[f] = \sum_{\mathbf{k} \in \mathbb{Z}^2 \setminus \{\mathbf{0}\}} c_{\mathbf{k}}
\tilde{\chi}_P(k_1 / P) \tilde{\chi}_P(k_2 / P)$. -/
theorem quadratureBias2D_eq_tsum_complexResonance {f : ℝ × ℝ → ℂ} {c : ℤ × ℤ → ℂ}
    (hf : HasAbsConvFourierSeries2D f c) {P : ℕ} (hP : 2 ≤ P) :
    quadratureBias2D P f =
      ∑' k : {k : ℤ × ℤ // k ≠ (0, 0)},
        c k.1 * (complexResonance P ((k.1.1 : ℝ) / (P : ℝ)) *
          complexResonance P ((k.1.2 : ℝ) / (P : ℝ))) := by
  have hP0 : 0 < P := lt_of_lt_of_le Nat.zero_lt_two hP
  have hIp : periodicTrapezoidal2D P f =
      ∑' k : ℤ × ℤ, c k * (complexResonance P ((k.1 : ℝ) / (P : ℝ)) *
        complexResonance P ((k.2 : ℝ) / (P : ℝ))) := by
    rw [periodicTrapezoidal2D_def]
    have hsum_pair : ∀ j₁ ∈ Finset.range P, ∀ j₂ ∈ Finset.range P,
        HasSum
          (fun k : ℤ × ℤ ↦ c k * fourierBasisMode2D k ((j₁ : ℝ) / (P : ℝ), (j₂ : ℝ) / (P : ℝ)))
          (f ((j₁ : ℝ) / (P : ℝ), (j₂ : ℝ) / (P : ℝ))) :=
      fun j₁ _ j₂ _ ↦ hf.2 _
    have hfin := hasSum_sum fun j₁ (hj₁ : j₁ ∈ Finset.range P) ↦ hasSum_sum (hsum_pair j₁ hj₁)
    have hscaled := hfin.mul_left (((P : ℂ) ^ 2)⁻¹)
    rw [← hscaled.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [← complexResonance2D_eq_mul, complexResonance2D_def]
    have hterm : ∀ j₁ ∈ Finset.range P, ∀ j₂ ∈ Finset.range P,
        fourierBasisMode2D k ((j₁ : ℝ) / (P : ℝ), (j₂ : ℝ) / (P : ℝ)) =
          Complex.exp (2 * Real.pi * Complex.I *
            ((((k.1 : ℝ) / (P : ℝ) : ℝ) : ℂ) * (j₁ : ℂ) +
              (((k.2 : ℝ) / (P : ℝ) : ℝ) : ℂ) * (j₂ : ℂ))) := by
      intro j₁ _ j₂ _
      rw [fourierBasisMode2D]
      congr 1
      push_cast
      ring
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j₁ hj₁ ↦ Finset.sum_congr rfl fun j₂ hj₂ ↦ hterm j₁ hj₁ j₂ hj₂]
    ring
  have hsummable : Summable (fun k : ℤ × ℤ ↦
      c k * (complexResonance P ((k.1 : ℝ) / (P : ℝ)) *
        complexResonance P ((k.2 : ℝ) / (P : ℝ)))) := by
    refine Summable.of_norm_bounded (g := fun k : ℤ × ℤ ↦ ‖c k‖) hf.1.norm fun k ↦ ?_
    rw [norm_mul, norm_mul]
    have h1 := norm_complexResonance_le_one hP0 ((k.1 : ℝ) / (P : ℝ))
    have h2 := norm_complexResonance_le_one hP0 ((k.2 : ℝ) / (P : ℝ))
    have hprod : ‖complexResonance P ((k.1 : ℝ) / (P : ℝ))‖ *
        ‖complexResonance P ((k.2 : ℝ) / (P : ℝ))‖ ≤ 1 := by
      nlinarith [norm_nonneg (complexResonance P ((k.1 : ℝ) / (P : ℝ))),
        norm_nonneg (complexResonance P ((k.2 : ℝ) / (P : ℝ)))]
    exact mul_le_of_le_one_right (norm_nonneg _) hprod
  rw [quadratureBias2D_def, hIp, exactIntegral2D_eq_coeff_zero hf,
    ← hsummable.tsum_subtype_add_tsum_subtype_compl {(0, 0)}]
  have hzero : (∑' k : ({(0, 0)} : Set (ℤ × ℤ)),
      c k.1 * (complexResonance P ((k.1.1 : ℝ) / (P : ℝ)) *
        complexResonance P ((k.1.2 : ℝ) / (P : ℝ)))) = c (0, 0) := by
    rw [tsum_fintype, Fintype.sum_unique]
    simp [complexResonance_zero hP0]
  rw [hzero]
  have hcompl : (({(0, 0)} : Set (ℤ × ℤ))ᶜ) = {k : ℤ × ℤ | k ≠ (0, 0)} := by
    ext k
    simp
  rw [hcompl, add_sub_cancel_left]
  rfl

/-- **Equivalence to the 2D classical aliasing formula:**
$B_P^{(2)}[f] = \sum_{\mathbf{l} \in \mathbb{Z}^2 \setminus \{\mathbf{0}\}} c_{(l_1 P, l_2 P)}$
for $P \ge 2$. -/
theorem quadratureBias2D_eq_tsum_aliasing {f : ℝ × ℝ → ℂ} {c : ℤ × ℤ → ℂ}
    (hf : HasAbsConvFourierSeries2D f c) {P : ℕ} (hP : 2 ≤ P) :
    quadratureBias2D P f =
      ∑' l : {l : ℤ × ℤ // l ≠ (0, 0)}, c (l.1.1 * (P : ℤ), l.1.2 * (P : ℤ)) := by
  have hP0 : 0 < P := lt_of_lt_of_le Nat.zero_lt_two hP
  have hP_ne : (P : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hP0.ne'
  rw [quadratureBias2D_eq_tsum_complexResonance hf hP]
  have hsum_full : Summable (fun k : ℤ × ℤ ↦
      c k * (complexResonance P ((k.1 : ℝ) / (P : ℝ)) *
        complexResonance P ((k.2 : ℝ) / (P : ℝ)))) := by
    refine Summable.of_norm_bounded (g := fun k : ℤ × ℤ ↦ ‖c k‖) hf.1.norm fun k ↦ ?_
    rw [norm_mul, norm_mul]
    have h1 := norm_complexResonance_le_one hP0 ((k.1 : ℝ) / (P : ℝ))
    have h2 := norm_complexResonance_le_one hP0 ((k.2 : ℝ) / (P : ℝ))
    have hprod : ‖complexResonance P ((k.1 : ℝ) / (P : ℝ))‖ *
        ‖complexResonance P ((k.2 : ℝ) / (P : ℝ))‖ ≤ 1 := by
      nlinarith [norm_nonneg (complexResonance P ((k.1 : ℝ) / (P : ℝ))),
        norm_nonneg (complexResonance P ((k.2 : ℝ) / (P : ℝ)))]
    exact mul_le_of_le_one_right (norm_nonneg _) hprod
  have hsummable : Summable (fun k : {k : ℤ × ℤ // k ≠ (0, 0)} ↦
      c k.1 * (complexResonance P ((k.1.1 : ℝ) / (P : ℝ)) *
        complexResonance P ((k.1.2 : ℝ) / (P : ℝ)))) :=
    hsum_full.subtype _
  let s : Set {k : ℤ × ℤ // k ≠ (0, 0)} := {k | (P : ℤ) ∣ k.1.1 ∧ (P : ℤ) ∣ k.1.2}
  rw [← hsummable.tsum_subtype_add_tsum_subtype_compl s]
  have hoff : (∑' k : (sᶜ : Set {k : ℤ × ℤ // k ≠ (0, 0)}),
      c k.1.1 * (complexResonance P ((k.1.1.1 : ℝ) / (P : ℝ)) *
        complexResonance P ((k.1.1.2 : ℝ) / (P : ℝ)))) = 0 := by
    have hfun : (fun k : (sᶜ : Set {k : ℤ × ℤ // k ≠ (0, 0)}) ↦
        c k.1.1 * (complexResonance P ((k.1.1.1 : ℝ) / (P : ℝ)) *
          complexResonance P ((k.1.1.2 : ℝ) / (P : ℝ)))) = fun _ ↦ 0 := by
      ext k
      have hnot : ¬ ((P : ℤ) ∣ k.1.1.1 ∧ (P : ℤ) ∣ k.1.1.2) := k.2
      rw [not_and_or] at hnot
      rcases hnot with h1 | h2
      · rw [complexResonance_int_div_eq_zero hP0 h1, zero_mul, mul_zero]
      · rw [complexResonance_int_div_eq_zero hP0 h2, mul_zero, mul_zero]
    rw [hfun, tsum_zero]
  rw [hoff, add_zero]
  let e : {l : ℤ × ℤ // l ≠ (0, 0)} ≃ s :=
    { toFun := fun l ↦
        ⟨⟨(l.1.1 * (P : ℤ), l.1.2 * (P : ℤ)), by
          intro h0
          rcases Prod.mk.inj h0 with ⟨h1, h2⟩
          exact l.2 (Prod.ext (mul_eq_zero.mp h1 |>.resolve_right hP_ne)
            (mul_eq_zero.mp h2 |>.resolve_right hP_ne))⟩,
          ⟨dvd_mul_left (P : ℤ) l.1.1, dvd_mul_left (P : ℤ) l.1.2⟩⟩
      invFun := fun k ↦
        ⟨(k.1.1.1 / (P : ℤ), k.1.1.2 / (P : ℤ)), by
          intro h0
          rcases k.2 with ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
          rcases Prod.mk.inj h0 with ⟨h1, h2⟩
          rw [hm₁, Int.mul_ediv_cancel_left m₁ hP_ne] at h1
          rw [hm₂, Int.mul_ediv_cancel_left m₂ hP_ne] at h2
          subst h1 h2
          simp only [mul_zero] at hm₁ hm₂
          exact k.1.2 (Prod.ext hm₁ hm₂)⟩
      left_inv := fun l ↦ by
        ext <;> exact Int.mul_ediv_cancel _ hP_ne
      right_inv := fun k ↦ by
        ext
        · dsimp only
          rcases k.2.1 with ⟨m₁, hm₁⟩
          rw [hm₁, Int.mul_ediv_cancel_left m₁ hP_ne, mul_comm]
        · dsimp only
          rcases k.2.2 with ⟨m₂, hm₂⟩
          rw [hm₂, Int.mul_ediv_cancel_left m₂ hP_ne, mul_comm] }
  rw [← e.tsum_eq]
  refine tsum_congr fun l ↦ ?_
  dsimp [e]
  rw [complexResonance_int_div_eq_ite hP0 (l.1.1 * (P : ℤ)),
    complexResonance_int_div_eq_ite hP0 (l.1.2 * (P : ℤ))]
  simp [dvd_mul_left]

/-! ### 3. Appendix A Benchmarks & Intended-Domain Non-Vacuity Witnesses -/

/-- **Appendix A, Table 1, Case 1:**
For $f(x) = \sin^2(2\pi (23/10) x)$ and $P = 20$ ($m = 23/5$, $m/P = 23/100$),
$B_{20}[f] = -\frac{1}{2}\chi_{20}(23/100) + C(23/5)$. -/
theorem appendix_case1_bias :
    quadratureBiasReal 20 (sinSqPrototype (23 / 10 : ℝ)) =
      -(1 / 2) * realResonance 20 (23 / 100 : ℝ) + continuousCorrection (23 / 5 : ℝ) := by
  have h := quadratureBiasReal_sinSqPrototype (by norm_num : (0 : ℝ) < 23 / 10)
    (by decide : 2 ≤ 20)
  norm_num at h ⊢
  exact h

/-- Fourier coefficient sequence $c_4 = c_{-4} = 1/2$ ($0$ otherwise) for Case 2 of Appendix A,
$f(x) = \cos(8\pi x)$. -/
def appendixCase2Coeffs (k : ℤ) : ℂ :=
  if k = 4 ∨ k = -4 then 1 / 2 else 0

/-- Intended-domain witness: $f(x) = \cos(8\pi x)$ has an absolutely convergent Fourier series
with coefficients `appendixCase2Coeffs`. -/
theorem appendix_case2_hasAbsConvFourierSeries :
    HasAbsConvFourierSeries (fun x : ℝ ↦ (Real.cos (8 * Real.pi * x) : ℂ)) appendixCase2Coeffs := by
  refine ⟨summable_of_ne_finset_zero (s := {4, -4}) fun k hk ↦ ?_, fun x ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [appendixCase2Coeffs, hk.1, hk.2]
  · have hsum_fin :
        HasSum (fun k : ℤ ↦ appendixCase2Coeffs k * fourierBasisMode k x)
          (∑ k ∈ ({4, -4} : Finset ℤ), appendixCase2Coeffs k * fourierBasisMode k x) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [appendixCase2Coeffs, hk.1, hk.2]
    convert hsum_fin using 1
    have hne : (4 : ℤ) ≠ -4 := by decide
    rw [Finset.sum_pair hne]
    simp only [appendixCase2Coeffs, true_or, or_true, ↓reduceIte, fourierBasisMode_def]
    have hpos : (2 : ℂ) * Real.pi * Complex.I * (4 : ℤ) * (x : ℂ) =
        ((8 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hneg : (2 : ℂ) * Real.pi * Complex.I * (-4 : ℤ) * (x : ℂ) =
        ((-(8 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hpos, hneg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring

/-- **Appendix A, Table 1, Case 2:**
For $f(x) = \cos(8\pi x)$ and $P = 4$, $B_4[f] = 1$. -/
theorem appendix_case2_bias_eq_one :
    quadratureBias 4 (fun x : ℝ ↦ (Real.cos (8 * Real.pi * x) : ℂ)) = 1 := by
  rw [quadratureBias_eq_tsum_aliasing appendix_case2_hasAbsConvFourierSeries (by decide : 2 ≤ 4)]
  simp only [Nat.cast_ofNat]
  have hfin : ∀ l : {l : ℤ // l ≠ 0}, l ∉ ({⟨1, by decide⟩, ⟨-1, by decide⟩} :
      Finset {l : ℤ // l ≠ 0}) → appendixCase2Coeffs (l.1 * 4) = 0 := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, not_or] at hl
    simp only [appendixCase2Coeffs, ite_eq_right_iff]
    rintro (h4 | hm4) <;> omega
  rw [tsum_eq_sum hfin]
  have hne : (⟨1, by decide⟩ : {l : ℤ // l ≠ 0}) ≠ ⟨-1, by decide⟩ := by
    intro h
    have hv : (1 : ℤ) = -1 := congrArg Subtype.val h
    omega
  rw [Finset.sum_pair hne]
  simp [appendixCase2Coeffs]
  norm_num

/-- **Appendix A, Table 1, Case 3:**
For $f(x_1, x_2) = \cos(8\pi x_1)\cos(8\pi x_2)$ and $P = 4$, $B_4^{(2)}[f] = 1$. -/
theorem appendix_case3_bias2D_eq_one :
    quadratureBias2D 4
      (fun x : ℝ × ℝ ↦
        ((Real.cos (8 * Real.pi * x.1) * Real.cos (8 * Real.pi * x.2) : ℝ) : ℂ)) = 1 := by
  have hfactor_Ip :
      periodicTrapezoidal2D 4
        (fun x : ℝ × ℝ ↦
          ((Real.cos (8 * Real.pi * x.1) * Real.cos (8 * Real.pi * x.2) : ℝ) : ℂ)) =
      periodicTrapezoidal 4 (fun x : ℝ ↦ (Real.cos (8 * Real.pi * x) : ℂ)) *
        periodicTrapezoidal 4 (fun x : ℝ ↦ (Real.cos (8 * Real.pi * x) : ℂ)) := by
    rw [periodicTrapezoidal2D_def, periodicTrapezoidal_def]
    simp_rw [Complex.ofReal_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hfactor_I :
      exactIntegral2D
        (fun x : ℝ × ℝ ↦
          ((Real.cos (8 * Real.pi * x.1) * Real.cos (8 * Real.pi * x.2) : ℝ) : ℂ)) =
      exactIntegral (fun x : ℝ ↦ (Real.cos (8 * Real.pi * x) : ℂ)) *
        exactIntegral (fun x : ℝ ↦ (Real.cos (8 * Real.pi * x) : ℂ)) := by
    rw [exactIntegral2D_def, exactIntegral_def]
    simp_rw [Complex.ofReal_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const]
  have hI0 : exactIntegral (fun x : ℝ ↦ (Real.cos (8 * Real.pi * x) : ℂ)) = 0 := by
    rw [exactIntegral_eq_coeff_zero appendix_case2_hasAbsConvFourierSeries]
    simp [appendixCase2Coeffs]
  have hIp1 : periodicTrapezoidal 4 (fun x : ℝ ↦ (Real.cos (8 * Real.pi * x) : ℂ)) = 1 := by
    have hb := appendix_case2_bias_eq_one
    rw [quadratureBias_def, hI0, sub_zero] at hb
    exact hb
  rw [quadratureBias2D_def, hfactor_Ip, hfactor_I, hIp1, hI0]
  norm_num

end Papers.arxiv_2503_12117

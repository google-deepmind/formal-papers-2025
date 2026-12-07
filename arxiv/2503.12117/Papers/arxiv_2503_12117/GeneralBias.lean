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

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2503_12117.PrototypeBias

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General RBF Bias Formula, Equivalence to Classical Aliasing, and Convergence Rates

This module formalizes Sections 2 and 5.1–5.5 of William Cook, *The Resonance Bias Framework:
Resonance, Structure, and Arithmetic in Quadrature Error* (`arXiv:2503.12117v3`):

1. **Absolutely convergent $1$-periodic Fourier series** (`HasAbsConvFourierSeries`,
   Section 5.1): $f(x) = \sum_{k \in \mathbb{Z}} c_k e^{2\pi i k x}$ with
   $\sum_{k \in \mathbb{Z}} |c_k| < \infty$, bridge from Mathlib's `UnitAddCircle` `fourierCoeff`
   via `hasSum_fourier_series_of_summable`, and integral extraction $I[f] = c_0$ and
   $c_k = \int_0^1 f(x) e^{-2\pi i k x}\,dx$.
2. **General RBF Bias Formula** (Theorem 5.1):
   spectral filtering representation $I_P[f] = \sum_{k \in \mathbb{Z}} c_k \tilde{\chi}_P(k/P)$ and
   $B_P[f] = \sum_{k \in \mathbb{Z} \setminus \{0\}} c_k \tilde{\chi}_P(k/P)$.
3. **Equivalence to the classical aliasing formula** (Section 5.3):
   $B_P[f] = \sum_{l \in \mathbb{Z} \setminus \{0\}} c_{lP}$, together with Hermitian symmetry
   $c_{-k} = \overline{c_k}$ and real-part reduction
   $B_P[f] = \sum_{l=1}^\infty 2 \mathrm{Re}(c_{lP})$ for real-valued $f$ (Section 5.4).
4. **Algebraic and exponential error bounds** (Section 5.5):
   $|B_P[f]| \le 2 C \zeta(s+1) P^{-(s+1)}$ when $|c_k| \le C |k|^{-(s+1)}$ ($s \ge 1$), and
   $|B_P[f]| \le 2 C \frac{e^{-\gamma P}}{1 - e^{-\gamma P}}$ when $|c_k| \le C e^{-\gamma |k|}$
   ($\gamma > 0$).

## Main declarations

* `fourierBasisMode`, `HasAbsConvFourierSeries`, `hasAbsConvFourierSeries_of_unitAddCircle`:
  Fourier modes and absolutely convergent periodic Fourier series.
* `exactIntegral_eq_coeff_zero`, `fourierCoeff_eq_coeff`: exact integral and Fourier coefficient
  identities.
* `periodicTrapezoidal_eq_tsum_complexResonance`, `quadratureBias_eq_tsum_complexResonance`:
  General RBF Bias Formula (Theorem 5.1).
* `quadratureBias_eq_tsum_aliasing`, `quadratureBias_unitAddCircle_eq_tsum_aliasing`:
  equivalence to the classical aliasing sum.
* `coeff_neg_eq_conj_of_realValued`, `quadratureBias_eq_tsum_two_mul_re_of_realValued`:
  Hermitian symmetry and real-valued bias formula.
* `norm_quadratureBias_le_zeta`, `norm_quadratureBias_le_exp`: algebraic and exponential
  convergence bounds.

## Source correspondence

* `main.tex` (`arXiv:2503.12117v3`, Sections 2 and 5.1–5.5):
  * `\label{eq:classical_error}`: `quadratureBias_eq_tsum_aliasing`.
  * `\label{eq:Ip_filtered_spectrum}`: `periodicTrapezoidal_eq_tsum_complexResonance`.
  * `\label{thm:rbf_bias_general}`, `\label{eq:rbf_bias_general}`:
    `quadratureBias_eq_tsum_complexResonance`.
  * `\label{eq:bias_classical_recovered}`: `quadratureBias_eq_tsum_aliasing`.
  * Section 5.4: `coeff_neg_eq_conj_of_realValued`,
    `quadratureBias_eq_tsum_two_mul_re_of_realValued`.
  * Section 5.5: `norm_quadratureBias_le_zeta`, `norm_quadratureBias_le_exp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset MeasureTheory Set
open scoped Real Topology Interval

namespace Papers.arxiv_2503_12117

/-! ### 1. Absolutely Convergent Fourier Series and Integral Orthogonality (Section 5.1) -/

/-- The $k$-th complex Fourier basis mode $x \mapsto e^{2\pi i k x}$ on $\mathbb{R}$. -/
def fourierBasisMode (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))

/-- Definitional unfolding of `fourierBasisMode`. -/
theorem fourierBasisMode_def (k : ℤ) (x : ℝ) :
    fourierBasisMode k x = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) :=
  rfl

@[simp]
theorem norm_fourierBasisMode (k : ℤ) (x : ℝ) : ‖fourierBasisMode k x‖ = 1 := by
  rw [fourierBasisMode_def]
  have harg : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) =
      ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

@[simp]
theorem fourierBasisMode_zero (x : ℝ) : fourierBasisMode 0 x = 1 := by
  simp [fourierBasisMode]

/-- A function $f : \mathbb{R} \to \mathbb{C}$ is represented by an absolutely convergent Fourier
series with coefficients $c : \mathbb{Z} \to \mathbb{C}$ (`Section 5.1`). -/
def HasAbsConvFourierSeries (f : ℝ → ℂ) (c : ℤ → ℂ) : Prop :=
  Summable c ∧ ∀ x : ℝ, HasSum (fun k : ℤ ↦ c k * fourierBasisMode k x) (f x)

/-- Any continuous function `g : C(UnitAddCircle, ℂ)` with summable `fourierCoeff g` lifts to an
absolutely convergent Fourier series on $\mathbb{R}$ via Mathlib's
`hasSum_fourier_series_of_summable`. -/
theorem hasAbsConvFourierSeries_of_unitAddCircle (g : C(UnitAddCircle, ℂ))
    (hc : Summable (fourierCoeff g)) :
    HasAbsConvFourierSeries (fun x : ℝ ↦ g (x : UnitAddCircle)) (fourierCoeff g) := by
  refine ⟨hc, fun x ↦ ?_⟩
  have hsum := hasSum_fourier_series_of_summable hc
  have heval := (ContinuousMap.evalCLM ℂ (x : UnitAddCircle)).hasSum hsum
  refine heval.congr_fun fun k ↦ ?_
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    fourier_coe_apply, Complex.ofReal_one, fourierBasisMode_def]
  simp

/-- Exact integral of a single Fourier mode on $[0, 1]$:
$\int_0^1 e^{2\pi i k x}\,dx = \delta_{k,0}$. -/
theorem exactIntegral_fourierBasisMode (k : ℤ) :
    exactIntegral (fourierBasisMode k) = if k = 0 then 1 else 0 := by
  rw [exactIntegral_def]
  split_ifs with hk
  · subst hk
    simp [fourierBasisMode_zero]
  · have hpi : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have hderiv : ∀ x ∈ ([[(0 : ℝ), 1]] : Set ℝ),
        HasDerivAt (fun t : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) /
            (2 * Real.pi * Complex.I * (k : ℂ)))
          (fourierBasisMode k x) x := by
      intro x _
      have harg : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))
          (2 * Real.pi * Complex.I * (k : ℂ)) x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
          (2 * Real.pi * Complex.I * (k : ℂ)))
      have hexp := (Complex.hasDerivAt_exp _).comp x harg
      convert hexp.div_const (2 * Real.pi * Complex.I * (k : ℂ)) using 1
      · rfl
      · rw [fourierBasisMode_def, mul_div_cancel_right₀ _ hpi]
    have hcont : Continuous (fourierBasisMode k) := by
      unfold fourierBasisMode
      fun_prop
    have hint : IntervalIntegrable (fourierBasisMode k) volume 0 1 :=
      hcont.intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (1 : ℂ)) = 1 := by
      have h1 : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (1 : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [h1, Complex.exp_int_mul_two_pi_mul_I]
    simp only [Complex.ofReal_one, Complex.ofReal_zero]
    rw [hexp1, mul_zero, Complex.exp_zero, sub_self]

/-- For an absolutely convergent Fourier series $f(x) = \sum_{k \in \mathbb{Z}} c_k e^{2\pi i k x}$,
the exact integral over $[0, 1]$ is the zeroth Fourier coefficient: $I[f] = c_0$ (Section 5.1). -/
theorem exactIntegral_eq_coeff_zero {f : ℝ → ℂ} {c : ℤ → ℂ}
    (hf : HasAbsConvFourierSeries f c) :
    exactIntegral f = c 0 := by
  rcases hf with ⟨hc_sum, hf_sum⟩
  rw [exactIntegral_def, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hfn : f = fun x : ℝ ↦ ∑' k : ℤ, c k * fourierBasisMode k x :=
    funext fun x ↦ (hf_sum x).tsum_eq.symm
  rw [hfn]
  dsimp only
  rw [← integral_tsum_of_summable_integral_norm]
  · have hterm : ∀ k : ℤ,
        ∫ x in Ioc (0 : ℝ) 1, c k * fourierBasisMode k x = if k = 0 then c 0 else 0 := by
      intro k
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        ← exactIntegral_def, exactIntegral_fourierBasisMode]
      split_ifs with hk <;> simp [hk]
    simp_rw [hterm]
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro k hk
      simp [hk]
  · intro k
    have hcont : Continuous (fun x : ℝ ↦ c k * fourierBasisMode k x) := by
      unfold fourierBasisMode
      fun_prop
    exact hcont.integrableOn_Ioc
  · have hnorm_int : ∀ k : ℤ,
        (∫ x in Ioc (0 : ℝ) 1, ‖c k * fourierBasisMode k x‖) = ‖c k‖ := by
      intro k
      simp
    simp_rw [hnorm_int]
    exact hc_sum.norm

/-- Fourier coefficient extraction $c_n = \int_0^1 f(x) e^{-2\pi i n x}\,dx$ for an absolutely
convergent Fourier series (Section 5.1). -/
theorem fourierCoeff_eq_coeff {f : ℝ → ℂ} {c : ℤ → ℂ}
    (hf : HasAbsConvFourierSeries f c) (n : ℤ) :
    (∫ x in (0 : ℝ)..1, f x * fourierBasisMode (-n) x) = c n := by
  let g : ℝ → ℂ := fun x ↦ f x * fourierBasisMode (-n) x
  let d : ℤ → ℂ := fun m ↦ c (m + n)
  have hg : HasAbsConvFourierSeries g d := by
    refine ⟨?_, fun x ↦ ?_⟩
    · exact (Equiv.addRight n).summable_iff.mpr hf.1
    · have hmul := (hf.2 x).mul_right (fourierBasisMode (-n) x)
      have hshift := (Equiv.addRight n).hasSum_iff.mpr hmul
      refine hshift.congr_fun fun m ↦ ?_
      simp only [Function.comp_apply, Equiv.coe_addRight, d, fourierBasisMode]
      rw [mul_assoc (c (m + n)), ← Complex.exp_add]
      congr 2
      push_cast
      ring
  have hint := exactIntegral_eq_coeff_zero hg
  rw [exactIntegral_def] at hint
  simpa [d] using hint

/-! ### 2. General RBF Bias Formula & Equivalence to Classical Aliasing (Theorems 5.1–5.3) -/

/-- Filtered-spectrum representation of the $P$-point trapezoidal sum:
$I_P[f] = \sum_{k \in \mathbb{Z}} c_k \tilde{\chi}_P(k / P)$. -/
theorem periodicTrapezoidal_eq_tsum_complexResonance {f : ℝ → ℂ} {c : ℤ → ℂ}
    (hf : HasAbsConvFourierSeries f c) (P : ℕ) :
    periodicTrapezoidal P f =
      ∑' k : ℤ, c k * complexResonance P ((k : ℝ) / (P : ℝ)) := by
  rcases hf with ⟨hc_sum, hf_sum⟩
  rw [periodicTrapezoidal_def]
  have hsum_j : ∀ j ∈ Finset.range P,
      HasSum (fun k : ℤ ↦ c k * fourierBasisMode k ((j : ℝ) / (P : ℝ)))
        (f ((j : ℝ) / (P : ℝ))) :=
    fun j _ ↦ hf_sum ((j : ℝ) / (P : ℝ))
  have hfin := hasSum_sum hsum_j
  have hscaled := hfin.mul_left (((P : ℂ))⁻¹)
  rw [← hscaled.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [complexResonance_def]
  have hterm : ∀ j ∈ Finset.range P,
      fourierBasisMode k ((j : ℝ) / (P : ℝ)) =
        Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (P : ℝ) : ℝ) : ℂ) * (j : ℂ)) := by
    intro j _
    rw [fourierBasisMode_def]
    congr 1
    push_cast
    ring
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j hj ↦ hterm j hj]
  ring

/-- **Theorem 5.1 (General RBF Bias Formula):**
For a $1$-periodic function $f(x) = \sum_{k \in \mathbb{Z}} c_k e^{2\pi i k x}$ with
$\sum_{k \in \mathbb{Z}} |c_k| < \infty$ and $P \ge 2$, the quadrature bias is
$B_P[f] = \sum_{k \in \mathbb{Z} \setminus \{0\}} c_k \tilde{\chi}_P(k / P)$. -/
theorem quadratureBias_eq_tsum_complexResonance {f : ℝ → ℂ} {c : ℤ → ℂ}
    (hf : HasAbsConvFourierSeries f c) {P : ℕ} (hP : 2 ≤ P) :
    quadratureBias P f =
      ∑' k : {k : ℤ // k ≠ 0}, c k.1 * complexResonance P ((k.1 : ℝ) / (P : ℝ)) := by
  have hP0 : 0 < P := lt_of_lt_of_le Nat.zero_lt_two hP
  have hsummable : Summable (fun k : ℤ ↦ c k * complexResonance P ((k : ℝ) / (P : ℝ))) := by
    refine Summable.of_norm_bounded (g := fun k : ℤ ↦ ‖c k‖) hf.1.norm fun k ↦ ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_complexResonance_le_one hP0 _)
  rw [quadratureBias_def, periodicTrapezoidal_eq_tsum_complexResonance hf P,
    exactIntegral_eq_coeff_zero hf, ← hsummable.tsum_subtype_add_tsum_subtype_compl {0}]
  have hzero :
      (∑' k : ({0} : Set ℤ),
        c k.1 * complexResonance P ((k.1 : ℝ) / (P : ℝ))) = c 0 := by
    rw [tsum_fintype, Fintype.sum_unique]
    simp [complexResonance_zero hP0]
  rw [hzero]
  have hcompl : (({0} : Set ℤ)ᶜ) = {k : ℤ | k ≠ 0} := by
    ext k
    simp
  rw [hcompl, add_sub_cancel_left]
  rfl

/-- **Equivalence to the classical Fourier aliasing formula:**
$B_P[f] = \sum_{l \in \mathbb{Z} \setminus \{0\}} c_{lP}$ for $P \ge 2$. -/
theorem quadratureBias_eq_tsum_aliasing {f : ℝ → ℂ} {c : ℤ → ℂ}
    (hf : HasAbsConvFourierSeries f c) {P : ℕ} (hP : 2 ≤ P) :
    quadratureBias P f = ∑' l : {l : ℤ // l ≠ 0}, c (l.1 * (P : ℤ)) := by
  have hP0 : 0 < P := lt_of_lt_of_le Nat.zero_lt_two hP
  have hP_ne : (P : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hP0.ne'
  rw [quadratureBias_eq_tsum_complexResonance hf hP]
  have hsum_full : Summable (fun k : ℤ ↦ c k * complexResonance P ((k : ℝ) / (P : ℝ))) := by
    refine Summable.of_norm_bounded (g := fun k : ℤ ↦ ‖c k‖) hf.1.norm fun k ↦ ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_complexResonance_le_one hP0 _)
  have hsummable : Summable (fun k : {k : ℤ // k ≠ 0} ↦
      c k.1 * complexResonance P ((k.1 : ℝ) / (P : ℝ))) :=
    hsum_full.subtype _
  let s : Set {k : ℤ // k ≠ 0} := {k | (P : ℤ) ∣ k.1}
  rw [← hsummable.tsum_subtype_add_tsum_subtype_compl s]
  have hoff : (∑' k : (sᶜ : Set {k : ℤ // k ≠ 0}),
      c k.1.1 * complexResonance P ((k.1.1 : ℝ) / (P : ℝ))) = 0 := by
    have hfun : (fun k : (sᶜ : Set {k : ℤ // k ≠ 0}) ↦
        c k.1.1 * complexResonance P ((k.1.1 : ℝ) / (P : ℝ))) = fun _ ↦ 0 := by
      ext k
      have hndiv : ¬ ((P : ℤ) ∣ k.1.1) := k.2
      rw [complexResonance_int_div_eq_zero hP0 hndiv, mul_zero]
    rw [hfun, tsum_zero]
  rw [hoff, add_zero]
  let e : {l : ℤ // l ≠ 0} ≃ s :=
    { toFun := fun l ↦ ⟨⟨l.1 * (P : ℤ), mul_ne_zero l.2 hP_ne⟩, dvd_mul_left (P : ℤ) l.1⟩
      invFun := fun k ↦
        ⟨k.1.1 / (P : ℤ), by
          intro h0
          rcases k.2 with ⟨m, hm⟩
          rw [hm, Int.mul_ediv_cancel_left m hP_ne] at h0
          subst h0
          simp only [mul_zero] at hm
          exact k.1.2 hm⟩
      left_inv := fun l ↦ by
        ext
        exact Int.mul_ediv_cancel l.1 hP_ne
      right_inv := fun k ↦ by
        ext
        dsimp only
        rcases k.2 with ⟨m, hm⟩
        rw [hm, Int.mul_ediv_cancel_left m hP_ne, mul_comm] }
  rw [← e.tsum_eq]
  refine tsum_congr fun l ↦ ?_
  dsimp [e]
  rw [complexResonance_int_div_eq_ite hP0 (l.1 * (P : ℤ))]
  simp [dvd_mul_left]

/-- Direct corollary on Mathlib's `UnitAddCircle`: for `g : C(UnitAddCircle, ℂ)` with summable
`fourierCoeff g`, `quadratureBias P (fun x ↦ g x)` equals the classical aliasing sum
`∑' l : {l : ℤ // l ≠ 0}, fourierCoeff g (l.1 * P)`. -/
theorem quadratureBias_unitAddCircle_eq_tsum_aliasing (g : C(UnitAddCircle, ℂ))
    (hc : Summable (fourierCoeff g)) {P : ℕ} (hP : 2 ≤ P) :
    quadratureBias P (fun x : ℝ ↦ g (x : UnitAddCircle)) =
      ∑' l : {l : ℤ // l ≠ 0}, fourierCoeff g (l.1 * (P : ℤ)) :=
  quadratureBias_eq_tsum_aliasing (hasAbsConvFourierSeries_of_unitAddCircle g hc) hP

/-! ### 3. Real-Valued Functions and Hermitian Symmetry (Section 5.4) -/

/-- Helper folding a summable sum over `ℤ \ {0}` into a sum over positive integers `n > 0`. -/
private lemma tsum_ne_zero_eq_tsum_pos {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    (g : ℤ → α) (hg : Summable g) :
    (∑' l : {l : ℤ // l ≠ 0}, g l.1) =
      ∑' n : {n : ℕ // 0 < n}, (g (n.1 : ℤ) + g (-(n.1 : ℤ))) := by
  have hg_nz : Summable (fun l : {l : ℤ // l ≠ 0} ↦ g l.1) := hg.subtype _
  let posSet : Set {l : ℤ // l ≠ 0} := {l | 0 < l.1}
  rw [← hg_nz.tsum_subtype_add_tsum_subtype_compl posSet]
  let ePos : {n : ℕ // 0 < n} ≃ posSet :=
    { toFun := fun n ↦
        ⟨⟨(n.1 : ℤ), Nat.cast_ne_zero.mpr n.2.ne'⟩,
          show (0 : ℤ) < (n.1 : ℤ) from Nat.cast_pos.mpr n.2⟩
      invFun := fun l ↦ ⟨l.1.1.natAbs, Int.natAbs_pos.mpr l.1.2⟩
      left_inv := fun n ↦ by ext; simp
      right_inv := fun l ↦ by
        ext
        exact Int.natAbs_of_nonneg (le_of_lt l.2) }
  let eNeg : {n : ℕ // 0 < n} ≃ (posSetᶜ : Set {l : ℤ // l ≠ 0}) :=
    { toFun := fun n ↦
        ⟨⟨-(n.1 : ℤ), by have := n.2; omega⟩, by
          change ¬ (0 < -(n.1 : ℤ))
          linarith [(Nat.cast_pos (α := ℤ)).mpr n.2]⟩
      invFun := fun l ↦ ⟨l.1.1.natAbs, Int.natAbs_pos.mpr l.1.2⟩
      left_inv := fun n ↦ by ext; simp
      right_inv := fun l ↦ by
        ext
        have hlt : l.1.1 < 0 := lt_of_le_of_ne (not_lt.mp l.2) l.1.2
        have hneg := Int.ofNat_natAbs_of_nonpos hlt.le
        linarith }
  rw [← ePos.tsum_eq, ← eNeg.tsum_eq]
  simp only [Equiv.coe_fn_mk, ePos, eNeg]
  have hsumPos : Summable (fun n : {n : ℕ // 0 < n} ↦ g (n.1 : ℤ)) :=
    hg.comp_injective fun a b hab ↦ Subtype.ext (Nat.cast_injective hab)
  have hsumNeg : Summable (fun n : {n : ℕ // 0 < n} ↦ g (-(n.1 : ℤ))) :=
    hg.comp_injective fun a b hab ↦ Subtype.ext (Nat.cast_injective (neg_injective hab))
  rw [← Summable.tsum_add hsumPos hsumNeg]

/-- Hermitian symmetry $c_{-k} = \overline{c_k}$ of the Fourier coefficients of a real-valued
function (Section 5.4). -/
theorem coeff_neg_eq_conj_of_realValued {f : ℝ → ℂ} {c : ℤ → ℂ}
    (hf : HasAbsConvFourierSeries f c) (hreal : ∀ x : ℝ, (f x).im = 0) (k : ℤ) :
    c (-k) = starRingEnd ℂ (c k) := by
  have hneg : (-(-k)) = k := neg_neg k
  rw [← fourierCoeff_eq_coeff hf (-k), ← fourierCoeff_eq_coeff hf k, hneg,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hfx : starRingEnd ℂ (f x) = f x := Complex.conj_eq_iff_im.mpr (hreal x)
  rw [map_mul, hfx]
  congr 1
  rw [fourierBasisMode_def, fourierBasisMode_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_neg,
    map_ofNat]
  ring

/-- For a real-valued function $f$, the quadrature bias simplifies to a positive-index sum of
real parts: $B_P[f] = \sum_{l=1}^{\infty} 2 \mathrm{Re}(c_{lP})$ (Section 5.4). -/
theorem quadratureBias_eq_tsum_two_mul_re_of_realValued {f : ℝ → ℂ} {c : ℤ → ℂ}
    (hf : HasAbsConvFourierSeries f c) (hreal : ∀ x : ℝ, (f x).im = 0) {P : ℕ} (hP : 2 ≤ P) :
    quadratureBias P f =
      ∑' l : {l : ℕ // 0 < l}, ((2 * (c ((l.1 : ℤ) * (P : ℤ))).re : ℝ) : ℂ) := by
  rw [quadratureBias_eq_tsum_aliasing hf hP]
  have hP0 : 0 < P := lt_of_lt_of_le Nat.zero_lt_two hP
  have hP_ne : (P : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hP0.ne'
  have hsub_sum : Summable (fun l : ℤ ↦ c (l * (P : ℤ))) :=
    hf.1.comp_injective fun a b hab ↦ mul_right_cancel₀ hP_ne hab
  rw [tsum_ne_zero_eq_tsum_pos (fun l : ℤ ↦ c (l * (P : ℤ))) hsub_sum]
  refine tsum_congr fun l ↦ ?_
  have hneg_idx : -(l.1 : ℤ) * (P : ℤ) = -((l.1 : ℤ) * (P : ℤ)) := by ring
  rw [hneg_idx, coeff_neg_eq_conj_of_realValued hf hreal, Complex.add_conj]

/-! ### 4. Algebraic and Exponential Convergence Rates (Section 5.5) -/

/-- **Algebraic error bound (Section 5.5):**
If $|c_k| \le C |k|^{-(s+1)}$ for all $k \neq 0$ with $s \ge 1$, then for $P \ge 2$,
$|B_P[f]| \le 2 C \zeta(s + 1) P^{-(s+1)}$. -/
theorem norm_quadratureBias_le_zeta {f : ℝ → ℂ} {c : ℤ → ℂ}
    (hf : HasAbsConvFourierSeries f c) {P s : ℕ} (hP : 2 ≤ P) (hs : 1 ≤ s) (C : ℝ)
    (hdecay : ∀ k : ℤ, k ≠ 0 → ‖c k‖ ≤ C * (|(k : ℝ)|) ^ (-(((s + 1 : ℕ) : ℝ)))) :
    ‖quadratureBias P f‖ ≤
      2 * C * (riemannZeta (((s + 1 : ℕ) : ℂ))).re * (P : ℝ) ^ (-(((s + 1 : ℕ) : ℝ))) := by
  have hP0 : 0 < P := lt_of_lt_of_le Nat.zero_lt_two hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP0
  have hP_ne : (P : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hP0.ne'
  have hs1 : 1 < s + 1 := by omega
  rw [quadratureBias_eq_tsum_aliasing hf hP]
  have hsummable_c : Summable (fun l : {l : ℤ // l ≠ 0} ↦ c (l.1 * (P : ℤ))) :=
    (hf.1.comp_injective fun a b hab ↦ mul_right_cancel₀ hP_ne hab).subtype _
  have hzeta_eq : (riemannZeta (((s + 1 : ℕ) : ℂ))).re =
      ∑' n : ℕ, 1 / (n : ℝ) ^ (s + 1) := by
    rw [zeta_nat_eq_tsum_of_gt_one hs1, Complex.re_tsum]
    · refine tsum_congr fun n ↦ ?_
      have hcast : (1 : ℂ) / (n : ℂ) ^ (s + 1) = ((1 / (n : ℝ) ^ (s + 1) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.ofReal_re]
    · have hsum_real : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (s + 1)) := by
        simpa using Real.summable_one_div_nat_pow.mpr hs1
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ 1 / (n : ℝ) ^ (s + 1)) hsum_real fun n ↦ ?_
      simp
  have hsum_pos : Summable (fun n : {n : ℕ // 0 < n} ↦ 1 / (n.1 : ℝ) ^ (s + 1)) :=
    (Real.summable_one_div_nat_pow.mpr hs1).subtype _
  have hsum_pnat : (∑' n : {n : ℕ // 0 < n}, 1 / (n.1 : ℝ) ^ (s + 1)) =
      ∑' n : ℕ, 1 / (n : ℝ) ^ (s + 1) := by
    have hfull : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (s + 1)) :=
      Real.summable_one_div_nat_pow.mpr hs1
    rw [← hfull.tsum_subtype_add_tsum_subtype_compl {0}]
    have h0 : (∑' n : ({0} : Set ℕ), 1 / (n.1 : ℝ) ^ (s + 1)) = 0 := by
      rw [tsum_fintype, Fintype.sum_unique]
      simp
    have hcompl : (({0} : Set ℕ)ᶜ) = {n : ℕ | 0 < n} := by
      ext n
      simp [Nat.pos_iff_ne_zero]
    rw [h0, zero_add, hcompl]
    rfl
  let base : ℤ → ℝ := fun l ↦ 1 / (l.natAbs : ℝ) ^ (s + 1)
  have hbase_sum : Summable base := by
    have hpos_int : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (s + 1)) :=
      Real.summable_one_div_nat_pow.mpr hs1
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa [base] using hpos_int, by simpa [base] using hpos_int⟩
  let maj : {l : ℤ // l ≠ 0} → ℝ := fun l ↦
    C * (P : ℝ) ^ (-(((s + 1 : ℕ) : ℝ))) * base l.1
  have hmaj_sum : Summable maj :=
    (hbase_sum.subtype _).mul_left (C * (P : ℝ) ^ (-(((s + 1 : ℕ) : ℝ))))
  have hterm_le : ∀ l : {l : ℤ // l ≠ 0}, ‖c (l.1 * (P : ℤ))‖ ≤ maj l := by
    intro l
    have hne : l.1 * (P : ℤ) ≠ 0 := mul_ne_zero l.2 hP_ne
    have habs : |((l.1 * (P : ℤ) : ℤ) : ℝ)| = (l.1.natAbs : ℝ) * (P : ℝ) := by
      push_cast
      rw [abs_mul, abs_of_pos hP_pos]
      simp
    have hpow : (|((l.1 * (P : ℤ) : ℤ) : ℝ)|) ^ (-(((s + 1 : ℕ) : ℝ))) =
        (P : ℝ) ^ (-(((s + 1 : ℕ) : ℝ))) * base l.1 := by
      dsimp [base]
      rw [habs, Real.mul_rpow (Nat.cast_nonneg _) hP_pos.le, Real.rpow_neg (Nat.cast_nonneg _),
        Real.rpow_natCast, one_div]
      ring
    calc
      ‖c (l.1 * (P : ℤ))‖ ≤ C * (|((l.1 * (P : ℤ) : ℤ) : ℝ)|) ^ (-(((s + 1 : ℕ) : ℝ))) :=
        hdecay (l.1 * (P : ℤ)) hne
      _ = maj l := by
        dsimp [maj]
        rw [hpow]
        ring
  have hmaj_eval : (∑' l : {l : ℤ // l ≠ 0}, maj l) =
      2 * C * (riemannZeta (((s + 1 : ℕ) : ℂ))).re * (P : ℝ) ^ (-(((s + 1 : ℕ) : ℝ))) := by
    dsimp [maj]
    rw [tsum_mul_left, tsum_ne_zero_eq_tsum_pos base hbase_sum]
    have hdouble : (∑' n : {n : ℕ // 0 < n}, (base (n.1 : ℤ) + base (-(n.1 : ℤ)))) =
        2 * ∑' n : {n : ℕ // 0 < n}, 1 / (n.1 : ℝ) ^ (s + 1) := by
      rw [Summable.tsum_add]
      · have hpos_eq : (∑' n : {n : ℕ // 0 < n}, base (n.1 : ℤ)) =
            ∑' n : {n : ℕ // 0 < n}, 1 / (n.1 : ℝ) ^ (s + 1) := by
          refine tsum_congr fun n ↦ ?_
          simp [base]
        have hneg_eq : (∑' n : {n : ℕ // 0 < n}, base (-(n.1 : ℤ))) =
            ∑' n : {n : ℕ // 0 < n}, 1 / (n.1 : ℝ) ^ (s + 1) := by
          refine tsum_congr fun n ↦ ?_
          simp [base]
        rw [hpos_eq, hneg_eq, two_mul]
      · simpa [base] using hsum_pos
      · simpa [base] using hsum_pos
    rw [hdouble, hsum_pnat, hzeta_eq]
    ring
  calc
    ‖∑' l : {l : ℤ // l ≠ 0}, c (l.1 * (P : ℤ))‖
        ≤ ∑' l : {l : ℤ // l ≠ 0}, ‖c (l.1 * (P : ℤ))‖ :=
      norm_tsum_le_tsum_norm hsummable_c.norm
    _ ≤ ∑' l : {l : ℤ // l ≠ 0}, maj l :=
      Summable.tsum_le_tsum hterm_le hsummable_c.norm hmaj_sum
    _ = 2 * C * (riemannZeta (((s + 1 : ℕ) : ℂ))).re * (P : ℝ) ^ (-(((s + 1 : ℕ) : ℝ))) :=
      hmaj_eval

/-- **Exponential error bound (Section 5.5):**
If $|c_k| \le C e^{-\gamma |k|}$ for all $k \neq 0$ with $\gamma > 0$, then for $P \ge 2$,
$|B_P[f]| \le 2 C \frac{e^{-\gamma P}}{1 - e^{-\gamma P}}$. -/
theorem norm_quadratureBias_le_exp {f : ℝ → ℂ} {c : ℤ → ℂ}
    (hf : HasAbsConvFourierSeries f c) {P : ℕ} (hP : 2 ≤ P) {C γ : ℝ} (hγ : 0 < γ)
    (hdecay : ∀ k : ℤ, k ≠ 0 → ‖c k‖ ≤ C * Real.exp (-γ * |(k : ℝ)|)) :
    ‖quadratureBias P f‖ ≤
      2 * C * (Real.exp (-γ * (P : ℝ)) / (1 - Real.exp (-γ * (P : ℝ)))) := by
  have hP0 : 0 < P := lt_of_lt_of_le Nat.zero_lt_two hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP0
  have hP_ne : (P : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hP0.ne'
  set r : ℝ := Real.exp (-γ * (P : ℝ))
  have hr_nonneg : 0 ≤ r := Real.exp_nonneg _
  have hr_lt_one : r < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  rw [quadratureBias_eq_tsum_aliasing hf hP]
  have hsummable_c : Summable (fun l : {l : ℤ // l ≠ 0} ↦ c (l.1 * (P : ℤ))) :=
    (hf.1.comp_injective fun a b hab ↦ mul_right_cancel₀ hP_ne hab).subtype _
  have hgeom_full : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr_nonneg hr_lt_one
  have hgeom_pos : (∑' n : {n : ℕ // 0 < n}, r ^ n.1) = r / (1 - r) := by
    have hsplit := hgeom_full.tsum_subtype_add_tsum_subtype_compl {0}
    rw [tsum_geometric_of_lt_one hr_nonneg hr_lt_one, tsum_fintype, Fintype.sum_unique] at hsplit
    have hcompl : (({0} : Set ℕ)ᶜ) = {n : ℕ | 0 < n} := by
      ext n
      simp [Nat.pos_iff_ne_zero]
    rw [hcompl] at hsplit
    change r ^ (0 : ℕ) + ∑' n : {n : ℕ // 0 < n}, r ^ n.1 = (1 - r)⁻¹ at hsplit
    rw [pow_zero] at hsplit
    have hr1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt_one.ne'
    have hdiff : (∑' n : {n : ℕ // 0 < n}, r ^ n.1) = (1 - r)⁻¹ - 1 := by linarith
    rw [hdiff]
    field_simp
    ring
  let base : ℤ → ℝ := fun l ↦ r ^ l.natAbs
  have hbase_sum : Summable base := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa [base] using hgeom_full, by simpa [base] using hgeom_full⟩
  let maj : {l : ℤ // l ≠ 0} → ℝ := fun l ↦ C * base l.1
  have hsum_pos : Summable (fun n : {n : ℕ // 0 < n} ↦ r ^ n.1) := hgeom_full.subtype _
  have hmaj_sum : Summable maj := (hbase_sum.subtype _).mul_left C
  have hterm_le : ∀ l : {l : ℤ // l ≠ 0}, ‖c (l.1 * (P : ℤ))‖ ≤ maj l := by
    intro l
    have hne : l.1 * (P : ℤ) ≠ 0 := mul_ne_zero l.2 hP_ne
    have habs : |((l.1 * (P : ℤ) : ℤ) : ℝ)| = (l.1.natAbs : ℝ) * (P : ℝ) := by
      push_cast
      rw [abs_mul, abs_of_pos hP_pos]
      simp
    have hexp : Real.exp (-γ * |((l.1 * (P : ℤ) : ℤ) : ℝ)|) = base l.1 := by
      dsimp [base]
      rw [habs, ← Real.exp_nat_mul]
      congr 1
      ring
    calc
      ‖c (l.1 * (P : ℤ))‖ ≤ C * Real.exp (-γ * |((l.1 * (P : ℤ) : ℤ) : ℝ)|) :=
        hdecay (l.1 * (P : ℤ)) hne
      _ = maj l := by
        dsimp [maj]
        rw [hexp]
  have hmaj_eval : (∑' l : {l : ℤ // l ≠ 0}, maj l) = 2 * C * (r / (1 - r)) := by
    dsimp [maj]
    rw [tsum_mul_left, tsum_ne_zero_eq_tsum_pos base hbase_sum]
    have hdouble : (∑' n : {n : ℕ // 0 < n}, (base (n.1 : ℤ) + base (-(n.1 : ℤ)))) =
        2 * ∑' n : {n : ℕ // 0 < n}, r ^ n.1 := by
      rw [Summable.tsum_add]
      · have hpos_eq : (∑' n : {n : ℕ // 0 < n}, base (n.1 : ℤ)) =
            ∑' n : {n : ℕ // 0 < n}, r ^ n.1 := by
          refine tsum_congr fun n ↦ ?_
          simp [base]
        have hneg_eq : (∑' n : {n : ℕ // 0 < n}, base (-(n.1 : ℤ))) =
            ∑' n : {n : ℕ // 0 < n}, r ^ n.1 := by
          refine tsum_congr fun n ↦ ?_
          simp [base]
        rw [hpos_eq, hneg_eq, two_mul]
      · simpa [base] using hsum_pos
      · simpa [base] using hsum_pos
    rw [hdouble, hgeom_pos]
    ring
  calc
    ‖∑' l : {l : ℤ // l ≠ 0}, c (l.1 * (P : ℤ))‖
        ≤ ∑' l : {l : ℤ // l ≠ 0}, ‖c (l.1 * (P : ℤ))‖ :=
      norm_tsum_le_tsum_norm hsummable_c.norm
    _ ≤ ∑' l : {l : ℤ // l ≠ 0}, maj l :=
      Summable.tsum_le_tsum hterm_le hsummable_c.norm hmaj_sum
    _ = 2 * C * (r / (1 - r)) := hmaj_eval

end Papers.arxiv_2503_12117

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Fuchs, "The Fejér-Dirichlet Lift:
   Entire Functions and $ζ$-Factorization Identities", arXiv:2509.12297 (v1),
   https://arxiv.org/abs/2509.12297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12297.FejerKernel

import PaperLib.Analysis.Fourier.PaleyWienerEntire

/-!
# Quantitative Kernel Estimates, Real Restriction, and Integer Derivatives

This module proves quantitative renormalization bounds comparing $\phi_i(z)$ with
$\phi_\infty(z) = (\mathrm{sinc}(\pi z))^2$, introduces the real-axis restriction `phiReal`,
and establishes its exact integer derivatives up to order $3$ (`lem:second-derivatives`).

## Main declarations

* `Papers.arxiv_2509_12297.fejerTerm_mul_sinc_sq_eq_fejerInf`: global identity
  $\phi_i(z)\,\mathrm{sinc}(\pi z / i)^2 = \phi_\infty(z)$.
* `Papers.arxiv_2509_12297.norm_fejerTerm_sub_fejerInf_le`: uniform $O_R(i^{-2})$ bound for
  $|\phi_i(z) - \phi_\infty(z)|$ on $|z| \le R$.
* `Papers.arxiv_2509_12297.phiReal`: real-axis kernel $\phi_i(x)$ on $\mathbb{R}$.
* `Papers.arxiv_2509_12297.iteratedDeriv_two_phiReal_of_not_dvd`,
  `Papers.arxiv_2509_12297.iteratedDeriv_two_phiReal_of_dvd`: exact second derivatives at
  integers (`lem:second-derivatives`).
* `Papers.arxiv_2509_12297.iteratedDeriv_three_phiReal_of_not_dvd`,
  `Papers.arxiv_2509_12297.iteratedDeriv_three_phiReal_of_dvd`: exact third derivatives at
  integers (giving the nonzero cubic term $-12\pi^3\cos(\pi m/i)/(i^3\sin^3(\pi m/i))$ when
  $i \nmid m$, $i \nmid 2m$).

## Source correspondence (`arXiv:2509.12297v1`)

* Appendix C (`app:fdlift-proofs`, `thm:renormalized-muLambda`, `prop:spectral-diff`):
  `fejerTerm_mul_sinc_sq_eq_fejerInf`, `norm_fejerTerm_sub_fejerInf_le`.
* Appendices D--F (`app:standard-tools`, `app:real-zero-original`, `app:real-zero-fsharp`):
  `lem:second-derivatives`.

## Formalization Notes

* In `lem:second-derivatives` item 1 (`fejer_kernel_lift.tex` L2570) and `app:standard-tools`
  (L2099), $\phi_i'''(m) \ne 0$ when $i \nmid m$ and $i \nmid 2m$, so the local expansion around
  $m$ has remainder $O(|\eta|^3)$ rather than $O(\eta^4)$ (witnessed in `ErrataDetails.lean`).
-/

public section

namespace Papers.arxiv_2509_12297

open Complex Real Finset Filter Set
open scoped Topology

/-! ### Renormalization Identity and Uniform $O_R(i^{-2})$ Estimate -/

/-- Global renormalization identity $\phi_i(z)\,\mathrm{sinc}(\pi z / i)^2 = \phi_\infty(z)$ for
all $z \in \mathbb{C}$ and $i \ge 1$. -/
theorem fejerTerm_mul_sinc_sq_eq_fejerInf (z : ℂ) {i : ℕ} (hi : 1 ≤ i) :
    fejerTerm z i * PaperLib.Complex.sinc ((π : ℂ) * z / (i : ℂ)) ^ 2 = fejerInf z := by
  by_cases hz : z = 0
  · subst hz; simp [hi]
  · have hi0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi : (π : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hz
    have hpi_i : (π : ℂ) * z / (i : ℂ) ≠ 0 := div_ne_zero hpi hi0
    rw [fejerTerm_def, fejerInf_def, PaperLib.Complex.sinc_of_ne_zero hpi_i,
      PaperLib.Complex.sinc_of_ne_zero hpi]
    have hcleared := sin_sq_mul_fejerKernel z hi
    calc fejerKernel z i / (i : ℂ) ^ 2 *
          (Complex.sin ((π : ℂ) * z / (i : ℂ)) / ((π : ℂ) * z / (i : ℂ))) ^ 2
      _ = (Complex.sin ((π : ℂ) * z / (i : ℂ)) ^ 2 * fejerKernel z i) /
            ((i : ℂ) ^ 2 * ((π : ℂ) * z / (i : ℂ)) ^ 2) := by ring
      _ = Complex.sin ((π : ℂ) * z) ^ 2 / ((π : ℂ) * z) ^ 2 := by
            rw [hcleared]
            have hden : (i : ℂ) ^ 2 * ((π : ℂ) * z / (i : ℂ)) ^ 2 = ((π : ℂ) * z) ^ 2 := by
              field_simp [hi0]
            rw [hden]
      _ = (Complex.sin ((π : ℂ) * z) / ((π : ℂ) * z)) ^ 2 := by ring

/-- Uniform renormalization difference bound on compact disks $|z| \le R$:
$|\phi_i(z) - \phi_\infty(z)| \le C(R) / i^2$ for all $i \ge 1$. -/
theorem norm_fejerTerm_sub_fejerInf_le {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R)
    {i : ℕ} (hi : 1 ≤ i) :
    ‖fejerTerm z i - fejerInf z‖ ≤
      (Real.cosh (2 * π * R) * (Real.exp (π * R) + 1) ^ 2 * (π * R) ^ 2) / (i : ℝ) ^ 2 := by
  have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hi_pos : (0 : ℝ) < (i : ℝ) := by positivity
  let w : ℂ := (π : ℂ) * z / (i : ℂ)
  have hid : fejerTerm z i - fejerInf z = -(fejerTerm z i * (PaperLib.Complex.sinc w ^ 2 - 1)) := by
    rw [← fejerTerm_mul_sinc_sq_eq_fejerInf z hi]
    ring
  rw [hid, norm_neg, norm_mul]
  have h1 : ‖fejerTerm z i‖ ≤ Real.cosh (2 * π * R) := by
    refine (norm_fejerTerm_le z i).trans ?_
    have h2piR : |2 * π * R| = 2 * π * R := abs_of_nonneg (by positivity)
    rw [Real.cosh_le_cosh, h2piR, abs_mul, abs_of_nonneg (by positivity), abs_abs]
    have him : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hz
    exact mul_le_mul_of_nonneg_left him (by positivity)
  have hw_le : ‖w‖ ≤ π * R / (i : ℝ) := by
    dsimp [w]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz Real.pi_pos.le) hi_pos.le
  have hw_le_R : ‖w‖ ≤ π * R := hw_le.trans (div_le_self (by positivity) hiR)
  have hwim_le : |w.im| ≤ π * R := (Complex.abs_im_le_norm w).trans hw_le_R
  have hexp_sinc : ‖PaperLib.Complex.sinc w‖ ≤ Real.exp (π * R) :=
    (Complex.norm_sinc_le_exp_im w).trans (Real.exp_le_exp.mpr hwim_le)
  have h2 : ‖PaperLib.Complex.sinc w ^ 2 - 1‖ ≤
      ((Real.exp (π * R) + 1) ^ 2 * (π * R) ^ 2) / (i : ℝ) ^ 2 := by
    by_cases hw1 : ‖w‖ ≤ 1
    · have hfac : PaperLib.Complex.sinc w ^ 2 - 1 =
          (PaperLib.Complex.sinc w - 1) * (PaperLib.Complex.sinc w + 1) := by ring
      rw [hfac, norm_mul]
      have ha : ‖PaperLib.Complex.sinc w - 1‖ ≤ (π * R) ^ 2 / (i : ℝ) ^ 2 := by
        refine (Complex.norm_sinc_sub_one_le hw1).trans ?_
        have hsq : ‖w‖ ^ 2 ≤ (π * R / (i : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hw_le 2
        simpa [div_pow] using hsq
      have hb : ‖PaperLib.Complex.sinc w + 1‖ ≤ Real.exp (π * R) + 1 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one]; linarith
      have he : Real.exp (π * R) + 1 ≤ (Real.exp (π * R) + 1) ^ 2 := by
        have hgt : 1 ≤ Real.exp (π * R) + 1 := by linarith [Real.exp_pos (π * R)]
        nlinarith
      calc ‖PaperLib.Complex.sinc w - 1‖ * ‖PaperLib.Complex.sinc w + 1‖
        _ ≤ ((π * R) ^ 2 / (i : ℝ) ^ 2) * (Real.exp (π * R) + 1) := by gcongr
        _ ≤ ((π * R) ^ 2 / (i : ℝ) ^ 2) * (Real.exp (π * R) + 1) ^ 2 := by gcongr
        _ = ((Real.exp (π * R) + 1) ^ 2 * (π * R) ^ 2) / (i : ℝ) ^ 2 := by ring
    · have hw1' : 1 < ‖w‖ := lt_of_not_ge hw1
      have hone_le : (1 : ℝ) ≤ (π * R / (i : ℝ)) ^ 2 := by
        have h1 : (1 : ℝ) ≤ π * R / (i : ℝ) := hw1'.le.trans hw_le
        nlinarith
      have hsq_sinc : ‖PaperLib.Complex.sinc w ^ 2 - 1‖ ≤ (Real.exp (π * R) + 1) ^ 2 := by
        calc ‖PaperLib.Complex.sinc w ^ 2 - 1‖
          _ ≤ ‖PaperLib.Complex.sinc w ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = ‖PaperLib.Complex.sinc w‖ ^ 2 + 1 := by rw [norm_pow, norm_one]
          _ ≤ Real.exp (π * R) ^ 2 + 1 := by gcongr
          _ ≤ (Real.exp (π * R) + 1) ^ 2 := by nlinarith [Real.exp_pos (π * R)]
      calc ‖PaperLib.Complex.sinc w ^ 2 - 1‖
        _ ≤ (Real.exp (π * R) + 1) ^ 2 * 1 := by linarith
        _ ≤ (Real.exp (π * R) + 1) ^ 2 * (π * R / (i : ℝ)) ^ 2 := by gcongr
        _ = ((Real.exp (π * R) + 1) ^ 2 * (π * R) ^ 2) / (i : ℝ) ^ 2 := by ring
  calc ‖fejerTerm z i‖ * ‖PaperLib.Complex.sinc w ^ 2 - 1‖
    _ ≤ Real.cosh (2 * π * R) * (((Real.exp (π * R) + 1) ^ 2 * (π * R) ^ 2) / (i : ℝ) ^ 2) := by
          gcongr
    _ = (Real.cosh (2 * π * R) * (Real.exp (π * R) + 1) ^ 2 * (π * R) ^ 2) / (i : ℝ) ^ 2 := by
          ring

/-! ### Real Restriction `phiReal` -/

/-- Real-axis normalized Fejér kernel $\phi_i(x) = F(x, i) / i^2$ for $x \in \mathbb{R}$. -/
@[expose] noncomputable def phiReal (x : ℝ) (i : ℕ) : ℝ :=
  (fejerTerm (x : ℂ) i).re

/-- Definitional unfolding of `phiReal`. -/
theorem phiReal_def (x : ℝ) (i : ℕ) : phiReal x i = (fejerTerm (x : ℂ) i).re := rfl

private lemma fejerTerm_ofReal_conj (x : ℝ) (i : ℕ) :
    starRingEnd ℂ (fejerTerm (x : ℂ) i) = fejerTerm (x : ℂ) i := by
  rw [fejerTerm_def, map_div₀, map_pow, map_natCast]
  congr 1
  simpa using conj_fejerKernel_conj (x : ℂ) i

/-- Complex-cast compatibility `(phiReal x i : ℂ) = fejerTerm (x : ℂ) i`. -/
@[simp] theorem ofReal_phiReal (x : ℝ) (i : ℕ) :
    (phiReal x i : ℂ) = fejerTerm (x : ℂ) i := by
  have him : (fejerTerm (x : ℂ) i).im = 0 := by
    have hconj := congrArg Complex.im (fejerTerm_ofReal_conj x i)
    simp only [Complex.conj_im] at hconj
    linarith
  exact Complex.ext rfl (by simp [him])

@[simp, grind =] theorem phiReal_zero_right (x : ℝ) : phiReal x 0 = 0 := by
  simp [phiReal]

@[simp, grind =] theorem phiReal_one_right (x : ℝ) : phiReal x 1 = 1 := by
  simp [phiReal]

@[simp, grind =] theorem phiReal_zero_left {i : ℕ} (hi : 1 ≤ i) : phiReal 0 i = 1 := by
  simp [phiReal, hi]

@[simp] theorem phiReal_neg (x : ℝ) (i : ℕ) : phiReal (-x) i = phiReal x i := by
  rw [phiReal_def, phiReal_def]
  simp

/-- Real periodicity $\phi_i(x + i m) = \phi_i(x)$ for $m \in \mathbb{Z}$. -/
theorem phiReal_add_mul_int (x : ℝ) (i : ℕ) (m : ℤ) :
    phiReal (x + (i : ℝ) * (m : ℝ)) i = phiReal x i := by
  rw [phiReal_def, phiReal_def, fejerTerm_def, fejerTerm_def]
  have heq : ((x + (i : ℝ) * (m : ℝ) : ℝ) : ℂ) = (x : ℂ) + (i : ℂ) * (m : ℂ) := by
    push_cast; rfl
  rw [heq, fejerKernel_add_mul_int]

/-- Integer evaluation $\phi_i(n) = \mathbf{1}_{i \mid n}$ on $\mathbb{R}$. -/
@[simp] theorem phiReal_intCast (n : ℤ) (i : ℕ) :
    phiReal (n : ℝ) i = if i ≠ 0 ∧ (i : ℤ) ∣ n then 1 else 0 := by
  rw [phiReal_def]
  have h := fejerTerm_intCast n i
  simp only [Complex.ofReal_intCast]
  rw [h]
  split_ifs <;> simp

/-- Natural-number evaluation $\phi_i(n) = \mathbf{1}_{i \mid n}$ on $\mathbb{R}$ for $i \ge 1$. -/
@[simp] theorem phiReal_natCast (n : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    phiReal (n : ℝ) i = if i ∣ n then 1 else 0 := by
  have h := phiReal_intCast (n : ℤ) i
  have hi0 : i ≠ 0 := by omega
  have hdvd : ((i : ℤ) ∣ (n : ℤ)) ↔ i ∣ n := Int.ofNat_dvd
  simpa [hi0, hdvd] using h

/-- Cosine-sum representation of $\phi_i(x)$ on $\mathbb{R}$ for $i \ge 1$. -/
theorem phiReal_eq_cosine_sum (x : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    phiReal x i = ((i : ℝ) + 2 * ∑ k ∈ Finset.Icc 1 (i - 1),
      ((i - k : ℕ) : ℝ) * Real.cos (2 * π * (k : ℝ) * x / (i : ℝ))) / (i : ℝ) ^ 2 := by
  apply Complex.ofReal_injective
  rw [ofReal_phiReal, fejerTerm_def, fejerKernel_eq_cosine_sum (x : ℂ) hi]
  push_cast; rfl

/-- Real dyadic cosine cascade: $\phi_{2m}(x) = \phi_m(x)\cos^2(\pi x / (2m))$. -/
theorem phiReal_two_mul (x : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    phiReal x (2 * m) = phiReal x m * Real.cos (π * x / (2 * (m : ℝ))) ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_cos, ofReal_phiReal,
    ofReal_phiReal, fejerTerm_two_mul (x : ℂ) hm]
  push_cast; rfl

/-- Real cleared-denominator identity:
$i^2 \sin^2(\pi x / i)\,\phi_i(x) = \sin^2(\pi x)$ for all $x \in \mathbb{R}$ and $i \ge 1$. -/
theorem sin_sq_mul_phiReal (x : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    (i : ℝ) ^ 2 * Real.sin (π * x / (i : ℝ)) ^ 2 * phiReal x i = Real.sin (π * x) ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_pow, Complex.ofReal_sin, Complex.ofReal_sin, ofReal_phiReal, fejerTerm_def]
  have hi0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcl := sin_sq_mul_fejerKernel (x : ℂ) hi
  push_cast
  calc (i : ℂ) ^ 2 * Complex.sin ((π : ℂ) * (x : ℂ) / (i : ℂ)) ^ 2 *
        (fejerKernel (x : ℂ) i / (i : ℂ) ^ 2)
    _ = Complex.sin ((π : ℂ) * (x : ℂ) / (i : ℂ)) ^ 2 * fejerKernel (x : ℂ) i := by
          field_simp [hi0]
    _ = Complex.sin ((π : ℂ) * (x : ℂ)) ^ 2 := hcl

/-- Real closed-form quotient $\phi_i(x) = \sin^2(\pi x) / (i^2 \sin^2(\pi x / i))$ when
$\sin(\pi x / i) \ne 0$. -/
theorem phiReal_eq_sin_div_sq {x : ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hsin : Real.sin (π * x / (i : ℝ)) ≠ 0) :
    phiReal x i = Real.sin (π * x) ^ 2 / ((i : ℝ) ^ 2 * Real.sin (π * x / (i : ℝ)) ^ 2) := by
  have hden : (i : ℝ) ^ 2 * Real.sin (π * x / (i : ℝ)) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero 2 hsin)
  exact eq_div_of_mul_eq hden (by rw [mul_comm, sin_sq_mul_phiReal x hi])

/-- Nonnegativity of `phiReal`: $0 \le \phi_i(x)$ for all $x \in \mathbb{R}$ and
$i \in \mathbb{N}$. -/
theorem phiReal_nonneg (x : ℝ) (i : ℕ) : 0 ≤ phiReal x i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · by_cases hsin : Real.sin (π * x / (i : ℝ)) = 0
    · rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
      have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hx : x = (i : ℝ) * (k : ℝ) := by
        apply mul_left_cancel₀ Real.pi_ne_zero
        calc π * x = (i : ℝ) * (π * x / (i : ℝ)) := by field_simp [hi0]
          _ = (i : ℝ) * ((k : ℝ) * π) := by rw [hk]
          _ = π * ((i : ℝ) * (k : ℝ)) := by ring
      have hval : phiReal x i = 1 := by
        rw [hx, show (i : ℝ) * (k : ℝ) = ((i : ℤ) * k : ℤ) by push_cast; ring, phiReal_intCast]
        simp [show i ≠ 0 by omega]
      linarith
    · rw [phiReal_eq_sin_div_sq hi hsin]
      positivity

/-- Upper bound $\phi_i(x) \le 1$ on $\mathbb{R}$. -/
theorem phiReal_le_one (x : ℝ) (i : ℕ) : phiReal x i ≤ 1 := by
  have h := norm_fejerTerm_le (x : ℂ) i
  simp only [Complex.ofReal_im, abs_zero, mul_zero, Real.cosh_zero, ← ofReal_phiReal,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- Norm bound $|\phi_i(x)| \le 1$ on $\mathbb{R}$. -/
theorem abs_phiReal_le_one (x : ℝ) (i : ℕ) : |phiReal x i| ≤ 1 :=
  abs_le.mpr ⟨by linarith [phiReal_nonneg x i], phiReal_le_one x i⟩

/-- Smoothness $C^\infty(\mathbb{R})$ of `phiReal · i`. -/
@[fun_prop] theorem contDiff_phiReal (i : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x ↦ phiReal x i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [contDiff_const]
  · have hfn : (fun x ↦ phiReal x i) = fun x ↦ ((i : ℝ) + 2 * ∑ k ∈ Finset.Icc 1 (i - 1),
        ((i - k : ℕ) : ℝ) * Real.cos (2 * π * (k : ℝ) * x / (i : ℝ))) / (i : ℝ) ^ 2 :=
      funext fun x ↦ phiReal_eq_cosine_sum x hi
    rw [hfn]
    fun_prop

/-! ### Exact Integer Derivatives (`lem:second-derivatives`) and Local Expansions -/

private lemma hasDerivAt_sin_sq_div (i : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (i : ℝ) ^ 2 * Real.sin (π * t / (i : ℝ)) ^ 2)
      ((i : ℝ) ^ 2 * (2 * Real.sin (π * x / (i : ℝ)) *
        (Real.cos (π * x / (i : ℝ)) * (π / (i : ℝ))))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ π * t / (i : ℝ)) (π / (i : ℝ)) x := by
    have h := (hasDerivAt_id' x).const_mul π |>.div_const (i : ℝ)
    simpa [mul_div_assoc] using h
  have hsin := hlin.sin
  have hsq : HasDerivAt (fun t : ℝ ↦ Real.sin (π * t / (i : ℝ)) ^ 2)
      (2 * Real.sin (π * x / (i : ℝ)) * (Real.cos (π * x / (i : ℝ)) * (π / (i : ℝ)))) x := by
    convert hsin.pow 2 using 1
    ring
  exact hsq.const_mul ((i : ℝ) ^ 2)

private lemma hasDerivAt_sin_pi_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (π * t) ^ 2) (π * Real.sin (2 * π * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ π * t) π x := by
    simpa using (hasDerivAt_id' x).const_mul π
  have hsq := hlin.sin.pow 2
  convert hsq using 1
  rw [show 2 * π * x = 2 * (π * x) by ring, Real.sin_two_mul]
  ring

private lemma iteratedDeriv_sin_pi_sq_at_int (m : ℤ) :
    Real.sin (π * (m : ℝ)) ^ 2 = 0 ∧
      deriv (fun t : ℝ ↦ Real.sin (π * t) ^ 2) (m : ℝ) = 0 ∧
      iteratedDeriv 2 (fun t : ℝ ↦ Real.sin (π * t) ^ 2) (m : ℝ) = 2 * π ^ 2 ∧
      iteratedDeriv 3 (fun t : ℝ ↦ Real.sin (π * t) ^ 2) (m : ℝ) = 0 := by
  have h1 : deriv (fun u : ℝ ↦ Real.sin (π * u) ^ 2) =
      fun t ↦ π * Real.sin (2 * π * t) := funext fun t ↦ (hasDerivAt_sin_pi_sq t).deriv
  have h2_hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ π * Real.sin (2 * π * u))
      (2 * π ^ 2 * Real.cos (2 * π * t)) t := fun t ↦ by
    have hl : HasDerivAt (fun u : ℝ ↦ 2 * π * u) (2 * π) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 * π)
    convert (hl.sin).const_mul π using 1
    ring
  have h2 : iteratedDeriv 2 (fun u : ℝ ↦ Real.sin (π * u) ^ 2) =
      fun t ↦ 2 * π ^ 2 * Real.cos (2 * π * t) := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    exact (h2_hd t).deriv
  have h3_hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ 2 * π ^ 2 * Real.cos (2 * π * u))
      (-4 * π ^ 3 * Real.sin (2 * π * t)) t := fun t ↦ by
    have hl : HasDerivAt (fun u : ℝ ↦ 2 * π * u) (2 * π) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 * π)
    convert (hl.cos).const_mul (2 * π ^ 2) using 1
    ring
  have h3 : iteratedDeriv 3 (fun u : ℝ ↦ Real.sin (π * u) ^ 2) =
      fun t ↦ -4 * π ^ 3 * Real.sin (2 * π * t) := by
    ext t
    rw [iteratedDeriv_succ, h2]
    exact (h3_hd t).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_comm, Real.sin_int_mul_pi, zero_pow two_ne_zero]
  · rw [h1]; dsimp only
    rw [show 2 * π * (m : ℝ) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring,
      Real.sin_int_mul_pi, mul_zero]
  · rw [h2]; dsimp only
    rw [show 2 * π * (m : ℝ) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring,
      show ((2 * m : ℤ) : ℝ) * π = (m : ℝ) * (2 * π) by push_cast; ring]
    rw [← zero_add ((m : ℝ) * (2 * π)), Real.cos_add_int_mul_two_pi, Real.cos_zero]
    ring
  · rw [h3]; dsimp only
    rw [show 2 * π * (m : ℝ) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring,
      Real.sin_int_mul_pi, mul_zero]

private lemma iteratedDeriv_mul_three {f g : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (x : ℝ) :
    iteratedDeriv 3 (fun t ↦ f t * g t) x =
      iteratedDeriv 3 f x * g x + 3 * iteratedDeriv 2 f x * deriv g x +
        3 * deriv f x * iteratedDeriv 2 g x + f x * iteratedDeriv 3 g x := by
  change iteratedDeriv 3 (f * g) x = _
  rw [iteratedDeriv_mul (hf.contDiffAt.of_le le_rfl) (hg.contDiffAt.of_le le_rfl),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
    Nat.choose_one_right, Nat.cast_ofNat, Nat.choose_succ_self_right, Nat.choose_self]
  norm_num [Nat.choose, iteratedDeriv_one]
  ring

private lemma iteratedDeriv_mul_two {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : ℝ) :
    iteratedDeriv 2 (fun t ↦ f t * g t) x =
      iteratedDeriv 2 f x * g x + 2 * deriv f x * deriv g x + f x * iteratedDeriv 2 g x := by
  change iteratedDeriv 2 (f * g) x = _
  rw [iteratedDeriv_mul (hf.contDiffAt.of_le le_rfl) (hg.contDiffAt.of_le le_rfl),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
    Nat.choose_one_right, Nat.cast_ofNat, Nat.choose_self]
  norm_num [Nat.choose, iteratedDeriv_one]
  ring

/-- Local evenness around multiples of $i$: when $i \mid m$, $\phi_i(m - \eta) = \phi_i(m + \eta)$
for all $\eta \in \mathbb{R}$. -/
theorem phiReal_int_sub_of_dvd {m : ℤ} {i : ℕ} (hdvd : (i : ℤ) ∣ m) (η : ℝ) :
    phiReal ((m : ℝ) - η) i = phiReal ((m : ℝ) + η) i := by
  rcases hdvd with ⟨k, rfl⟩
  calc phiReal (((i : ℤ) * k : ℤ) - η) i
    _ = phiReal (-η + (i : ℝ) * (k : ℝ)) i := by push_cast; ring_nf
    _ = phiReal (-η) i := phiReal_add_mul_int (-η) i k
    _ = phiReal η i := phiReal_neg η i
    _ = phiReal (η + (i : ℝ) * (k : ℝ)) i := (phiReal_add_mul_int η i k).symm
    _ = phiReal (((i : ℤ) * k : ℤ) + η) i := by push_cast; ring_nf

/-- Nonvanishing of $\sin(\pi m / i)$ when $i \ge 1$ and $i \nmid m$. -/
theorem sin_pi_div_ne_zero_of_not_dvd {m : ℤ} {i : ℕ} (hi : 1 ≤ i) (hdvd : ¬ (i : ℤ) ∣ m) :
    Real.sin (π * (m : ℝ) / (i : ℝ)) ≠ 0 := by
  intro hsin
  rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm : (m : ℝ) = ((i : ℤ) * k : ℤ) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    calc π * (m : ℝ) = (i : ℝ) * (π * (m : ℝ) / (i : ℝ)) := by field_simp [hi0]
      _ = (i : ℝ) * ((k : ℝ) * π) := by rw [hk]
      _ = π * (((i : ℤ) * k : ℤ) : ℝ) := by push_cast; ring
  exact hdvd ⟨k, by exact_mod_cast hm⟩

private lemma sin_pi_mul_div_ne_zero {i : ℕ} (hi : 1 ≤ i) {η : ℝ} (h0 : η ≠ 0) (hη : |η| < 1) :
    Real.sin (π * η / (i : ℝ)) ≠ 0 := by
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hlt : |π * η / (i : ℝ)| < π := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hi_pos]
    have h1 : π * |η| / (i : ℝ) ≤ π * |η| := div_le_self (by positivity) hiR
    have h2 : π * |η| < π := mul_lt_of_lt_one_right Real.pi_pos hη
    linarith
  intro hsin
  rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul] at hk
    exact div_ne_zero (mul_ne_zero Real.pi_ne_zero h0) hi0 hk.symm
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  have hk_eq : |π * η / (i : ℝ)| = |(k : ℝ)| * π := by
    rw [← hk, abs_mul, abs_of_pos Real.pi_pos]
  have hge : π ≤ |(k : ℝ)| * π := le_mul_of_one_le_left Real.pi_pos.le hk1
  linarith

private lemma phiReal_not_dvd_derivs {m : ℤ} {i : ℕ} (hi : 1 ≤ i) (hdvd : ¬ (i : ℤ) ∣ m) :
    deriv (fun x ↦ phiReal x i) (m : ℝ) = 0 ∧
      iteratedDeriv 2 (fun x ↦ phiReal x i) (m : ℝ) =
        2 * π ^ 2 / ((i : ℝ) ^ 2 * Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2) ∧
      iteratedDeriv 3 (fun x ↦ phiReal x i) (m : ℝ) =
        -(12 * π ^ 3 * Real.cos (π * (m : ℝ) / (i : ℝ))) /
          ((i : ℝ) ^ 3 * Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 3) := by
  let h : ℝ → ℝ := fun t ↦ (i : ℝ) ^ 2 * Real.sin (π * t / (i : ℝ)) ^ 2
  let g : ℝ → ℝ := fun t ↦ Real.sin (π * t) ^ 2
  have h_eq : (fun t ↦ h t * phiReal t i) = g := funext fun t ↦ sin_sq_mul_phiReal t hi
  have hh_cd : ContDiff ℝ 3 h := by
    change ContDiff ℝ 3 (fun t ↦ (i : ℝ) ^ 2 * Real.sin (π * t / (i : ℝ)) ^ 2)
    fun_prop
  have hphi_cd : ContDiff ℝ 3 (fun t ↦ phiReal t i) := contDiff_phiReal i
  have hphi0 : phiReal (m : ℝ) i = 0 := by
    rw [phiReal_intCast]
    simp [hdvd]
  have hsin_ne : Real.sin (π * (m : ℝ) / (i : ℝ)) ≠ 0 := sin_pi_div_ne_zero_of_not_dvd hi hdvd
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hh_ne : h (m : ℝ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hi0) (pow_ne_zero 2 hsin_ne)
  obtain ⟨_, hg1, hg2, hg3⟩ := iteratedDeriv_sin_pi_sq_at_int m
  have hd1 : deriv (fun t ↦ h t * phiReal t i) (m : ℝ) = deriv g (m : ℝ) := by rw [h_eq]
  rw [deriv_fun_mul (hh_cd.differentiable (by decide) (m : ℝ))
    (hphi_cd.differentiable (by decide) (m : ℝ)), hg1, hphi0, mul_zero, zero_add] at hd1
  have hphi1 : deriv (fun x ↦ phiReal x i) (m : ℝ) = 0 := (mul_eq_zero.mp hd1).resolve_left hh_ne
  have hd2 : iteratedDeriv 2 (fun t ↦ h t * phiReal t i) (m : ℝ) =
      iteratedDeriv 2 g (m : ℝ) := by rw [h_eq]
  rw [iteratedDeriv_mul_two (hh_cd.of_le (by decide)) (hphi_cd.of_le (by decide)),
    hphi0, hphi1, hg2, mul_zero, mul_zero, zero_add, zero_add] at hd2
  have hphi2 : iteratedDeriv 2 (fun x ↦ phiReal x i) (m : ℝ) =
      2 * π ^ 2 / ((i : ℝ) ^ 2 * Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2) :=
    eq_div_of_mul_eq hh_ne (by rw [mul_comm]; exact hd2)
  have hd3 : iteratedDeriv 3 (fun t ↦ h t * phiReal t i) (m : ℝ) =
      iteratedDeriv 3 g (m : ℝ) := by rw [h_eq]
  rw [iteratedDeriv_mul_three hh_cd hphi_cd, hphi0, hphi1, hg3] at hd3
  simp only [mul_zero, zero_add] at hd3
  have hh1 : deriv h (m : ℝ) =
      2 * π * (i : ℝ) * Real.sin (π * (m : ℝ) / (i : ℝ)) * Real.cos (π * (m : ℝ) / (i : ℝ)) := by
    rw [(hasDerivAt_sin_sq_div i (m : ℝ)).deriv]
    field_simp [hi0]
  have hphi3 : iteratedDeriv 3 (fun x ↦ phiReal x i) (m : ℝ) =
      -(12 * π ^ 3 * Real.cos (π * (m : ℝ) / (i : ℝ))) /
        ((i : ℝ) ^ 3 * Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 3) := by
    apply eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero 3 hi0) (pow_ne_zero 3 hsin_ne))
    have hmul : h (m : ℝ) * iteratedDeriv 3 (fun x ↦ phiReal x i) (m : ℝ) =
        -(3 * deriv h (m : ℝ) * iteratedDeriv 2 (fun x ↦ phiReal x i) (m : ℝ)) := by
      linear_combination hd3
    rw [hh1, hphi2] at hmul
    calc iteratedDeriv 3 (fun x ↦ phiReal x i) (m : ℝ) *
          ((i : ℝ) ^ 3 * Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 3)
      _ = (i : ℝ) * Real.sin (π * (m : ℝ) / (i : ℝ)) *
            (h (m : ℝ) * iteratedDeriv 3 (fun x ↦ phiReal x i) (m : ℝ)) := by
          dsimp [h]; ring
      _ = (i : ℝ) * Real.sin (π * (m : ℝ) / (i : ℝ)) *
            -(3 * (2 * π * (i : ℝ) * Real.sin (π * (m : ℝ) / (i : ℝ)) *
              Real.cos (π * (m : ℝ) / (i : ℝ))) *
              (2 * π ^ 2 / ((i : ℝ) ^ 2 * Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2))) := by rw [hmul]
      _ = -(12 * π ^ 3 * Real.cos (π * (m : ℝ) / (i : ℝ))) := by
          field_simp [hi0, hsin_ne]
          ring
  exact ⟨hphi1, hphi2, hphi3⟩

/-- Sinc-quotient representation
$\phi_i(\eta) = (\mathrm{sinc}(\pi\eta)/\mathrm{sinc}(\pi\eta/i))^2$ for $|\eta| < 1$ and $i \ge 1$.
-/
theorem phiReal_eq_sinc_div_sq_near {i : ℕ} (hi : 1 ≤ i) {η : ℝ} (hη : |η| < 1) :
    phiReal η i = (Real.sinc (π * η) / Real.sinc (π * η / (i : ℝ))) ^ 2 := by
  by_cases h0 : η = 0
  · subst h0; simp [hi]
  · have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpiη : π * η ≠ 0 := mul_ne_zero Real.pi_ne_zero h0
    have hpiη_i : π * η / (i : ℝ) ≠ 0 := div_ne_zero hpiη hi0
    have hsin_ne : Real.sin (π * η / (i : ℝ)) ≠ 0 := sin_pi_mul_div_ne_zero hi h0 hη
    rw [phiReal_eq_sin_div_sq hi hsin_ne, Real.sinc_of_ne_zero hpiη,
      Real.sinc_of_ne_zero hpiη_i]
    field_simp [hi0, hpiη, hsin_ne]

private lemma sinc_comp_derivs_zero (c : ℝ) :
    Real.sinc (c * 0) = 1 ∧
      deriv (fun t : ℝ ↦ Real.sinc (c * t)) 0 = 0 ∧
      iteratedDeriv 2 (fun t : ℝ ↦ Real.sinc (c * t)) 0 = -c ^ 2 / 3 ∧
      iteratedDeriv 3 (fun t : ℝ ↦ Real.sinc (c * t)) 0 = 0 := by
  have hc : ContDiff ℝ 3 Real.sinc := PaperLib.Real.contDiff_sinc.of_le le_top
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [← iteratedDeriv_one, congrFun (iteratedDeriv_comp_const_mul (hc.of_le (by decide)) c) 0,
      mul_zero, iteratedDeriv_one, PaperLib.Real.deriv_sinc_zero, mul_zero]
  · rw [congrFun (iteratedDeriv_comp_const_mul (hc.of_le (by decide)) c) 0, mul_zero,
      PaperLib.Real.iteratedDeriv_two_sinc_zero]
    ring
  · rw [congrFun (iteratedDeriv_comp_const_mul hc c) 0, mul_zero,
      PaperLib.Real.iteratedDeriv_three_sinc_zero, mul_zero]

private lemma phiReal_dvd_derivs {m : ℤ} {i : ℕ} (hi : 1 ≤ i) (hdvd : (i : ℤ) ∣ m) :
    deriv (fun x ↦ phiReal x i) (m : ℝ) = 0 ∧
      iteratedDeriv 2 (fun x ↦ phiReal x i) (m : ℝ) =
        -(2 * π ^ 2 / 3) * (1 - 1 / (i : ℝ) ^ 2) ∧
      iteratedDeriv 3 (fun x ↦ phiReal x i) (m : ℝ) = 0 := by
  have hshift : (fun η : ℝ ↦ phiReal ((m : ℝ) + η) i) = fun η : ℝ ↦ phiReal η i := by
    rcases hdvd with ⟨k, rfl⟩
    ext η
    calc phiReal (((i : ℤ) * k : ℤ) + η) i
      _ = phiReal (η + (i : ℝ) * (k : ℝ)) i := by push_cast; ring_nf
      _ = phiReal η i := phiReal_add_mul_int η i k
  have hshift_deriv : ∀ n : ℕ,
      iteratedDeriv n (fun x ↦ phiReal x i) (m : ℝ) = iteratedDeriv n (fun η ↦ phiReal η i) 0 :=
    fun n ↦ by
      rw [show (m : ℝ) = (m : ℝ) + 0 by ring]
      exact (congrFun (iteratedDeriv_comp_const_add (n := n) (f := fun x ↦ phiReal x i)
        (s := (m : ℝ))) 0).symm.trans (by rw [hshift])
  have h1 : deriv (fun x ↦ phiReal x i) (m : ℝ) = 0 := by
    have heq : (fun t : ℝ ↦ phiReal ((m : ℝ) - t) i) = fun t : ℝ ↦ phiReal ((m : ℝ) + t) i :=
      funext (phiReal_int_sub_of_dvd hdvd)
    have hd := congrFun (congrArg deriv heq) 0
    have hL : deriv (fun t : ℝ ↦ phiReal ((m : ℝ) - t) i) 0 =
        -deriv (fun x ↦ phiReal x i) (m : ℝ) := by
      rw [← iteratedDeriv_one]
      exact (congrFun (iteratedDeriv_comp_const_sub (n := 1) (f := fun x ↦ phiReal x i)
        (s := (m : ℝ))) 0).trans (by simp [iteratedDeriv_one])
    have hR : deriv (fun t : ℝ ↦ phiReal ((m : ℝ) + t) i) 0 =
        deriv (fun x ↦ phiReal x i) (m : ℝ) := by
      rw [← iteratedDeriv_one]
      exact (congrFun (iteratedDeriv_comp_const_add (n := 1) (f := fun x ↦ phiReal x i)
        (s := (m : ℝ))) 0).trans (by simp [iteratedDeriv_one])
    linarith
  have h3 : iteratedDeriv 3 (fun x ↦ phiReal x i) (m : ℝ) = 0 := by
    have heq : (fun t : ℝ ↦ phiReal ((m : ℝ) - t) i) = fun t : ℝ ↦ phiReal ((m : ℝ) + t) i :=
      funext (phiReal_int_sub_of_dvd hdvd)
    have hd := congrFun (congrArg (iteratedDeriv 3) heq) 0
    have hL : iteratedDeriv 3 (fun t : ℝ ↦ phiReal ((m : ℝ) - t) i) 0 =
        -iteratedDeriv 3 (fun x ↦ phiReal x i) (m : ℝ) :=
      (congrFun (iteratedDeriv_comp_const_sub (n := 3) (f := fun x ↦ phiReal x i)
        (s := (m : ℝ))) 0).trans (by norm_num)
    have hR : iteratedDeriv 3 (fun t : ℝ ↦ phiReal ((m : ℝ) + t) i) 0 =
        iteratedDeriv 3 (fun x ↦ phiReal x i) (m : ℝ) :=
      (congrFun (iteratedDeriv_comp_const_add (n := 3) (f := fun x ↦ phiReal x i)
        (s := (m : ℝ))) 0).trans (by simp)
    linarith
  let u : ℝ → ℝ := fun η ↦ Real.sinc (π * η)
  let v : ℝ → ℝ := fun η ↦ Real.sinc (π / (i : ℝ) * η)
  have hu_cd : ContDiff ℝ 2 u :=
    (PaperLib.Real.contDiff_sinc.comp (contDiff_const.mul contDiff_id)).of_le le_top
  have hv_cd : ContDiff ℝ 2 v :=
    (PaperLib.Real.contDiff_sinc.comp (contDiff_const.mul contDiff_id)).of_le le_top
  have hphi_cd : ContDiff ℝ 2 (fun η ↦ phiReal η i) := contDiff_phiReal i
  have hev : (fun η ↦ phiReal η i * (v η) ^ 2) =ᶠ[𝓝 0] fun η ↦ (u η) ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with η hη
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη
    rw [phiReal_eq_sinc_div_sq_near hi hη]
    have hv_ne : v η ≠ 0 := by
      dsimp [v]
      rw [show π / (i : ℝ) * η = π * η / (i : ℝ) by ring]
      by_cases h0 : η = 0
      · simp [h0]
      · have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero Real.pi_ne_zero h0) hi0)]
        exact div_ne_zero (sin_pi_mul_div_ne_zero hi h0 hη)
          (div_ne_zero (mul_ne_zero Real.pi_ne_zero h0) hi0)
    have hv_ne' : Real.sinc (π * η / (i : ℝ)) ≠ 0 := by
      simpa [v, show π / (i : ℝ) * η = π * η / (i : ℝ) by ring] using hv_ne
    dsimp [u, v]
    rw [show π / (i : ℝ) * η = π * η / (i : ℝ) by ring, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero 2 hv_ne')]
  have hd2_eq := hev.iteratedDeriv_eq 2
  obtain ⟨hu0, hu1, hu2, _⟩ := sinc_comp_derivs_zero π
  obtain ⟨hv0, hv1, hv2, _⟩ := sinc_comp_derivs_zero (π / (i : ℝ))
  have hv_sq_0 : v 0 ^ 2 = 1 := by change Real.sinc (π / (i : ℝ) * 0) ^ 2 = 1; rw [hv0]; norm_num
  have hv_sq_1 : deriv (fun η ↦ v η ^ 2) 0 = 0 := by
    have hsq : (fun η ↦ v η ^ 2) = fun η ↦ v η * v η := funext fun η ↦ sq _
    rw [hsq, deriv_fun_mul (hv_cd.differentiable (by decide) 0)
      (hv_cd.differentiable (by decide) 0)]
    dsimp only [v]
    simp [hv1]
  have hv_sq_2 : iteratedDeriv 2 (fun η ↦ v η ^ 2) 0 = -(2 * π ^ 2 / (3 * (i : ℝ) ^ 2)) := by
    have hsq : (fun η ↦ v η ^ 2) = fun η ↦ v η * v η := funext fun η ↦ sq _
    rw [hsq, iteratedDeriv_mul_two hv_cd hv_cd]
    dsimp only [v]
    rw [hv0, hv1, hv2]
    ring
  have hu_sq_2 : iteratedDeriv 2 (fun η ↦ u η ^ 2) 0 = -(2 * π ^ 2 / 3) := by
    have hsq : (fun η ↦ u η ^ 2) = fun η ↦ u η * u η := funext fun η ↦ sq _
    rw [hsq, iteratedDeriv_mul_two hu_cd hu_cd]
    dsimp only [u]
    rw [hu0, hu1, hu2]
    ring
  have hphi0 : phiReal 0 i = 1 := phiReal_zero_left hi
  have hphi1_0 : deriv (fun η ↦ phiReal η i) 0 = 0 := by
    have hev1 : (fun η ↦ phiReal (-η) i) = fun η ↦ phiReal η i := funext fun η ↦ phiReal_neg η i
    have hd := congrFun (congrArg deriv hev1) 0
    have hL : deriv (fun η ↦ phiReal (-η) i) 0 = -deriv (fun η ↦ phiReal η i) 0 := by
      rw [← iteratedDeriv_one, iteratedDeriv_comp_neg 1 (fun η ↦ phiReal η i) 0]
      norm_num [iteratedDeriv_one]
    linarith
  rw [iteratedDeriv_mul_two hphi_cd (hv_cd.pow 2), hphi0, hphi1_0, hv_sq_0, hv_sq_1, hv_sq_2,
    hu_sq_2] at hd2_eq
  have h2_0 : iteratedDeriv 2 (fun η ↦ phiReal η i) 0 =
      -(2 * π ^ 2 / 3) * (1 - 1 / (i : ℝ) ^ 2) := by
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    linear_combination hd2_eq
  rw [← hshift_deriv 2] at h2_0
  exact ⟨h1, h2_0, h3⟩

/-- First derivative at any integer vanishes: $\phi_i'(m) = 0$. -/
@[simp] theorem deriv_phiReal_intCast (m : ℤ) (i : ℕ) :
    deriv (fun x ↦ phiReal x i) (m : ℝ) = 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · by_cases hdvd : (i : ℤ) ∣ m
    · exact (phiReal_dvd_derivs hi hdvd).1
    · exact (phiReal_not_dvd_derivs hi hdvd).1

/-- Exact second derivative at an integer (`lem:second-derivatives` item 1):
when $i \ge 1$ and $i \nmid m$, $\phi_i''(m) = \frac{2\pi^2}{i^2 \sin^2(\pi m / i)}$. -/
theorem iteratedDeriv_two_phiReal_of_not_dvd {m : ℤ} {i : ℕ} (hi : 1 ≤ i)
    (hdvd : ¬ (i : ℤ) ∣ m) :
    iteratedDeriv 2 (fun x ↦ phiReal x i) (m : ℝ) =
      2 * π ^ 2 / ((i : ℝ) ^ 2 * Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2) :=
  (phiReal_not_dvd_derivs hi hdvd).2.1

/-- Positivity of $\phi_i''(m)$ for $i \nmid m$. -/
theorem iteratedDeriv_two_phiReal_pos_of_not_dvd {m : ℤ} {i : ℕ} (hi : 1 ≤ i)
    (hdvd : ¬ (i : ℤ) ∣ m) :
    0 < iteratedDeriv 2 (fun x ↦ phiReal x i) (m : ℝ) := by
  rw [iteratedDeriv_two_phiReal_of_not_dvd hi hdvd]
  have hi0 : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hsin : Real.sin (π * (m : ℝ) / (i : ℝ)) ≠ 0 := sin_pi_div_ne_zero_of_not_dvd hi hdvd
  positivity

/-- Lower bound $|\sin(\pi m / i)| \ge 2 / i$ for $i \ge 2$ and $i \nmid m$. -/
theorem two_div_le_abs_sin_pi_div_of_not_dvd {m : ℤ} {i : ℕ} (hi : 2 ≤ i)
    (hdvd : ¬ (i : ℤ) ∣ m) :
    2 / (i : ℝ) ≤ |Real.sin (π * (m : ℝ) / (i : ℝ))| := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  let q : ℝ := (m : ℝ) / (i : ℝ)
  let k : ℤ := round q
  have hqk : |q - (k : ℝ)| ≤ 1 / 2 := abs_sub_round q
  have hne : 1 ≤ |m - k * (i : ℤ)| :=
    Int.one_le_abs (fun h ↦ hdvd ⟨k, by linarith⟩)
  have hqk_lb : 1 / (i : ℝ) ≤ |q - (k : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ) * (i : ℝ)| := by exact_mod_cast hne
    have hdiff : q - (k : ℝ) = ((m : ℝ) - (k : ℝ) * (i : ℝ)) / (i : ℝ) := by
      dsimp [q]; field_simp [hi_pos.ne']
    rw [hdiff, abs_div, abs_of_pos hi_pos]
    exact div_le_div_of_nonneg_right h1 hi_pos.le
  let u : ℝ := π * (q - (k : ℝ))
  have hu_le : |u| ≤ π / 2 := by
    dsimp [u]; rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  have hsin_eq : |Real.sin (π * (m : ℝ) / (i : ℝ))| = |Real.sin u| := by
    have harg : π * (m : ℝ) / (i : ℝ) = u + (k : ℝ) * π := by dsimp [u, q]; ring
    rw [harg, Real.sin_add_int_mul_pi, abs_mul]
    simp
  have hmul : 2 / π * |u| ≤ |Real.sin u| := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0] at hu_le ⊢
      have hm := Real.mul_le_sin hu0 hu_le
      have hsin0 : 0 ≤ Real.sin u :=
        Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
      rwa [abs_of_nonneg hsin0]
    · rw [abs_of_nonpos hu0] at hu_le ⊢
      have hm := Real.mul_le_sin (neg_nonneg.mpr hu0) hu_le
      rw [Real.sin_neg] at hm
      have hnegu : 0 ≤ -u := neg_nonneg.mpr hu0
      have hpos : 0 ≤ 2 / π * -u := by positivity
      have hsin0 : Real.sin u ≤ 0 := by linarith
      rw [abs_of_nonpos hsin0]
      exact hm
  rw [hsin_eq]
  have h2u : 2 / (i : ℝ) ≤ 2 / π * |u| := by
    dsimp [u]
    rw [abs_mul, abs_of_pos Real.pi_pos, show 2 / π * (π * |q - (k : ℝ)|) =
      2 * |q - (k : ℝ)| by field_simp [Real.pi_ne_zero]]
    calc 2 / (i : ℝ) = 2 * (1 / (i : ℝ)) := by ring
      _ ≤ 2 * |q - (k : ℝ)| := by gcongr
  exact h2u.trans hmul

/-- Uniform upper bound $\phi_i''(m) \le \pi^2 / 2$ for $i \ge 2$ and $i \nmid m$. -/
theorem iteratedDeriv_two_phiReal_le_of_not_dvd {m : ℤ} {i : ℕ} (hi : 2 ≤ i)
    (hdvd : ¬ (i : ℤ) ∣ m) :
    iteratedDeriv 2 (fun x ↦ phiReal x i) (m : ℝ) ≤ π ^ 2 / 2 := by
  rw [iteratedDeriv_two_phiReal_of_not_dvd (by omega) hdvd]
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlb := two_div_le_abs_sin_pi_div_of_not_dvd hi hdvd
  have hsq : 4 ≤ (i : ℝ) ^ 2 * Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2 := by
    have h1 : (2 / (i : ℝ)) ^ 2 ≤ Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hlb 2
    calc (4 : ℝ) = (i : ℝ) ^ 2 * (2 / (i : ℝ)) ^ 2 := by field_simp [hi_pos.ne']; ring
      _ ≤ (i : ℝ) ^ 2 * Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2 := by gcongr
  calc 2 * π ^ 2 / ((i : ℝ) ^ 2 * Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 2)
    _ ≤ 2 * π ^ 2 / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hsq
    _ = π ^ 2 / 2 := by ring

/-- Exact second derivative at an integer (`lem:second-derivatives` item 2):
when $i \ge 1$ and $i \mid m$, $\phi_i''(m) = -\frac{2\pi^2}{3}(1 - i^{-2})$. -/
theorem iteratedDeriv_two_phiReal_of_dvd {m : ℤ} {i : ℕ} (hi : 1 ≤ i) (hdvd : (i : ℤ) ∣ m) :
    iteratedDeriv 2 (fun x ↦ phiReal x i) (m : ℝ) =
      -(2 * π ^ 2 / 3) * (1 - 1 / (i : ℝ) ^ 2) :=
  (phiReal_dvd_derivs hi hdvd).2.1

/-- Negativity and lower bound $-\frac{2\pi^2}{3} \le \phi_i''(m) < 0$ for $i \ge 2$, $i \mid m$. -/
theorem iteratedDeriv_two_phiReal_neg_of_dvd {m : ℤ} {i : ℕ} (hi : 2 ≤ i) (hdvd : (i : ℤ) ∣ m) :
    -(2 * π ^ 2 / 3) ≤ iteratedDeriv 2 (fun x ↦ phiReal x i) (m : ℝ) ∧
      iteratedDeriv 2 (fun x ↦ phiReal x i) (m : ℝ) < 0 := by
  rw [iteratedDeriv_two_phiReal_of_dvd (by omega) hdvd]
  have hi2 : (4 : ℝ) ≤ (i : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    nlinarith
  have h1 : 0 < 1 - 1 / (i : ℝ) ^ 2 := by
    have : 1 / (i : ℝ) ^ 2 ≤ 1 / 4 := by gcongr
    linarith
  have h2 : 1 - 1 / (i : ℝ) ^ 2 ≤ 1 := by
    have : 0 ≤ 1 / (i : ℝ) ^ 2 := by positivity
    linarith
  constructor
  · nlinarith [sq_pos_of_pos Real.pi_pos]
  · exact mul_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos Real.pi_pos]) h1

/-- Exact third derivative at an integer when $i \mid m$: $\phi_i'''(m) = 0$. -/
theorem iteratedDeriv_three_phiReal_of_dvd {m : ℤ} {i : ℕ} (hi : 1 ≤ i) (hdvd : (i : ℤ) ∣ m) :
    iteratedDeriv 3 (fun x ↦ phiReal x i) (m : ℝ) = 0 :=
  (phiReal_dvd_derivs hi hdvd).2.2

/-- Exact third derivative at an integer when $i \nmid m$:
$\phi_i'''(m) = -12\pi^3 \cos(\pi m / i) / (i^3 \sin^3(\pi m / i))$, which is nonzero whenever
$i \nmid 2m$ (showing that `lem:second-derivatives` item 1 has $O(|\eta|^3)$ remainder rather than
$O(\eta^4)$ in general). -/
theorem iteratedDeriv_three_phiReal_of_not_dvd {m : ℤ} {i : ℕ} (hi : 1 ≤ i)
    (hdvd : ¬ (i : ℤ) ∣ m) :
    iteratedDeriv 3 (fun x ↦ phiReal x i) (m : ℝ) =
      -(12 * π ^ 3 * Real.cos (π * (m : ℝ) / (i : ℝ))) /
        ((i : ℝ) ^ 3 * Real.sin (π * (m : ℝ) / (i : ℝ)) ^ 3) :=
  (phiReal_not_dvd_derivs hi hdvd).2.2

end Papers.arxiv_2509_12297

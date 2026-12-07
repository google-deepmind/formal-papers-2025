module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Carley, "Numerical evaluation of
   the Kirchhoff-Helmholtz integral outside a sphere", arXiv:2506.04809,
   https://arxiv.org/abs/2506.04809, DOI: https://doi.org/10.1121/10.0039386. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
public import Mathlib.Data.Matrix.Basic

import Papers.arxiv_2506_04809.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Spherical Harmonic Expansion, Coefficient Recovery, and Algorithms 1--2

Formalizes the real spherical harmonic basis using normalized associated Legendre functions
$\bar{P}_n^m$ (Eq. (8), `Manuscript.tex:379-388`), Fourier--Legendre expansion coefficients
(Eqs. (7), (9a)-(9b), `Manuscript.tex:368-411`), full biorthogonality and exact
coefficient recovery on finite expansions up to degree $N_S$, and the Lebedev quadrature
analysis matrix $\mathbf{A}$ (Algorithm 1), evaluation vector $\mathbf{b}(\theta, \phi)$
(Algorithm 2), and interpolant $\mathbf{b}(\theta, \phi) \cdot (\mathbf{A}\mathbf{f})$
(Eqs. (11)-(13), `Manuscript.tex:433-456`).
-/

public section

noncomputable section

open Finset Matrix SphericalHarmonic
open scoped Real

namespace Papers.arxiv_2506_04809

/-! ### Normalized associated Legendre functions and real spherical harmonics -/

/-- Normalized associated Legendre function
$\bar{P}_n^m(\theta) = \left[\frac{2n+1}{2}\frac{(n-m)!}{(n+m)!}\right]^{1/2} P_n^m(\cos\theta)$
(Eq. (8), `Manuscript.tex:379-388`). -/
@[expose] def carleyAssocLegendreBar (n m : ℕ) (θ : ℝ) : ℝ :=
  Real.sqrt (((2 * (n : ℝ) + 1) / 2) * (((n - m).factorial : ℝ) / ((n + m).factorial : ℝ))) *
    Real.assocLegendreUnsigned n (m : ℤ) (Real.cos θ)

theorem carleyAssocLegendreBar_def (n m : ℕ) (θ : ℝ) :
    carleyAssocLegendreBar n m θ =
      Real.sqrt (((2 * (n : ℝ) + 1) / 2) * (((n - m).factorial : ℝ) / ((n + m).factorial : ℝ))) *
        Real.assocLegendreUnsigned n (m : ℤ) (Real.cos θ) := rfl

/-- Bridge between `carleyAssocLegendreBar` and `SphericalHarmonic.normFactor` for $m \le n$. -/
theorem carleyAssocLegendreBar_eq_bridge {n m : ℕ} (hm : m ≤ n) (θ : ℝ) :
    carleyAssocLegendreBar n m θ =
      (-1 : ℝ) ^ m * Real.sqrt (2 * Real.pi) *
        (SphericalHarmonic.normFactor n (m : ℤ) * Real.assocLegendre n (m : ℤ) (Real.cos θ)) := by
  have hle : |(m : ℤ)| ≤ (n : ℤ) := by rw [abs_of_nonneg (Int.natCast_nonneg m)]; exact_mod_cast hm
  rw [carleyAssocLegendreBar_def, SphericalHarmonic.normFactor_of_abs_le hle,
    Real.assocLegendre_eq_neg_one_pow_mul_unsigned n (Int.natCast_nonneg m), Int.toNat_natCast]
  have hsq : Real.sqrt (2 * Real.pi) *
      Real.sqrt (((2 * (n : ℝ) + 1) * ((n - (m : ℤ)).toNat.factorial : ℝ)) /
        (4 * Real.pi * ((n + (m : ℤ)).toNat.factorial : ℝ))) =
      Real.sqrt (((2 * (n : ℝ) + 1) / 2) *
        (((n - m).factorial : ℝ) / ((n + m).factorial : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1
    rw [show ((n : ℤ) - (m : ℤ)).toNat = n - m by omega,
      show ((n : ℤ) + (m : ℤ)).toNat = n + m by omega]
    have hf : (((n + m).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [Real.pi_ne_zero, hf]; norm_num
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  rw [← hsq]; linear_combination -Real.sqrt (2 * Real.pi) * Real.sqrt
    (((2 * (n : ℝ) + 1) * ((n - (m : ℤ)).toNat.factorial : ℝ)) /
      (4 * Real.pi * ((n + (m : ℤ)).toNat.factorial : ℝ))) *
    Real.assocLegendreUnsigned n (m : ℤ) (Real.cos θ) * hsign

/-- Cosine real spherical harmonic $\bar{P}_n^m(\theta)\cos(m\phi)$
(Eq. (7), `Manuscript.tex:368-376`). -/
@[expose] def carleyHarmonicCos (n m : ℕ) (θ φ : ℝ) : ℝ :=
  carleyAssocLegendreBar n m θ * Real.cos ((m : ℝ) * φ)

theorem carleyHarmonicCos_def (n m : ℕ) (θ φ : ℝ) :
    carleyHarmonicCos n m θ φ = carleyAssocLegendreBar n m θ * Real.cos ((m : ℝ) * φ) := rfl

/-- Sine real spherical harmonic $\bar{P}_n^m(\theta)\sin(m\phi)$
(Eq. (7), `Manuscript.tex:368-376`). -/
@[expose] def carleyHarmonicSin (n m : ℕ) (θ φ : ℝ) : ℝ :=
  carleyAssocLegendreBar n m θ * Real.sin ((m : ℝ) * φ)

theorem carleyHarmonicSin_def (n m : ℕ) (θ φ : ℝ) :
    carleyHarmonicSin n m θ φ = carleyAssocLegendreBar n m θ * Real.sin ((m : ℝ) * φ) := rfl

theorem carleyHarmonicCos_eq_sphericalHarmonicRe {n m : ℕ} (hm : m ≤ n) (θ φ : ℝ) :
    carleyHarmonicCos n m θ φ =
      (-1 : ℝ) ^ m * Real.sqrt (2 * Real.pi) *
        SphericalHarmonic.sphericalHarmonicRe n (m : ℤ) φ θ := by
  rw [carleyHarmonicCos_def, carleyAssocLegendreBar_eq_bridge hm,
    SphericalHarmonic.sphericalHarmonicRe_eq]; push_cast; ring

theorem carleyHarmonicSin_eq_sphericalHarmonicIm {n m : ℕ} (hm : m ≤ n) (θ φ : ℝ) :
    carleyHarmonicSin n m θ φ =
      (-1 : ℝ) ^ m * Real.sqrt (2 * Real.pi) *
        SphericalHarmonic.sphericalHarmonicIm n (m : ℤ) φ θ := by
  rw [carleyHarmonicSin_def, carleyAssocLegendreBar_eq_bridge hm,
    SphericalHarmonic.sphericalHarmonicIm_eq]; push_cast; ring

/-! ### Spherical surface inner product, expansion coefficients, and exact recovery -/

/-- Spherical surface inner product
$\int_0^\pi (\int_0^{2\pi} u(\theta, \phi) v(\theta, \phi)\,d\phi)\sin\theta\,d\theta$. -/
@[expose] def carleySphereInner (u v : ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, (∫ φ in (0 : ℝ)..(2 * Real.pi), u θ φ * v θ φ) * Real.sin θ

theorem carleySphereInner_def (u v : ℝ → ℝ → ℝ) :
    carleySphereInner u v =
      ∫ θ in (0 : ℝ)..Real.pi,
        (∫ φ in (0 : ℝ)..(2 * Real.pi), u θ φ * v θ φ) * Real.sin θ := rfl

/-- Unscaled cosine expansion coefficient printed in Eq. (9a) (`Manuscript.tex:392-411`). -/
@[expose] def paperUnscaledCoeffA (n m : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  (if m = 0 then (1 / 2 : ℝ) else 1) * carleySphereInner (carleyHarmonicCos n m) f

theorem paperUnscaledCoeffA_def (n m : ℕ) (f : ℝ → ℝ → ℝ) :
    paperUnscaledCoeffA n m f =
      (if m = 0 then (1 / 2 : ℝ) else 1) * carleySphereInner (carleyHarmonicCos n m) f := rfl

/-- Unscaled sine expansion coefficient printed in Eq. (9b) (`Manuscript.tex:392-411`). -/
@[expose] def paperUnscaledCoeffB (n m : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  carleySphereInner (carleyHarmonicSin n m) f

theorem paperUnscaledCoeffB_def (n m : ℕ) (f : ℝ → ℝ → ℝ) :
    paperUnscaledCoeffB n m f = carleySphereInner (carleyHarmonicSin n m) f := rfl

/-- Repaired cosine expansion coefficient $a_{n,m}$ with the $1/\pi$ normalization factor. -/
@[expose] def carleyExactCoeffA (n m : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ((if m = 0 then (2 : ℝ) else 1) * Real.pi)⁻¹ * carleySphereInner (carleyHarmonicCos n m) f

theorem carleyExactCoeffA_def (n m : ℕ) (f : ℝ → ℝ → ℝ) :
    carleyExactCoeffA n m f =
      ((if m = 0 then (2 : ℝ) else 1) * Real.pi)⁻¹ *
        carleySphereInner (carleyHarmonicCos n m) f := rfl

/-- Repaired sine expansion coefficient $b_{n,m}$ with the $1/\pi$ normalization factor. -/
@[expose] def carleyExactCoeffB (n m : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  Real.pi⁻¹ * carleySphereInner (carleyHarmonicSin n m) f

theorem carleyExactCoeffB_def (n m : ℕ) (f : ℝ → ℝ → ℝ) :
    carleyExactCoeffB n m f = Real.pi⁻¹ * carleySphereInner (carleyHarmonicSin n m) f := rfl

private theorem carleyInner_eq_bridge {c₁ c₂ : ℝ} {u v U V : ℝ → ℝ → ℝ}
    (hu : ∀ θ φ, u θ φ = c₁ * U φ θ) (hv : ∀ θ φ, v θ φ = c₂ * V φ θ) :
    carleySphereInner u v = c₁ * c₂ * SphericalHarmonic.sphericalInnerReal U V := by
  rw [carleySphereInner_def, SphericalHarmonic.sphericalInnerReal_def,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hazim : (∫ φ in (0 : ℝ)..(2 * Real.pi), u θ φ * v θ φ) =
      c₁ * c₂ * ∫ φ in (0 : ℝ)..(2 * Real.pi), U φ θ * V φ θ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun φ _ ↦ by rw [hu, hv]; ring
  rw [hazim]; ring

private theorem sign_sqrt_two_pi_mul_self (m : ℕ) :
    ((-1 : ℝ) ^ m * Real.sqrt (2 * Real.pi)) * ((-1 : ℝ) ^ m * Real.sqrt (2 * Real.pi)) =
      2 * Real.pi := by
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  linear_combination (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * hsign + hsq

/-- Formalization note for Eqs. (9a)-(9b) (`Manuscript.tex:392-411`): for $f \equiv 1$,
$\bar{P}_0^0(\theta) \cdot \mathrm{paperUnscaledCoeffA}(0, 0, 1) = \pi \ne 1$. -/
theorem errata_cfft_constant_one_counterexample (θ φ : ℝ) :
    carleyHarmonicCos 0 0 θ φ * paperUnscaledCoeffA 0 0 (fun _ _ ↦ 1) = Real.pi ∧
      carleyHarmonicCos 0 0 θ φ * paperUnscaledCoeffA 0 0 (fun _ _ ↦ 1) ≠ 1 := by
  have hcos0 : ∀ t s : ℝ, carleyHarmonicCos 0 0 t s = Real.sqrt (1 / 2) := fun t s ↦ by
    rw [carleyHarmonicCos_def, carleyAssocLegendreBar_def, Real.assocLegendreUnsigned_natCast]
    simp [Nat.factorial]
  have hsqrt : Real.sqrt (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by rw [one_div, Real.sqrt_inv]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hcoeff : paperUnscaledCoeffA 0 0 (fun _ _ ↦ 1) = Real.sqrt 2 * Real.pi := by
    simp only [paperUnscaledCoeffA, carleySphereInner, ↓reduceIte, hcos0, mul_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi, hsqrt]
    field_simp [hs2]; rw [Real.sq_sqrt (by norm_num)]; ring
  have hval : carleyHarmonicCos 0 0 θ φ * paperUnscaledCoeffA 0 0 (fun _ _ ↦ 1) = Real.pi := by
    rw [hcos0, hcoeff, hsqrt]; field_simp [hs2]
  exact ⟨hval, by linarith [hval, Real.two_le_pi]⟩

/-- Formalization note for Eqs. (9a)-(9b) (`Manuscript.tex:392-411`): for
$f = \bar{P}_1^1(\theta)\sin\phi$, $\mathrm{paperUnscaledCoeffB}(1, 1, f) = \pi \ne 1$. -/
theorem errata_cfft_sine_counterexample :
    paperUnscaledCoeffB 1 1 (carleyHarmonicSin 1 1) = Real.pi ∧
      paperUnscaledCoeffB 1 1 (carleyHarmonicSin 1 1) ≠ 1 := by
  have hval : paperUnscaledCoeffB 1 1 (carleyHarmonicSin 1 1) = Real.pi := by
    have hs := carleyHarmonicSin_eq_sphericalHarmonicIm (n := 1) (m := 1) le_rfl
    rw [paperUnscaledCoeffB_def, carleyInner_eq_bridge hs hs,
      SphericalHarmonic.sphericalInnerReal_im_self le_rfl (by norm_num),
      sign_sqrt_two_pi_mul_self]; ring
  exact ⟨hval, by linarith [hval, Real.two_le_pi]⟩

/-- Exact cosine coefficient recovery under `carleyExactCoeffA` on `carleyHarmonicCos n m`. -/
theorem carleyExactCoeffA_harmonicCos {n' m' n m : ℕ} (hm' : m' ≤ n') (hm : m ≤ n) :
    carleyExactCoeffA n' m' (carleyHarmonicCos n m) = if n' = n ∧ m' = m then 1 else 0 := by
  rw [carleyExactCoeffA, carleyInner_eq_bridge (carleyHarmonicCos_eq_sphericalHarmonicRe hm')
    (carleyHarmonicCos_eq_sphericalHarmonicRe hm)]
  by_cases hmeq : m' = m
  · subst hmeq; by_cases hneq : n' = n
    · subst hneq
      have hle : |(m' : ℤ)| ≤ (n' : ℤ) := by
        rw [abs_of_nonneg (Int.natCast_nonneg m')]; exact_mod_cast hm'
      rw [SphericalHarmonic.sphericalInnerReal_re_self hle, sign_sqrt_two_pi_mul_self]
      simp only [Int.natCast_eq_zero, and_self, ↓reduceIte]
      split_ifs <;> field_simp [Real.pi_ne_zero]
    · rw [SphericalHarmonic.sphericalInnerReal_re_re_of_ne_degree _ hneq]; simp [hneq]
  · have habs : |(m' : ℤ)| ≠ |(m : ℤ)| := by simpa using hmeq
    rw [SphericalHarmonic.sphericalInnerReal_re_re_of_abs_ne _ _ habs]; simp [hmeq]

/-- Exact sine coefficient recovery under `carleyExactCoeffB` on `carleyHarmonicSin n m`. -/
theorem carleyExactCoeffB_harmonicSin {n' m' n m : ℕ} (hm' : m' ≤ n') (hm : m ≤ n) (hm0 : m ≠ 0) :
    carleyExactCoeffB n' m' (carleyHarmonicSin n m) = if n' = n ∧ m' = m then 1 else 0 := by
  rw [carleyExactCoeffB, carleyInner_eq_bridge (carleyHarmonicSin_eq_sphericalHarmonicIm hm')
    (carleyHarmonicSin_eq_sphericalHarmonicIm hm)]
  by_cases hmeq : m' = m
  · subst hmeq; by_cases hneq : n' = n
    · subst hneq
      have hle : |(m' : ℤ)| ≤ (n' : ℤ) := by
        rw [abs_of_nonneg (Int.natCast_nonneg m')]; exact_mod_cast hm'
      rw [SphericalHarmonic.sphericalInnerReal_im_self hle (Int.natCast_ne_zero.mpr hm0),
        sign_sqrt_two_pi_mul_self]
      simp only [and_self, ↓reduceIte]; field_simp [Real.pi_ne_zero]
    · rw [SphericalHarmonic.sphericalInnerReal_im_im_of_ne_degree _ hneq]; simp [hneq]
  · have habs : |(m' : ℤ)| ≠ |(m : ℤ)| := by simpa using hmeq
    rw [SphericalHarmonic.sphericalInnerReal_im_im_of_abs_ne _ _ habs]; simp [hmeq]

/-- Cross-parity orthogonality: `carleyExactCoeffA` vanishes on every `carleyHarmonicSin n m`. -/
theorem carleyExactCoeffA_harmonicSin {n' m' n m : ℕ} (hm' : m' ≤ n') (hm : m ≤ n) :
    carleyExactCoeffA n' m' (carleyHarmonicSin n m) = 0 := by
  rw [carleyExactCoeffA, carleyInner_eq_bridge (carleyHarmonicCos_eq_sphericalHarmonicRe hm')
    (carleyHarmonicSin_eq_sphericalHarmonicIm hm), SphericalHarmonic.sphericalInnerReal_re_im,
    mul_zero, mul_zero]

/-- Cross-parity orthogonality: `carleyExactCoeffB` vanishes on every `carleyHarmonicCos n m`. -/
theorem carleyExactCoeffB_harmonicCos {n' m' n m : ℕ} (hm' : m' ≤ n') (hm : m ≤ n) :
    carleyExactCoeffB n' m' (carleyHarmonicCos n m) = 0 := by
  rw [carleyExactCoeffB, carleyInner_eq_bridge (carleyHarmonicSin_eq_sphericalHarmonicIm hm')
    (carleyHarmonicCos_eq_sphericalHarmonicRe hm), SphericalHarmonic.sphericalInnerReal_comm,
    SphericalHarmonic.sphericalInnerReal_re_im, mul_zero, mul_zero]

/-! ### Exact coefficient recovery on finite spherical harmonic expansions -/

private theorem continuous_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ x ∈ s, Continuous (f x)) : Continuous fun t ↦ ∑ x ∈ s, f x t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private theorem integral_sum_cont {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ x ∈ s, Continuous (f x)) (a b : ℝ) :
    (∫ t in a..b, ∑ x ∈ s, f x t) = ∑ x ∈ s, ∫ t in a..b, f x t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add ((hf x (Finset.mem_insert_self _ _)).intervalIntegrable _ _)
      ((continuous_sum s fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)).intervalIntegrable _ _),
      ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)]

private theorem integral_sum_pair {NS : ℕ} {a b : ℕ → ℕ → ℝ} {f g : ℕ → ℕ → ℝ → ℝ}
    (hf : ∀ n' m', Continuous (f n' m')) (hg : ∀ n' m', Continuous (g n' m')) (x y : ℝ) :
    (∫ t in x..y, ∑ n' ∈ range (NS + 1), ∑ m' ∈ range (n' + 1),
        (a n' m' * f n' m' t + b n' m' * g n' m' t)) =
      ∑ n' ∈ range (NS + 1), ∑ m' ∈ range (n' + 1),
        (a n' m' * (∫ t in x..y, f n' m' t) + b n' m' * (∫ t in x..y, g n' m' t)) := by
  have htm : ∀ n' m', Continuous fun t ↦ a n' m' * f n' m' t + b n' m' * g n' m' t :=
    fun n' m' ↦ (continuous_const.mul (hf n' m')).add (continuous_const.mul (hg n' m'))
  rw [integral_sum_cont _ fun n' _ ↦ continuous_sum _ fun m' _ ↦ htm n' m']
  refine Finset.sum_congr rfl fun n' _ ↦ ?_
  rw [integral_sum_cont _ fun m' _ ↦ htm n' m']
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  rw [intervalIntegral.integral_add (((hf n' m').intervalIntegrable _ _).const_mul _)
    (((hg n' m').intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private theorem continuous_carleyAssocLegendreBar (n m : ℕ) :
    Continuous (carleyAssocLegendreBar n m) := by
  have hfn : carleyAssocLegendreBar n m = fun θ ↦
      Real.sqrt (((2 * (n : ℝ) + 1) / 2) * (((n - m).factorial : ℝ) / ((n + m).factorial : ℝ))) *
        ((1 - Real.cos θ ^ 2) ^ ((m : ℝ) / 2) *
          ((Polynomial.derivative^[m]) (Polynomial.legendre n)).eval (Real.cos θ)) :=
    funext fun θ ↦ by rw [carleyAssocLegendreBar_def, Real.assocLegendreUnsigned_natCast]
  rw [hfn]
  refine continuous_const.mul (((continuous_const.sub (Real.continuous_cos.pow 2)).rpow_const
    fun _ ↦ Or.inr (by positivity)).mul ?_)
  simp_rw [Polynomial.eval_eq_sum]
  exact continuous_sum _ fun _ _ ↦ continuous_const.mul (Real.continuous_cos.pow _)

private theorem continuous_inner_sep {u v : ℝ → ℝ → ℝ} {P Q P' Q' : ℝ → ℝ}
    (hu : ∀ θ φ, u θ φ = P θ * Q φ) (hv : ∀ θ φ, v θ φ = P' θ * Q' φ)
    (hP : Continuous P) (hP' : Continuous P') :
    Continuous fun θ ↦ (∫ φ in (0 : ℝ)..(2 * Real.pi), u θ φ * v θ φ) * Real.sin θ := by
  rw [show (fun θ ↦ (∫ φ in (0 : ℝ)..(2 * Real.pi), u θ φ * v θ φ) * Real.sin θ) =
      fun θ ↦ (P θ * P' θ * ∫ φ in (0 : ℝ)..(2 * Real.pi), Q φ * Q' φ) * Real.sin θ from
    funext fun θ ↦ by
      rw [show (fun φ ↦ u θ φ * v θ φ) = fun φ ↦ (P θ * P' θ) * (Q φ * Q' φ) from
        funext fun φ ↦ by rw [hu, hv]; ring, intervalIntegral.integral_const_mul]]
  exact (((hP.mul hP').mul continuous_const).mul Real.continuous_sin)

private theorem carleySphereInner_sep_linearComb {u : ℝ → ℝ → ℝ} {P Q : ℝ → ℝ}
    (hu : ∀ θ φ, u θ φ = P θ * Q φ) (hP : Continuous P) (hQ : Continuous Q)
    (NS : ℕ) (a b : ℕ → ℕ → ℝ) :
    carleySphereInner u (fun θ φ ↦
      ∑ n' ∈ Finset.range (NS + 1), ∑ m' ∈ Finset.range (n' + 1),
        (a n' m' * carleyHarmonicCos n' m' θ φ + b n' m' * carleyHarmonicSin n' m' θ φ)) =
      ∑ n' ∈ Finset.range (NS + 1), ∑ m' ∈ Finset.range (n' + 1),
        (a n' m' * carleySphereInner u (carleyHarmonicCos n' m') +
          b n' m' * carleySphereInner u (carleyHarmonicSin n' m')) := by
  have htrig : ∀ (G : ℕ → ℕ → ℝ → ℝ → ℝ) {F : ℕ → ℝ → ℝ},
      (∀ n' m' θ φ, G n' m' θ φ = carleyAssocLegendreBar n' m' θ * F m' φ) →
      (∀ m', Continuous (F m')) → ∀ θ n' m', Continuous fun φ ↦ u θ φ * G n' m' θ φ :=
    fun _ _ hG hF _ _ _ ↦ by
      simp_rw [hu, hG]; exact (continuous_const.mul hQ).mul (continuous_const.mul (hF _))
  have hφ : ∀ θ, (∫ φ in (0 : ℝ)..(2 * Real.pi), u θ φ *
      ∑ n' ∈ range (NS + 1), ∑ m' ∈ range (n' + 1),
        (a n' m' * carleyHarmonicCos n' m' θ φ + b n' m' * carleyHarmonicSin n' m' θ φ)) =
      ∑ n' ∈ range (NS + 1), ∑ m' ∈ range (n' + 1),
        (a n' m' * (∫ φ in (0 : ℝ)..(2 * Real.pi), u θ φ * carleyHarmonicCos n' m' θ φ) +
         b n' m' * (∫ φ in (0 : ℝ)..(2 * Real.pi), u θ φ * carleyHarmonicSin n' m' θ φ)) :=
           fun θ ↦ by
    rw [show (fun φ ↦ u θ φ * ∑ n' ∈ range (NS + 1), ∑ m' ∈ range (n' + 1),
        (a n' m' * carleyHarmonicCos n' m' θ φ + b n' m' * carleyHarmonicSin n' m' θ φ)) =
        fun φ ↦ ∑ n' ∈ range (NS + 1), ∑ m' ∈ range (n' + 1),
          (a n' m' * (u θ φ * carleyHarmonicCos n' m' θ φ) +
            b n' m' * (u θ φ * carleyHarmonicSin n' m' θ φ)) from funext fun φ ↦ by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_sum_pair (htrig _ carleyHarmonicCos_def (fun _ ↦ by fun_prop) θ)
        (htrig _ carleyHarmonicSin_def (fun _ ↦ by fun_prop) θ)]
  rw [carleySphereInner_def]; simp_rw [hφ]
  rw [show (fun θ ↦ (∑ n' ∈ range (NS + 1), ∑ m' ∈ range (n' + 1),
      (a n' m' * (∫ φ in (0 : ℝ)..(2 * Real.pi), u θ φ * carleyHarmonicCos n' m' θ φ) +
        b n' m' * (∫ φ in (0 : ℝ)..(2 * Real.pi), u θ φ * carleyHarmonicSin n' m' θ φ))) *
      Real.sin θ) = fun θ ↦ ∑ n' ∈ range (NS + 1), ∑ m' ∈ range (n' + 1),
        (a n' m' * ((∫ φ in (0 : ℝ)..(2 * Real.pi), u θ φ * carleyHarmonicCos n' m' θ φ) *
          Real.sin θ) + b n' m' * ((∫ φ in (0 : ℝ)..(2 * Real.pi),
          u θ φ * carleyHarmonicSin n' m' θ φ) * Real.sin θ)) from funext fun θ ↦ by
    simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_sum_pair (fun n' m' ↦ continuous_inner_sep hu (carleyHarmonicCos_def n' m') hP
      (continuous_carleyAssocLegendreBar n' m')) (fun n' m' ↦ continuous_inner_sep hu
      (carleyHarmonicSin_def n' m') hP (continuous_carleyAssocLegendreBar n' m'))]
  rfl

private theorem sum_range_double_ite {NS n m : ℕ} (hn : n ≤ NS) (hm : m ≤ n) {F : ℕ → ℕ → ℝ}
    {c : ℝ} (hF : ∀ n' m', m' ≤ n' → F n' m' = if n = n' ∧ m = m' then c else 0) :
    (∑ n' ∈ Finset.range (NS + 1), ∑ m' ∈ Finset.range (n' + 1), F n' m') = c := by
  rw [Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single m]
    · rw [hF n m hm]; simp
    · exact fun m' hm' hne ↦ by
        rw [hF n m' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm'))]; simp [Ne.symm hne]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hmem
  · exact fun n' _ hne ↦ Finset.sum_eq_zero fun m' hm' ↦ by
      rw [hF n' m' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm'))]; simp [Ne.symm hne]
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hmem

/-- Exact cosine coefficient recovery on any finite real spherical harmonic expansion up to degree
$N_S$ (Eq. (7), `Manuscript.tex:368-376`; repaired Eqs. (9a)-(9b), `Manuscript.tex:392-411`). -/
theorem carleyExactCoeffA_linearComb {NS n m : ℕ} (hn : n ≤ NS) (hm : m ≤ n)
    (a b : ℕ → ℕ → ℝ) :
    carleyExactCoeffA n m (fun θ φ ↦
      ∑ n' ∈ Finset.range (NS + 1), ∑ m' ∈ Finset.range (n' + 1),
        (a n' m' * carleyHarmonicCos n' m' θ φ + b n' m' * carleyHarmonicSin n' m' θ φ)) =
      a n m := by
  rw [carleyExactCoeffA, carleySphereInner_sep_linearComb (carleyHarmonicCos_def n m)
    (continuous_carleyAssocLegendreBar n m)
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)) NS a b, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine sum_range_double_ite hn hm fun n' m' hm' ↦ ?_
  have hA := carleyExactCoeffA_harmonicCos hm hm'; have hB := carleyExactCoeffA_harmonicSin hm hm'
  rw [carleyExactCoeffA] at hA hB
  by_cases hnm : n = n' ∧ m = m'
  · rcases hnm with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte] at hA ⊢
    linear_combination a n m * hA + b n m * hB
  · simp only [hnm, ↓reduceIte] at hA ⊢; linear_combination a n' m' * hA + b n' m' * hB

/-- Exact sine coefficient recovery on any finite real spherical harmonic expansion up to degree
$N_S$ for $1 \le m \le n \le N_S$ (Eq. (7), `Manuscript.tex:368-376`; repaired Eqs. (9a)-(9b),
`Manuscript.tex:392-411`). -/
theorem carleyExactCoeffB_linearComb {NS n m : ℕ} (hn : n ≤ NS) (hm : m ≤ n) (hm0 : 1 ≤ m)
    (a b : ℕ → ℕ → ℝ) :
    carleyExactCoeffB n m (fun θ φ ↦
      ∑ n' ∈ Finset.range (NS + 1), ∑ m' ∈ Finset.range (n' + 1),
        (a n' m' * carleyHarmonicCos n' m' θ φ + b n' m' * carleyHarmonicSin n' m' θ φ)) =
      b n m := by
  rw [carleyExactCoeffB, carleySphereInner_sep_linearComb (carleyHarmonicSin_def n m)
    (continuous_carleyAssocLegendreBar n m)
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)) NS a b, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine sum_range_double_ite hn hm fun n' m' hm' ↦ ?_
  have hA := carleyExactCoeffB_harmonicCos hm hm'; rw [carleyExactCoeffB] at hA
  by_cases hm'0 : m' = 0
  · subst hm'0
    have hB : carleySphereInner (carleyHarmonicSin n m) (carleyHarmonicSin n' 0) = 0 := by
      simp [carleySphereInner_def, carleyHarmonicSin_def]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), hB]; linear_combination a n' 0 * hA
  · have hB := carleyExactCoeffB_harmonicSin hm hm' hm'0; rw [carleyExactCoeffB] at hB
    by_cases hnm : n = n' ∧ m = m'
    · rcases hnm with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte] at hB ⊢
      linear_combination a n m * hA + b n m * hB
    · simp only [hnm, ↓reduceIte] at hB ⊢; linear_combination a n' m' * hA + b n' m' * hB

/-! ### Algorithms 1 and 2: Lebedev analysis matrix $\mathbf{A}$ and evaluation vector
$\mathbf{b}$ -/

/-- Packed triangular mode index $j(n, m) = n(n + 1)/2 + m$ for $0 \le m \le n$. -/
@[expose] def sphericalModeIndex (n m : ℕ) : ℕ := n * (n + 1) / 2 + m

/-- Total real harmonic vector length $(N_S + 1)(N_S + 2)$ for degree $N_S$. -/
@[expose] def sphericalModeCount (NS : ℕ) : ℕ := (NS + 1) * (NS + 2)

/-- Strict upper bound $2(n(n+1)/2 + m) + 1 < (N_S + 1)(N_S + 2)$ for $m \le n \le N_S$. -/
theorem two_mul_sphericalModeIndex_add_one_lt {NS n m : ℕ} (hn : n ≤ NS) (hm : m ≤ n) :
    2 * sphericalModeIndex n m + 1 < sphericalModeCount NS := by
  have h1 : n * (n + 1) + 2 * m + 1 < (NS + 1) * (NS + 2) := by nlinarith
  have h2 : 2 * (n * (n + 1) / 2) ≤ n * (n + 1) := Nat.mul_div_le _ 2
  unfold sphericalModeIndex sphericalModeCount; omega

/-- Lebedev quadrature analysis matrix $\mathbf{A} \in \mathbb{R}^{(N_S+1)(N_S+2) \times N_Q}$
with the $1/((1 + \delta_{m0})\pi)$ normalization factor (Eq. (11), `Manuscript.tex:433-436`;
Algorithm 1, `Manuscript.tex:965-987`). -/
@[expose] def lebedevAnalysisMatrix (NS NQ : ℕ) (w θ φ : Fin NQ → ℝ) :
    Matrix (Fin (sphericalModeCount NS)) (Fin NQ) ℝ :=
  Matrix.of fun r i ↦
    ∑ n ∈ Finset.range (NS + 1), ∑ m ∈ Finset.range (n + 1),
      if r.1 = 2 * sphericalModeIndex n m then
        ((if m = 0 then (2 : ℝ) else 1) * Real.pi)⁻¹ * w i * carleyHarmonicCos n m (θ i) (φ i)
      else if r.1 = 2 * sphericalModeIndex n m + 1 then
        Real.pi⁻¹ * w i * carleyHarmonicSin n m (θ i) (φ i)
      else 0

theorem lebedevAnalysisMatrix_def (NS NQ : ℕ) (w θ φ : Fin NQ → ℝ) :
    lebedevAnalysisMatrix NS NQ w θ φ = Matrix.of fun r i ↦
      ∑ n ∈ Finset.range (NS + 1), ∑ m ∈ Finset.range (n + 1),
        if r.1 = 2 * sphericalModeIndex n m then ((if m = 0 then (2 : ℝ) else 1) * Real.pi)⁻¹ *
          w i * carleyHarmonicCos n m (θ i) (φ i)
        else if r.1 = 2 * sphericalModeIndex n m + 1 then
          Real.pi⁻¹ * w i * carleyHarmonicSin n m (θ i) (φ i) else 0 := rfl

/-- Spherical harmonic evaluation vector $\mathbf{b}(\theta, \phi) \in \mathbb{R}^{(N_S+1)(N_S+2)}$
(Eq. (13), `Manuscript.tex:450-456`; Algorithm 2, `Manuscript.tex:988-1006`). -/
@[expose] def sphericalHarmonicEvalVec (NS : ℕ) (θ φ : ℝ) : Fin (sphericalModeCount NS) → ℝ :=
  fun r ↦
    ∑ n ∈ Finset.range (NS + 1), ∑ m ∈ Finset.range (n + 1),
      if r.1 = 2 * sphericalModeIndex n m then carleyHarmonicCos n m θ φ
      else if r.1 = 2 * sphericalModeIndex n m + 1 then carleyHarmonicSin n m θ φ else 0

theorem sphericalHarmonicEvalVec_def (NS : ℕ) (θ φ : ℝ) :
    sphericalHarmonicEvalVec NS θ φ = fun r ↦
      ∑ n ∈ Finset.range (NS + 1), ∑ m ∈ Finset.range (n + 1),
        if r.1 = 2 * sphericalModeIndex n m then carleyHarmonicCos n m θ φ
        else if r.1 = 2 * sphericalModeIndex n m + 1 then carleyHarmonicSin n m θ φ else 0 := rfl

/-- Spherical harmonic interpolant $\mathbf{b}(\theta, \phi) \cdot (\mathbf{A}\mathbf{f})$
(Eq. (12), `Manuscript.tex:444-447`). -/
@[expose] def sphericalHarmonicInterpolant (NS NQ : ℕ) (w θq φq fvals : Fin NQ → ℝ)
    (θ φ : ℝ) : ℝ :=
  dotProduct (sphericalHarmonicEvalVec NS θ φ)
    ((lebedevAnalysisMatrix NS NQ w θq φq).mulVec fvals)

theorem sphericalHarmonicInterpolant_def (NS NQ : ℕ) (w θq φq fvals : Fin NQ → ℝ) (θ φ : ℝ) :
    sphericalHarmonicInterpolant NS NQ w θq φq fvals θ φ =
      dotProduct (sphericalHarmonicEvalVec NS θ φ)
        ((lebedevAnalysisMatrix NS NQ w θq φq).mulVec fvals) := rfl

/-! ### Mode index injectivity and entry-access lemmas -/

/-- Strict upper bound $2(n(n+1)/2 + m) < (N_S + 1)(N_S + 2)$ for $m \le n \le N_S$. -/
theorem two_mul_sphericalModeIndex_lt {NS n m : ℕ} (hn : n ≤ NS) (hm : m ≤ n) :
    2 * sphericalModeIndex n m < sphericalModeCount NS := by
  linarith [two_mul_sphericalModeIndex_add_one_lt hn hm]

/-- Injectivity of the packed triangular mode index $j(n, m) = n(n+1)/2 + m$ on $m \le n$. -/
theorem sphericalModeIndex_injective {n₁ m₁ n₂ m₂ : ℕ} (hm₁ : m₁ ≤ n₁) (hm₂ : m₂ ≤ n₂)
    (h : sphericalModeIndex n₁ m₁ = sphericalModeIndex n₂ m₂) : n₁ = n₂ ∧ m₁ = m₂ := by
  have h1 : 2 * (n₁ * (n₁ + 1) / 2) = n₁ * (n₁ + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n₁).two_dvd
  have h2 : 2 * (n₂ * (n₂ + 1) / 2) = n₂ * (n₂ + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n₂).two_dvd
  unfold sphericalModeIndex at h
  have heq : n₁ * (n₁ + 1) + 2 * m₁ = n₂ * (n₂ + 1) + 2 * m₂ := by omega
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exfalso; nlinarith
  · exact ⟨rfl, by omega⟩
  · exfalso; nlinarith

private theorem double_sum_modeIndex {NS n m : ℕ} (hn : n ≤ NS) (hm : m ≤ n) (b : Bool)
    (f g : ℕ → ℕ → ℝ) :
    (∑ n' ∈ Finset.range (NS + 1), ∑ m' ∈ Finset.range (n' + 1),
      if 2 * sphericalModeIndex n m + b.toNat = 2 * sphericalModeIndex n' m' then f n' m'
      else if 2 * sphericalModeIndex n m + b.toNat = 2 * sphericalModeIndex n' m' + 1 then g n' m'
      else 0) = if b then g n m else f n m := by
  have hstep : ∀ n' m', m' ≤ n' → (n' ≠ n ∨ m' ≠ m) →
      (if 2 * sphericalModeIndex n m + b.toNat = 2 * sphericalModeIndex n' m' then f n' m'
       else if 2 * sphericalModeIndex n m + b.toNat = 2 * sphericalModeIndex n' m' + 1 then g n' m'
       else 0) = 0 := fun n' m' hm' hne ↦ by
    have hinj : sphericalModeIndex n m ≠ sphericalModeIndex n' m' := fun heq ↦ by
      rcases sphericalModeIndex_injective hm hm' heq with ⟨rfl, rfl⟩
      exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
    cases b <;> rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp; omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp; omega))]
  rw [Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single m]
    · cases b
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simp) h)]; rfl
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp)),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by simp) h)]; rfl
    · exact fun m' hm' hne ↦ hstep n m' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')) (Or.inr hne)
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hmem
  · exact fun n' _ hne ↦ Finset.sum_eq_zero fun m' hm' ↦
      hstep n' m' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')) (Or.inl hne)
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hmem

/-- Cosine-row entry formula for `lebedevAnalysisMatrix` at $r = 2 j(n, m)$ ($m \le n \le N_S$). -/
theorem lebedevAnalysisMatrix_apply_even {NS NQ n m : ℕ} (hn : n ≤ NS) (hm : m ≤ n)
    (w θ φ : Fin NQ → ℝ) (r : Fin (sphericalModeCount NS))
    (hr : r.1 = 2 * sphericalModeIndex n m) (i : Fin NQ) :
    lebedevAnalysisMatrix NS NQ w θ φ r i =
      ((if m = 0 then (2 : ℝ) else 1) * Real.pi)⁻¹ * w i * carleyHarmonicCos n m (θ i) (φ i) := by
  simp only [lebedevAnalysisMatrix, Matrix.of_apply,
    hr]; simpa using double_sum_modeIndex hn hm false _ _

/-- Sine-row entry formula for `lebedevAnalysisMatrix` at $r = 2 j(n, m) + 1$
($m \le n \le N_S$). -/
theorem lebedevAnalysisMatrix_apply_odd {NS NQ n m : ℕ} (hn : n ≤ NS) (hm : m ≤ n)
    (w θ φ : Fin NQ → ℝ) (r : Fin (sphericalModeCount NS))
    (hr : r.1 = 2 * sphericalModeIndex n m + 1) (i : Fin NQ) :
    lebedevAnalysisMatrix NS NQ w θ φ r i =
      Real.pi⁻¹ * w i * carleyHarmonicSin n m (θ i) (φ i) := by
  simp only [lebedevAnalysisMatrix, Matrix.of_apply,
    hr]; simpa using double_sum_modeIndex hn hm true _ _

/-- Cosine-entry formula for `sphericalHarmonicEvalVec` at $r = 2 j(n, m)$ ($m \le n \le N_S$). -/
theorem sphericalHarmonicEvalVec_apply_even {NS n m : ℕ} (hn : n ≤ NS) (hm : m ≤ n)
    (θ φ : ℝ) (r : Fin (sphericalModeCount NS)) (hr : r.1 = 2 * sphericalModeIndex n m) :
    sphericalHarmonicEvalVec NS θ φ r = carleyHarmonicCos n m θ φ := by
  simp only [sphericalHarmonicEvalVec, hr]; simpa using double_sum_modeIndex hn hm false _ _

/-- Sine-entry formula for `sphericalHarmonicEvalVec` at $r = 2 j(n, m) + 1$ ($m \le n \le N_S$). -/
theorem sphericalHarmonicEvalVec_apply_odd {NS n m : ℕ} (hn : n ≤ NS) (hm : m ≤ n)
    (θ φ : ℝ) (r : Fin (sphericalModeCount NS)) (hr : r.1 = 2 * sphericalModeIndex n m + 1) :
    sphericalHarmonicEvalVec NS θ φ r = carleyHarmonicSin n m θ φ := by
  simp only [sphericalHarmonicEvalVec, hr]; simpa using double_sum_modeIndex hn hm true _ _

end Papers.arxiv_2506_04809

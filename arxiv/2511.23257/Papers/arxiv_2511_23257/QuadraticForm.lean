module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23257.IntervalDistributions

/-!
# Matrix Elements, Diagonal Freedom, and Kernel Representation of `Q`

Formalizes Sections 4.1–4.2 (Proposition 4.1, diagonal integral identities,
Proposition 4.2, and Remark 4.3) together with Proposition A.3(ii)
of Alain Connes and Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the
Spectral Action* (`arXiv:2511.23257v1`, `Araki-final-oct25.tex`),
building on `Papers.arxiv_2511_23257.IntervalDistributions`.

## Main declarations

* `psiDist`, `contDiff_psiDist`,
  `deriv_psiDist_int`, `quadFormMatrix_eq_psiDist`:
  Proposition 4.1 expressing the matrix entries `q_{m,n}` via
  `ψ(x) = (1 / π) ∫_0^L sin(2π x (1 - y / L)) 𝒟(y) dy` (Eq. (10)).
* `two_mul_integral_one_sub_exp_cos_ne`,
  `two_mul_integral_one_sub_exp_cos_self`,
  `two_mul_integral_one_sub_zero`:
  diagonal Fourier integral identities in Section 4.2.
* `IsFreedomMatrix`, `quadFormSubmatrix`,
  `trigPolyCoe`, `IsRealTrigPolyCoeff`,
  `IsRealTrigPolyDist`,
  `isFreedomMatrix_quadFormSubmatrix`,
  `isFreedomMatrix_iff_exists_quadFormSubmatrix`,
  `existsUnique_trigPoly_of_isFreedomMatrix`,
  `existsUnique_isRealTrigPolyDist_of_isFreedomMatrix`:
  Proposition 4.2 characterizing the finite truncations `(q_{i,j})_{i,j ∈ [-N, N]}`
  and establishing existence and uniqueness of the realizing real trigonometric polynomial
  distribution for general `L > 0`.
* `symmetrizeDist_deltaDeriv_zero_one`,
  `quadFormMatrix_deltaDeriv_zero_one`,
  `deltaDeriv_zero_one_nuance`:
  Remark 4.3 showing that `δ'_0` has vanishing even symmetrization while inducing
  a nonzero quadratic form (`q_{0,0} = 2 / L`).
* `integral_symmetrized_convStar_mul`:
  Proposition A.3(ii) kernel representation `𝒟(|x - y|)`.

## Source correspondence

* `Araki-final-oct25.tex`:
  - Section 4.1 (Proposition 4.1, Eq. (10), lines 1058–1077): `psiDist`,
    `deriv_psiDist_int`, `quadFormMatrix_eq_psiDist`.
  - Section 4.2 (lines 1078–1123): `two_mul_integral_one_sub_exp_cos_ne`,
    `two_mul_integral_one_sub_exp_cos_self`, `two_mul_integral_one_sub_zero`, `IsFreedomMatrix`,
    `quadFormSubmatrix`, `isFreedomMatrix_quadFormSubmatrix`,
    `isFreedomMatrix_iff_exists_quadFormSubmatrix`, `existsUnique_trigPoly_of_isFreedomMatrix`,
    `existsUnique_isRealTrigPolyDist_of_isFreedomMatrix`, `deltaDeriv_zero_one_nuance`.
  - Proposition A.3(ii) (lines 1630–1641): `integral_symmetrized_convStar_mul`.

## Formalization notes

Proposition A.3(ii) (`integral_symmetrized_convStar_mul`) formalizes the `D(|x - y|)`
kernel identity for continuous densities `h ∈ C([0, L])` matching lines 1637–1640 of the
paper's proof, complemented by `quadFormTrig_delta_zero` (`IntervalDistributions.lean`) for
the `δ_0` doubling on line 1636 and `deltaDeriv_zero_one_nuance` for `δ'_0`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Matrix Topology

namespace Papers.arxiv_2511_23257

/-! ### Proposition 4.1 (lines 1058–1077) -/

section MatrixComp

/-- The auxiliary smooth odd function
`ψ(x) = (1 / π) pairInterval T L (fun y ↦ sin(2π x (1 - y / L)))` from Prop. 4.1. -/
@[expose] def psiDist (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (x : ℝ) : ℝ :=
  (1 / Real.pi) * pairInterval T L (fun y ↦ Real.sin (2 * Real.pi * x * (1 - y / L)))

/-- Definitional formula for `psiDist`. -/
theorem psiDist_def (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (x : ℝ) :
    psiDist T L x = (1 / Real.pi) *
      pairInterval T L (fun y ↦ Real.sin (2 * Real.pi * x * (1 - y / L))) := rfl

private theorem contDiff_sin_kernel (L : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (Function.uncurry fun x y : ℝ ↦ Real.sin (2 * Real.pi * x * (1 - y / L))) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ Real.sin (2 * Real.pi * p.1 * (1 - p.2 / L)))
  fun_prop

/-- `psiDist T L` is smooth on `ℝ`. -/
theorem contDiff_psiDist (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (psiDist T L) := by
  rw [show psiDist T L = _ from funext (psiDist_def T L)]
  exact contDiff_const.mul (contDiff_pairInterval T L (contDiff_sin_kernel L))

/-- `psiDist T L` is an odd function of `x`. -/
theorem psiDist_neg (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L x : ℝ) :
    psiDist T L (-x) = -psiDist T L x := by
  rw [psiDist_def, psiDist_def]
  have hsin : (fun y ↦ Real.sin (2 * Real.pi * (-x) * (1 - y / L))) =
      fun y ↦ -Real.sin (2 * Real.pi * x * (1 - y / L)) := by
    ext y; rw [show 2 * Real.pi * (-x) * (1 - y / L) = -(2 * Real.pi * x * (1 - y / L)) by ring,
      Real.sin_neg]
  rw [hsin, pairInterval_neg_right T L (by fun_prop)]; ring

/-- `psiDist T L` vanishes at `0`. -/
@[simp] theorem psiDist_zero (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) : psiDist T L 0 = 0 := by
  simp [psiDist_def]

/-- The derivative of `psiDist T L` is an even function of `x`. -/
theorem deriv_psiDist_neg (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L x : ℝ) :
    deriv (psiDist T L) (-x) = deriv (psiDist T L) x := by
  have hd : HasDerivAt (psiDist T L) (deriv (psiDist T L) (-x)) (-x) :=
    ((contDiff_psiDist T L).differentiable (by simp) (-x)).hasDerivAt
  have hcomp : HasDerivAt (fun t ↦ psiDist T L (-t)) (-deriv (psiDist T L) (-x)) x := by
    simpa [Function.comp_def] using hd.comp x (hasDerivAt_neg x)
  rw [show (fun t ↦ psiDist T L (-t)) = fun t ↦ -psiDist T L t from funext (psiDist_neg T L)]
    at hcomp
  linarith [hcomp.unique (((contDiff_psiDist T L).differentiable (by simp) x).hasDerivAt.neg)]

/-- At integer points `n : ℤ`, `deriv (psiDist T L) n` equals
`2 * pairInterval T L (fun y ↦ (1 - y / L) * cos(2π n y / L))`. -/
theorem deriv_psiDist_int (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (n : ℤ) :
    deriv (psiDist T L) n =
      2 * pairInterval T L (fun y ↦ (1 - y / L) * Real.cos (2 * Real.pi * n * y / L)) := by
  rw [show psiDist T L = _ from funext (psiDist_def T L),
    deriv_const_mul _ ((contDiff_pairInterval T L (contDiff_sin_kernel L)).differentiable
      (by simp) n), deriv_pairInterval T L (contDiff_sin_kernel L) n]
  have hderiv (y : ℝ) : deriv (fun x ↦ Real.sin (2 * Real.pi * x * (1 - y / L))) n =
      (2 * Real.pi) * ((1 - y / L) * Real.cos (2 * Real.pi * n * y / L)) := by
    have h1 : HasDerivAt (fun x ↦ 2 * Real.pi * x * (1 - y / L))
        (2 * Real.pi * (1 - y / L)) (n : ℝ) := by
      simpa using ((hasDerivAt_id (n : ℝ)).const_mul (2 * Real.pi)).mul_const (1 - y / L)
    have h2 := (Real.hasDerivAt_sin (2 * Real.pi * n * (1 - y / L))).comp (n : ℝ) h1
    rw [show (fun x ↦ Real.sin (2 * Real.pi * x * (1 - y / L))) =
        Real.sin ∘ (fun x ↦ 2 * Real.pi * x * (1 - y / L)) from rfl, h2.deriv,
      show 2 * Real.pi * (n : ℝ) * (1 - y / L) =
        -(2 * Real.pi * n * y / L) - ((-n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_sub_int_mul_two_pi, Real.cos_neg]; ring
  simp_rw [hderiv]; rw [pairInterval_smul_right T L (2 * Real.pi) (by fun_prop)]
  set S := pairInterval T L (fun y ↦ (1 - y / L) * Real.cos (2 * Real.pi * n * y / L))
  field_simp [Real.pi_ne_zero]

/-- Proposition 4.1 (Eq. (10)): the matrix entries `q_{m,n}` of the
quadratic form equal `ψ'(n)` on the diagonal `m = n` and `(ψ(m) - ψ(n)) / (m - n)` off the
diagonal `m ≠ n`. -/
theorem quadFormMatrix_eq_psiDist (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (m n : ℤ) :
    quadFormMatrix T L m n =
      if m = n then deriv (psiDist T L) n else (psiDist T L m - psiDist T L n) / (m - n) := by
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left rfl, deriv_psiDist_int T L m, quadFormMatrix_def,
      show kernelMN L m m = fun y ↦ 2 * ((1 - y / L) * Real.cos (2 * Real.pi * m * y / L)) from
        funext fun y ↦ by rw [kernelMN_self]; ring]
    exact pairInterval_smul_right T L 2 (by fun_prop)
  · rw [ite_eq_right hmn, quadFormMatrix_def,
      show kernelMN L m n = fun y ↦ (1 / (Real.pi * (n - m))) *
        (Real.sin (2 * Real.pi * m * y / L) - Real.sin (2 * Real.pi * n * y / L)) from
        funext fun y ↦ by rw [kernelMN_of_ne L hmn]; ring]
    have hpsi (k : ℤ) : psiDist T L k =
        -(1 / Real.pi) * pairInterval T L (fun y ↦ Real.sin (2 * Real.pi * k * y / L)) := by
      rw [psiDist_def]
      have hsin : (fun y ↦ Real.sin (2 * Real.pi * k * (1 - y / L))) =
          fun y ↦ -Real.sin (2 * Real.pi * k * y / L) := by
        ext y
        rw [show 2 * Real.pi * (k : ℝ) * (1 - y / L) =
            -(2 * Real.pi * k * y / L) - ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.sin_sub_int_mul_two_pi, Real.sin_neg]
      rw [hsin, pairInterval_neg_right T L (by fun_prop)]; ring
    rw [hpsi m, hpsi n]
    have hcdm : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ Real.sin (2 * Real.pi * m * y / L)) := by fun_prop
    have hcdn : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ Real.sin (2 * Real.pi * n * y / L)) := by fun_prop
    rw [pairInterval_smul_right T L (1 / (Real.pi * (n - m))) (hcdm.sub hcdn),
      pairInterval_sub_right T L hcdm hcdn]
    set S₁ := pairInterval T L (fun y ↦ Real.sin (2 * Real.pi * m * y / L))
    set S₂ := pairInterval T L (fun y ↦ Real.sin (2 * Real.pi * n * y / L))
    have hnm : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (mod_cast Ne.symm hmn)
    have hmn' : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (mod_cast hmn)
    have hnm' : -(n : ℝ) + m ≠ 0 := fun h ↦ hmn' (by linarith)
    field_simp [Real.pi_ne_zero, hnm, hmn', hnm']; ring

end MatrixComp

/-! ### Diagonal integrals and Proposition 4.2 (lines 1078–1119) -/

section DiagonalAndFreedom

private theorem intervalIntegral_exp_two_pi_div {L : ℝ} (hL : 0 < L) (m : ℤ) :
    ∫ y in (0 : ℝ)..L, Complex.exp (2 * Real.pi * Complex.I * m * y / L) =
      if m = 0 then (L : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right hm]
    let c : ℂ := 2 * Real.pi * Complex.I * m / L
    have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (mod_cast hm))
      (Complex.ofReal_ne_zero.mpr hL.ne')
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun s : ℝ ↦ c⁻¹ * Complex.exp (c * s))
          (Complex.exp (2 * Real.pi * Complex.I * m * y / L)) y := fun y _ ↦ by
      have hy : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c y := by
        simpa using (hasDerivAt_id y).ofReal_comp.const_mul c
      convert ((Complex.hasDerivAt_exp (c * y)).comp y hy).const_mul c⁻¹ using 1
      · ext s; simp
      · simp only [c]; field_simp [hc, hL.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 L),
      show Complex.exp (c * (L : ℝ)) = 1 from by
        rw [show c * (L : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
          simp only [c]; field_simp [hL.ne']]
        exact Complex.exp_int_mul_two_pi_mul_I m]
    simp

private theorem integral_one_sub_mul_exp (m : ℤ) :
    ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * m * x) =
      if m = 0 then (1 / 2 : ℂ) else Complex.I / (2 * Real.pi * m) := by
  by_cases hm : m = 0
  · subst hm; simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, ↓reduceIte]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ ((t - t ^ 2 / 2 : ℝ) : ℂ)) ((1 - x : ℝ) : ℂ) x := fun x _ ↦
      (((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
        (by ring)).ofReal_comp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  · rw [ite_eq_right hm]
    let c : ℂ := 2 * Real.pi * Complex.I * m
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (mod_cast hm)
    let F : ℝ → ℂ := fun x ↦ ((1 - x : ℝ) : ℂ) * c⁻¹ * Complex.exp (c * x) +
      (c ^ 2)⁻¹ * Complex.exp (c * x)
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (((1 - x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * m * x)) x :=
      fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hlin : HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) * c⁻¹) (-c⁻¹) x := by
        simpa using h1.ofReal_comp.mul_const c⁻¹
      have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t)) (c * Complex.exp (c * x)) x := by
        convert (Complex.hasDerivAt_exp (c * x)).comp x
          (by simpa using (hasDerivAt_id x).ofReal_comp.const_mul c) using 1
        · ext t; simp
        · ring
      convert (hlin.mul hexp).add (hexp.const_mul (c ^ 2)⁻¹) using 1
      simp only [c]; field_simp [hc]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hcexp : Complex.exp c = 1 := by
      rw [show c = (m : ℂ) * (2 * Real.pi * Complex.I) by dsimp only [c]; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp only [F, Complex.ofReal_one, sub_self, Complex.ofReal_zero, sub_zero,
      mul_zero, zero_mul, zero_add, mul_one, Complex.exp_zero, hcexp]
    simp only [c]; field_simp [hc]
    calc 1 - (2 * Real.pi * Complex.I * m + 1) = 2 * Real.pi * (-1) * Complex.I * m := by ring
      _ = 2 * Real.pi * Complex.I ^ 2 * Complex.I * m := by rw [Complex.I_sq]
      _ = 2 * Real.pi * Complex.I ^ 3 * m := by ring

private theorem two_mul_exp_cos_eq (k n : ℤ) (x : ℝ) :
    2 * ((1 - x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k * x) *
        ((Real.cos (2 * Real.pi * n * x) : ℝ) : ℂ) =
      ((1 - x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((k + n : ℤ)) * x) +
        ((1 - x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((k - n : ℤ)) * x) := by
  have hcos : ((Real.cos (2 * Real.pi * n * x) : ℝ) : ℂ) =
      (Complex.exp (2 * Real.pi * Complex.I * n * x) +
        Complex.exp (-(2 * Real.pi * Complex.I * n * x))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]; congr 1
    rw [show -((2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I =
        -(2 * Real.pi * Complex.I * n * x) by push_cast; ring,
      show ((2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * n * x by push_cast; ring, add_comm]
  rw [hcos]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * k * x) *
      Complex.exp (2 * Real.pi * Complex.I * n * x) =
      Complex.exp (2 * Real.pi * Complex.I * ((k + n : ℤ)) * x) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (2 * Real.pi * Complex.I * k * x) *
      Complex.exp (-(2 * Real.pi * Complex.I * n * x)) =
      Complex.exp (2 * Real.pi * Complex.I * ((k - n : ℤ)) * x) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc 2 * ((1 - x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k * x) *
        ((Complex.exp (2 * Real.pi * Complex.I * n * x) +
          Complex.exp (-(2 * Real.pi * Complex.I * n * x))) / 2)
      = ((1 - x : ℝ) : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * k * x) *
            Complex.exp (2 * Real.pi * Complex.I * n * x)) +
          ((1 - x : ℝ) : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * k * x) *
            Complex.exp (-(2 * Real.pi * Complex.I * n * x))) := by ring
    _ = _ := by rw [h1, h2]

/-- Off-diagonal Fourier integral identity `2 ∫_0^1 (1 - x) exp(2π i k x) cos(2π n x) dx =
i k / (π k^2 - π n^2)` for `k ≠ ± n` (Section 4.2, line 1081). -/
theorem two_mul_integral_one_sub_exp_cos_ne {k n : ℤ} (hkn : k ≠ n) (hkneg : k ≠ -n) :
    2 * ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k * x) *
        ((Real.cos (2 * Real.pi * n * x) : ℝ) : ℂ) =
      (Complex.I * k) / (Real.pi * (k : ℂ) ^ 2 - Real.pi * (n : ℂ) ^ 2) := by
  have hadd : k + n ≠ 0 := fun h ↦ hkneg (eq_neg_of_add_eq_zero_left h)
  have hsub : k - n ≠ 0 := sub_ne_zero.mpr hkn
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [← mul_assoc]
  rw [intervalIntegral.integral_congr (fun x _ ↦ two_mul_exp_cos_eq k n x),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    integral_one_sub_mul_exp (k + n), integral_one_sub_mul_exp (k - n),
    ite_eq_right hadd, ite_eq_right hsub]
  have h1 : (k : ℂ) + n ≠ 0 := mod_cast hadd
  have h2 : (k : ℂ) - n ≠ 0 := mod_cast hsub
  have h3 : (k : ℂ) ^ 2 - (n : ℂ) ^ 2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero h1 h2
  push_cast; field_simp [Real.pi_ne_zero, h1, h2, h3]; ring

/-- Diagonal Fourier integral identity `2 ∫_0^1 (1 - x) exp(2π i n x) cos(2π n x) dx =
1 / 2 + i / (4π n)` for `n ≠ 0` (Section 4.2, line 1082). -/
theorem two_mul_integral_one_sub_exp_cos_self {n : ℤ} (hn : n ≠ 0) :
    2 * ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * x) *
        ((Real.cos (2 * Real.pi * n * x) : ℝ) : ℂ) =
      (1 / 2 : ℂ) + Complex.I / (4 * Real.pi * n) := by
  have h2n : n + n ≠ 0 := by omega
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [← mul_assoc]
  rw [intervalIntegral.integral_congr (fun x _ ↦ two_mul_exp_cos_eq n n x),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    integral_one_sub_mul_exp (n + n), integral_one_sub_mul_exp (n - n),
    ite_eq_right h2n, sub_self, ite_eq_left rfl, add_comm]
  push_cast; field_simp [Real.pi_ne_zero, hn]; ring

/-- Zero-mode integral identity `2 ∫_0^1 (1 - x) dx = 1`. -/
theorem two_mul_integral_one_sub_zero : 2 * ∫ x in (0 : ℝ)..1, (1 - x) = 1 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - x) x :=
    fun x _ ↦ ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

/-- Predicate characterizing matrices `(q_{i,j})_{i,j ∈ [-N, N]}` of the form Eq. (11) in
Proposition 4.2: `q_{i,i} = a_i` and `q_{i,j} = (b_i - b_j) / (i - j)` for `i ≠ j`,
with `a` even and `b` odd. -/
@[expose] def IsFreedomMatrix (N : ℕ)
    (Q : Matrix (Set.Icc (-(N : ℤ)) N) (Set.Icc (-(N : ℤ)) N) ℝ) : Prop :=
  ∃ a b : ℤ → ℝ, (∀ i, a (-i) = a i) ∧ (∀ i, b (-i) = -b i) ∧
    ∀ i j : Set.Icc (-(N : ℤ)) N,
      Q i j = if (i : ℤ) = j then a i else (b i - b j) / ((i : ℤ) - j)

/-- Definitional characterization of `IsFreedomMatrix`. -/
@[simp, grind =] theorem isFreedomMatrix_iff (N : ℕ)
    (Q : Matrix (Set.Icc (-(N : ℤ)) N) (Set.Icc (-(N : ℤ)) N) ℝ) :
    IsFreedomMatrix N Q ↔ ∃ a b : ℤ → ℝ, (∀ i, a (-i) = a i) ∧ (∀ i, b (-i) = -b i) ∧
      ∀ i j : Set.Icc (-(N : ℤ)) N,
        Q i j = if (i : ℤ) = j then a i else (b i - b j) / ((i : ℤ) - j) := Iff.rfl

/-- Definitional equality for `IsFreedomMatrix`. -/
theorem isFreedomMatrix_def (N : ℕ)
    (Q : Matrix (Set.Icc (-(N : ℤ)) N) (Set.Icc (-(N : ℤ)) N) ℝ) :
    IsFreedomMatrix N Q = (∃ a b : ℤ → ℝ, (∀ i, a (-i) = a i) ∧ (∀ i, b (-i) = -b i) ∧
      ∀ i j : Set.Icc (-(N : ℤ)) N,
        Q i j = if (i : ℤ) = j then a i else (b i - b j) / ((i : ℤ) - j)) := rfl

/-- Finite principal submatrix `(q_{i,j})_{i,j ∈ [-N, N]}` of `quadFormMatrix T L`. -/
@[expose] def quadFormSubmatrix (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (N : ℕ) :
    Matrix (Set.Icc (-(N : ℤ)) N) (Set.Icc (-(N : ℤ)) N) ℝ :=
  Matrix.of fun i j ↦ quadFormMatrix T L i.1 j.1

/-- Definitional formula for `quadFormSubmatrix`. -/
theorem quadFormSubmatrix_def (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (N : ℕ) :
    quadFormSubmatrix T L N = Matrix.of fun i j ↦ quadFormMatrix T L i.1 j.1 := rfl

/-- Matrix entry evaluation for `quadFormSubmatrix`. -/
@[simp, grind =] theorem quadFormSubmatrix_apply (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (N : ℕ)
    (i j : Set.Icc (-(N : ℤ)) N) : quadFormSubmatrix T L N i j = quadFormMatrix T L i.1 j.1 := rfl

/-- Every distribution `T` gives rise to a submatrix `quadFormSubmatrix T L N` satisfying
`IsFreedomMatrix N` (forward direction of Proposition 4.2). -/
theorem isFreedomMatrix_quadFormSubmatrix (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (N : ℕ) :
    IsFreedomMatrix N (quadFormSubmatrix T L N) := by
  refine ⟨fun i ↦ deriv (psiDist T L) i, fun i ↦ psiDist T L i,
    fun i ↦ by simpa using deriv_psiDist_neg T L i,
    fun i ↦ by simpa using psiDist_neg T L i, fun i j ↦ ?_⟩
  rw [quadFormSubmatrix_apply, quadFormMatrix_eq_psiDist]; dsimp only
  split_ifs with hij <;> [rw [hij]; rfl]

/-- Real part of the degree-`N` trigonometric polynomial `∑_{k = -N}^N c_k exp(2π i k y / L)`. -/
@[expose] def trigPolyCoe (L : ℝ) (N : ℕ) (c : ℤ → ℂ) (y : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * Complex.exp (2 * Real.pi * Complex.I * k * y / L)).re

/-- Definitional formula for `trigPolyCoe`. -/
theorem trigPolyCoe_def (L : ℝ) (N : ℕ) (c : ℤ → ℂ) (y : ℝ) :
    trigPolyCoe L N c y = (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      c k * Complex.exp (2 * Real.pi * Complex.I * k * y / L)).re := rfl

/-- Pointwise evaluation of `trigPolyCoe`. -/
@[simp, grind =] theorem trigPolyCoe_apply (L : ℝ) (N : ℕ) (c : ℤ → ℂ) (y : ℝ) :
    trigPolyCoe L N c y = (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      c k * Complex.exp (2 * Real.pi * Complex.I * k * y / L)).re := rfl

/-- Conjugate-symmetric Fourier coefficient sequences `c : ℤ → ℂ` supported in `[-N, N]`. -/
@[expose] def IsRealTrigPolyCoeff (N : ℕ) (c : ℤ → ℂ) : Prop :=
  (∀ k, c (-k) = star (c k)) ∧ ∀ k, N < k.natAbs → c k = 0

/-- Definitional equality for `IsRealTrigPolyCoeff`. -/
theorem isRealTrigPolyCoeff_def (N : ℕ) (c : ℤ → ℂ) :
    IsRealTrigPolyCoeff N c = ((∀ k, c (-k) = star (c k)) ∧ ∀ k, N < k.natAbs → c k = 0) := rfl

/-- Characterization of `IsRealTrigPolyCoeff`. -/
@[simp, grind =] theorem isRealTrigPolyCoeff_iff (N : ℕ) (c : ℤ → ℂ) :
    IsRealTrigPolyCoeff N c ↔ (∀ k, c (-k) = star (c k)) ∧ ∀ k, N < k.natAbs → c k = 0 := Iff.rfl

/-- Real distributions on `[0, L]` induced by a real trigonometric polynomial of degree at most
`N` (i.e., with Fourier modes vanishing outside `{-N, …, N}`). -/
@[expose] def IsRealTrigPolyDist (L : ℝ) (N : ℕ) (T : 𝓓'((⊤ : Opens ℝ), ℝ)) : Prop :=
  ∃ c : ℤ → ℂ, IsRealTrigPolyCoeff N c ∧ T = intervalFunDist L (trigPolyCoe L N c)

/-- Definitional equality for `IsRealTrigPolyDist`. -/
theorem isRealTrigPolyDist_def (L : ℝ) (N : ℕ) (T : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    IsRealTrigPolyDist L N T =
      (∃ c : ℤ → ℂ, IsRealTrigPolyCoeff N c ∧ T = intervalFunDist L (trigPolyCoe L N c)) := rfl

/-- Characterization of `IsRealTrigPolyDist`. -/
@[simp, grind =] theorem isRealTrigPolyDist_iff (L : ℝ) (N : ℕ) (T : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    IsRealTrigPolyDist L N T ↔
      ∃ c : ℤ → ℂ, IsRealTrigPolyCoeff N c ∧ T = intervalFunDist L (trigPolyCoe L N c) := Iff.rfl

/-- `trigPolyCoe L N c` is continuous on `ℝ`. -/
theorem continuous_trigPolyCoe (L : ℝ) (N : ℕ) (c : ℤ → ℂ) : Continuous (trigPolyCoe L N c) := by
  rw [show trigPolyCoe L N c = fun y : ℝ ↦ (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      c k * Complex.exp (2 * Real.pi * Complex.I * k * y / L)).re from
    funext (trigPolyCoe_def L N c)]
  fun_prop

/-- For conjugate-symmetric coefficients `c`, the trigonometric polynomial sum is purely real and
coincides with `trigPolyCoe L N c y`. -/
theorem ofReal_trigPolyCoe {N : ℕ} {c : ℤ → ℂ} (hc : IsRealTrigPolyCoeff N c) (L y : ℝ) :
    (trigPolyCoe L N c y : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * Complex.exp (2 * Real.pi * Complex.I * k * y / L) := by
  set z : ℂ :=
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * Complex.exp (2 * Real.pi * Complex.I * k * y / L)
  have hstar : star z = z := by
    dsimp only [z]; rw [star_sum]
    refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun k hk ↦ ⟨-k, by rw [Finset.mem_Icc] at hk ⊢; omega, neg_neg k⟩) (fun k _ ↦ ?_)
    rw [star_mul', ← hc.1 k, Complex.star_def, ← Complex.exp_conj]
    congr 2
    rw [show 2 * Real.pi * Complex.I * k * y / L =
        ((2 * Real.pi * k * y / L : ℝ) : ℂ) * Complex.I by push_cast; ring,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have him : z.im = 0 := by
    have h := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  exact Complex.ext rfl him.symm

private theorem integral_trigPolyCoe_mul {L : ℝ} {N : ℕ} {c : ℤ → ℂ}
    (hc : IsRealTrigPolyCoeff N c) {g : ℝ → ℂ} (hg : Continuous g) :
    ∫ y in (0 : ℝ)..L, ((trigPolyCoe L N c y : ℝ) : ℂ) * g y =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        c k * ∫ y in (0 : ℝ)..L, Complex.exp (2 * Real.pi * Complex.I * k * y / L) * g y := by
  have heq : (fun y : ℝ ↦ ((trigPolyCoe L N c y : ℝ) : ℂ) * g y) =
      fun y : ℝ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        c k * (Complex.exp (2 * Real.pi * Complex.I * k * y / L) * g y) := by
    ext y; rw [ofReal_trigPolyCoe hc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq, intervalIntegral.integral_finsetSum fun k _ ↦ Continuous.intervalIntegrable
    (by fun_prop) 0 L]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

/-- The `k`-th Fourier coefficient of `trigPolyCoe L N c` on `[0, L]` (`L > 0`) equals `c k` for
`|k| ≤ N` and `0` otherwise. -/
theorem fourierCoeffOn_trigPolyCoe {L : ℝ} (hL : 0 < L) {N : ℕ} {c : ℤ → ℂ}
    (hc : IsRealTrigPolyCoeff N c) (k : ℤ) :
    fourierCoeffOn hL (fun y ↦ (trigPolyCoe L N c y : ℂ)) k =
      if k.natAbs ≤ N then c k else 0 := by
  rw [fourierCoeffOn_eq_integral, sub_zero, one_div]
  have hmul : (fun x : ℝ ↦ fourier (-k) (x : AddCircle L) • (trigPolyCoe L N c x : ℂ)) =
      fun x : ℝ ↦ ((trigPolyCoe L N c x : ℝ) : ℂ) * fourier (-k) (x : AddCircle L) := by
    ext x; rw [smul_eq_mul, mul_comm]
  rw [hmul, integral_trigPolyCoe_mul hc (by fun_prop)]
  have hint (m : ℤ) : ∫ y in (0 : ℝ)..L,
      Complex.exp (2 * Real.pi * Complex.I * m * y / L) *
        fourier (-k) (y : AddCircle L) = if m = k then (L : ℂ) else 0 := by
    have hfun : (fun y : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * m * y / L) *
        fourier (-k) (y : AddCircle L)) =
        fun y : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((m - k : ℤ)) * y / L) := by
      ext y; rw [fourier_coe_apply, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfun, intervalIntegral_exp_two_pi_div hL (m - k)]; simp only [sub_eq_zero]
  simp_rw [hint, mul_ite, mul_zero, Finset.sum_ite_eq']
  have hmem : k ∈ Finset.Icc (-(N : ℤ)) N ↔ k.natAbs ≤ N := by rw [Finset.mem_Icc]; omega
  by_cases h1 : k ∈ Finset.Icc (-(N : ℤ)) N <;> by_cases h2 : k.natAbs ≤ N
  · simp [h1, h2, Complex.real_smul, Complex.ofReal_inv, mul_comm (c k), ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne')]
  · exact absurd (hmem.mp h1) h2
  · exact absurd (hmem.mpr h2) h1
  · simp [h1, h2]

private theorem psiDist_trigPolyCoe {L : ℝ} (hL : 0 < L) {N : ℕ} {c : ℤ → ℂ}
    (hc : IsRealTrigPolyCoeff N c) (n : ℤ) :
    psiDist (intervalFunDist L (trigPolyCoe L N c)) L n = (L / Real.pi) * (c n).im := by
  rw [psiDist_def, pairInterval_intervalFunDist hL.le (continuous_trigPolyCoe L N c).continuousOn
    (by fun_prop)]
  have hsin : ∀ y : ℝ, Real.sin (2 * Real.pi * n * (1 - y / L)) =
      -Real.sin (2 * Real.pi * n * y / L) := fun y ↦ by
    rw [show 2 * Real.pi * (n : ℝ) * (1 - y / L) =
        -(2 * Real.pi * n * y / L) - ((-n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_sub_int_mul_two_pi, Real.sin_neg]
  simp_rw [hsin, mul_neg, intervalIntegral.integral_neg]
  have hint_real : IntervalIntegrable
      (fun y : ℝ ↦ trigPolyCoe L N c y * Real.sin (2 * Real.pi * n * y / L)) volume 0 L :=
    Continuous.intervalIntegrable ((continuous_trigPolyCoe L N c).mul (by fun_prop)) 0 L
  have hcmplx : ((∫ y in (0 : ℝ)..L,
      trigPolyCoe L N c y * Real.sin (2 * Real.pi * n * y / L) : ℝ) : ℂ) =
      -((L : ℂ) * (c n).im) := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.intervalIntegral_comp_comm hint_real]
    simp_rw [Complex.ofRealCLM_apply, Complex.ofReal_mul]
    rw [integral_trigPolyCoe_mul hc (by fun_prop)]
    have hterm (k : ℤ) :
        c k * ∫ y in (0 : ℝ)..L, Complex.exp (2 * Real.pi * Complex.I * k * y / L) *
          ((Real.sin (2 * Real.pi * n * y / L) : ℝ) : ℂ) =
        (L : ℂ) * (c k / (2 * Complex.I)) *
          ((if k + n = 0 then 1 else 0) - (if k - n = 0 then 1 else 0)) := by
      have harg : (fun y : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * k * y / L) *
          ((Real.sin (2 * Real.pi * n * y / L) : ℝ) : ℂ)) =
          fun y : ℝ ↦ (1 / (2 * Complex.I)) *
            (Complex.exp (2 * Real.pi * Complex.I * ((k + n : ℤ)) * y / L) -
              Complex.exp (2 * Real.pi * Complex.I * ((k - n : ℤ)) * y / L)) := by
        ext y; rw [Complex.ofReal_sin, Complex.sin]
        have h1 : Complex.exp (2 * Real.pi * Complex.I * k * y / L) *
            Complex.exp (2 * Real.pi * Complex.I * n * y / L) =
            Complex.exp (2 * Real.pi * Complex.I * ((k + n : ℤ)) * y / L) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have h2 : Complex.exp (2 * Real.pi * Complex.I * k * y / L) *
            Complex.exp (-(2 * Real.pi * Complex.I * n * y / L)) =
            Complex.exp (2 * Real.pi * Complex.I * ((k - n : ℤ)) * y / L) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [show -((2 * Real.pi * n * y / L : ℝ) : ℂ) * Complex.I =
            -(2 * Real.pi * Complex.I * n * y / L) by push_cast; ring,
          show ((2 * Real.pi * n * y / L : ℝ) : ℂ) * Complex.I =
            2 * Real.pi * Complex.I * n * y / L by push_cast; ring]
        have hI : ((Complex.exp (-(2 * Real.pi * Complex.I * n * y / L)) -
              Complex.exp (2 * Real.pi * Complex.I * n * y / L)) * Complex.I / 2) =
            (1 / (2 * Complex.I)) * (Complex.exp (2 * Real.pi * Complex.I * n * y / L) -
              Complex.exp (-(2 * Real.pi * Complex.I * n * y / L))) := by
          field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
        rw [hI, ← h1, ← h2]; ring
      rw [harg, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 L)
          (Continuous.intervalIntegrable (by fun_prop) 0 L),
        intervalIntegral_exp_two_pi_div hL (k + n), intervalIntegral_exp_two_pi_div hL (k - n)]
      split_ifs <;> ring
    simp_rw [hterm]
    by_cases hn_mem : n ∈ Finset.Icc (-(N : ℤ)) N
    · have hneg_mem : -n ∈ Finset.Icc (-(N : ℤ)) N := by rw [Finset.mem_Icc] at hn_mem ⊢; omega
      have hsum_split : (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (L : ℂ) * (c k / (2 * Complex.I)) *
            ((if k + n = 0 then 1 else 0) - (if k - n = 0 then 1 else 0))) =
          (L : ℂ) * (c (-n) / (2 * Complex.I)) - (L : ℂ) * (c n / (2 * Complex.I)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h1 : (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            (L : ℂ) * (c k / (2 * Complex.I)) * (if k + n = 0 then (1 : ℂ) else 0)) =
            (L : ℂ) * (c (-n) / (2 * Complex.I)) := by
          have hs : ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
              (L : ℂ) * (c k / (2 * Complex.I)) * (if k + n = 0 then (1 : ℂ) else 0) =
                if k = -n then (L : ℂ) * (c (-n) / (2 * Complex.I)) else 0 := fun k _ ↦ by
            by_cases hk : k = -n
            · subst hk; simp
            · simp [hk, show k + n ≠ 0 from fun h ↦ hk (eq_neg_of_add_eq_zero_left h)]
          rw [Finset.sum_congr rfl hs, Finset.sum_ite_eq', ite_eq_left hneg_mem]
        have h2 : (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            (L : ℂ) * (c k / (2 * Complex.I)) * (if k - n = 0 then (1 : ℂ) else 0)) =
            (L : ℂ) * (c n / (2 * Complex.I)) := by
          have hs : ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
              (L : ℂ) * (c k / (2 * Complex.I)) * (if k - n = 0 then (1 : ℂ) else 0) =
                if k = n then (L : ℂ) * (c n / (2 * Complex.I)) else 0 := fun k _ ↦ by
            by_cases hk : k = n
            · subst hk; simp
            · simp [hk, sub_ne_zero.mpr hk]
          rw [Finset.sum_congr rfl hs, Finset.sum_ite_eq', ite_eq_left hn_mem]
        rw [h1, h2]
      rw [hsum_split, hc.1 n]
      have hsub : star (c n) - c n = -2 * Complex.I * (c n).im := by
        conv_lhs => rw [← Complex.re_add_im (c n)]
        rw [Complex.star_def, map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal,
          Complex.conj_I]; ring
      calc (L : ℂ) * (star (c n) / (2 * Complex.I)) - (L : ℂ) * (c n / (2 * Complex.I))
          = (L : ℂ) * ((-2 * Complex.I * (c n).im) / (2 * Complex.I)) := by rw [← hsub]; ring
        _ = -((L : ℂ) * (c n).im) := by field_simp [Complex.I_ne_zero]
    · have hn_gt : N < n.natAbs := by rw [Finset.mem_Icc] at hn_mem; omega
      rw [hc.2 n hn_gt, Complex.zero_im, Complex.ofReal_zero, mul_zero, neg_zero]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; simp [show k + n ≠ 0 by omega, show k - n ≠ 0 by omega]
  have hreal := congrArg Complex.re hcmplx
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hreal
  rw [hreal]; ring

private theorem intervalIntegral_one_sub_div_exp_cos {L : ℝ} (hL : 0 < L) (k n : ℤ) :
    2 * ∫ y in (0 : ℝ)..L, ((1 - y / L : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * k * y / L) *
          ((Real.cos (2 * Real.pi * n * y / L) : ℝ) : ℂ) =
      (L : ℂ) * (2 * ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * k * x) *
          ((Real.cos (2 * Real.pi * n * x) : ℝ) : ℂ)) := by
  have hsub := intervalIntegral.integral_comp_div
    (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k * t) *
      ((Real.cos (2 * Real.pi * n * t) : ℝ) : ℂ)) hL.ne' (a := (0 : ℝ)) (b := L)
  rw [zero_div, div_self hL.ne', Complex.real_smul] at hsub
  have harg : (fun y : ℝ ↦ ((1 - y / L : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * k * y / L) *
        ((Real.cos (2 * Real.pi * n * y / L) : ℝ) : ℂ)) =
      fun y : ℝ ↦ ((1 - y / L : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * k * (y / L : ℝ)) *
          ((Real.cos (2 * Real.pi * n * (y / L)) : ℝ) : ℂ) := by
    ext y; congr 3
    · push_cast; ring
    · ring
  rw [harg, hsub]; ring

private theorem integral_one_sub_div_exp_cos_conj {k n : ℤ} :
    2 * ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ)) * x) *
          ((Real.cos (2 * Real.pi * n * x) : ℝ) : ℂ) =
      star (2 * ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * k * x) *
          ((Real.cos (2 * Real.pi * n * x) : ℝ) : ℂ)) := by
  rw [star_mul', Complex.star_def, ← intervalIntegral.intervalIntegral_conj]
  congr 1
  · exact (map_ofNat (starRingEnd ℂ) 2).symm
  · refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      show 2 * Real.pi * Complex.I * k * x =
        ((2 * Real.pi * k * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.conj_I]
    congr 3; push_cast; ring

private theorem I_mul_int_div_re_im (k n : ℤ) :
    let z : ℂ := (Complex.I * k) / (Real.pi * (k : ℂ) ^ 2 - Real.pi * (n : ℂ) ^ 2)
    z.re = 0 ∧ z.im = k / (Real.pi * (k : ℝ) ^ 2 - Real.pi * (n : ℝ) ^ 2) := by
  intro z
  have hz : z = ((k / (Real.pi * (k : ℝ) ^ 2 - Real.pi * (n : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I := by
    simp only [z]; push_cast; ring
  rw [hz, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  exact ⟨by ring, by ring⟩

private theorem quadFormMatrix_diag_trigPolyCoe {L : ℝ} (hL : 0 < L) {N : ℕ} {c : ℤ → ℂ}
    (hc : IsRealTrigPolyCoeff N c) (n : ℤ) :
    quadFormMatrix (intervalFunDist L (trigPolyCoe L N c)) L n n =
      if n = 0 then
        L * ((c 0).re - ∑ k ∈ Finset.Icc (1 : ℤ) N, (c k).im * (2 / (Real.pi * k)))
      else
        L * ((c n).re - (c n).im / (2 * Real.pi * n) +
          ∑ k ∈ (Finset.Icc (1 : ℤ) N).filter (· ≠ (n.natAbs : ℤ)),
            (c k).im * ((2 * k) / (Real.pi * n ^ 2 - Real.pi * k ^ 2))) := by
  rw [quadFormMatrix_def, show kernelMN L n n =
      fun y ↦ 2 * (1 - y / L) * Real.cos (2 * Real.pi * n * y / L) from funext (kernelMN_self L n),
    pairInterval_intervalFunDist hL.le (continuous_trigPolyCoe L N c).continuousOn (by fun_prop)]
  have hint_real : IntervalIntegrable (fun y : ℝ ↦
      trigPolyCoe L N c y * (2 * (1 - y / L) * Real.cos (2 * Real.pi * n * y / L))) volume 0 L :=
    Continuous.intervalIntegrable ((continuous_trigPolyCoe L N c).mul (by fun_prop)) 0 L
  let I₁ : ℤ → ℂ := fun k ↦ 2 * ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * k * x) * ((Real.cos (2 * Real.pi * n * x) : ℝ) : ℂ)
  have hcmplx : ((∫ y in (0 : ℝ)..L,
      trigPolyCoe L N c y * (2 * (1 - y / L) * Real.cos (2 * Real.pi * n * y / L)) : ℝ) : ℂ) =
      (L : ℂ) * ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * I₁ k := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.intervalIntegral_comp_comm hint_real]
    simp_rw [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [integral_trigPolyCoe_mul hc (by fun_prop), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (fun y : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * k * y / L) *
        (2 * ((1 - y / L : ℝ) : ℂ) * ((Real.cos (2 * Real.pi * n * y / L) : ℝ) : ℂ))) =
        fun y : ℝ ↦ 2 * (((1 - y / L : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * k * y / L) *
            ((Real.cos (2 * Real.pi * n * y / L) : ℝ) : ℂ)) := by ext y; ring
    rw [hmul, intervalIntegral.integral_const_mul, intervalIntegral_one_sub_div_exp_cos hL k n]
    dsimp only [I₁]; ring
  have hpair (k : ℤ) (hk0 : 0 < k) :
      (c k * I₁ k + c (-k) * I₁ (-k)).re =
        if k = (n.natAbs : ℤ) then (c n).re - (c n).im / (2 * Real.pi * n)
        else (c k).im * ((2 * k) / (Real.pi * n ^ 2 - Real.pi * k ^ 2)) := by
    rw [show I₁ (-k) = star (I₁ k) from integral_one_sub_div_exp_cos_conj, hc.1 k]
    have hsym : (c k * I₁ k + star (c k) * star (I₁ k)).re =
        2 * ((c k).re * (I₁ k).re - (c k).im * (I₁ k).im) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]; ring
    rw [hsym]
    by_cases hkn : k = (n.natAbs : ℤ)
    · have hn0 : n ≠ 0 := by omega
      rw [ite_eq_left hkn]
      have hI_re_im (z : ℂ) (hz : z = (1 / 2 : ℂ) + ((4 * Real.pi * k)⁻¹ : ℝ) * Complex.I) :
          z.re = 1 / 2 ∧ z.im = (4 * Real.pi * k)⁻¹ := by
        rw [hz]; exact ⟨by simp, by simp⟩
      rcases eq_or_ne k n with rfl | hkn'
      · obtain ⟨hre, him⟩ := hI_re_im (I₁ k) (by
          dsimp only [I₁]; rw [two_mul_integral_one_sub_exp_cos_self hn0]; push_cast; ring)
        rw [hre, him]; ring
      · have hnk : n = -k := by omega
        subst hnk
        have hcos_neg : ∀ x : ℝ, Real.cos (2 * Real.pi * (-k : ℤ) * x) =
            Real.cos (2 * Real.pi * k * x) := fun x ↦ by
          rw [show 2 * Real.pi * ((-k : ℤ) : ℝ) * x = -(2 * Real.pi * k * x) by push_cast; ring,
            Real.cos_neg]
        obtain ⟨hre, him⟩ := hI_re_im (I₁ k) (by
          have hs := two_mul_integral_one_sub_exp_cos_self (n := k) (by omega)
          dsimp only [I₁]; simp_rw [hcos_neg]; rw [hs]; push_cast; ring)
        have hc_re : (c k).re = (c (-k)).re := by
          have := congrArg Complex.re (hc.1 k)
          simp only [Complex.star_def, Complex.conj_re] at this; exact this.symm
        have hc_im : (c k).im = -(c (-k)).im := by
          have := congrArg Complex.im (hc.1 k)
          simp only [Complex.star_def, Complex.conj_im] at this; linarith
        rw [hre, him, hc_re, hc_im, Int.cast_neg]; ring
    · rw [ite_eq_right hkn]
      have hI : I₁ k = (Complex.I * k) / (Real.pi * (k : ℂ) ^ 2 - Real.pi * (n : ℂ) ^ 2) :=
        two_mul_integral_one_sub_exp_cos_ne (by omega) (by omega)
      obtain ⟨hIre, hIim⟩ := I_mul_int_div_re_im k n
      rw [hI, hIre, hIim]
      have h1 : (k : ℝ) ^ 2 - (n : ℝ) ^ 2 ≠ 0 := by
        rw [sq_sub_sq, mul_ne_zero_iff]
        exact ⟨by exact_mod_cast (by omega : k + n ≠ 0), by exact_mod_cast (by omega : k - n ≠ 0)⟩
      have hden1 : Real.pi * (k : ℝ) ^ 2 - Real.pi * (n : ℝ) ^ 2 ≠ 0 := by
        rw [← mul_sub]; exact mul_ne_zero Real.pi_ne_zero h1
      have hden2 : Real.pi * (n : ℝ) ^ 2 - Real.pi * (k : ℝ) ^ 2 ≠ 0 := fun h ↦ hden1 (by linarith)
      rw [show (Real.pi * (n : ℝ) ^ 2 - Real.pi * (k : ℝ) ^ 2) =
          -(Real.pi * (k : ℝ) ^ 2 - Real.pi * (n : ℝ) ^ 2) by ring]
      field_simp [hden1, hden2]; ring
  have hsplit_sum (f : ℤ → ℂ) :
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k = f 0 + ∑ k ∈ Finset.Icc (1 : ℤ) N, (f k + f (-k)) := by
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) N) ((Finset.Icc (1 : ℤ) N).image Neg.neg) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩; rw [Finset.mem_Icc] at hx1 hy; omega
    have hunion : Finset.Icc (-(N : ℤ)) N =
        insert 0 (Finset.Icc (1 : ℤ) N ∪ (Finset.Icc (1 : ℤ) N).image Neg.neg) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx
        rcases lt_trichotomy x 0 with hlt | rfl | hgt
        · exact Or.inr (Or.inr ⟨-x, ⟨by omega, by omega⟩, by omega⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨by omega, hx.2⟩)
      · rintro (rfl | hpos | ⟨y, hy, rfl⟩) <;> omega
    have h0not : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) N ∪ (Finset.Icc (1 : ℤ) N).image Neg.neg := by
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image, not_or, not_and, not_exists]
      exact ⟨fun _ _ ↦ by omega, fun _ _ _ ↦ by omega⟩
    rw [hunion, Finset.sum_insert h0not, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h), Finset.sum_add_distrib]
  have hreal_re := congrArg Complex.re hcmplx
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hreal_re
  rw [hreal_re, hsplit_sum (fun k ↦ c k * I₁ k), Complex.add_re, Complex.re_sum]
  have h0_term : (c 0 * I₁ 0).re = if n = 0 then (c 0).re else 0 := by
    by_cases hn0 : n = 0
    · subst hn0
      have hI0 : I₁ 0 = 1 := by
        simp only [I₁, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, Real.cos_zero,
          Complex.ofReal_one, mul_one]
        have h2 := congrArg ((↑) : ℝ → ℂ) two_mul_integral_one_sub_zero
        simpa [← intervalIntegral.integral_ofReal] using h2
      rw [ite_eq_left rfl, hI0, mul_one]
    · rw [ite_eq_right hn0]
      have hI0 : I₁ 0 = 0 := by
        simpa [I₁] using two_mul_integral_one_sub_exp_cos_ne (k := 0) (n := n) (Ne.symm hn0)
          (by omega)
      rw [hI0, mul_zero, Complex.zero_re]
  rw [h0_term]
  have hsum_pair : (∑ k ∈ Finset.Icc (1 : ℤ) N, (c k * I₁ k + c (-k) * I₁ (-k)).re) =
      ∑ k ∈ Finset.Icc (1 : ℤ) N,
        if k = (n.natAbs : ℤ) then (c n).re - (c n).im / (2 * Real.pi * n)
        else (c k).im * ((2 * k) / (Real.pi * n ^ 2 - Real.pi * k ^ 2)) :=
    Finset.sum_congr rfl fun k hk ↦ hpair k (Finset.mem_Icc.mp hk).1
  simp_rw [hsum_pair]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Int.natAbs_zero, Nat.cast_zero, Int.cast_zero, ↓reduceIte]
    congr 1; conv_rhs => rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkpos : (0 : ℤ) < k := by linarith [(Finset.mem_Icc.mp hk).1]
    have hkreal : (k : ℝ) ≠ 0 := mod_cast hkpos.ne'
    rw [ite_eq_right hkpos.ne']; field_simp [Real.pi_ne_zero, hkreal]; ring
  · rw [ite_eq_right hn0, ite_eq_right hn0, zero_add]
    congr 1
    by_cases hmem : (n.natAbs : ℤ) ∈ Finset.Icc (1 : ℤ) N
    · rw [← Finset.add_sum_erase (Finset.Icc (1 : ℤ) N) _ hmem, ite_eq_left rfl]
      congr 1
      rw [show (Finset.Icc (1 : ℤ) N).erase (n.natAbs : ℤ) =
          (Finset.Icc (1 : ℤ) N).filter (· ≠ (n.natAbs : ℤ)) from by
        ext k; simp [Finset.mem_erase, and_comm]]
      exact Finset.sum_congr rfl fun k hk ↦ ite_eq_right (Finset.mem_filter.mp hk).2
    · have hgt : N < n.natAbs := by rw [Finset.mem_Icc] at hmem; omega
      have hcz : c n = 0 := hc.2 n hgt
      rw [hcz, Complex.zero_re, Complex.zero_im, zero_div, sub_zero, zero_add,
        show (Finset.Icc (1 : ℤ) N).filter (· ≠ (n.natAbs : ℤ)) = Finset.Icc (1 : ℤ) N from by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]; intro; omega]
      exact Finset.sum_congr rfl fun k hk ↦ ite_eq_right fun (h : k = (n.natAbs : ℤ)) ↦ by
        subst h; exact hmem hk

private theorem trigPoly_coeff_unique_of_matrix {L : ℝ} (hL : 0 < L) (N : ℕ) {c₁ c₂ : ℤ → ℂ}
    (hc₁ : IsRealTrigPolyCoeff N c₁) (hc₂ : IsRealTrigPolyCoeff N c₂)
    (hmat : quadFormSubmatrix (intervalFunDist L (trigPolyCoe L N c₁)) L N =
      quadFormSubmatrix (intervalFunDist L (trigPolyCoe L N c₂)) L N) : c₁ = c₂ := by
  have hc0_im : ∀ {c : ℤ → ℂ}, IsRealTrigPolyCoeff N c → (c 0).im = 0 := fun hc ↦ by
    have h := congrArg Complex.im (hc.1 0)
    simp only [neg_zero, Complex.star_def, Complex.conj_im] at h; linarith
  have him_eq : ∀ k : ℤ, (c₁ k).im = (c₂ k).im := fun k ↦ by
    by_cases hk : k.natAbs ≤ N
    · by_cases hk0 : k = 0
      · subst hk0; rw [hc0_im hc₁, hc0_im hc₂]
      · have hk_mem : k ∈ Set.Icc (-(N : ℤ)) N := by rw [Set.mem_Icc]; omega
        have h0_mem : (0 : ℤ) ∈ Set.Icc (-(N : ℤ)) N := by rw [Set.mem_Icc]; omega
        have hq := congrArg (fun M ↦ M ⟨k, hk_mem⟩ ⟨0, h0_mem⟩) hmat
        simp only [quadFormSubmatrix_apply, quadFormMatrix_eq_psiDist, ite_eq_right hk0,
          psiDist_trigPolyCoe hL hc₁, psiDist_trigPolyCoe hL hc₂] at hq
        rw [hc0_im hc₁, hc0_im hc₂, mul_zero, sub_zero, Int.cast_zero, sub_zero, sub_zero] at hq
        have hk_real : (k : ℝ) ≠ 0 := mod_cast hk0
        exact mul_left_cancel₀ (div_ne_zero hL.ne' Real.pi_ne_zero) ((div_left_inj₀ hk_real).mp hq)
    · have hkgt := not_le.mp hk; rw [hc₁.2 k hkgt, hc₂.2 k hkgt]
  ext k
  · by_cases hk : k.natAbs ≤ N
    · have hk_mem : k ∈ Set.Icc (-(N : ℤ)) N := by rw [Set.mem_Icc]; omega
      have hq := congrArg (fun M ↦ M ⟨k, hk_mem⟩ ⟨k, hk_mem⟩) hmat
      simp only [quadFormSubmatrix_apply, quadFormMatrix_diag_trigPolyCoe hL hc₁,
        quadFormMatrix_diag_trigPolyCoe hL hc₂] at hq
      by_cases hk0 : k = 0
      · subst hk0; rw [ite_eq_left rfl, ite_eq_left rfl] at hq
        have hq' := mul_left_cancel₀ hL.ne' hq
        have hsum : (∑ m ∈ Finset.Icc (1 : ℤ) N, (c₁ m).im * (2 / (Real.pi * m))) =
            ∑ m ∈ Finset.Icc (1 : ℤ) N, (c₂ m).im * (2 / (Real.pi * m)) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [him_eq m]
        rw [hsum] at hq'
        exact Complex.ext (by linarith) (him_eq 0)
      · rw [ite_eq_right hk0, ite_eq_right hk0] at hq
        have hq' := mul_left_cancel₀ hL.ne' hq
        have hsum : ∑ m ∈ (Finset.Icc (1 : ℤ) N).filter (· ≠ (k.natAbs : ℤ)),
              (c₁ m).im * ((2 * m) / (Real.pi * k ^ 2 - Real.pi * m ^ 2)) =
            ∑ m ∈ (Finset.Icc (1 : ℤ) N).filter (· ≠ (k.natAbs : ℤ)),
              (c₂ m).im * ((2 * m) / (Real.pi * k ^ 2 - Real.pi * m ^ 2)) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [him_eq m]
        rw [him_eq k, hsum] at hq'
        exact Complex.ext (by linarith) (him_eq k)
    · have hkgt := not_le.mp hk; rw [hc₁.2 k hkgt, hc₂.2 k hkgt]

private theorem quadFormSubmatrix_freedomCoeffs {L : ℝ} (hL : 0 < L) {N : ℕ}
    {Q : Matrix (Set.Icc (-(N : ℤ)) N) (Set.Icc (-(N : ℤ)) N) ℝ}
    {a b : ℤ → ℝ} (ha_even : ∀ i, a (-i) = a i) (hb_odd : ∀ i, b (-i) = -b i)
    (hQ_eq : ∀ i j : Set.Icc (-(N : ℤ)) N,
      Q i j = if (i : ℤ) = j then a i else (b i - b j) / ((i : ℤ) - j)) :
    let y : ℤ → ℝ := fun k ↦ if k.natAbs ≤ N then (Real.pi / L) * b k else 0
    let x : ℤ → ℝ := fun k ↦
      if k.natAbs ≤ N then
        if k = 0 then (a 0) / L + ∑ m ∈ Finset.Icc (1 : ℤ) N, y m * (2 / (Real.pi * m))
        else (a k) / L + y k / (2 * Real.pi * k) -
          ∑ m ∈ (Finset.Icc (1 : ℤ) N).filter (· ≠ (k.natAbs : ℤ)),
            y m * ((2 * m) / (Real.pi * k ^ 2 - Real.pi * m ^ 2))
      else 0
    let c : ℤ → ℂ := fun k ↦ (x k : ℂ) + Complex.I * (y k : ℂ)
    IsRealTrigPolyCoeff N c ∧
      quadFormSubmatrix (intervalFunDist L (trigPolyCoe L N c)) L N = Q := by
  intro y x c
  have hy_odd : ∀ k, y (-k) = -y k := fun k ↦ by
    by_cases hk : k.natAbs ≤ N
    · simp only [y, Int.natAbs_neg, hk, ↓reduceIte, hb_odd k]; ring
    · simp only [y, Int.natAbs_neg, hk, ↓reduceIte, neg_zero]
  have hx_even : ∀ k, x (-k) = x k := fun k ↦ by
    simp only [x, Int.natAbs_neg]; split_ifs with hk hnk0 hk0
    · rfl
    · omega
    · omega
    · simp only [Int.cast_neg, neg_sq]; rw [ha_even k, hy_odd k]; ring
    · rfl
  have hc_real : IsRealTrigPolyCoeff N c := ⟨fun k ↦ Complex.ext (by simp [c, hx_even k])
    (by simp [c, hy_odd k]), fun k hk ↦ by simp [c, x, y, not_le.mpr hk]⟩
  refine ⟨hc_real, Matrix.ext fun i j ↦ ?_⟩
  rw [quadFormSubmatrix_apply, hQ_eq i j]
  by_cases hij : i.1 = j.1
  · rw [hij, ite_eq_left rfl, quadFormMatrix_diag_trigPolyCoe hL hc_real]
    have hj_le : j.1.natAbs ≤ N := by have := j.2; rw [Set.mem_Icc] at this; omega
    have hcim (m : ℤ) : (c m).im = y m := by simp [c]
    have hcre (m : ℤ) : (c m).re = x m := by simp [c]
    simp_rw [hcim, hcre]
    by_cases hj0 : j.1 = 0
    · have hx0 : x 0 = a 0 / L + ∑ m ∈ Finset.Icc (1 : ℤ) N, y m * (2 / (Real.pi * m)) := by
        dsimp only [x]; rw [ite_eq_left (by simp), ite_eq_left rfl]
      rw [ite_eq_left hj0, hj0, hx0]
      set S := ∑ m ∈ Finset.Icc (1 : ℤ) N, y m * (2 / (Real.pi * m))
      field_simp [hL.ne']; ring
    · rw [ite_eq_right hj0]
      have hxj : x j.1 = a j.1 / L + y j.1 / (2 * Real.pi * j.1) -
          ∑ m ∈ (Finset.Icc (1 : ℤ) N).filter (· ≠ (j.1.natAbs : ℤ)),
            y m * ((2 * m) / (Real.pi * j.1 ^ 2 - Real.pi * m ^ 2)) := by
        dsimp only [x]; rw [ite_eq_left hj_le, ite_eq_right hj0]
      rw [hxj]
      set S := ∑ m ∈ (Finset.Icc (1 : ℤ) N).filter (· ≠ (j.1.natAbs : ℤ)),
        y m * ((2 * m) / (Real.pi * j.1 ^ 2 - Real.pi * m ^ 2))
      field_simp [hL.ne']; ring
  · rw [ite_eq_right hij, quadFormMatrix_eq_psiDist, ite_eq_right hij,
      psiDist_trigPolyCoe hL hc_real, psiDist_trigPolyCoe hL hc_real]
    have hi_le : i.1.natAbs ≤ N := by have := i.2; rw [Set.mem_Icc] at this; omega
    have hj_le : j.1.natAbs ≤ N := by have := j.2; rw [Set.mem_Icc] at this; omega
    simp only [c, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_add, zero_mul, one_mul, Complex.ofReal_re, y, hi_le, hj_le, ↓reduceIte]
    field_simp [hL.ne', Real.pi_ne_zero]

/-- Proposition 4.2 (coefficient form): for `L > 0` and any matrix `Q` satisfying
`IsFreedomMatrix N Q`, there exists a unique conjugate-symmetric Fourier coefficient sequence `c`
supported in `[-N, N]` whose induced trigonometric polynomial distribution has `N`-submatrix `Q`. -/
theorem existsUnique_trigPoly_of_isFreedomMatrix {L : ℝ} (hL : 0 < L) (N : ℕ)
    {Q : Matrix (Set.Icc (-(N : ℤ)) N) (Set.Icc (-(N : ℤ)) N) ℝ} (hQ : IsFreedomMatrix N Q) :
    ∃! c : ℤ → ℂ, IsRealTrigPolyCoeff N c ∧
      quadFormSubmatrix (intervalFunDist L (trigPolyCoe L N c)) L N = Q := by
  obtain ⟨a, b, ha_even, hb_odd, hQ_eq⟩ := hQ
  obtain ⟨hc_real, hmat⟩ := quadFormSubmatrix_freedomCoeffs hL ha_even hb_odd hQ_eq
  exact ⟨_, ⟨hc_real, hmat⟩, fun c' ⟨hc', hmat'⟩ ↦
    trigPoly_coeff_unique_of_matrix hL N hc' hc_real (hmat'.trans hmat.symm)⟩

/-- Proposition 4.2 (distribution form): for `L > 0` and any matrix `Q` satisfying
`IsFreedomMatrix N Q`, there exists a unique real trigonometric polynomial distribution `T` of
degree at most `N` on `[0, L]` whose `N`-submatrix equals `Q`. -/
theorem existsUnique_isRealTrigPolyDist_of_isFreedomMatrix {L : ℝ} (hL : 0 < L) (N : ℕ)
    {Q : Matrix (Set.Icc (-(N : ℤ)) N) (Set.Icc (-(N : ℤ)) N) ℝ} (hQ : IsFreedomMatrix N Q) :
    ∃! T : 𝓓'((⊤ : Opens ℝ), ℝ), IsRealTrigPolyDist L N T ∧ quadFormSubmatrix T L N = Q := by
  obtain ⟨c, ⟨hc, hmat⟩, hc_uniq⟩ := existsUnique_trigPoly_of_isFreedomMatrix hL N hQ
  refine ⟨intervalFunDist L (trigPolyCoe L N c), ⟨⟨c, hc, rfl⟩, hmat⟩, ?_⟩
  rintro T ⟨⟨c', hc', rfl⟩, hmat'⟩; rw [hc_uniq c' ⟨hc', hmat'⟩]

/-- Proposition 4.2 (characterization of finite truncations): for `L > 0`, a matrix
`Q` on `[-N, N] × [-N, N]` satisfies `IsFreedomMatrix N Q` if and only if it arises as
`quadFormSubmatrix T L N` for some real distribution `T` supported in `[0, L]`. -/
theorem isFreedomMatrix_iff_exists_quadFormSubmatrix {L : ℝ} (hL : 0 < L) (N : ℕ)
    (Q : Matrix (Set.Icc (-(N : ℤ)) N) (Set.Icc (-(N : ℤ)) N) ℝ) :
    IsFreedomMatrix N Q ↔
      ∃ T : 𝓓'((⊤ : Opens ℝ), ℝ), Distribution.dsupport T ⊆ Set.Icc 0 L ∧
        quadFormSubmatrix T L N = Q := by
  constructor
  · intro hQ
    obtain ⟨T, ⟨hpoly, hmat⟩, -⟩ := existsUnique_isRealTrigPolyDist_of_isFreedomMatrix hL N hQ
    obtain ⟨c, _, rfl⟩ := hpoly
    exact ⟨intervalFunDist L (trigPolyCoe L N c), dsupport_intervalFunDist_subset L _, hmat⟩
  · rintro ⟨T, _, rfl⟩; exact isFreedomMatrix_quadFormSubmatrix T L N

end DiagonalAndFreedom

/-! ### Remark 4.3 (`δ'_0`, line 1121) -/

section Nuance

/-- The even symmetrization of the first Dirac derivative `δ'_0` vanishes identically. -/
theorem symmetrizeDist_deltaDeriv_zero_one :
    symmetrizeDist (Distribution.deltaDeriv (0 : ℝ) 1 : 𝓓'((⊤ : Opens ℝ), ℝ)) = 0 := by
  ext φ; rw [symmetrizeDist_apply, zero_apply, Distribution.deltaDeriv_apply,
    Distribution.deltaDeriv_apply]
  simp only [pow_one, iteratedDeriv_one, neg_mul, one_mul]
  have hd : HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) 0) (-0) := by
    simpa using (φ.contDiff.differentiable (by simp) 0).hasDerivAt
  have hcomp : HasDerivAt (fun x : ℝ ↦ φ (-x)) (-deriv (φ : ℝ → ℝ) 0) 0 := by
    simpa [Function.comp_def] using hd.comp 0 (hasDerivAt_neg 0)
  rw [show (reflectTestFunction φ : ℝ → ℝ) = fun x : ℝ ↦ φ (-x) by ext x; simp, hcomp.deriv]; ring

/-- For `L > 0`, the `(0, 0)` quadratic form entry of `δ'_0` equals `2 / L`. -/
theorem quadFormMatrix_deltaDeriv_zero_one {L : ℝ} (hL : 0 < L) :
    quadFormMatrix (Distribution.deltaDeriv (0 : ℝ) 1) L 0 0 = 2 / L := by
  rw [quadFormMatrix_def, pairInterval_deltaDeriv_zero_one hL.le (contDiff_kernelMN L 0 0),
    show kernelMN L 0 0 = fun y : ℝ ↦ 2 * (1 - y / L) from funext fun y ↦ by simp]
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y / L) (-L⁻¹) 0 := by
    rw [show (fun y : ℝ ↦ 1 - y / L) = fun y ↦ 1 + -(y / L) from funext fun _ ↦ sub_eq_add_neg _ _]
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const L).neg.const_add (1 : ℝ)
  have hd : HasDerivAt (fun y : ℝ ↦ 2 * (1 - y / L)) (-(2 / L)) 0 := by
    convert h1.const_mul 2 using 1; ring
  rw [hd.deriv, neg_neg]

/-- Remark 4.3: for `L > 0`, `δ'_0` is supported in `[0, L]` and has zero even
symmetrization, yet its associated quadratic form matrix is nonzero (`q_{0,0} = 2 / L ≠ 0`). -/
theorem deltaDeriv_zero_one_nuance {L : ℝ} (hL : 0 < L) :
    Distribution.dsupport (Distribution.deltaDeriv (0 : ℝ) 1 : 𝓓'((⊤ : Opens ℝ), ℝ)) ⊆
        Set.Icc 0 L ∧
      symmetrizeDist (Distribution.deltaDeriv (0 : ℝ) 1 : 𝓓'((⊤ : Opens ℝ), ℝ)) = 0 ∧
      quadFormMatrix (Distribution.deltaDeriv (0 : ℝ) 1) L 0 0 = 2 / L ∧
      quadFormMatrix (Distribution.deltaDeriv (0 : ℝ) 1) L 0 0 ≠ 0 :=
  ⟨dsupport_deltaDeriv_zero_one_subset_Icc hL.le, symmetrizeDist_deltaDeriv_zero_one,
    quadFormMatrix_deltaDeriv_zero_one hL, by
      rw [quadFormMatrix_deltaDeriv_zero_one hL]; exact div_ne_zero two_ne_zero hL.ne'⟩

end Nuance

/-! ### Proposition A.3(ii): Kernel `D(|x - y|)` (lines 1630–1641) -/

section AppendixAPropII

private theorem aestronglyMeasurable_ext_zero_Icc {E : Type*} [NormedAddCommGroup E]
    {L : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 L)) (hf0 : ∀ x ∉ Set.Icc 0 L, f x = 0) :
    AEStronglyMeasurable f volume := by
  have hind : (Set.Icc 0 L).indicator f = f := by
    ext x; by_cases hx : x ∈ Set.Icc 0 L <;> simp [hx, hf0]
  rw [← hind]
  exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
    (hf.aestronglyMeasurable measurableSet_Icc)

private theorem bdd_ext_zero_Icc {E : Type*} [NormedAddCommGroup E] {L : ℝ} (hL : 0 ≤ L)
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 L)) (hf0 : ∀ x ∉ Set.Icc 0 L, f x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hL⟩ hf.norm
  refine ⟨‖f x₀‖, norm_nonneg _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc 0 L
  · exact hx₀ hx
  · rw [hf0 x hx, norm_zero]; exact norm_nonneg _

private theorem qmp_add_restrict_prod (L : ℝ) :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 + p.2)
      ((volume.restrict (Set.Icc 0 L)).prod (volume.restrict (Set.Icc 0 L))) volume :=
  (Measure.quasiMeasurePreserving_snd.comp
    (measurePreserving_prod_add volume volume).quasiMeasurePreserving).mono_left
    (Measure.absolutelyContinuous_of_le
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))

private theorem qmp_sub_restrict_prod (L : ℝ) :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2)
      ((volume.restrict (Set.Icc 0 L)).prod (volume.restrict (Set.Icc 0 L))) volume := by
  have hmp_neg : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, -p.2))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hmp : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2)
      ((volume : Measure ℝ).prod volume) volume := by
    simpa [Function.comp_def, sub_eq_add_neg] using (Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_prod_add volume volume).quasiMeasurePreserving).comp
      hmp_neg.quasiMeasurePreserving
  exact hmp.mono_left (Measure.absolutelyContinuous_of_le
    (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))

private theorem integrable_prod_conv_kernel {L : ℝ} {h : ℝ → ℝ} {f g : ℝ → ℂ}
    {Bf Bg Bh : ℝ} (hBf0 : 0 ≤ Bf) (hBg0 : 0 ≤ Bg)
    (hBf : ∀ x, ‖f x‖ ≤ Bf) (hBg : ∀ x, ‖g x‖ ≤ Bg) (hBh : ∀ y ∈ Set.Icc 0 L, ‖h y‖ ≤ Bh)
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Icc 0 L)))
    {φ : ℝ × ℝ → ℝ} (hqmp : QuasiMeasurePreserving φ
      ((volume.restrict (Set.Icc 0 L)).prod (volume.restrict (Set.Icc 0 L))) volume) :
    Integrable (fun p : ℝ × ℝ ↦ star (f p.1) * g (φ p) * (h p.2 : ℂ))
      ((volume.restrict (Set.Icc 0 L)).prod (volume.restrict (Set.Icc 0 L))) := by
  have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ star (f p.1))
      ((volume.restrict (Set.Icc 0 L)).prod (volume.restrict (Set.Icc 0 L))) :=
    continuous_star.comp_aestronglyMeasurable (hf_meas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.mono_left (Measure.absolutelyContinuous_of_le
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))))
  have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (h p.2 : ℂ))
      ((volume.restrict (Set.Icc 0 L)).prod (volume.restrict (Set.Icc 0 L))) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hh_meas).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  refine Integrable.of_bound ((h1.mul (hg_meas.comp_quasiMeasurePreserving hqmp)).mul h3)
    (Bf * Bg * Bh) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  simp only [norm_mul, norm_star, Complex.norm_real]
  exact mul_le_mul (mul_le_mul (hBf p.1) (hBg (φ p)) (norm_nonneg _) hBf0)
    (hBh p.2 hp.2) (norm_nonneg _) (mul_nonneg hBf0 hBg0)

/-- Proposition A.3(ii): for `0 ≤ L`, `h` continuous on `[0, L]`, and `f, g : ℝ → ℂ`
continuous on `[0, L]` and vanishing outside `[0, L]`, integrating `h(y)` against the symmetrized
convolution `(f^* * g)(y) + (f^* * g)(-y)` over `[0, L]` equals the double integral against the
distance kernel `h |x - y|`. -/
theorem integral_symmetrized_convStar_mul {L : ℝ} (hL : 0 ≤ L) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 L)) {f g : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 L))
    (hf₀ : ∀ x ∉ Set.Icc 0 L, f x = 0) (hg : ContinuousOn g (Set.Icc 0 L))
    (hg₀ : ∀ x ∉ Set.Icc 0 L, g x = 0) :
    ∫ y in (0 : ℝ)..L,
        (realConv (convStar f) g y + realConv (convStar f) g (-y)) * (h y : ℂ) =
      ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, star (f x) * (h |x - y| : ℂ) * g y := by
  have hf_meas := aestronglyMeasurable_ext_zero_Icc hf hf₀
  have hg_meas := aestronglyMeasurable_ext_zero_Icc hg hg₀
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Icc 0 L)) :=
    hh.aestronglyMeasurable measurableSet_Icc
  obtain ⟨Bf, hBf0, hBf⟩ := bdd_ext_zero_Icc hL hf hf₀
  obtain ⟨Bg, hBg0, hBg⟩ := bdd_ext_zero_Icc hL hg hg₀
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hL⟩ hh.norm
  let Bh := ‖h y₀‖
  have hBh : ∀ y ∈ Set.Icc 0 L, ‖h y‖ ≤ Bh := fun y hy ↦ hy₀ hy
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) L)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hconv_eq (y : ℝ) :
      realConv (convStar f) g y = ∫ x in Set.Icc 0 L, star (f x) * g (x + y) := by
    rw [realConv_def, ← integral_neg_eq_self (fun u ↦ convStar f u * g (y - u)) volume]
    simp only [convStar_apply, neg_neg, sub_neg_eq_add, add_comm y]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]; intro x hx; simp [hf₀ x hx]
  have hconv_neg_eq (y : ℝ) :
      realConv (convStar f) g (-y) = ∫ x in Set.Icc 0 L, star (f x) * g (x - y) := by
    rw [realConv_def, ← integral_neg_eq_self (fun u ↦ convStar f u * g (-y - u)) volume]
    simp only [convStar_apply, neg_neg]
    simp_rw [show ∀ x : ℝ, -y - -x = x - y from fun x ↦ by ring]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]; intro x hx; simp [hf₀ x hx]
  let F₁ : ℝ × ℝ → ℂ := fun p ↦ star (f p.1) * g (p.1 + p.2) * (h p.2 : ℂ)
  let F₂ : ℝ × ℝ → ℂ := fun p ↦ star (f p.1) * g (p.1 - p.2) * (h p.2 : ℂ)
  have hF₁_int := integrable_prod_conv_kernel hBf0 hBg0 hBf hBg hBh hf_meas hg_meas hh_meas
    (qmp_add_restrict_prod L)
  have hF₂_int := integrable_prod_conv_kernel hBf0 hBg0 hBf hBg hBh hf_meas hg_meas hh_meas
    (qmp_sub_restrict_prod L)
  have hF₁_swap : Integrable (Function.uncurry fun y x ↦ F₁ (x, y))
      ((volume.restrict (Set.Icc 0 L)).prod (volume.restrict (Set.Icc 0 L))) :=
    hF₁_int.swap
  have hF₂_swap : Integrable (Function.uncurry fun y x ↦ F₂ (x, y))
      ((volume.restrict (Set.Icc 0 L)).prod (volume.restrict (Set.Icc 0 L))) :=
    hF₂_int.swap
  rw [intervalIntegral.integral_of_le hL, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hlhs : (∫ y in Set.Icc 0 L,
      (realConv (convStar f) g y + realConv (convStar f) g (-y)) * (h y : ℂ)) =
      (∫ y in Set.Icc 0 L, ∫ x in Set.Icc 0 L, F₁ (x, y)) +
        (∫ y in Set.Icc 0 L, ∫ x in Set.Icc 0 L, F₂ (x, y)) := by
    have hsplit : (fun y : ℝ ↦
        (realConv (convStar f) g y + realConv (convStar f) g (-y)) * (h y : ℂ)) =
        (fun y ↦ ∫ x in Set.Icc 0 L, F₁ (x, y)) + fun y ↦ ∫ x in Set.Icc 0 L, F₂ (x, y) := by
      ext y; simp only [Pi.add_apply, add_mul, hconv_eq y, hconv_neg_eq y, F₁, F₂,
        integral_mul_const]
    rw [hsplit]; exact integral_add hF₁_swap.integral_prod_left hF₂_swap.integral_prod_left
  rw [hlhs, MeasureTheory.integral_integral_swap hF₁_swap,
    MeasureTheory.integral_integral_swap hF₂_swap,
    ← integral_add hF₁_int.integral_prod_left hF₂_int.integral_prod_left,
    intervalIntegral.integral_of_le hL, setIntegral_congr_set Ioc_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  have hinner1 : (∫ y in Set.Icc 0 L, F₁ (x, y)) =
      star (f x) * ∫ z in Set.Icc x L, (h |x - z| : ℂ) * g z := by
    simp only [F₁, mul_assoc, integral_const_mul]; congr 1
    rw [← integral_indicator measurableSet_Icc,
      ← integral_add_right_eq_self (fun y ↦ (Set.Icc 0 L).indicator
        (fun t ↦ g (x + t) * (h t : ℂ)) y) (-x),
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
    by_cases hz : z ∈ Set.Icc x L
    · have hzx : z + -x ∈ Set.Icc 0 L := ⟨by linarith [hz.1], by linarith [hz.2, hx.1]⟩
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hzx, show x + (z + -x) = z by ring,
        show |x - z| = z - x from by rw [abs_of_nonpos (sub_nonpos.mpr hz.1)]; ring,
        show z + -x = z - x by ring, mul_comm]
    · rw [Set.indicator_of_notMem hz]
      by_cases hzx : z + -x ∈ Set.Icc 0 L
      · rw [Set.indicator_of_mem hzx, show x + (z + -x) = z by ring,
          hg₀ z (fun hm ↦ hz ⟨by linarith [hzx.1], hm.2⟩), zero_mul]
      · rw [Set.indicator_of_notMem hzx]
  have hinner2 : (∫ y in Set.Icc 0 L, F₂ (x, y)) =
      star (f x) * ∫ z in Set.Icc 0 x, (h |x - z| : ℂ) * g z := by
    simp only [F₂, mul_assoc, integral_const_mul]; congr 1
    rw [← integral_indicator measurableSet_Icc,
      ← integral_sub_left_eq_self (fun y ↦ (Set.Icc 0 L).indicator
        (fun t ↦ g (x - t) * (h t : ℂ)) y) volume x,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
    by_cases hz : z ∈ Set.Icc 0 x
    · have hxz : x - z ∈ Set.Icc 0 L := ⟨by linarith [hz.2], by linarith [hz.1, hx.2]⟩
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hxz, sub_sub_cancel,
        show |x - z| = x - z from abs_of_nonneg (sub_nonneg.mpr hz.2), mul_comm]
    · rw [Set.indicator_of_notMem hz]
      by_cases hxz : x - z ∈ Set.Icc 0 L
      · rw [Set.indicator_of_mem hxz, sub_sub_cancel,
          hg₀ z (fun hm ↦ hz ⟨hm.1, by linarith [hxz.1]⟩), zero_mul]
      · rw [Set.indicator_of_notMem hxz]
  have hInt_Icc : IntegrableOn (fun z : ℝ ↦ (h |x - z| : ℂ) * g z) (Set.Icc 0 L) volume := by
    refine ContinuousOn.integrableOn_Icc (ContinuousOn.mul ?_ hg)
    exact Complex.continuous_ofReal.comp_continuousOn (hh.comp (by fun_prop) fun z hz ↦
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hx.1, hx.2, hz.1, hz.2],
        by linarith [hx.1, hx.2, hz.1, hz.2]⟩⟩)
  have hsum_int : (∫ z in Set.Icc 0 x, (h |x - z| : ℂ) * g z) +
      (∫ z in Set.Icc x L, (h |x - z| : ℂ) * g z) = ∫ z in Set.Icc 0 L, (h |x - z| : ℂ) * g z := by
    have haed : AEDisjoint volume (Set.Icc 0 x) (Set.Icc x L) := by
      rw [AEDisjoint, show Set.Icc 0 x ∩ Set.Icc x L = {x} from Set.ext fun z ↦
        ⟨fun ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ le_antisymm h1 h2,
          by rintro rfl; exact ⟨⟨hx.1, le_rfl⟩, ⟨le_rfl, hx.2⟩⟩⟩]
      exact measure_singleton x
    rw [← setIntegral_union₀ haed measurableSet_Icc.nullMeasurableSet
        (hInt_Icc.mono_set (Set.Icc_subset_Icc_right hx.2))
        (hInt_Icc.mono_set (Set.Icc_subset_Icc_left hx.1)), Set.Icc_union_Icc_eq_Icc hx.1 hx.2]
  rw [hinner1, hinner2, ← mul_add, add_comm (∫ z in Set.Icc x L, _), hsum_int,
    ← integral_const_mul, intervalIntegral.integral_of_le hL, setIntegral_congr_set Ioc_ae_eq_Icc]
  exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by ring

end AppendixAPropII

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Non-vacuity witness: `δ_0` is supported in `[0, 1]` with `q_{0,0} = 2`. -/
theorem delta_zero_unitIcc_witness :
    Distribution.dsupport (Distribution.delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ)) ⊆ Set.Icc 0 1 ∧
      quadFormMatrix (Distribution.delta (0 : ℝ)) 1 0 0 = 2 :=
  ⟨dsupport_delta_zero_subset_Icc zero_le_one, by
    rw [quadFormMatrix_delta_zero zero_le_one 0 0]; norm_num⟩

/-- Negative witness: `δ_{-1}` is not supported in `[0, 1]`. -/
theorem not_dsupport_delta_neg_one_subset_unitIcc :
    ¬ Distribution.dsupport (Distribution.delta (-1 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ)) ⊆ Set.Icc 0 1 := by
  rw [Distribution.dsupport_delta (-1 : ℝ) trivial, Set.singleton_subset_iff, Set.mem_Icc]
  intro h; linarith [h.1]

/-- Positive and negative witnesses for `IsFreedomMatrix 1`. -/
theorem isFreedomMatrix_witness :
    IsFreedomMatrix 1 (quadFormSubmatrix (Distribution.delta (0 : ℝ)) 1 1) ∧
      ∃ Q : Matrix (Set.Icc (-1 : ℤ) 1) (Set.Icc (-1 : ℤ) 1) ℝ, ¬ IsFreedomMatrix 1 Q := by
  refine ⟨isFreedomMatrix_quadFormSubmatrix _ 1 1,
    Matrix.of (fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else 0), ?_⟩
  rintro ⟨a, b, -, -, hQ⟩
  have h01 := hQ ⟨0, by decide⟩ ⟨1, by decide⟩
  have h10 := hQ ⟨1, by decide⟩ ⟨0, by decide⟩
  simp only [Matrix.of_apply, true_and, ↓reduceIte] at h01 h10
  norm_num at h01 h10; linarith

end Witnesses

end Papers.arxiv_2511_23257

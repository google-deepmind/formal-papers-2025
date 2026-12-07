module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Faulhuber, "Operator-isomorphism
   pairs and Zak transform methods for the study of Gabor systems", arXiv:2502.08358 (v2),
   https://arxiv.org/abs/2502.08358. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08358.HermiteGabor
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta

/-!
# Jacobi Theta Proof for the Second Hermite Function `h₂`

Formalization of Subsection 6.2 of Markus Faulhuber, *Operator-isomorphism pairs and Zak
transform methods for the study of Gabor systems* (`arXiv:2502.08358v2`, 2025): the explicit
formula `h₂(t) = 2^{-1/4}(-1 + 4π t²) e^{-π t²}`, the Jacobi theta-3 function `ϑ₃(z; τ)` and
`θ₃(α) = ϑ₃(0; iα)`, the Jacobi modular identity `√α θ₃(α) = θ₃(1/α)` and its logarithmic
derivative, the evaluation `2^{1/4}(Z h₂)(0, 0) = -θ₃(1) - 4 θ₃'(1) = 0`, and the resulting
independent proof that `G(h₂, (1/√2) R_r ℤ²)` is not a Gabor frame for `L²(ℝ, ℂ)`.

## Main declarations

- Explicit second Hermite function and its Zak transform: `hermiteFun_two_explicit`,
  `zak_hermiteFun_two_explicit`.
- Jacobi theta-3 functions and modular functional equation: `jacobiThetaTwoVar`, `thetaThree`,
  `ofReal_thetaThree_eq_jacobiThetaTwoVar`, `thetaThree_functional_eq`.
- Derivative identity and logarithmic differentiation: `deriv_thetaThree_eq`,
  `zak_hermiteFun_two_zero_zero_eq_thetaThree`, `logDeriv_thetaThree_functional_eq`,
  `logDeriv_thetaThree_symm_eq`.
- Vanishing at `(0, 0)` and non-frame corollary for `h₂`:
  `thetaThree_one_add_four_deriv_eq_zero`, `zak_hermiteFun_two_zero_zero_via_theta`,
  `not_isSingleGaborFrame_hermite_two_rot_via_theta`.

## Source correspondence

From `Zak_SampTA_Faulhuber.tex` (`arXiv:2502.08358v2`,
Subsection 6.2):
- Equation (368) (`line 368`): `hermiteFun_two_explicit`.
- Equation (374) (`line 374`): `zak_hermiteFun_two_explicit`.
- Equations (378) and (382) (`lines 378, 382`): `jacobiThetaTwoVar`, `thetaThree`,
  `ofReal_thetaThree_eq_jacobiThetaTwoVar`.
- Equation (`\label{eq:Jacobi}`, line 386): `thetaThree_functional_eq`.
- Equation (390) (`line 390`): `zak_hermiteFun_two_zero_zero_eq_thetaThree`.
- Equations (394) and (396) (`lines 394–396`): `logDeriv_thetaThree_functional_eq`,
  `logDeriv_thetaThree_symm_eq`.
- Equation (400) (`line 400`): `thetaThree_one_add_four_deriv_eq_zero`,
  `zak_hermiteFun_two_zero_zero_via_theta`.
- Line 404: `not_isSingleGaborFrame_hermite_two_rot_via_theta`.

## Formalization Notes

1. In `Zak_SampTA_Faulhuber.tex` (`\label{eq:Zak_PSF}`, line 266), the Poisson summation formula
   for the Zak transform is written
   $\mathcal{Z}f(x,\omega) = e^{-2\pi i x\omega}\mathcal{Z}\widehat{f}(-\omega,x)$, whereas
   Poisson summation on $t \mapsto f(t-x) e^{2\pi i \omega t}$ yields
   $\mathcal{Z}f(x,\omega) = e^{+2\pi i x\omega}\mathcal{Z}\widehat{f}(\omega,-x)$ (`zak_fourier`;
   refuted for the source sign/argument order on the Gaussian window by
   `not_zak_fourier_source_sign`).
2. In `Zak_SampTA_Faulhuber.tex` (`line 394`), the first term of the logarithmic derivative is
   typeset as `\frac{1}{2a}` instead of `\frac{1}{2\alpha}`; line 396 restores `\alpha`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2502_08358

private lemma summable_int_of_nat {f : ℤ → ℝ}
    (hp : Summable fun n : ℕ ↦ f n) (hn : Summable fun n : ℕ ↦ f (-(n + 1 : ℕ))) :
    Summable f := by
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨hp, ?_⟩
  rw [← summable_nat_add_iff 1]
  exact hn.congr fun n ↦ by push_cast; rfl

private lemma tsum_int_eq_zero_add_pos_neg {f : ℤ → ℝ} (hf : Summable f) :
    ∑' k : ℤ, f k = f 0 + (∑' n : ℕ, f (n + 1 : ℕ)) + ∑' n : ℕ, f (-(n + 1 : ℕ)) := by
  rw [tsum_int_eq_zero_add_tsum_pnat hf,
    ← Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ ↦ f n),
    ← Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ ↦ f (-n)),
    add_assoc]
  simp only [Equiv.pnatEquivNat, Equiv.coe_fn_symm_mk, Nat.succPNat_coe, Nat.cast_succ,
    neg_add_rev]
  ring

/-! ### 1. Explicit Formula for `h₂` and Its Zak Transform -/

private lemma sqrt_sqrt_two_pi_div_sqrt_two_sqrt_pi :
    Real.sqrt (Real.sqrt (2 * Real.pi)) / Real.sqrt ((2 : ℝ) * Real.sqrt Real.pi) =
      (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlhs_pos : 0 < Real.sqrt (Real.sqrt (2 * Real.pi)) /
      Real.sqrt ((2 : ℝ) * Real.sqrt Real.pi) := by positivity
  have hrhs_pos : 0 < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  refine (pow_left_inj₀ hlhs_pos.le hrhs_pos.le (by decide : 4 ≠ 0)).mp ?_
  rw [div_pow]
  have hnum : (Real.sqrt (Real.sqrt (2 * Real.pi))) ^ 4 = 2 * Real.pi := by
    calc (Real.sqrt (Real.sqrt (2 * Real.pi))) ^ 4
        = ((Real.sqrt (Real.sqrt (2 * Real.pi))) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (2 * Real.pi)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      _ = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hden : (Real.sqrt ((2 : ℝ) * Real.sqrt Real.pi)) ^ 4 = 4 * Real.pi := by
    calc (Real.sqrt ((2 : ℝ) * Real.sqrt Real.pi)) ^ 4
        = ((Real.sqrt ((2 : ℝ) * Real.sqrt Real.pi)) ^ 2) ^ 2 := by ring
      _ = ((2 : ℝ) * Real.sqrt Real.pi) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      _ = 4 * (Real.sqrt Real.pi) ^ 2 := by ring
      _ = 4 * Real.pi := by rw [Real.sq_sqrt hpi.le]
  have hrhs4 : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num [Real.rpow_neg_one]
  rw [hnum, hden, hrhs4]
  field_simp [hpi.ne']
  norm_num

/-- Explicit formula for the second `2π`-normalized Hermite function (`Zak_SampTA_Faulhuber.tex`,
eq. (368)): `h₂(t) = 2^{-1/4}(-1 + 4π t²) e^{-π t²}`. -/
theorem hermiteFun_two_explicit (t : ℝ) :
    hermiteFun 2 t =
      (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (-1 + 4 * Real.pi * (t : ℂ) ^ 2) *
        Complex.exp (-Real.pi * (t : ℂ) ^ 2) := by
  rw [hermiteFun_apply, TauCeti.twoPiHermiteFunction_def, TauCeti.hermiteFunction_two]
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpoly : (Real.sqrt (2 * Real.pi) * t * Real.sqrt 2) ^ 2 - 1 = -1 + 4 * Real.pi * t ^ 2 := by
    calc (Real.sqrt (2 * Real.pi) * t * Real.sqrt 2) ^ 2 - 1
        = Real.sqrt (2 * Real.pi) ^ 2 * Real.sqrt 2 ^ 2 * t ^ 2 - 1 := by ring
      _ = (2 * Real.pi) * 2 * t ^ 2 - 1 := by rw [hsq, hsq2]
      _ = -1 + 4 * Real.pi * t ^ 2 := by ring
  have hexp : -((Real.sqrt (2 * Real.pi) * t) ^ 2 / 2) = -Real.pi * t ^ 2 := by
    calc -((Real.sqrt (2 * Real.pi) * t) ^ 2 / 2)
        = -(Real.sqrt (2 * Real.pi) ^ 2 * t ^ 2 / 2) := by ring
      _ = -(2 * Real.pi * t ^ 2 / 2) := by rw [hsq]
      _ = -Real.pi * t ^ 2 := by ring
  rw [hpoly, hexp]
  have hreal : Real.sqrt (Real.sqrt (2 * Real.pi)) *
      ((-1 + 4 * Real.pi * t ^ 2) * Real.exp (-Real.pi * t ^ 2) /
        Real.sqrt ((2 : ℝ) * Real.sqrt Real.pi)) =
      (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (-1 + 4 * Real.pi * t ^ 2) * Real.exp (-Real.pi * t ^ 2) := by
    rw [← sqrt_sqrt_two_pi_div_sqrt_two_sqrt_pi]
    ring
  rw [hreal]
  push_cast
  rfl

/-- Explicit Zak series for `h₂` (`Zak_SampTA_Faulhuber.tex`, eq. (374)):
`2^{1/4}(Z h₂)(x, ω) = ∑' k : ℤ, (-1 + 4π(k - x)²) e^{-π(k - x)²} e^{2π i k ω}`. -/
theorem zak_hermiteFun_two_explicit (x ω : ℝ) :
    (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * zak (hermiteFun 2) x ω =
      ∑' k : ℤ, (-1 + 4 * Real.pi * ((k : ℂ) - x) ^ 2) *
        Complex.exp (-Real.pi * ((k : ℂ) - x) ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * k * ω) := by
  rw [zak_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [hermiteFun_two_explicit]
  have hpow : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add zero_lt_two]
    norm_num
  calc (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        ((((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          (-1 + 4 * (Real.pi : ℂ) * (((k : ℝ) - x : ℝ) : ℂ) ^ 2) *
          Complex.exp (-(Real.pi : ℂ) * (((k : ℝ) - x : ℝ) : ℂ) ^ 2) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (k : ℂ)))
      = ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) *
          ((-1 + 4 * (Real.pi : ℂ) * ((k : ℂ) - (x : ℂ)) ^ 2) *
          Complex.exp (-(Real.pi : ℂ) * ((k : ℂ) - (x : ℂ)) ^ 2) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ω : ℂ))) := by
        push_cast; ring
    _ = (-1 + 4 * (Real.pi : ℂ) * ((k : ℂ) - (x : ℂ)) ^ 2) *
          Complex.exp (-(Real.pi : ℂ) * ((k : ℂ) - (x : ℂ)) ^ 2) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ω : ℂ)) := by
        rw [hpow, one_mul]

/-! ### 2. Jacobi Theta-3 Function and Modular Functional Equation -/

/-- Two-variable Jacobi theta-3 function (`Zak_SampTA_Faulhuber.tex`, eq. (378)):
`ϑ₃(z; τ) = ∑' k : ℤ, exp(π i τ k² + 2π i k z)`. -/
def jacobiThetaTwoVar (z τ : ℂ) : ℂ :=
  ∑' k : ℤ, Complex.exp (Real.pi * Complex.I * τ * (k : ℂ) ^ 2 + 2 * Real.pi * Complex.I * k * z)

/-- Definitional unfolding of `jacobiThetaTwoVar`. -/
theorem jacobiThetaTwoVar_def (z τ : ℂ) :
    jacobiThetaTwoVar z τ =
      ∑' k : ℤ,
        Complex.exp (Real.pi * Complex.I * τ * (k : ℂ) ^ 2 + 2 * Real.pi * Complex.I * k * z) := by
  rfl

/-- Restricted real Jacobi theta-3 function (`Zak_SampTA_Faulhuber.tex`, eq. (382)):
`θ₃(α) = ϑ₃(0; iα) = Real.jacobiTheta₃ α`. -/
def thetaThree (α : ℝ) : ℝ :=
  Real.jacobiTheta₃ α

/-- Definitional unfolding of `thetaThree`. -/
theorem thetaThree_def (α : ℝ) : thetaThree α = Real.jacobiTheta₃ α := by rfl

/-- Complex specialization identity `θ₃(α) = ϑ₃(0; iα)` for `α > 0` (eq. (382)). -/
theorem ofReal_thetaThree_eq_jacobiThetaTwoVar {α : ℝ} (hα : 0 < α) :
    (thetaThree α : ℂ) = jacobiThetaTwoVar 0 (Complex.I * α) := by
  rw [thetaThree_def, Real.ofReal_jacobiTheta₃ hα, jacobiTheta, jacobiThetaTwoVar_def]
  refine tsum_congr fun k ↦ ?_
  congr 1
  simp only [mul_zero, add_zero]
  ring

/-- Jacobi modular functional equation (`eq:Jacobi`, line 386):
`√α θ₃(α) = θ₃(1 / α)` for every `α > 0`. -/
theorem thetaThree_functional_eq {α : ℝ} (hα : 0 < α) :
    Real.sqrt α * thetaThree α = thetaThree (1 / α) :=
  (Real.jacobiTheta₃_inv hα).symm

/-! ### 3. Derivative Identity and Logarithmic Differentiation at `α = 1` -/

/-- Derivative of `θ₃` on `(0, ∞)`:
`θ₃'(α) = -π ∑' k : ℤ, k² exp(-π k² α)`. -/
theorem deriv_thetaThree_eq {α : ℝ} (hα : 0 < α) :
    deriv thetaThree α =
      -Real.pi * ∑' k : ℤ, (k : ℝ) ^ 2 * Real.exp (-Real.pi * (k : ℝ) ^ 2 * α) := by
  have hev : thetaThree =ᶠ[𝓝 α] fun x ↦ 1 + 2 * Real.riemannPsi x := by
    filter_upwards [eventually_gt_nhds hα] with x hx
    exact Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi hx
  have hdiff : DifferentiableAt ℝ Real.riemannPsi α :=
    (Real.contDiffOn_riemannPsi.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioi.mem_nhds hα)
  rw [hev.deriv_eq, deriv_const_add, deriv_const_mul _ hdiff, Real.deriv_riemannPsi_eq_tsum hα]
  have hsumm_int :
      Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * Real.exp (-Real.pi * (k : ℝ) ^ 2 * α)) := by
    have hpos : Summable (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * α)) :=
      Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 2 hα
    refine summable_int_of_nat ?_ ?_
    · rw [← summable_nat_add_iff 1]
      exact hpos.congr fun n ↦ by push_cast; ring
    · exact hpos.congr fun n ↦ by push_cast; ring
  have hsplit := tsum_int_eq_zero_add_pos_neg hsumm_int
  rw [hsplit, Int.cast_zero, zero_pow two_ne_zero, zero_mul, zero_add]
  simp only [Int.cast_neg, Int.cast_natCast, neg_sq]
  ring

/-- Theta-derivative identity at the origin (`Zak_SampTA_Faulhuber.tex`, eq. (390)):
`2^{1/4}(Z h₂)(0, 0) = -θ₃(1) - 4 θ₃'(1)`. -/
theorem zak_hermiteFun_two_zero_zero_eq_thetaThree :
    (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * zak (hermiteFun 2) 0 0 =
      ((-thetaThree 1 - 4 * deriv thetaThree 1 : ℝ) : ℂ) := by
  rw [zak_hermiteFun_two_explicit 0 0, thetaThree_def, Real.jacobiTheta₃_def,
    deriv_thetaThree_eq zero_lt_one]
  have hs0 : Summable (fun k : ℤ ↦ Real.exp (-Real.pi * (k : ℝ) ^ 2)) := by
    simpa using Real.summable_exp_neg_pi_mul_sq_int zero_lt_one
  have hs2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * Real.exp (-Real.pi * (k : ℝ) ^ 2)) := by
    have hpos : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * 1)) :=
      Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 2 zero_lt_one
    refine summable_int_of_nat ?_ ?_
    · rw [← summable_nat_add_iff 1]
      exact hpos.congr fun n ↦ by push_cast; ring
    · exact hpos.congr fun n ↦ by push_cast; ring
  have hs2' : Summable (fun k : ℤ ↦
      (4 * Real.pi) * ((k : ℝ) ^ 2 * Real.exp (-Real.pi * (k : ℝ) ^ 2))) :=
    hs2.mul_left (4 * Real.pi)
  have hreal_tsum :
      -(∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 * 1)) -
        4 * (-Real.pi * ∑' k : ℤ, (k : ℝ) ^ 2 * Real.exp (-Real.pi * (k : ℝ) ^ 2 * 1)) =
      ∑' k : ℤ, (-1 + 4 * Real.pi * (k : ℝ) ^ 2) * Real.exp (-Real.pi * (k : ℝ) ^ 2) := by
    simp only [mul_one]
    have hlin : -(∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2)) -
        4 * (-Real.pi * ∑' k : ℤ, (k : ℝ) ^ 2 * Real.exp (-Real.pi * (k : ℝ) ^ 2)) =
        (∑' k : ℤ, -Real.exp (-Real.pi * (k : ℝ) ^ 2)) +
          ∑' k : ℤ, (4 * Real.pi) * ((k : ℝ) ^ 2 * Real.exp (-Real.pi * (k : ℝ) ^ 2)) := by
      rw [tsum_neg, tsum_mul_left]
      ring
    rw [hlin, ← hs0.neg.tsum_add hs2']
    refine tsum_congr fun k ↦ ?_
    ring
  rw [hreal_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  push_cast
  simp only [sub_zero, mul_zero, Complex.exp_zero, mul_one]

/-- Logarithmic derivative of the Jacobi functional equation (`Zak_SampTA_Faulhuber.tex`,
eq. (394)): `1 / (2α) + θ₃'(α) / θ₃(α) = -(1 / α²) * (θ₃'(1/α) / θ₃(1/α))` for all `α > 0`. -/
theorem logDeriv_thetaThree_functional_eq {α : ℝ} (hα : 0 < α) :
    1 / (2 * α) + deriv thetaThree α / thetaThree α =
      -(1 / α ^ 2) * (deriv thetaThree (1 / α) / thetaThree (1 / α)) := by
  have hdiff_theta : ∀ {x : ℝ}, 0 < x → DifferentiableAt ℝ thetaThree x := fun {x} hx ↦ by
    have hev : thetaThree =ᶠ[𝓝 x] fun y ↦ 1 + 2 * Real.riemannPsi y := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi hy
    have hpsi : DifferentiableAt ℝ Real.riemannPsi x :=
      (Real.contDiffOn_riemannPsi.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds hx)
    exact (hev.differentiableAt_iff).mpr ((differentiableAt_const _).add (hpsi.const_mul 2))
  have hlhs_deriv : HasDerivAt (fun x : ℝ ↦ Real.sqrt x * thetaThree x)
      ((1 / (2 * Real.sqrt α)) * thetaThree α + Real.sqrt α * deriv thetaThree α) α := by
    have h1 := Real.hasDerivAt_sqrt hα.ne'
    have h2 := (hdiff_theta hα).hasDerivAt
    convert h1.mul h2 using 1
  have hinv_deriv : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) / x) (-(1 / α ^ 2)) α := by
    simpa [one_div] using hasDerivAt_inv hα.ne'
  have hrhs_deriv : HasDerivAt (fun x : ℝ ↦ thetaThree (1 / x))
      (deriv thetaThree (1 / α) * (-(1 / α ^ 2))) α :=
    HasDerivAt.comp α (hdiff_theta (one_div_pos.mpr hα)).hasDerivAt hinv_deriv
  have hev_eq : (fun x : ℝ ↦ Real.sqrt x * thetaThree x) =ᶠ[𝓝 α]
      fun x : ℝ ↦ thetaThree (1 / x) := by
    filter_upwards [eventually_gt_nhds hα] with x hx
    exact thetaThree_functional_eq hx
  have hderiv_eq : (1 / (2 * Real.sqrt α)) * thetaThree α + Real.sqrt α * deriv thetaThree α =
      deriv thetaThree (1 / α) * (-(1 / α ^ 2)) :=
    (hev_eq.hasDerivAt_iff.mp hlhs_deriv).unique hrhs_deriv
  have hth_pos : 0 < thetaThree α := Real.jacobiTheta₃_pos hα
  have hth_inv_pos : 0 < thetaThree (1 / α) := Real.jacobiTheta₃_pos (one_div_pos.mpr hα)
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
  have hmod := thetaThree_functional_eq hα
  have hdiv := congrArg (fun y : ℝ ↦ y / (Real.sqrt α * thetaThree α)) hderiv_eq
  have h1 : ((1 / (2 * Real.sqrt α)) * thetaThree α + Real.sqrt α * deriv thetaThree α) /
      (Real.sqrt α * thetaThree α) = 1 / (2 * α) + deriv thetaThree α / thetaThree α := by
    field_simp [hsqrt_pos.ne', hth_pos.ne']
    rw [Real.sq_sqrt hα.le]
    ring
  have h2 : (deriv thetaThree (1 / α) * (-(1 / α ^ 2))) / (Real.sqrt α * thetaThree α) =
      -(1 / α ^ 2) * (deriv thetaThree (1 / α) / thetaThree (1 / α)) := by
    rw [hmod]
    ring
  rw [h1, h2] at hdiv
  exact hdiv

/-- Symmetric logarithmic derivative form (`Zak_SampTA_Faulhuber.tex`, eq. (396)):
`α (θ₃'(α) / θ₃(α)) + (1/α) (θ₃'(1/α) / θ₃(1/α)) = -1 / 2` for all `α > 0`. -/
theorem logDeriv_thetaThree_symm_eq {α : ℝ} (hα : 0 < α) :
    α * (deriv thetaThree α / thetaThree α) +
      (1 / α) * (deriv thetaThree (1 / α) / thetaThree (1 / α)) = -(1 / 2) := by
  have h := congrArg (fun y : ℝ ↦ α * y) (logDeriv_thetaThree_functional_eq hα)
  have hlhs : α * (1 / (2 * α) + deriv thetaThree α / thetaThree α) =
      1 / 2 + α * (deriv thetaThree α / thetaThree α) := by
    field_simp [hα.ne']
  have hrhs : α * (-(1 / α ^ 2) * (deriv thetaThree (1 / α) / thetaThree (1 / α))) =
      -((1 / α) * (deriv thetaThree (1 / α) / thetaThree (1 / α))) := by
    field_simp [hα.ne']
  rw [hlhs, hrhs] at h
  linarith

/-! ### 4. Vanishing of `(Z h₂)(0, 0)` and Non-Frame Corollary -/

/-- Exact relation at `α = 1` (`Zak_SampTA_Faulhuber.tex`, eq. (400)):
`θ₃(1) + 4 θ₃'(1) = 0`. -/
theorem thetaThree_one_add_four_deriv_eq_zero :
    thetaThree 1 + 4 * deriv thetaThree 1 = 0 := by
  have h1 := logDeriv_thetaThree_symm_eq zero_lt_one
  have hpos : 0 < thetaThree 1 := Real.jacobiTheta₃_pos zero_lt_one
  have h2 : 2 * (deriv thetaThree 1 / thetaThree 1) = -(1 / 2) := by linarith
  have h3 := congrArg (fun y : ℝ ↦ 2 * thetaThree 1 * y) h2
  field_simp [hpos.ne'] at h3
  linarith

/-- Vanishing `(Z h₂)(0, 0) = 0` deduced via Jacobi's theta identity (eq. (400)). -/
theorem zak_hermiteFun_two_zero_zero_via_theta :
    zak (hermiteFun 2) 0 0 = 0 := by
  have h := zak_hermiteFun_two_zero_zero_eq_thetaThree
  have h0 : -thetaThree 1 - 4 * deriv thetaThree 1 = 0 := by
    linarith [thetaThree_one_add_four_deriv_eq_zero]
  rw [h0, Complex.ofReal_zero] at h
  have h2pos : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos zero_lt_two _).ne'
  exact (mul_eq_zero.mp h).resolve_left h2pos

private lemma mem_latticeZ2 (p : ℝ × ℝ) :
    p ∈ latticeZ2 ↔ ∃ km : ℤ × ℤ, ((km.1 : ℝ), (km.2 : ℝ)) = p := by
  rw [latticeZ2_def]
  rfl

/-- Independent proof via Jacobi's theta identity (`Zak_SampTA_Faulhuber.tex`, line 404):
`G(h₂, (1/√2) R_r ℤ²)` is not a Gabor frame for `L²(ℝ, ℂ)`. -/
theorem not_isSingleGaborFrame_hermite_two_rot_via_theta (r A B : ℝ) :
    ¬ IsSingleGaborFrame (hermiteLp 2) (rotPlaneClockwise r '' latticeSqrtTwoInv) A B := by
  have hz00 : zak (hermiteFun 2) 0 0 = 0 := zak_hermiteFun_two_zero_zero_via_theta
  have hz12 : zak (hermiteFun 2) (1 / 2) (1 / 2) = 0 :=
    zak_half_half_eq_zero_of_even (hermiteFun_even 1)
  -- Reduce rotated `(1/√2) ℤ²` to `ℤ² ∪ (ℤ + 1/2)²` via `R_{π/4 - r}` and `ℱ_{π/4 - r}`
  let θ : ℝ := Real.pi / 4 - r
  have himg : rotPlaneClockwise θ '' (rotPlaneClockwise r '' latticeSqrtTwoInv) =
      latticeZ2 ∪ latticeZ2HalfBoth := by
    have hcomp : rotPlaneClockwise θ '' (rotPlaneClockwise r '' latticeSqrtTwoInv) =
        rotPlaneClockwise (Real.pi / 4) '' latticeSqrtTwoInv := by
      ext p
      simp only [mem_image, exists_exists_and_eq_and, rotPlaneClockwise_def,
        Gabor.rotPlaneEquiv_apply, ← Gabor.rotPlane_add]
      have hangle : -θ + -r = -(Real.pi / 4) := by dsimp only [θ]; ring
      rw [hangle]
    rw [hcomp, rotPlaneClockwise_pi_div_four_latticeSqrtTwoInv]
  intro hf
  have hrot := ((isOperatorIsoPair_frft θ).isSingleGaborFrame_iff
    (hermiteLp 2) (rotPlaneClockwise r '' latticeSqrtTwoInv) A B).mpr hf
  rw [himg, frftOp_hermiteLp] at hrot
  have hphase_norm : ‖Complex.exp (-Complex.I * (θ : ℂ) * ((2 : ℕ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * (θ : ℂ) * ((2 : ℕ) : ℂ) =
        ((-(θ * 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hsmul : IsSingleGaborFrame
      (Complex.exp (-Complex.I * (θ : ℂ) * ((2 : ℕ) : ℂ)) • hermiteLp 2)
      (latticeZ2 ∪ latticeZ2HalfBoth) A B ↔
      IsSingleGaborFrame (hermiteLp 2) (latticeZ2 ∪ latticeZ2HalfBoth) A B := by
    simp only [isSingleGaborFrame_iff, InnerProductSpace.isHilbertFrame_iff, gaborFamily_apply]
    simp_rw [fun (x : L2R) (lam : (latticeZ2 ∪ latticeZ2HalfBoth : Set (ℝ × ℝ))) ↦
      show ‖⟪tfShift lam.1
        (Complex.exp (-Complex.I * (θ : ℂ) * ((2 : ℕ) : ℂ)) • hermiteLp 2), x⟫_ℂ‖ ^ 2 =
        ‖⟪tfShift lam.1 (hermiteLp 2), x⟫_ℂ‖ ^ 2 by
      rw [map_smul, inner_smul_left, norm_mul, RCLike.norm_conj, hphase_norm, one_mul]]
  have hquincunx := hsmul.mp hrot
  -- Apply `isHilbertFrame_multiZ2_iff_zak` at common zero `(0, 0)` of `{h₂, π(1/2, 1/2) h₂}`
  have hdisj : Disjoint ((· + ((0 : ℝ), (0 : ℝ))) '' latticeZ2)
      ((· + ((1 / 2 : ℝ), (1 / 2 : ℝ))) '' latticeZ2) := by
    simp only [Set.disjoint_left, mem_image, latticeZ2_def, mem_range]
    rintro _ ⟨_, ⟨⟨k₁, n₁⟩, rfl⟩, rfl⟩ ⟨_, ⟨⟨k₂, n₂⟩, rfl⟩, h2⟩
    have hfst := congrArg Prod.fst h2
    simp only [Prod.mk_add_mk, add_zero] at hfst
    have hint : ((k₁ - k₂ : ℤ) : ℝ) = 1 / 2 := by push_cast; linarith
    have hlt1 : (k₁ - k₂ : ℤ) < 1 := by exact_mod_cast (by linarith : ((k₁ - k₂ : ℤ) : ℝ) < 1)
    have hgt0 : 0 < (k₁ - k₂ : ℤ) := by exact_mod_cast (by linarith : (0 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ))
    omega
  have hunion : ((· + ((0 : ℝ), (0 : ℝ))) '' latticeZ2) ∪
      ((· + ((1 / 2 : ℝ), (1 / 2 : ℝ))) '' latticeZ2) = latticeZ2 ∪ latticeZ2HalfBoth := by
    ext ⟨x, ω⟩
    simp only [mem_union, mem_image, latticeZ2_def, latticeZ2HalfBoth_def, mem_range]
    constructor
    · rintro (⟨_, ⟨km, rfl⟩, h⟩ | ⟨_, ⟨km, rfl⟩, h⟩)
      · exact Or.inl ⟨km, by simpa using h⟩
      · exact Or.inr ⟨km, h⟩
    · rintro (⟨km, h⟩ | ⟨km, h⟩)
      · exact Or.inl ⟨((km.1 : ℝ), (km.2 : ℝ)), ⟨km, rfl⟩, by simpa using h⟩
      · exact Or.inr ⟨((km.1 : ℝ), (km.2 : ℝ)), ⟨km, rfl⟩, h⟩
  have h2 := (isGaborSystemFrame_twoShift_iff_union (hermiteLp 2) latticeZ2 _ _
    hdisj A B).mpr (hunion ▸ hquincunx)
  let w : Fin 2 → ℝ → ℂ := fun j ↦
    Gabor.timeFreqShiftFun ((j : ℝ) / 2) ((j : ℝ) / 2) (hermiteFun 2)
  have hw_wiener : ∀ j : Fin 2, InWienerSpace (w j) := fun j ↦ by
    rcases j with ⟨_ | _ | k, hk⟩
    · dsimp only [w]
      have h0 : Gabor.timeFreqShiftFun (((⟨0, hk⟩ : Fin 2) : ℝ) / 2)
          (((⟨0, hk⟩ : Fin 2) : ℝ) / 2) (hermiteFun 2) = hermiteFun 2 := by
        funext t
        simp [Gabor.timeFreqShiftFun_apply]
      rw [h0]
      exact inWienerSpace_hermiteFun 2
    · dsimp only [w]
      have hc : Continuous (hermiteFun 2) := (inWienerSpace_hermiteFun 2).continuous
      have hcont : Continuous (Gabor.timeFreqShiftFun (1 / 2) (1 / 2) (hermiteFun 2)) := by
        simp only [Gabor.timeFreqShiftFun_def, Gabor.modulateFun_def, Gabor.translateFun_def]
        fun_prop
      obtain ⟨_, b, hb0, hbsum, hbound⟩ := Gabor.memWienerShiftSpace_iff.mp
        (inWienerSpace_hermiteFun 2).memWienerShiftSpace
      have hval : (((⟨1, hk⟩ : Fin 2) : ℝ) / 2) = 1 / 2 := by norm_num
      rw [hval]
      refine inWienerSpace_iff.mpr ⟨hcont, Gabor.memWienerShiftSpace_iff.mpr
        ⟨hcont.aestronglyMeasurable, fun k ↦ b k + b (k - 1),
          fun _ ↦ add_nonneg (hb0 _) (hb0 _),
          hbsum.add ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hbsum), fun k x hx ↦ ?_⟩⟩
      rw [Gabor.timeFreqShiftFun_apply, norm_mul,
        show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * ((x + (k : ℝ) : ℝ) : ℂ) =
          ((2 * Real.pi * (1 / 2) * (x + (k : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      by_cases hle : (1 / 2 : ℝ) ≤ x
      · rw [show x + (k : ℝ) - 1 / 2 = (x - 1 / 2) + (k : ℝ) by ring]
        exact (hbound k (x - 1 / 2) ⟨by linarith, by linarith [hx.2]⟩).trans
          (le_add_of_nonneg_right (hb0 _))
      · push Not at hle
        rw [show x + (k : ℝ) - 1 / 2 = (x + 1 / 2) + ((k - 1 : ℤ) : ℝ) by push_cast; ring]
        exact (hbound (k - 1) (x + 1 / 2) ⟨by linarith [hx.1], by linarith⟩).trans
          (le_add_of_nonneg_left (hb0 _))
    · omega
  have hw_toLp : ∀ j : Fin 2,
      (hw_wiener j).memWienerShiftSpace.memLp_two.toLp (w j) =
        tfShift (![((0 : ℝ), (0 : ℝ)), ((1 / 2 : ℝ), (1 / 2 : ℝ))] j) (hermiteLp 2) := by
    intro j
    rcases j with ⟨_ | _ | k, hk⟩
    · have hpt0 : (![((0 : ℝ), (0 : ℝ)), ((1 / 2 : ℝ), (1 / 2 : ℝ))] ⟨0, hk⟩) = 0 := rfl
      rw [hpt0, ← toLp_hermiteFun 2, tfShift_zero]
      refine Lp.ext ?_
      filter_upwards [(hw_wiener ⟨0, hk⟩).memWienerShiftSpace.memLp_two.coeFn_toLp,
        (inWienerSpace_hermiteFun 2).memWienerShiftSpace.memLp_two.coeFn_toLp] with t h1 h2
      rw [h1, h2]
      simp [w, Gabor.timeFreqShiftFun_apply]
    · have hpt1 : (![((0 : ℝ), (0 : ℝ)), ((1 / 2 : ℝ), (1 / 2 : ℝ))] ⟨1, hk⟩) =
          (1 / 2, 1 / 2) := rfl
      rw [hpt1, ← toLp_hermiteFun 2, tfShift_def]
      refine Lp.ext ?_
      filter_upwards [(hw_wiener ⟨1, hk⟩).memWienerShiftSpace.memLp_two.coeFn_toLp,
        Gabor.coeFn_timeFreqShiftLp_toLp (1 / 2) (1 / 2)
          (inWienerSpace_hermiteFun 2).memWienerShiftSpace.memLp_two] with t h1 h2
      rw [h1, h2]
      have hw1 : w ⟨1, hk⟩ t = Gabor.timeFreqShiftFun (1 / 2) (1 / 2) (hermiteFun 2) t := by
        dsimp only [w]
        have hval : (((⟨1, hk⟩ : Fin 2) : ℝ) / 2) = 1 / 2 := by norm_num
        rw [hval]
      rw [hw1]
    · omega
  let fZ : ℤ × ℤ → ℝ × ℝ := fun km ↦ ((km.1 : ℝ), (km.2 : ℝ))
  have hfZ_inj : Function.Injective fZ := fun _ _ h ↦
    Prod.ext (Int.cast_injective (congrArg Prod.fst h)) (Int.cast_injective (congrArg Prod.snd h))
  let eZ : ℤ × ℤ ≃ latticeZ2 :=
    { toFun := fun km ↦ ⟨fZ km, (mem_latticeZ2 (fZ km)).mpr ⟨km, rfl⟩⟩
      invFun := fun p ↦ ((mem_latticeZ2 p.1).mp p.2).choose
      left_inv := fun km ↦
        hfZ_inj ((mem_latticeZ2 (fZ km)).mp ((mem_latticeZ2 (fZ km)).mpr ⟨km, rfl⟩)).choose_spec
      right_inv := fun p ↦ Subtype.ext ((mem_latticeZ2 p.1).mp p.2).choose_spec }
  let σ : Fin 2 × (ℤ × ℤ) ≃ Fin 2 × latticeZ2 := Equiv.prodCongr (Equiv.refl _) eZ
  have hcomp : multiGaborFamily
      (fun j : Fin 2 ↦ tfShift (![((0 : ℝ), (0 : ℝ)), ((1 / 2 : ℝ), (1 / 2 : ℝ))] j) (hermiteLp 2))
      latticeZ2 ∘ σ =
      fun p : Fin 2 × (ℤ × ℤ) ↦
        Gabor.timeFreqShiftLp (p.2.1 : ℝ) (p.2.2 : ℝ)
          ((hw_wiener p.1).memWienerShiftSpace.memLp_two.toLp (w p.1)) := by
    funext ⟨j, km⟩
    simp only [Function.comp_apply, multiGaborFamily_apply, σ, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, eZ, Equiv.coe_fn_mk, fZ, tfShift_def, hw_toLp]
  rw [isGaborSystemFrame_iff, ← InnerProductSpace.isHilbertFrame_comp_equiv_iff σ, hcomp] at h2
  exact not_isHilbertFrame_multiZ2_of_common_zero hw_wiener
    ⟨0, 0, fun j ↦ by
      rcases j with ⟨_ | _ | k, hk⟩
      · simpa [w] using hz00
      · dsimp only [w]
        have hval : (((⟨1, hk⟩ : Fin 2) : ℝ) / 2) = 1 / 2 := by norm_num
        rw [hval, zak_timeFreqShiftFun]
        simp only [zero_add, hz12, mul_zero]
      · omega⟩ A B h2

/-! ### 5. Counterexample to Source Sign in `eq:Zak_PSF` -/

private lemma zak_gaussianWindow_quarter_neg_quarter_ne_zero :
    zak Gabor.gaussianWindow (1 / 4) (-(1 / 4)) ≠ 0 := by
  intro hz
  have hsum := summable_zakTerm Gabor.memWienerShiftSpace_gaussianWindow (1 / 4) (-(1 / 4))
  have hre_sum : Summable (fun k : ℤ ↦
      (Gabor.gaussianWindow ((k : ℝ) - 1 / 4) *
        Complex.exp (2 * Real.pi * Complex.I * (-(1 / 4 : ℝ)) * (k : ℝ))).re) := by
    simpa using Complex.reCLM.summable hsum
  have hre_zero : ∑' k : ℤ,
      (Gabor.gaussianWindow ((k : ℝ) - 1 / 4) *
        Complex.exp (2 * Real.pi * Complex.I * (-(1 / 4 : ℝ)) * (k : ℝ))).re = 0 := by
    have hmap := Complex.reCLM.map_tsum hsum
    rw [← zak_def, hz, Complex.reCLM_apply, Complex.zero_re] at hmap
    simpa using hmap.symm
  have hterm_re : ∀ k : ℤ,
      (Gabor.gaussianWindow ((k : ℝ) - 1 / 4) *
        Complex.exp (2 * Real.pi * Complex.I * (-(1 / 4 : ℝ)) * (k : ℝ))).re =
      (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * ((k : ℝ) - 1 / 4) ^ 2) *
        Real.cos (-(Real.pi * (k : ℝ) / 2)) := by
    intro k
    have hexp_eq : 2 * (Real.pi : ℂ) * Complex.I * -((1 / 4 : ℝ) : ℂ) * ((k : ℝ) : ℂ) =
        ((-(Real.pi * (k : ℝ) / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hexp_term : Complex.exp (-((Real.pi * ((k : ℝ) - 1 / 4) ^ 2 : ℝ) : ℂ)) =
        ((Real.exp (-Real.pi * ((k : ℝ) - 1 / 4) ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, Complex.ofReal_exp]
      congr 1
      ring
    rw [Gabor.gaussianWindow_apply, hexp_term, hexp_eq, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, mul_one]
  have hpi_ge_two : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    have hs := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hs
    linarith
  have hq_lt : Real.exp (-Real.pi) < 1 / 4 := by
    rw [Real.exp_neg]
    have hlt : (4 : ℝ) < Real.exp Real.pi := hexp2.trans_le (Real.exp_le_exp.mpr hpi_ge_two)
    rw [inv_lt_comm₀ (Real.exp_pos _) (by positivity)]
    linarith
  have hq_lt_one : Real.exp (-Real.pi) < 1 := by linarith
  let b : ℤ → ℝ := fun k ↦ if k = 0 then (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi / 16)
    else -((2 : ℝ) ^ (1 / 4 : ℝ) * (Real.exp (-Real.pi)) ^ k.natAbs)
  have hb_nat : Summable (fun n : ℕ ↦ -((2 : ℝ) ^ (1 / 4 : ℝ)) * (Real.exp (-Real.pi)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt_one).mul_left _
  have hb_pos : Summable (fun n : ℕ ↦ b n) := by
    rw [← summable_nat_add_iff 1]
    refine (hb_nat.mul_right (Real.exp (-Real.pi))).congr fun n ↦ ?_
    have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simp only [b, hne, ↓reduceIte, Int.natAbs_natCast, pow_succ]
    ring
  have hb_neg : Summable (fun n : ℕ ↦ b (-(n + 1 : ℕ))) := by
    refine (hb_nat.mul_right (Real.exp (-Real.pi))).congr fun n ↦ ?_
    have hne : (-(n + 1 : ℕ) : ℤ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have habs : (-(n + 1 : ℕ) : ℤ).natAbs = n + 1 := by
      rw [show (-(n + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) from rfl, Int.natAbs_neg,
        Int.natAbs_natCast]
    simp only [b, hne, ↓reduceIte, habs, pow_succ]
    ring
  have hb_sum : Summable b := summable_int_of_nat hb_pos hb_neg
  have hle_term : ∀ k : ℤ, b k ≤
      (Gabor.gaussianWindow ((k : ℝ) - 1 / 4) *
        Complex.exp (2 * Real.pi * Complex.I * (-(1 / 4 : ℝ)) * (k : ℝ))).re := by
    intro k
    rw [hterm_re]
    by_cases hk : k = 0
    · subst hk
      simp only [b, ↓reduceIte, Int.cast_zero, zero_sub]
      have hsq : (-Real.pi * (-(1 / 4 : ℝ)) ^ 2) = -Real.pi / 16 := by ring
      have hcos0 : -(Real.pi * (0 : ℝ) / 2) = 0 := by simp
      rw [hsq, hcos0, Real.cos_zero, mul_one]
    · simp only [b, hk, ↓reduceIte]
      by_cases hk1 : k = 1
      · subst hk1
        have hcos1 : Real.cos (-(Real.pi * (1 : ℤ) / 2)) = 0 := by
          simp [Real.cos_pi_div_two]
        rw [hcos1, mul_zero]
        exact neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg zero_le_two _)
          (pow_nonneg (Real.exp_nonneg _) _))
      · by_cases hkm1 : k = -1
        · subst hkm1
          have hcosm1 : Real.cos (-(Real.pi * (-1 : ℤ) / 2)) = 0 := by
            have : -(Real.pi * ((-1 : ℤ) : ℝ) / 2) = Real.pi / 2 := by push_cast; ring
            rw [this, Real.cos_pi_div_two]
          rw [hcosm1, mul_zero]
          exact neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (pow_nonneg (Real.exp_nonneg _) _))
        · have hcos : -1 ≤ Real.cos (-(Real.pi * (k : ℝ) / 2)) := Real.neg_one_le_cos _
          have hexp_pos : 0 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * ((k : ℝ) - 1 / 4) ^ 2) :=
            mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.exp_nonneg _)
          have hsq_ge : (k.natAbs : ℝ) ≤ ((k : ℝ) - 1 / 4) ^ 2 := by
            rcases lt_trichotomy k 0 with hklt | rfl | hkgt
            · have hk_le2 : (k : ℝ) ≤ -2 := by
                have : k ≤ -2 := by omega
                exact_mod_cast this
              have habs : (k.natAbs : ℝ) = -(k : ℝ) := by
                rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hklt.le, Int.cast_neg]
              rw [habs]
              have hid : ((k : ℝ) - 1 / 4) ^ 2 - (-(k : ℝ)) =
                  ((k : ℝ) + 2) ^ 2 - (7 / 2) * ((k : ℝ) + 2) + 49 / 16 := by ring
              have hsq0 : 0 ≤ ((k : ℝ) + 2) ^ 2 := sq_nonneg _
              linarith
            · exact absurd rfl hk
            · have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by
                have : 2 ≤ k := by omega
                exact_mod_cast this
              have habs : (k.natAbs : ℝ) = (k : ℝ) := by
                rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hkgt.le]
              rw [habs]
              have hid : ((k : ℝ) - 1 / 4) ^ 2 - (k : ℝ) =
                  ((k : ℝ) - 2) ^ 2 + (5 / 2) * ((k : ℝ) - 2) + 17 / 16 := by ring
              have hsq0 : 0 ≤ ((k : ℝ) - 2) ^ 2 := sq_nonneg _
              linarith
          have hexp_le : Real.exp (-Real.pi * ((k : ℝ) - 1 / 4) ^ 2) ≤
              (Real.exp (-Real.pi)) ^ k.natAbs := by
            rw [← Real.exp_nat_mul]
            refine Real.exp_le_exp.mpr ?_
            have hpi_nn : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
            nlinarith
          have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg zero_le_two _
          nlinarith
  have htsum_b : 0 < ∑' k : ℤ, b k := by
    have hsplit := tsum_int_eq_zero_add_pos_neg hb_sum
    have hb0 : b 0 = (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi / 16) := by simp [b]
    have hpos_sum : ∑' n : ℕ, b (n + 1 : ℕ) =
        -((2 : ℝ) ^ (1 / 4 : ℝ)) * (Real.exp (-Real.pi) * (1 - Real.exp (-Real.pi))⁻¹) := by
      have h1 : (fun n : ℕ ↦ b (n + 1 : ℕ)) =
          fun n : ℕ ↦
            -((2 : ℝ) ^ (1 / 4 : ℝ)) * (Real.exp (-Real.pi) * (Real.exp (-Real.pi)) ^ n) := by
        ext n
        have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        simp only [b, hne, ↓reduceIte, Int.natAbs_natCast, pow_succ']
        ring
      rw [h1, tsum_mul_left, tsum_mul_left,
        tsum_geometric_of_lt_one (Real.exp_pos _).le hq_lt_one]
    have hneg_sum : ∑' n : ℕ, b (-((n + 1 : ℕ) : ℤ)) =
        -((2 : ℝ) ^ (1 / 4 : ℝ)) * (Real.exp (-Real.pi) * (1 - Real.exp (-Real.pi))⁻¹) := by
      have h1 : (fun n : ℕ ↦ b (-((n + 1 : ℕ) : ℤ))) =
          fun n : ℕ ↦
            -((2 : ℝ) ^ (1 / 4 : ℝ)) * (Real.exp (-Real.pi) * (Real.exp (-Real.pi)) ^ n) := by
        ext n
        have hne : (-(n + 1 : ℕ) : ℤ) ≠ 0 :=
          neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        have habs : (-(n + 1 : ℕ) : ℤ).natAbs = n + 1 := by
          rw [show (-(n + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) from rfl, Int.natAbs_neg,
            Int.natAbs_natCast]
        simp only [b, hne, ↓reduceIte, habs, pow_succ']
        ring
      rw [h1, tsum_mul_left, tsum_mul_left,
        tsum_geometric_of_lt_one (Real.exp_pos _).le hq_lt_one]
    rw [hsplit, hb0, hpos_sum, hneg_sum]
    have htail_lt : Real.exp (-Real.pi) * (1 - Real.exp (-Real.pi))⁻¹ < 1 / 3 := by
      have h1 : 0 < 1 - Real.exp (-Real.pi) := by linarith
      have h2 : 3 / 4 < 1 - Real.exp (-Real.pi) := by linarith
      have h3 : (1 - Real.exp (-Real.pi))⁻¹ < 4 / 3 := by
        rw [inv_lt_comm₀ h1 (by positivity)]
        linarith
      nlinarith [Real.exp_pos (-Real.pi)]
    have hhead_ge : 3 / 4 ≤ Real.exp (-Real.pi / 16) := by
      have h1 := Real.add_one_le_exp (-Real.pi / 16)
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      have h2 : (-4 : ℝ) ≤ -Real.pi := neg_le_neg hpi4
      have h3 : (-4 : ℝ) / 16 ≤ -Real.pi / 16 := div_le_div_of_nonneg_right h2 (by norm_num)
      have h4 : (3 / 4 : ℝ) ≤ (-4 : ℝ) / 16 + 1 := by norm_num
      linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
    have hfactor :
        (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi / 16) +
          -((2 : ℝ) ^ (1 / 4 : ℝ)) * (Real.exp (-Real.pi) * (1 - Real.exp (-Real.pi))⁻¹) +
          -((2 : ℝ) ^ (1 / 4 : ℝ)) * (Real.exp (-Real.pi) * (1 - Real.exp (-Real.pi))⁻¹) =
        (2 : ℝ) ^ (1 / 4 : ℝ) * (Real.exp (-Real.pi / 16) -
          2 * (Real.exp (-Real.pi) * (1 - Real.exp (-Real.pi))⁻¹)) := by ring
    rw [hfactor]
    exact mul_pos h2pos (by linarith)
  linarith [hb_sum.tsum_le_tsum hle_term hre_sum]

/-- Concrete counterexample refuting the negative-exponent sign and swapped arguments in
`eq:Zak_PSF` (line 266) of the source: for `g = Gabor.gaussianWindow` at `(1/4, 1/4)`,
`(Z g)(1/4, 1/4) ≠ exp(-2π i (1/4)(1/4)) * (Z (𝓕 g))(-1/4, 1/4)`. -/
theorem not_zak_fourier_source_sign :
    zak Gabor.gaussianWindow (1 / 4) (1 / 4) ≠
      Complex.exp (-2 * Real.pi * Complex.I * (1 / 4) * (1 / 4)) *
        zak (𝓕 Gabor.gaussianWindow) (-(1 / 4)) (1 / 4) := by
  have hF : 𝓕 Gabor.gaussianWindow = Gabor.gaussianWindow :=
    funext Gabor.fourier_gaussianWindow
  have hgw : InWienerSpace Gabor.gaussianWindow :=
    inWienerSpace_iff.mpr
      ⟨Gabor.continuous_gaussianWindow, Gabor.memWienerShiftSpace_gaussianWindow⟩
  have hFw : InWienerSpace (𝓕 Gabor.gaussianWindow) := by
    rw [hF]
    exact hgw
  have htrue := zak_fourier hgw hFw (1 / 4) (1 / 4)
  rw [htrue, hF]
  have hsym : zak Gabor.gaussianWindow (-(1 / 4)) (1 / 4) =
      zak Gabor.gaussianWindow (1 / 4) (-(1 / 4)) := by
    rw [zak_eq_gaborZakTransform_neg, zak_eq_gaborZakTransform_of_even Gabor.gaussianWindow_neg,
      neg_neg]
  rw [hsym]
  intro heq
  have hdiff : (Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ)) -
      Complex.exp (-2 * Real.pi * Complex.I * (1 / 4) * (1 / 4))) *
      zak Gabor.gaussianWindow (1 / 4) (-(1 / 4)) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hdiff with hphase | hz
  · have him := congrArg Complex.im hphase
    rw [Complex.sub_im, Complex.zero_im,
      show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 4 : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) =
        ((Real.pi / 8 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -2 * (Real.pi : ℂ) * Complex.I * (1 / 4) * (1 / 4) =
        ((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
    have hsin : 0 < Real.sin (Real.pi / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  · exact zak_gaussianWindow_quarter_neg_quarter_ne_zero hz

/-- Counterexample showing that for `z = (0, 0) ∉ (ℤ + 1/2)²` in Subsection 6.3 (`line 413`),
the union `ℤ² ∪ (ℤ² + (0, 0)) = ℤ²` fails to yield a Gabor frame for `h₂`. -/
theorem not_isSingleGaborFrame_union_zero_hermite_two (A B : ℝ) :
    ¬ IsSingleGaborFrame (hermiteLp 2)
      (latticeZ2 ∪ ((· + ((0 : ℝ), (0 : ℝ))) '' latticeZ2)) A B := by
  have hunion : latticeZ2 ∪ ((· + ((0 : ℝ), (0 : ℝ))) '' latticeZ2) = latticeZ2 := by
    ext ⟨x, ω⟩
    simp only [mem_union, mem_image, mem_latticeZ2]
    constructor
    · rintro (h | ⟨⟨x₀, ω₀⟩, h, h0⟩)
      · exact h
      · have heq : (x₀, ω₀) = (x, ω) := by simpa using h0
        rwa [← heq]
    · exact Or.inl
  rw [hunion]
  intro hf
  let fZ : ℤ × ℤ → ℝ × ℝ := fun km ↦ ((km.1 : ℝ), (km.2 : ℝ))
  have hfZ_inj : Function.Injective fZ := fun _ _ h ↦
    Prod.ext (Int.cast_injective (congrArg Prod.fst h)) (Int.cast_injective (congrArg Prod.snd h))
  let σ : ℤ × ℤ ≃ latticeZ2 :=
    { toFun := fun km ↦ ⟨fZ km, (mem_latticeZ2 (fZ km)).mpr ⟨km, rfl⟩⟩
      invFun := fun p ↦ ((mem_latticeZ2 p.1).mp p.2).choose
      left_inv := fun km ↦
        hfZ_inj ((mem_latticeZ2 (fZ km)).mp ((mem_latticeZ2 (fZ km)).mpr ⟨km, rfl⟩)).choose_spec
      right_inv := fun p ↦ Subtype.ext ((mem_latticeZ2 p.1).mp p.2).choose_spec }
  have hcomp : gaborFamily (hermiteLp 2) latticeZ2 ∘ σ =
      Gabor.gaborSystemLp (hermiteLp 2) 1 1 := by
    funext km
    simp [σ, fZ, gaborFamily_apply, Gabor.gaborSystemLp_apply, tfShift_def]
  rw [isSingleGaborFrame_iff, ← InnerProductSpace.isHilbertFrame_comp_equiv_iff σ, hcomp] at hf
  have hframe : Gabor.IsGaborFrame (hermiteFun 2) 1 1 :=
    Gabor.isGaborFrame_iff.mpr ⟨(inWienerSpace_hermiteFun 2).memWienerShiftSpace.memLp_two,
      Gabor.isGaborFrameLp_iff.mpr ⟨A, B, by rwa [toLp_hermiteFun 2]⟩⟩
  exact not_isGaborFrame_one_one_of_zero (inWienerSpace_hermiteFun 2)
    ⟨0, 0, zak_hermiteFun_two_zero_zero_via_theta⟩ hframe

end Papers.arxiv_2502_08358

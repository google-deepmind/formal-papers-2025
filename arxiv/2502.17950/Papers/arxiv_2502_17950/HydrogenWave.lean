module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Yserentant, "The regularity of
   electronic wave functions in Barron spaces", arXiv:2502.17950,
   https://arxiv.org/abs/2502.17950, DOI: https://doi.org/10.1051/m2an/2026015. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2502_17950.InterSpace

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Hydrogen Ground State Wave Function and Sharp Barron Regularity

This module formalizes the hydrogen atom ground state wave function
$\psi(x) = \exp(-\|x\|)$ (eq. `(1.5)`), its exact unitary Fourier transform
$\widehat{\psi}(\omega) = \sqrt{2/\pi}\,2(1 + \|\omega\|^2)^{-2}$ (eq. `(1.6)`), the exact
evaluation and $(1 - s)^{-1}$ blow-up of its weighted $L^1$ Barron norms as $s \to 1^-$,
membership in $\mathcal{B}^s(\mathbb{R}^3)$ for $0 \le s < 1$, non-membership in
$\mathcal{B}^1(\mathbb{R}^3)$, and the single-electron configuration-space (`ConfSpace 1`) lift
into `WeightedL2 (ConfSpace 1) 1` and `InterSpace (ConfSpace 1) 0` from Harry Yserentant,
*The regularity of electronic wave functions in Barron spaces* (`arXiv:2502.17950`,
ESAIM: M2AN 60, 2026, 689–699).

## Main declarations

* `Papers.arxiv_2502_17950.hydrogenWave3D`, `Papers.arxiv_2502_17950.hydrogenHat3D`:
  the hydrogen ground state (eq. `(1.5)`) and its Fourier transform (eq. `(1.6)`).
* `Papers.arxiv_2502_17950.unitaryFourier_hydrogenWave3D`,
  `Papers.arxiv_2502_17950.unitaryFourierInv_hydrogenHat3D`: exact unitary Fourier transform
  identities (eq. `(1.6)`).
* `Papers.arxiv_2502_17950.integral_barronWeight_mul_hydrogenHat3D`,
  `Papers.arxiv_2502_17950.tendsto_one_sub_mul_hydrogen_barronNorm`,
  `Papers.arxiv_2502_17950.tendsto_hydrogen_barronNorm_atTop`: exact Beta/Gamma formula for the
  Barron norm and its $(1 - s)^{-1}$ divergence as $s \to 1^-$.
* `Papers.arxiv_2502_17950.hydrogenWave3D_memBarronSpace`,
  `Papers.arxiv_2502_17950.hydrogenWave3D_not_memBarronSpace_one`: sharp Barron regularity
  $\psi \in \mathcal{B}^s(\mathbb{R}^3)$ for $0 \le s < 1$ and $\psi \notin \mathcal{B}^1$.
* `Papers.arxiv_2502_17950.conf1EquivVec3`, `Papers.arxiv_2502_17950.hydrogenHatConf1`,
  `Papers.arxiv_2502_17950.hydrogenInterZero`: `ConfSpace 1` isometric identification and lifts.

## Source correspondence

* `paper.tex`:
  * Eq. `(1.5)` (`paper.tex:235–237`): `hydrogenWave3D`, `hydrogenWave3D_def`.
  * Eq. `(1.6)` (`paper.tex:239–243`): `hydrogenHat3D`, `hydrogenHat3D_def`,
    `unitaryFourier_hydrogenWave3D`, `unitaryFourierInv_hydrogenHat3D`.
  * `paper.tex:244–249, 1055–1058`: `integrable_barronWeight_mul_hydrogenHat3D`,
    `integral_barronWeight_mul_hydrogenHat3D`, `tendsto_one_sub_mul_hydrogen_barronNorm`,
    `exists_pos_tendsto_one_sub_mul_hydrogen_barronNorm`, `tendsto_hydrogen_barronNorm_atTop`,
    `hydrogenWave3D_memBarronSpace`, `not_integrable_barronWeight_one_mul_hydrogenHat3D`,
    `hydrogenWave3D_not_memBarronSpace_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17950

open Filter MeasureTheory Metric Module Real Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-! ### Hydrogen Ground State Wave Function and Fourier Profile (Eqs. `(1.5)`–`(1.6)`) -/

/-- The hydrogen atom ground state wave function $\psi(x) = \exp(-\|x\|)$ on `Vec3`. -/
def hydrogenWave3D (x : Vec3) : ℂ :=
  Complex.exp (-(‖x‖ : ℂ))

/-- Definition unfolding lemma for `hydrogenWave3D`. -/
theorem hydrogenWave3D_def (x : Vec3) :
    hydrogenWave3D x = Complex.exp (-(‖x‖ : ℂ)) := by
  rw [hydrogenWave3D]

/-- The momentum-space profile
$\widehat{\psi}(\omega) = \sqrt{2/\pi}\,2 / (1 + \|\omega\|^2)^2$ on `Vec3`. -/
def hydrogenHat3D (ω : Vec3) : ℂ :=
  ((Real.sqrt (2 / π) * (2 / (1 + ‖ω‖ ^ 2) ^ 2) : ℝ) : ℂ)

/-- Definition unfolding lemma for `hydrogenHat3D`. -/
theorem hydrogenHat3D_def (ω : Vec3) :
    hydrogenHat3D ω = ((Real.sqrt (2 / π) * (2 / (1 + ‖ω‖ ^ 2) ^ 2) : ℝ) : ℂ) := by
  rw [hydrogenHat3D]

private theorem norm_hydrogenHat3D (ω : Vec3) :
    ‖hydrogenHat3D ω‖ = Real.sqrt (2 / π) * (2 / (1 + ‖ω‖ ^ 2) ^ 2) := by
  rw [hydrogenHat3D_def, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem hydrogenHat3D_ne_zero (ω : Vec3) : hydrogenHat3D ω ≠ 0 := by
  rw [hydrogenHat3D_def]
  exact_mod_cast (show (0 : ℝ) < Real.sqrt (2 / π) * (2 / (1 + ‖ω‖ ^ 2) ^ 2) by positivity).ne'

/-- Continuity of `hydrogenWave3D`. -/
theorem continuous_hydrogenWave3D : Continuous hydrogenWave3D := by
  rw [show hydrogenWave3D = fun x : Vec3 ↦ Complex.exp (-(‖x‖ : ℂ)) from
    funext hydrogenWave3D_def]
  exact Complex.continuous_exp.comp (Complex.continuous_ofReal.comp continuous_norm).neg

/-- Continuity of `hydrogenHat3D`. -/
theorem continuous_hydrogenHat3D : Continuous hydrogenHat3D := by
  rw [show hydrogenHat3D = fun ω : Vec3 ↦ ((Real.sqrt (2 / π) * (2 / (1 + ‖ω‖ ^ 2) ^ 2) : ℝ) : ℂ)
    from funext hydrogenHat3D_def]
  refine Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.div ?_ fun ω ↦ ?_))
  · exact (continuous_const.add (continuous_norm.pow 2)).pow 2
  · positivity

/-- `hydrogenWave3D` is integrable on `Vec3`. -/
theorem integrable_hydrogenWave3D : Integrable hydrogenWave3D volume := by
  refine (TauCeti.integrable_exp_neg_mul_norm (E := Vec3) volume (a := 1) one_pos).mono'
    continuous_hydrogenWave3D.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [hydrogenWave3D_def, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, one_mul]

/-- `hydrogenWave3D` belongs to `L²(Vec3)`. -/
theorem memLp_two_hydrogenWave3D : MemLp hydrogenWave3D 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm continuous_hydrogenWave3D.aestronglyMeasurable]
  refine (TauCeti.integrable_exp_neg_mul_norm (E := Vec3) volume (a := 2) two_pos).congr
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hydrogenWave3D_def, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, sq, ← Real.exp_add]
  congr 1; ring

/-! ### 3D Radial Beta Integrals -/

/-- One-dimensional Beta-function integral `∫ r in Ioi 0, r^2 * (1 + r^2)^(-p)` for `p > 3/2`. -/
private theorem integral_sq_mul_one_add_sq_rpow_Ioi {p : ℝ} (hp : 3 / 2 < p) :
    IntegrableOn (fun r : ℝ ↦ r ^ 2 * (1 + r ^ 2) ^ (-p)) (Ioi 0) volume ∧
      ∫ r : ℝ in Ioi 0, r ^ 2 * (1 + r ^ 2) ^ (-p) =
        (1 / 2) * (Real.Gamma (3 / 2) * Real.Gamma (p - 3 / 2) / Real.Gamma p) := by
  let h : ℝ → ℝ := fun r ↦ r ^ 2 / (1 + r ^ 2)
  let h' : ℝ → ℝ := fun r ↦ 2 * r / (1 + r ^ 2) ^ 2
  let g : ℝ → ℝ := fun t ↦ t ^ ((3 : ℝ) / 2 - 1) * (1 - t) ^ (p - 3 / 2 - 1)
  have hh_img : h '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext t; constructor
    · rintro ⟨r, (hr : 0 < r), rfl⟩
      refine ⟨by dsimp only [h]; positivity, ?_⟩
      dsimp only [h]; rw [div_lt_one (by positivity)]; linarith
    · rintro ⟨ht0, ht1⟩
      have h1mt : 0 < 1 - t := sub_pos.mpr ht1
      refine ⟨Real.sqrt (t / (1 - t)), Real.sqrt_pos.mpr (div_pos ht0 h1mt), ?_⟩
      dsimp only [h]; rw [Real.sq_sqrt (div_nonneg ht0.le h1mt.le)]; field_simp [h1mt.ne']; ring
  have hh_inj : InjOn h (Ioi (0 : ℝ)) := fun r₁ (hr1 : 0 < r₁) r₂ (hr2 : 0 < r₂) heq ↦ by
    dsimp only [h] at heq; rw [div_eq_div_iff (by positivity) (by positivity)] at heq; nlinarith
  have hh_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt h (h' r) (Ioi 0) r := fun r _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have hdiv := hd1.div (hd1.const_add (1 : ℝ)) (by positivity : 1 + r ^ 2 ≠ 0)
    rw [show (2 * r * (1 + r ^ 2) - r ^ 2 * (2 * r)) / (1 + r ^ 2) ^ 2 = h' r by
      dsimp only [h']; ring] at hdiv
    exact hdiv.hasDerivWithinAt
  have hjac_eq : ∀ r ∈ Ioi (0 : ℝ), |h' r| • g (h r) = 2 * (r ^ 2 * (1 + r ^ 2) ^ (-p)) := by
    intro r (hr : 0 < r)
    have hden : 0 < 1 + r ^ 2 := by positivity
    rw [smul_eq_mul, abs_of_pos (by dsimp only [h']; positivity)]
    dsimp only [g, h']
    rw [show 1 - h r = (1 + r ^ 2)⁻¹ by dsimp only [h]; field_simp [hden.ne']; ring,
      show (h r) ^ ((3 : ℝ) / 2 - 1) = r * (1 + r ^ 2) ^ (-((1 : ℝ) / 2)) by
        dsimp only [h]
        rw [Real.div_rpow (sq_nonneg r) hden.le,
          show (r ^ 2) ^ ((3 : ℝ) / 2 - 1) = r by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
              show (2 : ℕ) * ((3 : ℝ) / 2 - 1) = 1 by norm_num, Real.rpow_one],
          show (1 + r ^ 2) ^ ((3 : ℝ) / 2 - 1) = ((1 + r ^ 2) ^ (-((1 : ℝ) / 2)))⁻¹ by
            rw [Real.rpow_neg hden.le, inv_inv, show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num],
          div_inv_eq_mul],
      Real.inv_rpow hden.le, ← Real.rpow_neg hden.le, div_eq_mul_inv,
      show ((1 + r ^ 2) ^ 2)⁻¹ = (1 + r ^ 2) ^ (-(2 : ℝ)) by
        rw [← Real.rpow_natCast (1 + r ^ 2) 2, ← Real.rpow_neg hden.le]; norm_num]
    calc 2 * r * (1 + r ^ 2) ^ (-(2 : ℝ)) *
          (r * (1 + r ^ 2) ^ (-((1 : ℝ) / 2)) * (1 + r ^ 2) ^ (-(p - 3 / 2 - 1)))
        = 2 * (r ^ 2 * ((1 + r ^ 2) ^ (-(2 : ℝ)) *
            ((1 + r ^ 2) ^ (-((1 : ℝ) / 2)) * (1 + r ^ 2) ^ (-(p - 3 / 2 - 1))))) := by ring
      _ = 2 * (r ^ 2 * (1 + r ^ 2) ^ (-(2 : ℝ) + (-((1 : ℝ) / 2) + -(p - 3 / 2 - 1)))) := by
            rw [← Real.rpow_add hden, ← Real.rpow_add hden]
      _ = 2 * (r ^ 2 * (1 + r ^ 2) ^ (-p)) := by congr 3; ring
  let u : ℂ := ((3 / 2 : ℝ) : ℂ)
  let v : ℂ := ((p - 3 / 2 : ℝ) : ℂ)
  have hu : 0 < u.re := by simp [u]
  have hv : 0 < v.re := by simp [v]; linarith
  have hbeta_pt : ∀ t ∈ Ioo (0 : ℝ) 1,
      (t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1) = (g t : ℂ) := fun t ht ↦ by
    dsimp only [g, u, v]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
    push_cast; rfl
  have hg_int : IntegrableOn g (Ioo 0 1) volume := Complex.reCLM.integrable_comp
    (IntegrableOn.congr_fun ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hu hv)) hbeta_pt measurableSet_Ioo)
  have hg_val : ∫ t : ℝ in Ioo 0 1, g t =
      Real.Gamma (3 / 2) * Real.Gamma (p - 3 / 2) / Real.Gamma p := by
    have hbeta_c : ((∫ t : ℝ in Ioo 0 1, g t : ℝ) : ℂ) = Complex.betaIntegral u v := by
      have hof : ∫ t : ℝ in Ioo 0 1, (g t : ℂ) = ((∫ t : ℝ in Ioo 0 1, g t : ℝ) : ℂ) :=
        integral_ofReal
      rw [← hof, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact (setIntegral_congr_fun measurableSet_Ioo hbeta_pt).symm
    have hgam := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv
    rw [← hbeta_c, show u + v = (p : ℂ) by dsimp only [u, v]; push_cast; ring,
      show u = ((3 / 2 : ℝ) : ℂ) from rfl, show v = ((p - 3 / 2 : ℝ) : ℂ) from rfl,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hgam
    have hgam_r : Real.Gamma (3 / 2) * Real.Gamma (p - 3 / 2) =
        Real.Gamma p * ∫ t : ℝ in Ioo 0 1, g t := by exact_mod_cast hgam
    rw [eq_div_iff (Real.Gamma_pos_of_pos (by linarith)).ne', mul_comm, ← hgam_r]
  have h2int : IntegrableOn (fun r : ℝ ↦ 2 * (r ^ 2 * (1 + r ^ 2) ^ (-p))) (Ioi 0) volume :=
    IntegrableOn.congr_fun
      ((MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioi hh_deriv hh_inj g).mp (hh_img.symm ▸ hg_int))
      hjac_eq measurableSet_Ioi
  refine ⟨IntegrableOn.congr_fun (h2int.const_mul (2 : ℝ)⁻¹) (fun _ _ ↦ by ring) measurableSet_Ioi,
    ?_⟩
  have h1 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hh_deriv hh_inj g
  rw [hh_img, hg_val, setIntegral_congr_fun measurableSet_Ioi hjac_eq, integral_const_mul] at h1
  linarith

/-- Exact 3D radial integral `∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (-p)` for `p > 3 / 2`. -/
private theorem integral_one_add_sq_rpow_vec3 {p : ℝ} (hp : 3 / 2 < p) :
    Integrable (fun ω : Vec3 ↦ (1 + ‖ω‖ ^ 2) ^ (-p)) volume ∧
      ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (-p) =
        2 * π * (Real.Gamma (3 / 2) * Real.Gamma (p - 3 / 2) / Real.Gamma p) := by
  have : Nontrivial Vec3 := Module.nontrivial_of_finrank_pos (by rw [finrank_vec3]; norm_num)
  obtain ⟨hrad_int, hrad_val⟩ := integral_sq_mul_one_add_sq_rpow_Ioi hp
  have hrad_congr : ∀ r ∈ Ioi (0 : ℝ),
      r ^ (Module.finrank ℝ Vec3 - 1) • (1 + r ^ 2) ^ (-p) = r ^ 2 * (1 + r ^ 2) ^ (-p) :=
    fun _ _ ↦ by rw [finrank_vec3, smul_eq_mul]
  have hvol : (volume : Measure Vec3).real (ball (0 : Vec3) 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [MeasureTheory.integrable_fun_norm_addHaar (μ := (volume : Measure Vec3))
      (f := fun r : ℝ ↦ (1 + r ^ 2) ^ (-p))]
    exact IntegrableOn.congr_fun hrad_int (fun r hr ↦ (hrad_congr r hr).symm) measurableSet_Ioi
  · rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Vec3))
      (f := fun r : ℝ ↦ (1 + r ^ 2) ^ (-p)),
      setIntegral_congr_fun measurableSet_Ioi hrad_congr, hrad_val, finrank_vec3, hvol,
      nsmul_eq_mul, smul_eq_mul]
    push_cast; ring

/-- `hydrogenHat3D` is integrable on `Vec3`. -/
theorem integrable_hydrogenHat3D : Integrable hydrogenHat3D volume := by
  obtain ⟨hint, _⟩ := integral_one_add_sq_rpow_vec3 (p := 2) (by norm_num)
  refine (hint.const_mul (Real.sqrt (2 / π) * 2)).mono'
    continuous_hydrogenHat3D.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_hydrogenHat3D, Real.rpow_neg (by positivity),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact le_of_eq (by ring)

/-- `hydrogenHat3D` belongs to the weighted Sobolev space `L²(sobolevMeasure Vec3 1)`. -/
theorem memLp_two_sobolev_hydrogenHat3D : MemLp hydrogenHat3D 2 (sobolevMeasure Vec3 1) := by
  rw [memLp_two_sobolevMeasure_iff]
  refine ⟨continuous_hydrogenHat3D.aestronglyMeasurable, ?_⟩
  obtain ⟨hint, _⟩ := integral_one_add_sq_rpow_vec3 (p := 3) (by norm_num)
  refine (hint.const_mul ((Real.sqrt (2 / π) * 2) ^ 2)).congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hden : 0 < 1 + ‖ω‖ ^ 2 := by positivity
  rw [sobolevWeight_def, norm_hydrogenHat3D, Real.rpow_one, Real.rpow_neg hden.le,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp [hden.ne']

/-! ### Exact Unitary Fourier Transform of the Hydrogen Ground State (Eq. `(1.6)`) -/

/-- One-dimensional Cauchy–Schlömilch Gaussian integral for `a > 0`:
`∫ s in Ioi 0, exp (-(s - a / s) ^ 2) = √π / 2`. -/
private theorem integral_exp_neg_sub_div_sq_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ s : ℝ in Ioi 0, Real.exp (-(s - a / s) ^ 2) = Real.sqrt π / 2 := by
  let φ : ℝ → ℝ := fun s ↦ s - a / s
  let φ' : ℝ → ℝ := fun s ↦ 1 + a / s ^ 2
  have hφ_img : φ '' Ioi (0 : ℝ) = univ := by
    ext y; simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    have hdisc : 0 < y ^ 2 + 4 * a := by positivity
    have hlt : -y < Real.sqrt (y ^ 2 + 4 * a) := Real.lt_sqrt_of_sq_lt (by nlinarith)
    refine ⟨(y + Real.sqrt (y ^ 2 + 4 * a)) / 2, by linarith, ?_⟩
    dsimp only [φ]
    have hsq : Real.sqrt (y ^ 2 + 4 * a) ^ 2 = y ^ 2 + 4 * a := Real.sq_sqrt hdisc.le
    field_simp [(by linarith : y + Real.sqrt (y ^ 2 + 4 * a) ≠ 0)]; nlinarith [hsq]
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := fun s₁ (hs1 : 0 < s₁) s₂ (hs2 : 0 < s₂) heq ↦ by
    dsimp only [φ] at heq
    have hmul : (s₁ - s₂) * (s₁ * s₂ + a) = 0 := by
      have h1 := congrArg (fun z ↦ z * (s₁ * s₂)) heq
      field_simp [hs1.ne', hs2.ne'] at h1; nlinarith
    linarith [(mul_eq_zero.mp hmul).resolve_right (by positivity : s₁ * s₂ + a ≠ 0)]
  have hdiv_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ a / x) (-a / s ^ 2) s :=
    fun s (hs : 0 < s) ↦ by
      simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hs.ne').const_mul a
  have hφ_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' s) (Ioi 0) s := fun s hs ↦ by
    have hsub := (hasDerivAt_id' s).sub (hdiv_deriv s hs)
    rw [show 1 - -a / s ^ 2 = φ' s by dsimp only [φ']; ring] at hsub
    exact hsub.hasDerivWithinAt
  have hgauss_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ 2)) univ volume := by
    rw [integrableOn_univ]
    exact (integrable_exp_neg_mul_sq one_pos).congr (Eventually.of_forall fun _ ↦ by simp)
  have hsum_int : IntegrableOn (fun s : ℝ ↦ (1 + a / s ^ 2) * Real.exp (-(s - a / s) ^ 2))
      (Ioi 0) volume := by
    refine IntegrableOn.congr_fun
      ((MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioi hφ_deriv hφ_inj (fun y : ℝ ↦ Real.exp (-y ^ 2))).mp
        (hφ_img.symm ▸ hgauss_int))
      (fun s (hs : 0 < s) ↦ by rw [smul_eq_mul, abs_of_pos (by dsimp only [φ']; positivity)])
      measurableSet_Ioi
  have hsum_val : ∫ s : ℝ in Ioi 0, (1 + a / s ^ 2) * Real.exp (-(s - a / s) ^ 2) =
      Real.sqrt π := by
    have h1 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hφ_deriv hφ_inj (fun y : ℝ ↦ Real.exp (-y ^ 2))
    rw [hφ_img, setIntegral_univ,
      show ∫ y : ℝ, Real.exp (-y ^ 2) = Real.sqrt π by simpa using integral_gaussian (1 : ℝ)] at h1
    rw [h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
      rw [smul_eq_mul, abs_of_pos (by dsimp only [φ']; positivity)]
  have h1_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-(s - a / s) ^ 2)) (Ioi 0) volume := by
    have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (-(s - a / s) ^ 2)) (Ioi 0) :=
      Real.continuous_exp.comp_continuousOn
        (((continuousOn_id.sub (continuousOn_const.div continuousOn_id
          fun s (hs : 0 < s) ↦ hs.ne')).pow 2).neg)
    refine hsum_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    nlinarith [Real.exp_pos (-(s - a / s) ^ 2), div_nonneg ha.le (sq_nonneg s)]
  let ψ : ℝ → ℝ := fun s ↦ a / s
  let ψ' : ℝ → ℝ := fun s ↦ -a / s ^ 2
  have hψ_img : ψ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; constructor
    · rintro ⟨s, (hs : 0 < s), rfl⟩; exact div_pos ha hs
    · intro (hu : 0 < u)
      exact ⟨a / u, div_pos ha hu, by dsimp only [ψ]; field_simp [ha.ne', hu.ne']⟩
  have hψ_inj : InjOn ψ (Ioi (0 : ℝ)) := fun s₁ (hs1 : 0 < s₁) s₂ (hs2 : 0 < s₂) heq ↦ by
    dsimp only [ψ] at heq; rw [div_eq_div_iff hs1.ne' hs2.ne'] at heq; nlinarith
  have hψ_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' s) (Ioi 0) s :=
    fun s hs ↦ (hdiv_deriv s hs).hasDerivWithinAt
  have hψ_eq : ∀ s ∈ Ioi (0 : ℝ),
      |ψ' s| • Real.exp (-(ψ s - a / ψ s) ^ 2) = (a / s ^ 2) * Real.exp (-(s - a / s) ^ 2) := by
    intro s (hs : 0 < s)
    rw [smul_eq_mul, show |ψ' s| = a / s ^ 2 by
      dsimp only [ψ']; rw [neg_div, abs_neg, abs_of_pos (by positivity)],
      show (ψ s - a / ψ s) ^ 2 = (s - a / s) ^ 2 by
        dsimp only [ψ]; rw [div_div_eq_mul_div, mul_div_cancel_left₀ s ha.ne']; ring]
  have h2_int : IntegrableOn (fun s : ℝ ↦ (a / s ^ 2) * Real.exp (-(s - a / s) ^ 2))
      (Ioi 0) volume :=
    IntegrableOn.congr_fun
      ((MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioi hψ_deriv hψ_inj (fun u : ℝ ↦ Real.exp (-(u - a / u) ^ 2))).mp
        (hψ_img.symm ▸ h1_int))
      hψ_eq measurableSet_Ioi
  have h2_val : ∫ s : ℝ in Ioi 0, (a / s ^ 2) * Real.exp (-(s - a / s) ^ 2) =
      ∫ s : ℝ in Ioi 0, Real.exp (-(s - a / s) ^ 2) := by
    have h1 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hψ_deriv hψ_inj (fun u : ℝ ↦ Real.exp (-(u - a / u) ^ 2))
    rw [hψ_img, setIntegral_congr_fun measurableSet_Ioi hψ_eq] at h1; exact h1.symm
  have hadd : (∫ s : ℝ in Ioi 0, Real.exp (-(s - a / s) ^ 2)) +
      (∫ s : ℝ in Ioi 0, (a / s ^ 2) * Real.exp (-(s - a / s) ^ 2)) = Real.sqrt π := by
    rw [← integral_add h1_int h2_int, ← hsum_val]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  linarith

/-- One-dimensional Laplace–Gaussian integral for `r ≥ 0`:
`∫ t in Ioi 0, t ^ (-1 / 2) * exp (-t - r ^ 2 / (4 * t)) = √π * exp (-r)`. -/
private theorem integral_rpow_neg_half_exp_neg_sub_div_Ioi {r : ℝ} (hr : 0 ≤ r) :
    ∫ t : ℝ in Ioi 0, t ^ (-(1 / 2 : ℝ)) * Real.exp (-t - r ^ 2 / (4 * t)) =
      Real.sqrt π * Real.exp (-r) := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := 1) (by norm_num) one_pos
    rw [one_div_one, Real.one_rpow, one_mul, Real.Gamma_one_half_eq] at h1
    rw [neg_zero, Real.exp_zero, mul_one, ← h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by norm_num
  · let sqf : ℝ → ℝ := fun s ↦ s ^ 2
    have hsq_img : sqf '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext t; constructor
      · rintro ⟨s, (hs : 0 < s), rfl⟩; exact sq_pos_of_pos hs
      · intro (ht : 0 < t); exact ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩
    have hsq_inj : InjOn sqf (Ioi (0 : ℝ)) := fun s₁ (hs1 : 0 < s₁) s₂ (hs2 : 0 < s₂) heq ↦ by
      dsimp only [sqf] at heq; nlinarith
    have hsq_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt sqf (2 * s) (Ioi 0) s :=
      fun s _ ↦ by simpa [sqf] using (hasDerivAt_pow 2 s).hasDerivWithinAt
    have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hsq_deriv hsq_inj
      (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-t - r ^ 2 / (4 * t)))
    rw [hsq_img] at hsub; rw [hsub]
    have hrew : ∀ s ∈ Ioi (0 : ℝ),
        |2 * s| • ((sqf s) ^ (-(1 / 2 : ℝ)) * Real.exp (-sqf s - r ^ 2 / (4 * sqf s))) =
          (2 * Real.exp (-r)) * Real.exp (-(s - (r / 2) / s) ^ 2) := by
      intro s (hs : 0 < s); dsimp only [sqf]
      rw [smul_eq_mul, abs_of_pos (by positivity),
        show (s ^ 2) ^ (-(1 / 2 : ℝ)) = s⁻¹ by
          rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le,
            show (2 : ℕ) * (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one],
        show -s ^ 2 - r ^ 2 / (4 * s ^ 2) = -r + -(s - (r / 2) / s) ^ 2 by
          field_simp [hs.ne']; ring, Real.exp_add]
      field_simp [hs.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul,
      integral_exp_neg_sub_div_sq_Ioi (half_pos hrpos)]
    ring

/-- The inverse unitary Fourier transform of `hydrogenHat3D` equals `hydrogenWave3D`. -/
theorem unitaryFourierInv_hydrogenHat3D (x : Vec3) :
    unitaryFourierInv hydrogenHat3D x = hydrogenWave3D x := by
  let g : Vec3 → ℂ := fun ω ↦ ((1 / (1 + ‖ω‖ ^ 2) ^ 2 : ℝ) : ℂ)
  let c : ℝ := Real.sqrt (2 / π) * 2
  have hinv_c : unitaryFourierInv hydrogenHat3D x = (c : ℂ) * unitaryFourierInv g x := by
    have hhat : hydrogenHat3D = fun ω ↦ (c : ℂ) * g ω := by
      ext ω; rw [hydrogenHat3D_def]; dsimp only [c, g]; push_cast; ring
    rw [hhat, unitaryFourierInv_eq_integral, unitaryFourierInv_eq_integral, ← mul_assoc,
      mul_comm (c : ℂ), mul_assoc]
    congr 1; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × Vec3 → ℂ := fun p ↦
    ((p.1 * Real.exp (-p.1) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪p.2, x⟫ : ℂ)) *
      Complex.exp (-(p.1 : ℂ) * (‖p.2‖ ^ 2 : ℂ))
  have hF_norm (t : ℝ) (ht : 0 < t) (ω : Vec3) :
      ‖F (t, ω)‖ = t * Real.exp (-((1 + ‖ω‖ ^ 2) * t)) := by
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show Complex.I * (⟪ω, x⟫ : ℂ) = ((⟪ω, x⟫ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp,
      show (-(t : ℂ) * (‖ω‖ ^ 2 : ℂ)).re = -t * ‖ω‖ ^ 2 by
        rw [show -(t : ℂ) * (‖ω‖ ^ 2 : ℂ) = ((-t * ‖ω‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re],
      mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hF_cont : Continuous F :=
    ((Complex.continuous_ofReal.comp
      (continuous_fst.mul (Real.continuous_exp.comp continuous_fst.neg))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_const))))).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).neg.mul
        ((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_snd)).pow 2)))
  have hF_int : Integrable F (μt.prod volume) := by
    rw [integrable_prod_iff' hF_cont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun ω ↦ ?_, ?_⟩
    · have hreal : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-((1 + ‖ω‖ ^ 2) * t))) (Ioi 0) := by
        simpa [pow_one] using
          TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 (b := 1 + ‖ω‖ ^ 2) (by positivity)
      refine hreal.mono' (hF_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      exact (hF_norm t ht ω).le
    · obtain ⟨hint_vec, _⟩ := integral_one_add_sq_rpow_vec3 (p := 2) (by norm_num)
      refine hint_vec.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hF_norm t ht ω]
      have h2 := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 (a := 1 + ‖ω‖ ^ 2) (by positivity)
      simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h2
      rw [h2, one_div, Real.rpow_neg (by positivity),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hLHS : ∫ p : ℝ × Vec3, F p ∂(μt.prod volume) =
      ∫ ω : Vec3, Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * g ω := by
    rw [integral_prod_symm F hF_int]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have hrew : ∀ t : ℝ, F (t, ω) =
        ((t * Real.exp (-((1 + ‖ω‖ ^ 2) * t)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) := fun t ↦ by
      dsimp only [F]
      rw [show Complex.exp (-(t : ℂ) * (‖ω‖ ^ 2 : ℂ)) = ((Real.exp (-t * ‖ω‖ ^ 2) : ℝ) : ℂ) by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring,
        mul_assoc, mul_comm (Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ))), ← mul_assoc,
        ← Complex.ofReal_mul]
      congr 2; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    simp_rw [hrew]; rw [integral_mul_const, mul_comm]; congr 1
    have hof : ∫ t : ℝ, ((t * Real.exp (-((1 + ‖ω‖ ^ 2) * t)) : ℝ) : ℂ) ∂μt =
        ((∫ t : ℝ, t * Real.exp (-((1 + ‖ω‖ ^ 2) * t)) ∂μt : ℝ) : ℂ) := integral_ofReal
    rw [hof]
    have h2 := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 (a := 1 + ‖ω‖ ^ 2) (by positivity)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h2
    exact congrArg Complex.ofReal h2
  have hRHS : (((2 * π) ^ (-((3 : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ p : ℝ × Vec3, F p ∂(μt.prod volume) =
      (((2 : ℝ) ^ (-((3 : ℝ) / 2)) * (Real.sqrt π * Real.exp (-‖x‖)) : ℝ) : ℂ) := by
    rw [integral_prod F hF_int, ← integral_const_mul]
    have hinner : ∀ t ∈ Ioi (0 : ℝ),
        (((2 * π) ^ (-((3 : ℝ) / 2)) : ℝ) : ℂ) * (∫ ω : Vec3, F (t, ω)) =
          (((2 : ℝ) ^ (-((3 : ℝ) / 2)) *
            (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t - ‖x‖ ^ 2 / (4 * t))) : ℝ) : ℂ) := by
      intro t (ht : 0 < t)
      have hfactor : ∫ ω : Vec3, F (t, ω) =
          ((t * Real.exp (-t) : ℝ) : ℂ) *
            ∫ ω : Vec3, Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) *
              Complex.exp (-(t : ℂ) * (‖ω‖ ^ 2 : ℂ)) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [F]; ring)
      rw [hfactor, ← mul_assoc, mul_comm (((2 * π) ^ (-((3 : ℝ) / 2)) : ℝ) : ℂ), mul_assoc]
      have hgauss : (((2 * π) ^ (-((3 : ℝ) / 2)) : ℝ) : ℂ) *
            (∫ ω : Vec3, Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) *
              Complex.exp (-(t : ℂ) * (‖ω‖ ^ 2 : ℂ))) =
          (((2 * t) ^ (-((3 : ℝ) / 2)) : ℝ) : ℂ) *
            Complex.exp (-((‖x‖ ^ 2 / (4 * t) : ℝ) : ℂ)) := by
        have hu := unitaryFourier_cexp_neg_mul_norm_sq (E := Vec3) ht (-x)
        rw [← unitaryFourierInv_eq_unitaryFourier_neg, unitaryFourierInv_eq_integral,
          finrank_vec3, norm_neg] at hu
        simpa using hu
      rw [hgauss, show Complex.exp (-((‖x‖ ^ 2 / (4 * t) : ℝ) : ℂ)) =
        ((Real.exp (-(‖x‖ ^ 2 / (4 * t))) : ℝ) : ℂ) by
          rw [← Complex.ofReal_neg, Complex.ofReal_exp],
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1; rw [Real.mul_rpow zero_le_two ht.le]
      have htpow : t * t ^ (-((3 : ℝ) / 2)) = t ^ (-(1 / 2 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht]; congr 1; norm_num
      have hexp_add : Real.exp (-t) * Real.exp (-(‖x‖ ^ 2 / (4 * t))) =
          Real.exp (-t - ‖x‖ ^ 2 / (4 * t)) := by rw [← Real.exp_add, sub_eq_add_neg]
      calc t * Real.exp (-t) * ((2 : ℝ) ^ (-((3 : ℝ) / 2)) * t ^ (-((3 : ℝ) / 2)) *
              Real.exp (-(‖x‖ ^ 2 / (4 * t))))
          = (2 : ℝ) ^ (-((3 : ℝ) / 2)) * ((t * t ^ (-((3 : ℝ) / 2))) *
              (Real.exp (-t) * Real.exp (-(‖x‖ ^ 2 / (4 * t))))) := by ring
        _ = (2 : ℝ) ^ (-((3 : ℝ) / 2)) *
              (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t - ‖x‖ ^ 2 / (4 * t))) := by rw [htpow, hexp_add]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner]
    have hof : ∫ t : ℝ in Ioi 0,
        (((2 : ℝ) ^ (-((3 : ℝ) / 2)) *
          (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t - ‖x‖ ^ 2 / (4 * t))) : ℝ) : ℂ) =
        ((∫ t : ℝ in Ioi 0, (2 : ℝ) ^ (-((3 : ℝ) / 2)) *
          (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t - ‖x‖ ^ 2 / (4 * t))) : ℝ) : ℂ) := integral_ofReal
    rw [hof, integral_const_mul, integral_rpow_neg_half_exp_neg_sub_div_Ioi (norm_nonneg x)]
  have hg_inv : unitaryFourierInv g x =
      (((2 : ℝ) ^ (-((3 : ℝ) / 2)) * (Real.sqrt π * Real.exp (-‖x‖)) : ℝ) : ℂ) := by
    rw [unitaryFourierInv_eq_integral, finrank_vec3]; simpa [hLHS] using hRHS
  rw [hinv_c, hg_inv, hydrogenWave3D_def, ← Complex.ofReal_mul]
  have hconst : c * ((2 : ℝ) ^ (-((3 : ℝ) / 2)) * Real.sqrt π) = 1 := by
    dsimp only [c]; rw [Real.sqrt_div zero_le_two, Real.sqrt_eq_rpow]
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) * 2 * (2 : ℝ) ^ (-((3 : ℝ) / 2)) = 1 := by
      rw [show (2 : ℝ) ^ ((1 : ℝ) / 2) * 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (1 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; norm_num
    calc (2 : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt π * 2 *
          ((2 : ℝ) ^ (-((3 : ℝ) / 2)) * Real.sqrt π)
        = ((2 : ℝ) ^ ((1 : ℝ) / 2) * 2 * (2 : ℝ) ^ (-((3 : ℝ) / 2))) *
            (Real.sqrt π / Real.sqrt π) := by ring
      _ = 1 := by rw [h2, div_self (Real.sqrt_pos.mpr pi_pos).ne', mul_one]
  rw [show c * ((2 : ℝ) ^ (-((3 : ℝ) / 2)) * (Real.sqrt π * Real.exp (-‖x‖))) =
      Real.exp (-‖x‖) by
    rw [show c * ((2 : ℝ) ^ (-((3 : ℝ) / 2)) * (Real.sqrt π * Real.exp (-‖x‖))) =
      (c * ((2 : ℝ) ^ (-((3 : ℝ) / 2)) * Real.sqrt π)) * Real.exp (-‖x‖) by ring, hconst, one_mul],
    Complex.ofReal_exp, Complex.ofReal_neg]

/-- The unitary Fourier transform of `hydrogenWave3D` equals `hydrogenHat3D`. -/
theorem unitaryFourier_hydrogenWave3D (ω : Vec3) :
    unitaryFourier hydrogenWave3D ω = hydrogenHat3D ω := by
  have hinv : unitaryFourierInv hydrogenHat3D = hydrogenWave3D :=
    funext unitaryFourierInv_hydrogenHat3D
  have hft := unitaryFourier_unitaryFourierInv continuous_hydrogenHat3D integrable_hydrogenHat3D
    (hinv ▸ integrable_hydrogenWave3D)
  rw [hinv] at hft
  exact congrFun hft ω

/-! ### Barron Norms, `(1 - s)⁻¹` Blow-up, and Non-Membership in `\mathcal{B}^1(\mathbb{R}^3)` -/

private theorem barronWeight_mul_norm_hydrogenHat3D_eq (s : ℝ) (ω : Vec3) :
    (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖hydrogenHat3D ω‖ =
      (Real.sqrt (2 / π) * 2) * (1 + ‖ω‖ ^ 2) ^ (-(2 - s / 2)) := by
  rw [norm_hydrogenHat3D]
  have hden : 0 < 1 + ‖ω‖ ^ 2 := by positivity
  rw [show (1 + ‖ω‖ ^ 2) ^ (-(2 - s / 2)) = (1 + ‖ω‖ ^ 2) ^ (s / 2) * ((1 + ‖ω‖ ^ 2) ^ 2)⁻¹ by
    rw [show ((1 + ‖ω‖ ^ 2) ^ 2)⁻¹ = (1 + ‖ω‖ ^ 2) ^ (-(2 : ℝ)) by
      rw [← Real.rpow_natCast (1 + ‖ω‖ ^ 2) 2, ← Real.rpow_neg hden.le]; norm_num,
      ← Real.rpow_add hden]; congr 1; ring,
    div_eq_mul_inv]
  ring

/-- For every `s < 1`, the weighted integrand `(1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖hydrogenHat3D ω‖` is
integrable on `Vec3`. -/
theorem integrable_barronWeight_mul_hydrogenHat3D {s : ℝ} (hs : s < 1) :
    Integrable (fun ω : Vec3 ↦ (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖hydrogenHat3D ω‖) volume := by
  obtain ⟨hint, _⟩ := integral_one_add_sq_rpow_vec3 (p := 2 - s / 2) (by linarith)
  exact (hint.const_mul (Real.sqrt (2 / π) * 2)).congr
    (Eventually.of_forall fun ω ↦ (barronWeight_mul_norm_hydrogenHat3D_eq s ω).symm)

/-- Exact Gamma-function evaluation of the weighted $L^1$ norm of `hydrogenHat3D` for `s < 1`:
`∫ ω, (1 + ‖ω‖^2)^(s/2) * ‖hydrogenHat3D ω‖ = 4 * √(2π) * Γ(3/2) * Γ((1 - s)/2) / Γ(2 - s/2)`. -/
theorem integral_barronWeight_mul_hydrogenHat3D {s : ℝ} (hs : s < 1) :
    ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖hydrogenHat3D ω‖ =
      4 * Real.sqrt (2 * π) *
        (Real.Gamma (3 / 2) * Real.Gamma ((1 - s) / 2) / Real.Gamma (2 - s / 2)) := by
  obtain ⟨_, hval⟩ := integral_one_add_sq_rpow_vec3 (p := 2 - s / 2) (by linarith)
  simp_rw [barronWeight_mul_norm_hydrogenHat3D_eq s]
  rw [integral_const_mul, hval, show (2 - s / 2) - 3 / 2 = (1 - s) / 2 by ring, ← mul_assoc]
  congr 1
  rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
  have hsq : Real.sqrt π ^ 2 = π := Real.sq_sqrt pi_pos.le
  field_simp [(Real.sqrt_pos.mpr pi_pos).ne']
  nlinarith [hsq]

/-- Exact `(1 - s)⁻¹` asymptotic residue as `s → 1⁻`:
`(1 - s) * ∫ ω, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖hydrogenHat3D ω‖ → 8 * √(2π)`. -/
theorem tendsto_one_sub_mul_hydrogen_barronNorm :
    Tendsto
      (fun s : ℝ ↦ (1 - s) * ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖hydrogenHat3D ω‖)
      (𝓝[<] 1) (𝓝 (8 * Real.sqrt (2 * π))) := by
  let g : ℝ → ℝ := fun s ↦
    8 * Real.sqrt (2 * π) *
      (Real.Gamma (3 / 2) * Real.Gamma ((3 - s) / 2) / Real.Gamma (2 - s / 2))
  have hg1 : g 1 = 8 * Real.sqrt (2 * π) := by
    dsimp only [g]
    rw [show ((3 : ℝ) - 1) / 2 = 1 by norm_num, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
      Real.Gamma_one, mul_one,
      div_self (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)).ne', mul_one]
  have hcont_num : ContinuousAt (fun s : ℝ ↦ Real.Gamma ((3 - s) / 2)) 1 :=
    (DifferentiableAt.comp (f := fun s : ℝ ↦ (3 - s) / 2) (g := Real.Gamma) 1
      (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
      (((differentiableAt_const (3 : ℝ)).sub differentiableAt_id).div_const 2)).continuousAt
  have hcont_den : ContinuousAt (fun s : ℝ ↦ Real.Gamma (2 - s / 2)) 1 :=
    (DifferentiableAt.comp (f := fun s : ℝ ↦ 2 - s / 2) (g := Real.Gamma) 1
      (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
      ((differentiableAt_const (2 : ℝ)).sub (differentiableAt_id.div_const 2))).continuousAt
  have hg_tend : Tendsto g (𝓝[<] 1) (𝓝 (8 * Real.sqrt (2 * π))) := by
    rw [← hg1]
    exact (continuousAt_const.mul ((continuousAt_const.mul hcont_num).div hcont_den
      (Real.Gamma_pos_of_pos (by norm_num)).ne')).tendsto.mono_left nhdsWithin_le_nhds
  refine hg_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
  rw [integral_barronWeight_mul_hydrogenHat3D hs]
  have hrec := Real.Gamma_add_one (by linarith : (1 - s) / 2 ≠ 0)
  rw [show (1 - s) / 2 + 1 = (3 - s) / 2 by ring] at hrec
  dsimp only [g]; rw [hrec]; ring

/-- There exists a strictly positive constant `c > 0` such that the hydrogen Barron norm satisfies
`(1 - s) * ‖hydrogenHat3D‖_{1,s} → c` as `s → 1⁻`. -/
theorem exists_pos_tendsto_one_sub_mul_hydrogen_barronNorm :
    ∃ c : ℝ, 0 < c ∧
      Tendsto
        (fun s : ℝ ↦ (1 - s) * ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖hydrogenHat3D ω‖)
        (𝓝[<] 1) (𝓝 c) :=
  ⟨8 * Real.sqrt (2 * π), by positivity, tendsto_one_sub_mul_hydrogen_barronNorm⟩

/-- Divergence of the weighted $L^1$ norm of `hydrogenHat3D` to `+∞` as `s → 1⁻`. -/
theorem tendsto_hydrogen_barronNorm_atTop :
    Tendsto
      (fun s : ℝ ↦ ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖hydrogenHat3D ω‖)
      (𝓝[<] 1) atTop := by
  have hinv : Tendsto (fun s : ℝ ↦ (1 - s)⁻¹) (𝓝[<] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have h1 : ContinuousAt (fun s : ℝ ↦ 1 - s) 1 :=
        (continuous_const.sub continuous_id).continuousAt
      simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1); exact sub_pos.mpr hs
  refine (Filter.Tendsto.pos_mul_atTop (by positivity : (0 : ℝ) < 8 * Real.sqrt (2 * π))
    tendsto_one_sub_mul_hydrogen_barronNorm hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
  field_simp [(by linarith : 1 - s ≠ 0)]

/-- For `0 ≤ s < 1`, the hydrogen ground state belongs to the spectral Barron space `ℬˢ(ℝ³)`. -/
theorem hydrogenWave3D_memBarronSpace {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    MemBarronSpace s hydrogenWave3D := by
  rw [memBarronSpace_def]
  have hmem : MemLp hydrogenHat3D 1 (barronMeasure Vec3 s) := by
    rw [memLp_one_barronMeasure_iff]
    refine ⟨continuous_hydrogenHat3D.aestronglyMeasurable, ?_⟩
    simpa only [barronWeight_def] using integrable_barronWeight_mul_hydrogenHat3D hs1
  let f : WeightedL1 Vec3 s := hmem.toLp hydrogenHat3D
  refine ⟨f, weightedL1_integrable_of_nonneg hs0 f, fun x ↦ ?_⟩
  rw [unitaryFourierInv_congr_ae (ae_barronMeasure_iff.mp hmem.coeFn_toLp) x,
    unitaryFourierInv_hydrogenHat3D x]

/-- At `s = 1`, `(1 + ‖ω‖ ^ 2) ^ (1 / 2) * ‖hydrogenHat3D ω‖` is not integrable on `Vec3`. -/
theorem not_integrable_barronWeight_one_mul_hydrogenHat3D :
    ¬ Integrable (fun ω : Vec3 ↦ (1 + ‖ω‖ ^ 2) ^ ((1 : ℝ) / 2) * ‖hydrogenHat3D ω‖) volume := by
  intro h1
  set M : ℝ := ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ ((1 : ℝ) / 2) * ‖hydrogenHat3D ω‖
  have hboth : ∀ᶠ s : ℝ in 𝓝[<] 1,
      M + 1 ≤ ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖hydrogenHat3D ω‖ ∧ s < 1 :=
    ((tendsto_atTop.mp tendsto_hydrogen_barronNorm_atTop) (M + 1)).and self_mem_nhdsWithin
  obtain ⟨s, hs_ge, hs_lt⟩ := hboth.exists
  have hle : ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖hydrogenHat3D ω‖ ≤ M :=
    integral_mono (integrable_barronWeight_mul_hydrogenHat3D hs_lt) h1 fun ω ↦
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ω‖]) (by linarith))
        (norm_nonneg _)
  linarith

/-- The hydrogen ground state does not belong to the spectral Barron space `ℬ¹(ℝ³)`. -/
theorem hydrogenWave3D_not_memBarronSpace_one : ¬ MemBarronSpace 1 hydrogenWave3D := by
  intro hmem
  rw [memBarronSpace_def] at hmem
  rcases hmem with ⟨f, _, hrep⟩
  have h0_mem : MemLp hydrogenHat3D 1 (barronMeasure Vec3 0) := by
    rw [barronMeasure_zero, memLp_one_iff_integrable]; exact integrable_hydrogenHat3D
  let f0 : WeightedL1 Vec3 0 := weightedL1Mono zero_le_one f
  let h0 : WeightedL1 Vec3 0 := h0_mem.toLp hydrogenHat3D
  have hf0_ae : (f0 : Vec3 → ℂ) =ᵐ[volume] (f : Vec3 → ℂ) := weightedL1Mono_coeFn_ae zero_le_one f
  have hh0_ae : (h0 : Vec3 → ℂ) =ᵐ[volume] hydrogenHat3D :=
    ae_barronMeasure_iff.mp h0_mem.coeFn_toLp
  have heq : f0 = h0 := memBarronSpace_unique
    (weightedL1_integrable_of_nonneg le_rfl f0) (weightedL1_integrable_of_nonneg le_rfl h0)
    (fun x ↦ by rw [unitaryFourierInv_congr_ae hf0_ae x, ← hrep x])
    (fun x ↦ by rw [unitaryFourierInv_congr_ae hh0_ae x, unitaryFourierInv_hydrogenHat3D x])
  apply not_integrable_barronWeight_one_mul_hydrogenHat3D
  refine (memLp_one_barronMeasure_iff.mp (Lp.memLp f)).2.congr ?_
  filter_upwards [hf0_ae.symm.trans (heq ▸ hh0_ae)] with ω hω
  rw [barronWeight_def, hω]

/-! ### Configuration-Space (`ConfSpace 1`) Lift -/

/-- Canonical linear isometry equivalence identifying the single-electron configuration space
`ConfSpace 1` with `Vec3`. -/
def conf1EquivVec3 : ConfSpace 1 ≃ₗᵢ[ℝ] Vec3 where
  toFun x := x 0
  invFun v := WithLp.toLp 2 (fun _ : Fin 1 ↦ v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' x := by
    symm
    rw [PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq (norm_nonneg _)]
    rfl

/-- Pointwise evaluation of `conf1EquivVec3`. -/
@[simp]
theorem conf1EquivVec3_apply (x : ConfSpace 1) : conf1EquivVec3 x = x 0 := by
  rw [conf1EquivVec3]; rfl

/-- Pointwise evaluation of `conf1EquivVec3.symm`. -/
@[simp]
theorem conf1EquivVec3_symm_apply (v : Vec3) :
    conf1EquivVec3.symm v = WithLp.toLp 2 (fun _ : Fin 1 ↦ v) := by
  rw [conf1EquivVec3]; rfl

private theorem memLp_two_sobolev_hydrogenHatConf1 :
    MemLp (fun ω : ConfSpace 1 ↦ hydrogenHat3D (ω 0)) 2 (sobolevMeasure (ConfSpace 1) 1) := by
  rw [memLp_two_sobolevMeasure_iff]
  refine ⟨(continuous_hydrogenHat3D.comp conf1EquivVec3.continuous).aestronglyMeasurable, ?_⟩
  have hcomp := (conf1EquivVec3.measurePreserving.integrable_comp_emb
    conf1EquivVec3.toHomeomorph.measurableEmbedding).mpr
    (memLp_two_sobolevMeasure_iff.mp memLp_two_sobolev_hydrogenHat3D).2
  refine hcomp.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [sobolevWeight_def, sobolevWeight_def, conf1EquivVec3.norm_map, conf1EquivVec3_apply]

/-- The hydrogen ground state Fourier transform lifted to `WeightedL2 (ConfSpace 1) 1`. -/
def hydrogenHatConf1 : WeightedL2 (ConfSpace 1) 1 :=
  memLp_two_sobolev_hydrogenHatConf1.toLp (fun ω : ConfSpace 1 ↦ hydrogenHat3D (ω 0))

/-- Almost-everywhere representative of `hydrogenHatConf1`. -/
theorem hydrogenHatConf1_coeFn_ae :
    (hydrogenHatConf1 : ConfSpace 1 → ℂ) =ᵐ[volume] fun ω ↦ hydrogenHat3D (ω 0) :=
  ae_sobolevMeasure_iff.mp memLp_two_sobolev_hydrogenHatConf1.coeFn_toLp

/-- `hydrogenHatConf1` is nonzero in `WeightedL2 (ConfSpace 1) 1`. -/
theorem hydrogenHatConf1_ne_zero : hydrogenHatConf1 ≠ 0 := by
  intro h0
  have hae0 : (hydrogenHatConf1 : ConfSpace 1 → ℂ) =ᵐ[volume] 0 := by
    rw [h0]; exact ae_sobolevMeasure_iff.mp (Lp.coeFn_zero ℂ 2 (sobolevMeasure (ConfSpace 1) 1))
  obtain ⟨ω, hω⟩ := (hydrogenHatConf1_coeFn_ae.symm.trans hae0).exists
  exact hydrogenHat3D_ne_zero (ω 0) hω

private theorem memLp_one_barron_zero_hydrogenHatConf1 :
    MemLp (fun ω : ConfSpace 1 ↦ hydrogenHat3D (ω 0)) 1 (barronMeasure (ConfSpace 1) 0) := by
  rw [barronMeasure_zero, memLp_one_iff_integrable]
  exact (conf1EquivVec3.measurePreserving.integrable_comp_emb
    conf1EquivVec3.toHomeomorph.measurableEmbedding).mpr integrable_hydrogenHat3D

/-- The hydrogen ground state Fourier transform lifted to `InterSpace (ConfSpace 1) 0`. -/
def hydrogenInterZero : InterSpace (ConfSpace 1) 0 where
  toH1 := hydrogenHatConf1
  toBs := memLp_one_barron_zero_hydrogenHatConf1.toLp (fun ω : ConfSpace 1 ↦ hydrogenHat3D (ω 0))
  ae_eq := hydrogenHatConf1_coeFn_ae.trans
    (Filter.EventuallyEq.symm
      (ae_barronMeasure_iff.mp memLp_one_barron_zero_hydrogenHatConf1.coeFn_toLp))

/-- The `toH1` component of `hydrogenInterZero` is `hydrogenHatConf1`. -/
@[simp]
theorem hydrogenInterZero_toH1 : hydrogenInterZero.toH1 = hydrogenHatConf1 := by
  rw [hydrogenInterZero]

/-- Almost-everywhere representative of `hydrogenInterZero.toBs`. -/
theorem hydrogenInterZero_toBs_coeFn_ae :
    (hydrogenInterZero.toBs : ConfSpace 1 → ℂ) =ᵐ[volume] fun ω ↦ hydrogenHat3D (ω 0) :=
  ae_barronMeasure_iff.mp memLp_one_barron_zero_hydrogenHatConf1.coeFn_toLp

/-- `hydrogenInterZero` is nonzero in `InterSpace (ConfSpace 1) 0`. -/
theorem hydrogenInterZero_ne_zero : hydrogenInterZero ≠ 0 := fun h ↦
  hydrogenHatConf1_ne_zero (by simpa using congrArg InterSpace.toH1 h)

end Papers.arxiv_2502_17950

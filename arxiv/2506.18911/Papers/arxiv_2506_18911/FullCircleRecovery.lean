module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Anikin,
   "Complexity of Radon transforms", arXiv:2506.18911 (v3),
   https://arxiv.org/abs/2506.18911 (DOI: 10.54546/NaturalSciRev.100501).
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18911.RegularizedInversion
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Full-Circle Recovery, Real/Imaginary Splitting, and Restricted-Angle Nonvanishing

This module formalizes full-circle inversion recovery, component decomposition, and restricted-angle
antisymmetric nonvanishing from Sections 2 and 5 of I. V. Anikin, *Complexity of Radon transforms*
(`arXiv:2506.18911v3`, *Natural Sci.Rev.* 2 (2025) 5, 100501):
1. Antipodal derivative oddness (`deriv_radonTransform2D_add_pi`) and exact cancellation of the
   antisymmetric boundary term over the full angular range $\varphi \in [0, 2\pi)$
   (`radonInvAntiSymm_fullAngleMeasure`).
2. Full-circle convergence (`tendsto_radonInvReg_fullAngleMeasure`) and exact point-wise recovery
   `radonInvSymm f fullAngleMeasure x = f x` (`radonInvSymm_fullAngleMeasure`) for every
   $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$.
3. Real and imaginary part decompositions (`re_radonInvSymm_eq`, `im_radonInvSymm_eq`,
   `re_radonInvAntiSymm_eq`, `im_radonInvAntiSymm_eq`) showing how $F_S$ and $F_A$ split into
   contributions from $\mathrm{Re}\mathcal{R}[f]$ and $\mathrm{Im}\mathcal{R}[f]$,
   reducing to pure real $F_S$ and pure imaginary $F_A$ when $\mathrm{Im}\mathcal{R}[f] = 0$
   (`im_radonInvSymm_and_re_radonInvAntiSymm_of_im_eq_zero`).
4. Concrete isotropic Gaussian witness proving that `radonInvAntiSymm` is genuinely non-zero on
   restricted angular domains (`exists_restrictedAngle_radonInvAntiSymm_ne_zero`).

## Main declarations

- `Papers.«arxiv-2506.18911».deriv_radonTransform2D_add_pi`: antipodal oddness of radial Radon
  derivatives.
- `Papers.«arxiv-2506.18911».radonInvAntiSymm_fullAngleMeasure`: full-circle cancellation
  $F_A(x) = 0$ for `fullAngleMeasure`.
- `Papers.«arxiv-2506.18911».tendsto_radonInvReg_fullAngleMeasure`,
  `Papers.«arxiv-2506.18911».radonInvSymm_fullAngleMeasure`: full-circle limit and exact recovery
  $F_S(x) = f(x)$.
- `Papers.«arxiv-2506.18911».re_radonInvSymm_eq`, `Papers.«arxiv-2506.18911».im_radonInvSymm_eq`,
  `Papers.«arxiv-2506.18911».re_radonInvAntiSymm_eq`,
  `Papers.«arxiv-2506.18911».im_radonInvAntiSymm_eq`,
  `Papers.«arxiv-2506.18911».im_radonInvSymm_and_re_radonInvAntiSymm_of_im_eq_zero`: real and
  imaginary part decompositions of $F_S$ and $F_A$.
- `Papers.«arxiv-2506.18911».exists_restrictedAngle_radonInvAntiSymm_ne_zero`: nonvanishing of $F_A$
  on restricted angular intervals.

## Source correspondence

- Section 2 (lines 303–311): `deriv_radonTransform2D_add_pi`, `radonInvAntiSymm_fullAngleMeasure`,
  `tendsto_radonInvReg_fullAngleMeasure`, `radonInvSymm_fullAngleMeasure`,
  `exists_restrictedAngle_radonInvAntiSymm_ne_zero`.
- Section 5 (`\label{Inv-F-t-2-4-S2}`, `\label{Inv-F-t-2-4-A2}`, lines 617–619):
  `re_radonInvSymm_eq`, `im_radonInvSymm_eq`, `re_radonInvAntiSymm_eq`, `im_radonInvAntiSymm_eq`,
  `im_radonInvSymm_and_re_radonInvAntiSymm_of_im_eq_zero`.
-/

namespace Papers.arxiv_2506_18911

open MeasureTheory Real InnerProductSpace Filter
open scoped Real ENNReal NNReal FourierTransform SchwartzMap Topology

public section

section FullCircleInversion

/-- Antipodal oddness of the radial derivative of the 2D Radon transform:
$\partial_\tau \mathcal{R}[f](\tau, \varphi + \pi) = -\partial_\tau \mathcal{R}[f](-\tau, \varphi)$
for $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$. -/
theorem deriv_radonTransform2D_add_pi (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (τ φ : ℝ) :
    deriv (fun t : ℝ ↦ radonTransform2D f t (φ + Real.pi)) τ =
      -deriv (fun t : ℝ ↦ radonTransform2D f t φ) (-τ) := by
  have hfun : (fun t : ℝ ↦ radonTransform2D f t (φ + Real.pi)) =
      fun t : ℝ ↦ radonTransform2D f (-t) φ :=
    funext fun t ↦ radonTransform2D_add_pi f t φ
  rw [hfun]
  have hg : Differentiable ℝ (fun t : ℝ ↦ radonTransform2D f t φ) :=
    (contDiff_radonTransform2D_slice f φ).differentiable (by simp)
  have hd : HasDerivAt (fun t : ℝ ↦ radonTransform2D f (-t) φ)
      ((-1 : ℝ) • deriv (fun t : ℝ ↦ radonTransform2D f t φ) (-τ)) τ :=
    (hg (-τ)).hasDerivAt.scomp τ (hasDerivAt_neg τ)
  exact hd.deriv.trans (neg_one_smul ℝ _)

/-- Full-circle cancellation of the antisymmetric boundary term: when $\mu$ covers $[0, 2\pi)$
(`fullAngleMeasure`), `radonInvAntiSymm f fullAngleMeasure x = 0` for every
$f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$ and $x \in \mathbb{R}^2$. -/
theorem radonInvAntiSymm_fullAngleMeasure
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x : EuclideanSpace ℝ (Fin 2)) :
    radonInvAntiSymm f fullAngleMeasure x = 0 := by
  rw [radonInvAntiSymm_def, integral_fullAngleMeasure]
  let h : ℝ → ℂ := fun φ ↦ deriv (fun t : ℝ ↦ radonTransform2D f t φ) ⟪radonDir φ, x⟫_ℝ
  have h_odd : ∀ φ : ℝ, h (φ + Real.pi) = -h φ := fun φ ↦ by
    dsimp only [h]
    have hdir : ⟪radonDir (φ + Real.pi), x⟫_ℝ = -⟪radonDir φ, x⟫_ℝ := by
      simp [radonDir_add_pi, inner_neg_left]
    rw [hdir, deriv_radonTransform2D_add_pi, neg_neg]
  have hc : Continuous h := continuous_deriv_radon_along_dir f x
  have hsplit : (∫ φ in (0 : ℝ)..(2 * Real.pi), h φ) =
      (∫ φ in (0 : ℝ)..Real.pi, h φ) + ∫ φ in Real.pi..(2 * Real.pi), h φ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 Real.pi) (hc.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hsecond : (∫ φ in Real.pi..(2 * Real.pi), h φ) = -∫ φ in (0 : ℝ)..Real.pi, h φ := by
    have hsub := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi) h Real.pi
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hsub
    rw [← hsub]
    simp_rw [h_odd]
    exact intervalIntegral.integral_neg
  change -Complex.I * (Real.pi : ℂ) * ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), h φ = 0
  rw [hsplit, hsecond, add_neg_cancel, mul_zero]

private lemma norm_fourier2DPolar_le_integral_norm
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (lam φ : ℝ) :
    ‖fourier2DPolar f lam φ‖ ≤ ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ := by
  rw [fourier2DPolar_def, fourier2D_apply]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  filter_upwards with x
  rw [norm_mul, Complex.norm_exp]
  have hre : (-Complex.I * (⟪x, lam • radonDir φ⟫_ℝ : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero, mul_one]

private lemma exists_fourier2DPolar_cubic_bound (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∃ C ≥ 0, ∀ lam φ : ℝ, 0 ≤ lam → ‖fourier2DPolar f lam φ‖ ≤ C / (1 + lam ^ 3) := by
  obtain ⟨C₀, hC₀⟩ := (𝓕 f).decay' 0 0
  obtain ⟨C₃, hC₃⟩ := (𝓕 f).decay' 3 0
  let B₀ : ℝ := max C₀ 0
  let B₃ : ℝ := max ((2 * Real.pi) ^ 3 * C₃) 0
  refine ⟨B₀ + B₃, by positivity, fun lam φ hlam ↦ ?_⟩
  have heq : ‖fourier2DPolar f lam φ‖ = ‖(𝓕 f) ((2 * Real.pi)⁻¹ • (lam • radonDir φ))‖ := by
    rw [fourier2DPolar_def, fourier2D_eq_fourier]
    rfl
  have hnorm_q : ‖(2 * Real.pi)⁻¹ • (lam • radonDir φ)‖ = (2 * Real.pi)⁻¹ * lam := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.two_pi_pos),
      Real.norm_eq_abs, abs_of_nonneg hlam, norm_radonDir, mul_one]
  have hb0 : ‖fourier2DPolar f lam φ‖ ≤ B₀ := by
    rw [heq]
    have h := hC₀ ((2 * Real.pi)⁻¹ • (lam • radonDir φ))
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h.trans (le_max_left _ _)
  have hb3 : lam ^ 3 * ‖fourier2DPolar f lam φ‖ ≤ B₃ := by
    rw [heq]
    have h := hC₃ ((2 * Real.pi)⁻¹ • (lam • radonDir φ))
    rw [hnorm_q, norm_iteratedFDeriv_zero] at h
    have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ 3 := pow_pos Real.two_pi_pos 3
    have hmul : lam ^ 3 * ‖(𝓕 f) ((2 * Real.pi)⁻¹ • (lam • radonDir φ))‖ ≤
        (2 * Real.pi) ^ 3 * C₃ := by
      have hpow : ((2 * Real.pi)⁻¹ * lam) ^ 3 *
          ‖(𝓕 f) ((2 * Real.pi)⁻¹ • (lam • radonDir φ))‖ ≤ C₃ := h
      calc lam ^ 3 * ‖(𝓕 f) ((2 * Real.pi)⁻¹ • (lam • radonDir φ))‖
          = (2 * Real.pi) ^ 3 * (((2 * Real.pi)⁻¹ * lam) ^ 3 *
              ‖(𝓕 f) ((2 * Real.pi)⁻¹ • (lam • radonDir φ))‖) := by
            field_simp [Real.two_pi_pos.ne']
        _ ≤ (2 * Real.pi) ^ 3 * C₃ := mul_le_mul_of_nonneg_left hpow h2pi_pos.le
    exact hmul.trans (le_max_left _ _)
  rw [le_div_iff₀ (by positivity)]
  calc ‖fourier2DPolar f lam φ‖ * (1 + lam ^ 3)
      = ‖fourier2DPolar f lam φ‖ + lam ^ 3 * ‖fourier2DPolar f lam φ‖ := by ring
    _ ≤ B₀ + B₃ := add_le_add hb0 hb3

private lemma tendsto_radonInvReg_to_self
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun ε : ℝ ↦ radonInvReg f fullAngleMeasure ε x) (𝓝[>] 0) (𝓝 (f x)) := by
  let M : ℝ := ∫ y : EuclideanSpace ℝ (Fin 2), ‖f y‖
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨C, hC_nn, hC⟩ := exists_fourier2DPolar_cubic_bound f
  let F : ℝ → ℝ → ℂ := fun ε lam ↦
    (lam : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ) -
        (ε : ℂ) * (lam : ℂ)) * fourier2DPolar f lam φ
  let F₀ : ℝ → ℂ := fun lam ↦
    (lam : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ)) * fourier2DPolar f lam φ
  have hrew : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      radonInvReg f fullAngleMeasure ε x =
        ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * ∫ lam in Set.Ioi (0 : ℝ), F ε lam := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [radonInvReg_eq_polar_fourier_integral f fullAngleMeasure hε x]
    congr 1
    let G : ℝ × ℝ → ℂ := fun p ↦
      (p.2 : ℂ) *
        Complex.exp (Complex.I * (p.2 : ℂ) * (⟪radonDir p.1, x⟫_ℝ : ℂ) -
          (ε : ℂ) * (p.2 : ℂ)) *
        fourier2DPolar f p.2 p.1
    have hG_cont : Continuous G := by
      have hdir : Continuous fun p : ℝ × ℝ ↦ ⟪radonDir p.1, x⟫_ℝ :=
        continuous_inner.comp ((continuous_radonDir.comp continuous_fst).prodMk continuous_const)
      have hfp : Continuous fun p : ℝ × ℝ ↦ fourier2DPolar f p.2 p.1 := by
        simp_rw [fourier2DPolar_def, fourier2D_eq_fourier]
        have hq : Continuous fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ • (p.2 • radonDir p.1) :=
          Continuous.const_smul
            (Continuous.smul continuous_snd (continuous_radonDir.comp continuous_fst))
            (2 * Real.pi)⁻¹
        exact (𝓕 f).continuous.comp hq
      have hexp : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (Complex.I * (p.2 : ℂ) * (⟪radonDir p.1, x⟫_ℝ : ℂ) -
            (ε : ℂ) * (p.2 : ℂ)) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
            (Complex.continuous_ofReal.comp hdir) |>.sub
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
      exact ((Complex.continuous_ofReal.comp continuous_snd).mul hexp).mul hfp
    have hG_int : Integrable (Function.uncurry fun φ lam ↦ G (φ, lam))
        (fullAngleMeasure.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * (M * (p.2 * Real.exp (-ε * p.2))))
          (fullAngleMeasure.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
        have h2 : Integrable (fun lam : ℝ ↦ M * (lam * Real.exp (-ε * lam)))
            (volume.restrict (Set.Ioi (0 : ℝ))) := by
          have hc : Continuous fun lam : ℝ ↦ lam * Real.exp (-ε * lam) := by fun_prop
          refine (((integrableOn_exp_mul_Ioi (by linarith : -(ε / 2) < 0) 0).const_mul
            (2 / ε)).const_mul M).mono' (continuous_const.mul hc).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM_nn
            (mul_nonneg hlam.le (Real.exp_pos _).le))]
          have hmul : (ε / 2) * lam ≤ Real.exp ((ε / 2) * lam) := by
            linarith [Real.add_one_le_exp ((ε / 2) * lam)]
          calc M * (lam * Real.exp (-ε * lam))
              = M * ((2 / ε) * ((ε / 2) * lam) * Real.exp (-ε * lam)) := by
                congr 1; field_simp [hε.ne']
            _ ≤ M * ((2 / ε) * Real.exp ((ε / 2) * lam) * Real.exp (-ε * lam)) := by gcongr
            _ = M * ((2 / ε) * Real.exp (-(ε / 2) * lam)) := by
                rw [mul_assoc, ← Real.exp_add]; congr 3; ring
        exact (integrable_const (1 : ℝ)).mul_prod h2
      refine hdom.mono' hG_cont.aestronglyMeasurable ?_
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := fullAngleMeasure)
        (ν := volume.restrict (Set.Ioi (0 : ℝ)))).ae (ae_restrict_mem measurableSet_Ioi)] with p
        (hp : 0 < p.2)
      change ‖G p‖ ≤ _
      dsimp only [G]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, Complex.norm_exp,
        one_mul]
      have hre : (Complex.I * (p.2 : ℂ) * (⟪radonDir p.1, x⟫_ℝ : ℂ) -
          (ε : ℂ) * (p.2 : ℂ)).re = -ε * p.2 := by
        simp [Complex.mul_re]
      rw [hre]
      calc p.2 * Real.exp (-ε * p.2) * ‖fourier2DPolar f p.2 p.1‖
          ≤ p.2 * Real.exp (-ε * p.2) * M :=
            mul_le_mul_of_nonneg_left (norm_fourier2DPolar_le_integral_norm f p.2 p.1)
              (mul_nonneg hp.le (Real.exp_pos _).le)
        _ = M * (p.2 * Real.exp (-ε * p.2)) := by ring
    have hswap :
        (∫ φ : ℝ, (∫ lam in Set.Ioi (0 : ℝ), G (φ, lam)) ∂fullAngleMeasure) =
          ∫ lam in Set.Ioi (0 : ℝ), ∫ φ : ℝ, G (φ, lam) ∂fullAngleMeasure :=
      integral_integral_swap hG_int
    dsimp only [G] at hswap
    rw [hswap]
    refine setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
    dsimp only [F, G]
    rw [integral_fullAngleMeasure, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    ring
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    have hc : Continuous (F ε) := by
      refine Complex.continuous_ofReal.mul ?_
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (lam : ℝ) (φ : ℝ) ↦
          Complex.exp (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ) -
            (ε : ℂ) * (lam : ℂ)) * fourier2DPolar f lam φ) ?_ 0 (2 * Real.pi)
      have hdir : Continuous fun p : ℝ × ℝ ↦ ⟪radonDir p.2, x⟫_ℝ :=
        continuous_inner.comp ((continuous_radonDir.comp continuous_snd).prodMk continuous_const)
      have hfp : Continuous fun p : ℝ × ℝ ↦ fourier2DPolar f p.1 p.2 := by
        simp_rw [fourier2DPolar_def, fourier2D_eq_fourier]
        have hq : Continuous fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ • (p.1 • radonDir p.2) :=
          Continuous.const_smul
            (Continuous.smul continuous_fst (continuous_radonDir.comp continuous_snd))
            (2 * Real.pi)⁻¹
        exact (𝓕 f).continuous.comp hq
      have hexp : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (Complex.I * (p.1 : ℂ) * (⟪radonDir p.2, x⟫_ℝ : ℂ) -
            (ε : ℂ) * (p.1 : ℂ)) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
            (Complex.continuous_ofReal.comp hdir) |>.sub
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)))
      exact hexp.mul hfp
    exact hc.aestronglyMeasurable.restrict
  have hF_bd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᵐ lam : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)),
        ‖F ε lam‖ ≤ (4 * Real.pi * C) * (1 + lam ^ 2)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam]
    have hint_bd : ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ) -
          (ε : ℂ) * (lam : ℂ)) * fourier2DPolar f lam φ‖ ≤
        (C / (1 + lam ^ 3)) * |2 * Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ _ ↦ ?_
      rw [norm_mul, Complex.norm_exp]
      have hre : (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ) -
          (ε : ℂ) * (lam : ℂ)).re = -ε * lam := by
        simp [Complex.mul_re]
      rw [hre]
      have hexp_le : Real.exp (-ε * lam) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc Real.exp (-ε * lam) * ‖fourier2DPolar f lam φ‖
          ≤ 1 * (C / (1 + lam ^ 3)) :=
            mul_le_mul hexp_le (hC lam φ hlam.le) (norm_nonneg _) zero_le_one
        _ = C / (1 + lam ^ 3) := one_mul _
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint_bd
    have hpoly : lam * (C / (1 + lam ^ 3)) ≤ (2 * C) * (1 + lam ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : lam * (1 + lam ^ 2) ≤ 2 * (1 + lam ^ 3) := by
        have hpos : 0 ≤ (lam - 1) ^ 2 * (lam + 1) + lam ^ 2 := by positivity
        have hcub : 0 ≤ lam ^ 3 := by positivity
        linarith [show (lam - 1) ^ 2 * (lam + 1) + lam ^ 2 = (1 + lam ^ 3) - lam by ring,
          show lam * (1 + lam ^ 2) = lam + lam ^ 3 by ring]
      calc lam * C * (1 + lam ^ 2)
          = C * (lam * (1 + lam ^ 2)) := by ring
        _ ≤ C * (2 * (1 + lam ^ 3)) := mul_le_mul_of_nonneg_left h1 hC_nn
        _ = 2 * C * (1 + lam ^ 3) := by ring
    calc lam * ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ) -
            (ε : ℂ) * (lam : ℂ)) * fourier2DPolar f lam φ‖
        ≤ lam * (C / (1 + lam ^ 3) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_bd hlam.le
      _ = (2 * Real.pi) * (lam * (C / (1 + lam ^ 3))) := by ring
      _ ≤ (2 * Real.pi) * ((2 * C) * (1 + lam ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hpoly Real.two_pi_pos.le
      _ = (4 * Real.pi * C) * (1 + lam ^ 2)⁻¹ := by ring
  have hF_lim : ∀ᵐ lam : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)),
      Tendsto (fun ε : ℝ ↦ F ε lam) (𝓝[>] 0) (𝓝 (F₀ lam)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
    dsimp only [F, F₀]
    refine tendsto_const_nhds.mul ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ M) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hc : Continuous fun φ : ℝ ↦
          Complex.exp (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ) -
            (ε : ℂ) * (lam : ℂ)) * fourier2DPolar f lam φ := by
        have hdir : Continuous fun φ : ℝ ↦ ⟪radonDir φ, x⟫_ℝ :=
          continuous_inner.comp (continuous_radonDir.prodMk continuous_const)
        have hfp : Continuous fun φ : ℝ ↦ fourier2DPolar f lam φ := by
          simp_rw [fourier2DPolar_def, fourier2D_eq_fourier]
          have hq : Continuous fun φ : ℝ ↦ (2 * Real.pi)⁻¹ • (lam • radonDir φ) :=
            Continuous.const_smul (Continuous.const_smul continuous_radonDir lam) (2 * Real.pi)⁻¹
          exact (𝓕 f).continuous.comp hq
        exact (Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp hdir)).sub
            continuous_const)).mul hfp
      exact hc.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards with φ _
      rw [norm_mul, Complex.norm_exp]
      have hre : (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ) -
          (ε : ℂ) * (lam : ℂ)).re = -ε * lam := by
        simp [Complex.mul_re]
      rw [hre]
      have hexp_le : Real.exp (-ε * lam) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc Real.exp (-ε * lam) * ‖fourier2DPolar f lam φ‖
          ≤ 1 * M :=
            mul_le_mul hexp_le (norm_fourier2DPolar_le_integral_norm f lam φ)
              (norm_nonneg _) zero_le_one
        _ = M := one_mul _
    · filter_upwards with φ _
      have hlim_exp : Tendsto (fun ε : ℝ ↦
          Complex.exp (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ) -
            (ε : ℂ) * (lam : ℂ))) (𝓝[>] 0)
          (𝓝 (Complex.exp (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ)))) := by
        have hsub : Tendsto (fun ε : ℝ ↦
            Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ) - (ε : ℂ) * (lam : ℂ))
            (𝓝[>] 0) (𝓝 (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ))) := by
          simpa using tendsto_const_nhds.sub
            ((Complex.continuous_ofReal.continuousWithinAt (x := (0 : ℝ))).mul tendsto_const_nhds)
        exact (Complex.continuous_exp.tendsto _).comp hsub
      exact hlim_exp.mul tendsto_const_nhds
  have hint_dom := tendsto_integral_filter_of_dominated_convergence
    (fun lam : ℝ ↦ (4 * Real.pi * C) * (1 + lam ^ 2)⁻¹)
    hF_meas hF_bd (integrable_inv_one_add_sq.const_mul (4 * Real.pi * C)).integrableOn hF_lim
  have hlim_full : Tendsto (fun ε : ℝ ↦ radonInvReg f fullAngleMeasure ε x) (𝓝[>] 0)
      (𝓝 (((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * ∫ lam in Set.Ioi (0 : ℝ), F₀ lam)) :=
    (tendsto_const_nhds.mul hint_dom).congr' (hrew.mono fun _ h ↦ h.symm)
  have hF₀_eq : ∀ lam : ℝ, F₀ lam =
      (lam : ℂ) * ∫ φ : ℝ,
        Complex.exp (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ)) *
          fourier2DPolar f lam φ ∂fullAngleMeasure := fun lam ↦ by
    dsimp only [F₀]; rw [integral_fullAngleMeasure]
  simp_rw [hF₀_eq] at hlim_full
  rw [← fourier2D_polar_inversion_schwartz f x] at hlim_full
  exact hlim_full

/-- Full-circle convergence (`\label{Inv-R-F-1}` specialized to $\mu = \mathrm{fullAngleMeasure}$):
for every $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$ and $x \in \mathbb{R}^2$,
$\lim_{\varepsilon \to 0^+} F_\varepsilon(x) = F_S(x)$. -/
theorem tendsto_radonInvReg_fullAngleMeasure
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun ε : ℝ ↦ radonInvReg f fullAngleMeasure ε x) (𝓝[>] 0)
      (𝓝 (radonInvSymm f fullAngleMeasure x)) := by
  have h := tendsto_radonInvReg f fullAngleMeasure x
  rwa [radonInvAntiSymm_fullAngleMeasure f x, add_zero] at h

/-- Exact full-circle Radon inversion (`\label{Inv-F-t-2-4-S2}` on $[0, 2\pi)$): for every
$f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$ and $x \in \mathbb{R}^2$,
$F_S(x) = f(x)$. -/
theorem radonInvSymm_fullAngleMeasure
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x : EuclideanSpace ℝ (Fin 2)) :
    radonInvSymm f fullAngleMeasure x = f x :=
  tendsto_nhds_unique (tendsto_radonInvReg_fullAngleMeasure f x) (tendsto_radonInvReg_to_self f x)

end FullCircleInversion

section RealImaginaryDecomposition

private lemma re_hadamardFpInvSq_of_contDiff {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g)
    (hint : Integrable g volume) :
    (hadamardFpInvSq g).re = (hadamardFpInvSq (fun η : ℝ ↦ ((g η).re : ℂ))).re := by
  have hg_re : ContDiff ℝ 2 (fun η : ℝ ↦ ((g η).re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hg)
  have hint_re : Integrable (fun η : ℝ ↦ ((g η).re : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (Complex.reCLM.integrable_comp hint)
  rw [hadamardFpInvSq_eq_integral_Ioi hg hint, hadamardFpInvSq_eq_integral_Ioi hg_re hint_re]
  have hint_Ioi : IntegrableOn (fun η : ℝ ↦ (g η + g (-η) - 2 * g 0) / ((η : ℂ) ^ 2))
      (Set.Ioi 0) volume :=
    integrableOn_Ioi_symm_diff_div_sq hg hint
  have hint_re_Ioi : IntegrableOn
      (fun η : ℝ ↦ (((g η).re : ℂ) + ((g (-η)).re : ℂ) - 2 * ((g 0).re : ℂ)) / ((η : ℂ) ^ 2))
      (Set.Ioi 0) volume :=
    integrableOn_Ioi_symm_diff_div_sq hg_re hint_re
  have hmap : ∀ z : ℂ, z.re = Complex.reCLM z := fun _ ↦ rfl
  rw [hmap, hmap, ← Complex.reCLM.integral_comp_comm hint_Ioi,
    ← Complex.reCLM.integral_comp_comm hint_re_Ioi]
  congr 1 with η
  simp only [Complex.reCLM_apply]
  have hreal : ((η : ℂ) ^ 2) = (((η ^ 2 : ℝ)) : ℂ) := by push_cast; rfl
  have hnum : g η + g (-η) - 2 * g 0 =
      ((((g η).re + (g (-η)).re - 2 * (g 0).re : ℝ)) : ℂ) +
        Complex.I * ((((g η).im + (g (-η)).im - 2 * (g 0).im : ℝ)) : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im (g η), ← Complex.re_add_im (g (-η)),
      ← Complex.re_add_im (g 0)]
    push_cast; ring
  have hnum_re : ((g η).re : ℂ) + ((g (-η)).re : ℂ) - 2 * ((g 0).re : ℂ) =
      ((((g η).re + (g (-η)).re - 2 * (g 0).re : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hreal, hnum, hnum_re, Complex.div_ofReal_re, Complex.div_ofReal_re]
  simp

private lemma im_hadamardFpInvSq_of_contDiff {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g)
    (hint : Integrable g volume) :
    (hadamardFpInvSq g).im = (hadamardFpInvSq (fun η : ℝ ↦ ((g η).im : ℂ))).re := by
  have hg_im : ContDiff ℝ 2 (fun η : ℝ ↦ ((g η).im : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp hg)
  have hint_im : Integrable (fun η : ℝ ↦ ((g η).im : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (Complex.imCLM.integrable_comp hint)
  rw [hadamardFpInvSq_eq_integral_Ioi hg hint, hadamardFpInvSq_eq_integral_Ioi hg_im hint_im]
  have hint_Ioi : IntegrableOn (fun η : ℝ ↦ (g η + g (-η) - 2 * g 0) / ((η : ℂ) ^ 2))
      (Set.Ioi 0) volume :=
    integrableOn_Ioi_symm_diff_div_sq hg hint
  have hint_im_Ioi : IntegrableOn
      (fun η : ℝ ↦ (((g η).im : ℂ) + ((g (-η)).im : ℂ) - 2 * ((g 0).im : ℂ)) / ((η : ℂ) ^ 2))
      (Set.Ioi 0) volume :=
    integrableOn_Ioi_symm_diff_div_sq hg_im hint_im
  have hmap_im : ∀ z : ℂ, z.im = Complex.imCLM z := fun _ ↦ rfl
  have hmap_re : ∀ z : ℂ, z.re = Complex.reCLM z := fun _ ↦ rfl
  rw [hmap_im, hmap_re, ← Complex.imCLM.integral_comp_comm hint_Ioi,
    ← Complex.reCLM.integral_comp_comm hint_im_Ioi]
  congr 1 with η
  simp only [Complex.imCLM_apply, Complex.reCLM_apply]
  have hreal : ((η : ℂ) ^ 2) = (((η ^ 2 : ℝ)) : ℂ) := by push_cast; rfl
  have hnum : g η + g (-η) - 2 * g 0 =
      ((((g η).re + (g (-η)).re - 2 * (g 0).re : ℝ)) : ℂ) +
        Complex.I * ((((g η).im + (g (-η)).im - 2 * (g 0).im : ℝ)) : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im (g η), ← Complex.re_add_im (g (-η)),
      ← Complex.re_add_im (g 0)]
    push_cast; ring
  have hnum_im : ((g η).im : ℂ) + ((g (-η)).im : ℂ) - 2 * ((g 0).im : ℂ) =
      ((((g η).im + (g (-η)).im - 2 * (g 0).im : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hreal, hnum, hnum_im, Complex.div_ofReal_im, Complex.div_ofReal_re]
  simp

private lemma integrable_hadamardFpInvSq_radon
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable
      (fun φ : ℝ ↦
        hadamardFpInvSq (fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ)) μ := by
  obtain ⟨Bfp, _, hBfp⟩ := exists_uniform_hadamardFpInvSq_radon_bound f
  exact (integrable_const Bfp).mono' (aestronglyMeasurable_hadamardFpInvSq_radon f x μ)
    (Eventually.of_forall fun φ ↦ hBfp φ ⟪radonDir φ, x⟫_ℝ)

/-- Real part of `radonInvSymm` (lines 617–619 of `arXiv:2506.18911v3`):
$\mathrm{Re} F_S(x)$ is determined solely by $\mathrm{Re} \mathcal{R}[f]$. -/
theorem re_radonInvSymm_eq
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin 2)) :
    (radonInvSymm f μ x).re =
      -((2 * Real.pi) ^ 2)⁻¹ *
        ∫ φ : ℝ,
          (hadamardFpInvSq
            (fun η : ℝ ↦ ((radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ).re : ℂ))).re ∂μ := by
  rw [radonInvSymm_def]
  have hpref : -((2 * (Real.pi : ℂ)) ^ 2)⁻¹ = (((-((2 * Real.pi) ^ 2)⁻¹ : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hpref, Complex.re_ofReal_mul]
  congr 1
  have hmap : ∀ z : ℂ, z.re = Complex.reCLM z := fun _ ↦ rfl
  rw [hmap, ← Complex.reCLM.integral_comp_comm (integrable_hadamardFpInvSq_radon f μ x)]
  refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
  let s : 𝓢(ℝ, ℂ) := shiftedRadonSlice f φ ⟪radonDir φ, x⟫_ℝ
  have hs_pt : ∀ η : ℝ, s η = radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ :=
    shiftedRadonSlice_apply f φ ⟪radonDir φ, x⟫_ℝ
  change (hadamardFpInvSq (fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ)).re = _
  simp_rw [← hs_pt]
  exact re_hadamardFpInvSq_of_contDiff (s.smooth 2) s.integrable

/-- Imaginary part of `radonInvSymm` (lines 617–619 of `arXiv:2506.18911v3`):
$\mathrm{Im} F_S(x)$ is determined solely by $\mathrm{Im} \mathcal{R}[f]$. -/
theorem im_radonInvSymm_eq
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin 2)) :
    (radonInvSymm f μ x).im =
      -((2 * Real.pi) ^ 2)⁻¹ *
        ∫ φ : ℝ,
          (hadamardFpInvSq
            (fun η : ℝ ↦ ((radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ).im : ℂ))).re ∂μ := by
  rw [radonInvSymm_def]
  have hpref : -((2 * (Real.pi : ℂ)) ^ 2)⁻¹ = (((-((2 * Real.pi) ^ 2)⁻¹ : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hpref, Complex.im_ofReal_mul]
  congr 1
  have hmap : ∀ z : ℂ, z.im = Complex.imCLM z := fun _ ↦ rfl
  rw [hmap, ← Complex.imCLM.integral_comp_comm (integrable_hadamardFpInvSq_radon f μ x)]
  refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
  let s : 𝓢(ℝ, ℂ) := shiftedRadonSlice f φ ⟪radonDir φ, x⟫_ℝ
  have hs_pt : ∀ η : ℝ, s η = radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ :=
    shiftedRadonSlice_apply f φ ⟪radonDir φ, x⟫_ℝ
  change (hadamardFpInvSq (fun η : ℝ ↦ radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ)).im = _
  simp_rw [← hs_pt]
  exact im_hadamardFpInvSq_of_contDiff (s.smooth 2) s.integrable

private lemma deriv_complex_re_eq {g : ℝ → ℂ} (hg : Differentiable ℝ g) (t : ℝ) :
    deriv (fun s : ℝ ↦ (g s).re) t = (deriv g t).re := by
  change deriv (Complex.reCLM ∘ g) t = (deriv g t).re
  simpa using ((Complex.reCLM.hasFDerivAt.comp t (hg t).hasDerivAt.hasFDerivAt).hasDerivAt).deriv

private lemma deriv_complex_im_eq {g : ℝ → ℂ} (hg : Differentiable ℝ g) (t : ℝ) :
    deriv (fun s : ℝ ↦ (g s).im) t = (deriv g t).im := by
  change deriv (Complex.imCLM ∘ g) t = (deriv g t).im
  simpa using ((Complex.imCLM.hasFDerivAt.comp t (hg t).hasDerivAt.hasFDerivAt).hasDerivAt).deriv

/-- Real part of `radonInvAntiSymm` (lines 617–619 of `arXiv:2506.18911v3`):
$\mathrm{Re} F_A(x)$ depends solely on $\partial_\tau \mathrm{Im} \mathcal{R}[f]$. -/
theorem re_radonInvAntiSymm_eq
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin 2)) :
    (radonInvAntiSymm f μ x).re =
      Real.pi * ((2 * Real.pi) ^ 2)⁻¹ *
        ∫ φ : ℝ, deriv (fun t : ℝ ↦ (radonTransform2D f t φ).im) ⟪radonDir φ, x⟫_ℝ ∂μ := by
  rw [radonInvAntiSymm_def]
  have hpref : -Complex.I * (Real.pi : ℂ) * ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ =
      Complex.I * (((-Real.pi * ((2 * Real.pi) ^ 2)⁻¹ : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hpref, mul_assoc, Complex.I_mul_re, Complex.im_ofReal_mul]
  have hint : Integrable
      (fun φ : ℝ ↦ deriv (fun t : ℝ ↦ radonTransform2D f t φ) ⟪radonDir φ, x⟫_ℝ) μ := by
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_uniform_deriv_radonTransform2D_div_one_add_sq_bound f
    exact (integrable_const C₁).mono'
      (continuous_deriv_radon_along_dir f x).aestronglyMeasurable
      (Eventually.of_forall fun φ ↦
        (hC₁ φ _).trans (div_le_self hC₁_nn (by linarith [sq_nonneg ⟪radonDir φ, x⟫_ℝ])))
  have hmap : ∀ z : ℂ, z.im = Complex.imCLM z := fun _ ↦ rfl
  rw [hmap, ← Complex.imCLM.integral_comp_comm hint]
  simp only [Complex.imCLM_apply]
  have hneg : -(-Real.pi * ((2 * Real.pi) ^ 2)⁻¹ *
      ∫ φ : ℝ, (deriv (fun t : ℝ ↦ radonTransform2D f t φ) ⟪radonDir φ, x⟫_ℝ).im ∂μ) =
      Real.pi * ((2 * Real.pi) ^ 2)⁻¹ *
        ∫ φ : ℝ, (deriv (fun t : ℝ ↦ radonTransform2D f t φ) ⟪radonDir φ, x⟫_ℝ).im ∂μ := by
    ring
  rw [hneg]
  exact congrArg (Real.pi * ((2 * Real.pi) ^ 2)⁻¹ * ·)
    (integral_congr_ae (ae_of_all μ fun φ ↦ by
      have hg : Differentiable ℝ (fun t : ℝ ↦ radonTransform2D f t φ) :=
        (contDiff_radonTransform2D_slice f φ).differentiable (by simp)
      exact (deriv_complex_im_eq hg ⟪radonDir φ, x⟫_ℝ).symm))

/-- Imaginary part of `radonInvAntiSymm` (lines 617–619 of `arXiv:2506.18911v3`):
$\mathrm{Im} F_A(x)$ depends solely on $\partial_\tau \mathrm{Re} \mathcal{R}[f]$. -/
theorem im_radonInvAntiSymm_eq
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin 2)) :
    (radonInvAntiSymm f μ x).im =
      -Real.pi * ((2 * Real.pi) ^ 2)⁻¹ *
        ∫ φ : ℝ, deriv (fun t : ℝ ↦ (radonTransform2D f t φ).re) ⟪radonDir φ, x⟫_ℝ ∂μ := by
  rw [radonInvAntiSymm_def]
  have hpref : -Complex.I * (Real.pi : ℂ) * ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ =
      Complex.I * (((-Real.pi * ((2 * Real.pi) ^ 2)⁻¹ : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hpref, mul_assoc, Complex.I_mul_im, Complex.re_ofReal_mul]
  have hint : Integrable
      (fun φ : ℝ ↦ deriv (fun t : ℝ ↦ radonTransform2D f t φ) ⟪radonDir φ, x⟫_ℝ) μ := by
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_uniform_deriv_radonTransform2D_div_one_add_sq_bound f
    exact (integrable_const C₁).mono'
      (continuous_deriv_radon_along_dir f x).aestronglyMeasurable
      (Eventually.of_forall fun φ ↦
        (hC₁ φ _).trans (div_le_self hC₁_nn (by linarith [sq_nonneg ⟪radonDir φ, x⟫_ℝ])))
  have hmap : ∀ z : ℂ, z.re = Complex.reCLM z := fun _ ↦ rfl
  rw [hmap, ← Complex.reCLM.integral_comp_comm hint]
  simp only [Complex.reCLM_apply]
  congr 1
  refine integral_congr_ae (ae_of_all μ fun φ ↦ ?_)
  dsimp only
  have hg : Differentiable ℝ (fun t : ℝ ↦ radonTransform2D f t φ) :=
    (contDiff_radonTransform2D_slice f φ).differentiable (by simp)
  rw [deriv_complex_re_eq hg]

/-- Real-Radon specialization: when $\mathrm{Im} \mathcal{R}[f] = 0$ identically, $F_S(x)$
is purely real (`(radonInvSymm f μ x).im = 0`) and $F_A(x)$ is purely imaginary
(`(radonInvAntiSymm f μ x).re = 0`). -/
theorem im_radonInvSymm_and_re_radonInvAntiSymm_of_im_eq_zero
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hf_im : ∀ τ φ : ℝ, (radonTransform2D f τ φ).im = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (radonInvSymm f μ x).im = 0 ∧ (radonInvAntiSymm f μ x).re = 0 := by
  refine ⟨?_, ?_⟩
  · rw [im_radonInvSymm_eq]
    have hzero : ∀ φ : ℝ,
        hadamardFpInvSq (fun η : ℝ ↦ ((radonTransform2D f (η + ⟪radonDir φ, x⟫_ℝ) φ).im : ℂ)) =
          0 := fun φ ↦ by
      simp_rw [hf_im, Complex.ofReal_zero]
      have h := (hasHadamardFpInvSq_of_contDiff (ψ := fun _ : ℝ ↦ (0 : ℂ)) contDiff_const
        (integrable_zero ℝ ℂ volume)).hadamardFpInvSq_eq
      simp only [add_zero, sub_self, mul_zero, zero_div, integral_zero] at h
      exact h
    simp [hzero]
  · rw [re_radonInvAntiSymm_eq]
    simp_rw [hf_im]
    simp

end RealImaginaryDecomposition

section RestrictedAngleNonvanishing

private lemma radonTransform2D_gaussian_one (τ φ : ℝ) :
    radonTransform2D (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2))
      (b := (1 : ℂ)) (by simp)) τ φ =
      ((Real.sqrt Real.pi * Real.exp (-τ ^ 2) : ℝ) : ℂ) := by
  rw [radonTransform2D_eq_integral_coord]
  have heq : (fun s : ℝ ↦
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (1 : ℂ)) (by simp))
        (radonCoordLinearEquiv φ (τ, s))) =
      fun s : ℝ ↦ Complex.ofRealCLM (Real.exp (-τ ^ 2) * Real.exp (-s ^ 2)) := by
    ext s
    rw [SchwartzMap.gaussian_apply, ← Complex.ofReal_pow, norm_radonCoordLinearEquiv_sq,
      Complex.ofRealCLM_apply]
    push_cast
    rw [← Complex.exp_add]
    congr 1; ring
  have hint : Integrable (fun s : ℝ ↦ Real.exp (-τ ^ 2) * Real.exp (-s ^ 2)) volume := by
    simpa [neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq zero_lt_one).const_mul (Real.exp (-τ ^ 2))
  have hg1 : (∫ a : ℝ, Real.exp (-a ^ 2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian 1
  rw [heq, Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply,
    integral_const_mul, hg1]
  push_cast
  simp [mul_comm]

/-- Non-triviality of `radonInvAntiSymm` on restricted angular ranges: for the canonical 2D
Gaussian $f(\vec{\mathbf{x}}) = e^{-\|\vec{\mathbf{x}}\|^2}$, the antisymmetric boundary term
$F_A(1, 0)$ over $\varphi \in [0, \pi/2]$ is strictly non-zero. -/
theorem exists_restrictedAngle_radonInvAntiSymm_ne_zero :
    ∃ (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      a < b ∧ radonInvAntiSymm f (restrictedAngleMeasure a b) x ≠ 0 := by
  let f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (1 : ℂ)) (by simp)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨f, 0, Real.pi / 2, x, Real.pi_div_two_pos, ?_⟩
  rw [radonInvAntiSymm_def, restrictedAngleMeasure_def,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
  have hderiv_gauss : ∀ φ τ : ℝ,
      deriv (fun t : ℝ ↦ radonTransform2D f t φ) τ =
        (((-2 * τ * Real.sqrt Real.pi * Real.exp (-τ ^ 2) : ℝ)) : ℂ) := fun φ τ ↦ by
    have hfun : (fun t : ℝ ↦ radonTransform2D f t φ) =
        Complex.ofRealCLM ∘ fun t : ℝ ↦ Real.sqrt Real.pi * Real.exp (-t ^ 2) :=
      funext fun t ↦ radonTransform2D_gaussian_one t φ
    rw [hfun]
    have hd_r : HasDerivAt (fun t : ℝ ↦ Real.sqrt Real.pi * Real.exp (-t ^ 2))
        (Real.sqrt Real.pi * (Real.exp (-τ ^ 2) * (-2 * τ))) τ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * τ) τ := by
        convert (hasDerivAt_pow 2 τ).neg using 1; ring
      exact ((Real.hasDerivAt_exp (-τ ^ 2)).comp τ h1).const_mul (Real.sqrt Real.pi)
    have hval : Real.sqrt Real.pi * (Real.exp (-τ ^ 2) * (-2 * τ)) =
        -2 * τ * Real.sqrt Real.pi * Real.exp (-τ ^ 2) := by ring
    rw [hval] at hd_r
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp τ hd_r.hasFDerivAt).hasDerivAt.deriv
  have hinner : ∀ φ : ℝ, ⟪radonDir φ, x⟫_ℝ = Real.cos φ := fun φ ↦ by
    simp [x, PiLp.inner_apply, Fin.sum_univ_two]
  simp_rw [hderiv_gauss, hinner]
  have hint_pos :
      0 < ∫ φ in (0 : ℝ)..(Real.pi / 2),
        2 * Real.cos φ * Real.sqrt Real.pi * Real.exp (-Real.cos φ ^ 2) := by
    have hc : Continuous fun φ : ℝ ↦
        2 * Real.cos φ * Real.sqrt Real.pi * Real.exp (-Real.cos φ ^ 2) := by fun_prop
    refine intervalIntegral.integral_pos Real.pi_div_two_pos hc.continuousOn
      (fun φ hφ ↦ ?_) ⟨0, ⟨le_rfl, Real.pi_div_two_pos.le⟩, ?_⟩
    · have hcos : 0 ≤ Real.cos φ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
      positivity
    · simp only [Real.cos_zero, mul_one, one_pow]
      positivity
  have hint_neg :
      (∫ φ in (0 : ℝ)..(Real.pi / 2),
        -2 * Real.cos φ * Real.sqrt Real.pi * Real.exp (-Real.cos φ ^ 2)) < 0 := by
    have heq : (fun φ : ℝ ↦ -2 * Real.cos φ * Real.sqrt Real.pi * Real.exp (-Real.cos φ ^ 2)) =
        fun φ : ℝ ↦ -(2 * Real.cos φ * Real.sqrt Real.pi * Real.exp (-Real.cos φ ^ 2)) :=
      funext fun φ ↦ by ring
    rw [heq, intervalIntegral.integral_neg]
    linarith
  have hint_c :
      (∫ φ in (0 : ℝ)..(Real.pi / 2),
        (((-2 * Real.cos φ * Real.sqrt Real.pi * Real.exp (-Real.cos φ ^ 2) : ℝ)) : ℂ)) =
        (((∫ φ in (0 : ℝ)..(Real.pi / 2),
          -2 * Real.cos φ * Real.sqrt Real.pi * Real.exp (-Real.cos φ ^ 2)) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
      intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
    have hc : Continuous fun φ : ℝ ↦
        -2 * Real.cos φ * Real.sqrt Real.pi * Real.exp (-Real.cos φ ^ 2) := by fun_prop
    exact Complex.ofRealCLM.integral_comp_comm (hc.intervalIntegrable 0 (Real.pi / 2)).1
  rw [hint_c]
  intro hzero
  have him := congrArg Complex.im hzero
  have hpref : -Complex.I * (Real.pi : ℂ) * ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ =
      Complex.I * (((-Real.pi * ((2 * Real.pi) ^ 2)⁻¹ : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hpref, mul_assoc, Complex.I_mul_im, Complex.re_ofReal_mul, Complex.ofReal_re] at him
  simp only [Complex.zero_im, mul_eq_zero, neg_eq_zero, inv_eq_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, false_or, or_self] at him
  rcases him with hpi | hint0
  · exact Real.pi_ne_zero hpi
  · linarith

end RestrictedAngleNonvanishing

end

end Papers.arxiv_2506_18911

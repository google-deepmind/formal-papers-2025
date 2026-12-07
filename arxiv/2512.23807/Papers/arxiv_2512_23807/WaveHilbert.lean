module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Zank, "A note on the space-time
variational formulation for the wave equation with source term in $L^2(Q)$", arXiv:2512.23807
(arXiv:2512.23807v2), https://arxiv.org/abs/2512.23807. Original paper copyright (c) 2026 Marco
Zank, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2512_23807.WaveSpaces

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Anisotropic Hilbert Spaces $H^{1,1}_{0;0,}(Q)$, $H^{1,1}_{0;,0}(Q)$ and Bilinear Form $a_{H^1}$

This module constructs the anisotropic space-time Hilbert spaces $H^{1,1}_{0;0,}(Q)$ and
$H^{1,1}_{0;,0}(Q)$ together with the continuous bilinear form $a_{H^1}$ of Marco Zank
(`arXiv:2512.23807v2`, Sections 1–2):

1. **Closedness & Hilbert structures on $H^{1,1}_{0;0,}(Q)$ and $H^{1,1}_{0;,0}(Q)$**: proves
   closedness of `h11InitZeroSubmodule` and `h11TermZeroSubmodule` in $H^1(Q)$ and equips
   `H11InitZero` and `H11TermZero` with the exact Hilbertian norm
   $\|w\|_{H^{1,1}} = \sqrt{\|\partial_t w\|_{L^2(Q)}^2 + \|\nabla_x w\|_{L^2(Q)^d}^2}$.
2. **Standard $H^1$ variational formulation (`zank:einf:aH1`, `zank:einf:VFH1`)**: defines
   $a_{H^1}(v, w) = \int_Q (-\partial_t v\,\partial_t w + \nabla_x v\cdot\nabla_x w)\,dx\,dt$ as a
   bounded bilinear operator `aH1Bilin` and defines `IsWaveH1Solution`.

## Main declarations

* `Papers.«arxiv-2512.23807».isClosed_hasZeroInitTrace`,
  `Papers.«arxiv-2512.23807».isClosed_hasZeroTermTrace`,
  `Papers.«arxiv-2512.23807».isClosed_hasZeroLateralTrace`: closedness of trace conditions in
  $H^1(Q)$.
* `Papers.«arxiv-2512.23807».H11InitZero`: Hilbert space $H^{1,1}_{0;0,}(Q)$.
* `Papers.«arxiv-2512.23807».H11TermZero`: Hilbert space $H^{1,1}_{0;,0}(Q)$.
* `Papers.«arxiv-2512.23807».aH1`, `Papers.«arxiv-2512.23807».aH1Bilin`,
  `Papers.«arxiv-2512.23807».IsWaveH1Solution`: bilinear form and variational problem
  `zank:einf:VFH1`.

## Source correspondence

Corresponds to `zank.tex` (`arXiv:2512.23807v2`):
* Section 1 (`zank:einf:aH1`, `zank:einf:VFH1`, lines 56–74)
* Section 2 (`zank:sec:FS`, lines 108–117)

-/

public section

noncomputable section

namespace Papers.arxiv_2512_23807

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Interval Topology

section AnisotropicHilbert

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

private lemma norm_cylVal_le_h1 (u : H1Cylinder Omega T) : ‖cylVal u‖ ≤ ‖u‖ := by
  have hsq : ‖cylVal u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_h1Cylinder_eq]
    linarith [sq_nonneg ‖cylGradX u‖, sq_nonneg ‖cylDt u‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private lemma norm_cylGradX_le_h1 (u : H1Cylinder Omega T) : ‖cylGradX u‖ ≤ ‖u‖ := by
  have hsq : ‖cylGradX u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_h1Cylinder_eq]
    linarith [sq_nonneg ‖cylVal u‖, sq_nonneg ‖cylDt u‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private lemma norm_cylDt_le_h1 (u : H1Cylinder Omega T) : ‖cylDt u‖ ≤ ‖u‖ := by
  have hsq : ‖cylDt u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_h1Cylinder_eq]
    linarith [sq_nonneg ‖cylVal u‖, sq_nonneg ‖cylGradX u‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private lemma abs_integral_cyl_mul_test_le
    (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) (ζ : ℝ → ℝ) (hζ : Continuous ζ) :
    |∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        f p * ζ (cylTimePart p) * ψ (cylSpacePart p)| ≤
      ‖ψ‖ * (sSup ((fun t ↦ ‖ζ t‖) '' Icc (min 0 T) (max 0 T)) *
        (max T 0) ^ ((1 : ℝ) / 2)) * ‖f‖ := by
  let μT := volume.restrict (Ioo 0 T)
  let M : ℝ := sSup ((fun t ↦ ‖ζ t‖) '' Icc (min 0 T) (max 0 T))
  have hM_nn : 0 ≤ M := by
    have h0 : (0 : ℝ) ∈ Icc (min 0 T) (max 0 T) := ⟨min_le_left 0 T, le_max_left 0 T⟩
    exact (norm_nonneg (ζ 0)).trans
      (le_csSup (isCompact_Icc.bddAbove_image hζ.norm.continuousOn) (mem_image_of_mem _ h0))
  have hζ_mem : MemLp ζ 2 μT := by
    have hcont : AEStronglyMeasurable ζ μT := hζ.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hcont]
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M ^ 2)).mono'
      (hcont.norm.pow 2) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
    have htIcc : t ∈ Icc (min 0 T) (max 0 T) :=
      ⟨(min_le_left 0 T).trans ht.1.le, ht.2.le.trans (le_max_right 0 T)⟩
    have hle : ‖ζ t‖ ≤ M :=
      le_csSup (isCompact_Icc.bddAbove_image hζ.norm.continuousOn) (mem_image_of_mem _ htIcc)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hc_mem := (memLp_cylTimeCoeff_and_sq_le f ψ).1
  let cL2 : Lp ℝ 2 μT := hc_mem.toLp (cylTimeCoeff f ψ)
  let zL2 : Lp ℝ 2 μT := hζ_mem.toLp ζ
  have hint_eq : ∫ p in (spaceTimeCylinder Omega T : Set _),
      f p * ζ (cylTimePart p) * ψ (cylSpacePart p) = ⟪cL2, zL2⟫_ℝ := by
    rw [integral_cyl_mul_time_spatial f ψ hζ]
    change _ = ∫ t in Ioo 0 T, ⟪cL2 t, zL2 t⟫_ℝ
    refine integral_congr_ae ?_
    filter_upwards [hc_mem.coeFn_toLp, hζ_mem.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hc_norm : ‖cL2‖ ≤ ‖ψ‖ * ‖f‖ := by
    have hsq : ‖cL2‖ ^ 2 ≤ (‖ψ‖ * ‖f‖) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have hcongr : ∫ t in Ioo 0 T, ‖cL2 t‖ ^ 2 = ∫ t in Ioo 0 T, (cylTimeCoeff f ψ t) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hc_mem.coeFn_toLp] with t ht
        rw [ht, Real.norm_eq_abs, sq_abs]
      rw [hcongr]
      calc ∫ t in Ioo 0 T, (cylTimeCoeff f ψ t) ^ 2
          ≤ ‖ψ‖ ^ 2 * ‖f‖ ^ 2 := (memLp_cylTimeCoeff_and_sq_le f ψ).2
        _ = (‖ψ‖ * ‖f‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg cL2) (by positivity)).1 hsq
  have hz_norm : ‖zL2‖ ≤ M * (max T 0) ^ ((1 : ℝ) / 2) := by
    have hsq : ‖zL2‖ ^ 2 ≤ (M * (max T 0) ^ ((1 : ℝ) / 2)) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have hint_ζsq : Integrable (fun t ↦ ‖ζ t‖ ^ 2) μT := hζ_mem.norm.integrable_sq
      have hzL2_sq : Integrable (fun t ↦ ‖zL2 t‖ ^ 2) μT :=
        hint_ζsq.congr (by filter_upwards [hζ_mem.coeFn_toLp] with t ht; rw [ht])
      have hcongr : ∫ t in Ioo 0 T, ‖zL2 t‖ ^ 2 ≤ ∫ _ in Ioo 0 T, M ^ 2 := by
        refine integral_mono_ae hzL2_sq (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
        filter_upwards [hζ_mem.coeFn_toLp,
          (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ht)]
          with t ht1 ht2
        rw [ht1]
        have htIcc : t ∈ Icc (min 0 T) (max 0 T) :=
          ⟨(min_le_left 0 T).trans ht2.1.le, ht2.2.le.trans (le_max_right 0 T)⟩
        have hle : ‖ζ t‖ ≤ M :=
          le_csSup (isCompact_Icc.bddAbove_image hζ.norm.continuousOn) (mem_image_of_mem _ htIcc)
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hvol : ∫ _ in Ioo 0 T, M ^ 2 = M ^ 2 * max T 0 := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, smul_eq_mul, mul_comm]
        rcases le_total T 0 with hT0 | hT0
        · rw [ENNReal.ofReal_of_nonpos hT0, ENNReal.toReal_zero, max_eq_right hT0, mul_zero]
        · rw [ENNReal.toReal_ofReal hT0, max_eq_left hT0]
      rw [hvol] at hcongr
      calc ∫ t in Ioo 0 T, ‖zL2 t‖ ^ 2 ≤ M ^ 2 * max T 0 := hcongr
        _ = M ^ 2 * ((max T 0) ^ ((1 : ℝ) / 2)) ^ 2 := by
            rw [← Real.rpow_natCast ((max T 0) ^ ((1 : ℝ) / 2)) 2,
              ← Real.rpow_mul (le_max_right T 0)]
            norm_num
        _ = (M * (max T 0) ^ ((1 : ℝ) / 2)) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg zL2)
      (mul_nonneg hM_nn (Real.rpow_nonneg (le_max_right T 0) _))).1 hsq
  rw [hint_eq]
  calc |⟪cL2, zL2⟫_ℝ| ≤ ‖cL2‖ * ‖zL2‖ := abs_real_inner_le_norm cL2 zL2
    _ ≤ (‖ψ‖ * ‖f‖) * (M * (max T 0) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul hc_norm hz_norm (norm_nonneg zL2) (mul_nonneg (norm_nonneg ψ) (norm_nonneg f))
    _ = ‖ψ‖ * (M * (max T 0) ^ ((1 : ℝ) / 2)) * ‖f‖ := by ring

private lemma continuous_cylTraceFunctional
    (ψ : L2Spatial Omega) (ζ₁ ζ₂ : ℝ → ℝ) (hζ₁ : Continuous ζ₁) (hζ₂ : Continuous ζ₂) :
    Continuous fun u : H1Cylinder Omega T ↦
      ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        (cylVal u p * ζ₁ (cylTimePart p) * ψ (cylSpacePart p) +
          cylDt u p * ζ₂ (cylTimePart p) * ψ (cylSpacePart p)) := by
  let μ := volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let L : H1Cylinder Omega T →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∫ p in (spaceTimeCylinder Omega T : Set _),
        (cylVal u p * ζ₁ (cylTimePart p) * ψ (cylSpacePart p) +
          cylDt u p * ζ₂ (cylTimePart p) * ψ (cylSpacePart p))
      map_add' := fun u v ↦ by
        have hi_u := (integrableOn_cyl_mul_test (cylVal u) ψ ζ₁ hζ₁).add
          (integrableOn_cyl_mul_test (cylDt u) ψ ζ₂ hζ₂)
        have hi_v := (integrableOn_cyl_mul_test (cylVal v) ψ ζ₁ hζ₁).add
          (integrableOn_cyl_mul_test (cylDt v) ψ ζ₂ hζ₂)
        have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
            cylVal (u + v) p * ζ₁ (cylTimePart p) * ψ (cylSpacePart p) +
              cylDt (u + v) p * ζ₂ (cylTimePart p) * ψ (cylSpacePart p)) =ᵐ[μ]
            fun p ↦ (cylVal u p * ζ₁ (cylTimePart p) * ψ (cylSpacePart p) +
              cylDt u p * ζ₂ (cylTimePart p) * ψ (cylSpacePart p)) +
              (cylVal v p * ζ₁ (cylTimePart p) * ψ (cylSpacePart p) +
                cylDt v p * ζ₂ (cylTimePart p) * ψ (cylSpacePart p)) := by
          rw [cylVal_add, cylDt_add]
          filter_upwards [Lp.coeFn_add (cylVal u) (cylVal v),
            Lp.coeFn_add (cylDt u) (cylDt v)] with p hp1 hp2
          simp only [Pi.add_apply, hp1, hp2]
          ring
        rw [integral_congr_ae hae]
        have hadd := integral_add hi_u hi_v
        simp only [Pi.add_apply] at hadd
        exact hadd
      map_smul' := fun c u ↦ by
        have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
            cylVal (c • u) p * ζ₁ (cylTimePart p) * ψ (cylSpacePart p) +
              cylDt (c • u) p * ζ₂ (cylTimePart p) * ψ (cylSpacePart p)) =ᵐ[μ]
            fun p ↦ c * (cylVal u p * ζ₁ (cylTimePart p) * ψ (cylSpacePart p) +
              cylDt u p * ζ₂ (cylTimePart p) * ψ (cylSpacePart p)) := by
          rw [cylVal_smul, cylDt_smul]
          filter_upwards [Lp.coeFn_smul c (cylVal u),
            Lp.coeFn_smul c (cylDt u)] with p hp1 hp2
          simp only [Pi.smul_apply, smul_eq_mul, hp1, hp2]
          ring
        rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  let K₁ : ℝ := ‖ψ‖ * (sSup ((fun t ↦ ‖ζ₁ t‖) '' Icc (min 0 T) (max 0 T)) *
    (max T 0) ^ ((1 : ℝ) / 2))
  let K₂ : ℝ := ‖ψ‖ * (sSup ((fun t ↦ ‖ζ₂ t‖) '' Icc (min 0 T) (max 0 T)) *
    (max T 0) ^ ((1 : ℝ) / 2))
  refine (L.mkContinuous (K₁ + K₂) fun u ↦ ?_).continuous
  change |∫ p in (spaceTimeCylinder Omega T : Set _),
    (cylVal u p * ζ₁ (cylTimePart p) * ψ (cylSpacePart p) +
      cylDt u p * ζ₂ (cylTimePart p) * ψ (cylSpacePart p))| ≤ (K₁ + K₂) * ‖u‖
  rw [integral_add (integrableOn_cyl_mul_test (cylVal u) ψ ζ₁ hζ₁)
    (integrableOn_cyl_mul_test (cylDt u) ψ ζ₂ hζ₂)]
  have hK₁_nn : 0 ≤ K₁ := by
    have h0 : (0 : ℝ) ∈ Icc (min 0 T) (max 0 T) := ⟨min_le_left 0 T, le_max_left 0 T⟩
    have hM : 0 ≤ sSup ((fun t ↦ ‖ζ₁ t‖) '' Icc (min 0 T) (max 0 T)) :=
      (norm_nonneg (ζ₁ 0)).trans
        (le_csSup (isCompact_Icc.bddAbove_image hζ₁.norm.continuousOn) (mem_image_of_mem _ h0))
    exact mul_nonneg (norm_nonneg _) (mul_nonneg hM (Real.rpow_nonneg (le_max_right T 0) _))
  have hK₂_nn : 0 ≤ K₂ := by
    have h0 : (0 : ℝ) ∈ Icc (min 0 T) (max 0 T) := ⟨min_le_left 0 T, le_max_left 0 T⟩
    have hM : 0 ≤ sSup ((fun t ↦ ‖ζ₂ t‖) '' Icc (min 0 T) (max 0 T)) :=
      (norm_nonneg (ζ₂ 0)).trans
        (le_csSup (isCompact_Icc.bddAbove_image hζ₂.norm.continuousOn) (mem_image_of_mem _ h0))
    exact mul_nonneg (norm_nonneg _) (mul_nonneg hM (Real.rpow_nonneg (le_max_right T 0) _))
  calc |(∫ p in (spaceTimeCylinder Omega T : Set _),
        cylVal u p * ζ₁ (cylTimePart p) * ψ (cylSpacePart p)) +
      ∫ p in (spaceTimeCylinder Omega T : Set _),
        cylDt u p * ζ₂ (cylTimePart p) * ψ (cylSpacePart p)|
      ≤ |∫ p in (spaceTimeCylinder Omega T : Set _),
          cylVal u p * ζ₁ (cylTimePart p) * ψ (cylSpacePart p)| +
        |∫ p in (spaceTimeCylinder Omega T : Set _),
          cylDt u p * ζ₂ (cylTimePart p) * ψ (cylSpacePart p)| := abs_add_le _ _
    _ ≤ K₁ * ‖cylVal u‖ + K₂ * ‖cylDt u‖ :=
        add_le_add (abs_integral_cyl_mul_test_le (cylVal u) ψ ζ₁ hζ₁)
          (abs_integral_cyl_mul_test_le (cylDt u) ψ ζ₂ hζ₂)
    _ ≤ K₁ * ‖u‖ + K₂ * ‖u‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_cylVal_le_h1 u) hK₁_nn)
          (mul_le_mul_of_nonneg_left (norm_cylDt_le_h1 u) hK₂_nn)
    _ = (K₁ + K₂) * ‖u‖ := by ring

/-- The set of $H^1(Q)$ functions with homogeneous initial trace $u(\cdot, 0) = 0$ is closed in
$H^1(Q)$. -/
theorem isClosed_hasZeroInitTrace :
    IsClosed {u : H1Cylinder Omega T | HasZeroInitTrace u} := by
  have heq : {u : H1Cylinder Omega T | HasZeroInitTrace u} =
      ⋂ (ψ : L2Spatial Omega) (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (_ : η T = 0),
        {u : H1Cylinder Omega T |
          ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
            (cylVal u p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
              cylDt u p * η (cylTimePart p) * ψ (cylSpacePart p)) = 0} := by
    ext u; simp
  rw [heq]
  refine isClosed_iInter fun ψ ↦ isClosed_iInter fun η ↦
    isClosed_iInter fun hη ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_singleton.preimage
    (continuous_cylTraceFunctional ψ (deriv η) η (hη.continuous_deriv le_rfl) hη.continuous)

/-- The set of $H^1(Q)$ functions with homogeneous terminal trace $w(\cdot, T) = 0$ is closed in
$H^1(Q)$. -/
theorem isClosed_hasZeroTermTrace :
    IsClosed {w : H1Cylinder Omega T | HasZeroTermTrace w} := by
  have heq : {w : H1Cylinder Omega T | HasZeroTermTrace w} =
      ⋂ (ψ : L2Spatial Omega) (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (_ : η 0 = 0),
        {w : H1Cylinder Omega T |
          ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
            (cylVal w p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
              cylDt w p * η (cylTimePart p) * ψ (cylSpacePart p)) = 0} := by
    ext w; simp
  rw [heq]
  refine isClosed_iInter fun ψ ↦ isClosed_iInter fun η ↦
    isClosed_iInter fun hη ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_singleton.preimage
    (continuous_cylTraceFunctional ψ (deriv η) η (hη.continuous_deriv le_rfl) hη.continuous)

private lemma memLp_cylCoord_of_L2Cylinder {E : Type*} [NormedAddCommGroup E]
    (f : Lp E 2 (volume.restrict
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    MemLp (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ f (cylCoord q.1 q.2)) 2
      ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T))) := by
  have hpre : (cylCoordMeasurableEquiv d) ⁻¹'
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T := by
    ext ⟨x, t⟩; simp [cylCoordMeasurableEquiv_apply]
  have hmp := (measurePreserving_cylCoordMeasurableEquiv d).restrict_preimage_emb
    (cylCoordMeasurableEquiv d).measurableEmbedding
    (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))
  rw [hpre] at hmp
  have hfn : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (f : EuclideanSpace ℝ (Fin (d + 1)) → E) (cylCoord q.1 q.2)) =
      (f : EuclideanSpace ℝ (Fin (d + 1)) → E) ∘ ⇑(cylCoordMeasurableEquiv d) := by
    ext q; simp [cylCoordMeasurableEquiv_apply]
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, hfn]
  exact (Lp.memLp f).comp_measurePreserving hmp

private lemma ae_eventually_cyl_sub_sq_le
    {v_seq : ℕ → H1Cylinder Omega T} {u : H1Cylinder Omega T}
    (hv_norm : ∀ n : ℕ, ‖v_seq n - u‖ ≤ (1 / 2 : ℝ) ^ n) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᶠ n in atTop,
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          ‖cylVal (v_seq n - u) (cylCoord x t)‖ ^ 2) +
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          ‖cylGradX (v_seq n - u) (cylCoord x t)‖ ^ 2) ≤ (1 / 2 : ℝ) ^ n := by
  let μT := volume.restrict (Ioo 0 T)
  let g_sum : ℕ → ℝ → ℝ := fun n t ↦
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖cylVal (v_seq n - u) (cylCoord x t)‖ ^ 2) +
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖cylGradX (v_seq n - u) (cylCoord x t)‖ ^ 2)
  have hmeas_g : ∀ n : ℕ,
      μT {t | (1 / 2 : ℝ) ^ n < g_sum n t} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    intro n
    have hdv_mem := memLp_cylCoord_of_L2Cylinder (T := T) (cylVal (v_seq n - u))
    have hdg_mem := memLp_cylCoord_of_L2Cylinder (T := T) (cylGradX (v_seq n - u))
    have hg_int : Integrable (g_sum n) μT :=
      hdv_mem.norm.integrable_sq.integral_prod_right.add
        hdg_mem.norm.integrable_sq.integral_prod_right
    have hg_nn : 0 ≤ᵐ[μT] g_sum n := Eventually.of_forall fun t ↦
      add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hg_int_le : ∫ t in Ioo 0 T, g_sum n t ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by
      rw [integral_add hdv_mem.norm.integrable_sq.integral_prod_right
        hdg_mem.norm.integrable_sq.integral_prod_right]
      have h1 : ∫ t in Ioo 0 T, ∫ x in (Omega : Set _),
          ‖cylVal (v_seq n - u) (cylCoord x t)‖ ^ 2 = ‖cylVal (v_seq n - u)‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, setIntegral_spaceTimeCylinder_eq_prod,
          parabolicCylinderMeasure_def]
        exact (MeasureTheory.integral_prod_symm _ hdv_mem.norm.integrable_sq).symm
      have h2 : ∫ t in Ioo 0 T, ∫ x in (Omega : Set _),
          ‖cylGradX (v_seq n - u) (cylCoord x t)‖ ^ 2 = ‖cylGradX (v_seq n - u)‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, setIntegral_spaceTimeCylinder_eq_prod,
          parabolicCylinderMeasure_def]
        exact (MeasureTheory.integral_prod_symm _ hdg_mem.norm.integrable_sq).symm
      rw [h1, h2]
      have hsum_le :
          ‖cylVal (v_seq n - u)‖ ^ 2 + ‖cylGradX (v_seq n - u)‖ ^ 2 ≤ ‖v_seq n - u‖ ^ 2 := by
        rw [norm_sq_h1Cylinder_eq]
        linarith [sq_nonneg ‖cylDt (v_seq n - u)‖]
      exact hsum_le.trans (pow_le_pow_left₀ (norm_nonneg _) (hv_norm n) 2)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hg_nn hg_int ((1 / 2 : ℝ) ^ n)
    have hreal_le : (1 / 2 : ℝ) ^ n * μT.real {t | (1 / 2 : ℝ) ^ n < g_sum n t} ≤
        ((1 / 2 : ℝ) ^ n) ^ 2 := by
      calc (1 / 2 : ℝ) ^ n * μT.real {t | (1 / 2 : ℝ) ^ n < g_sum n t}
          ≤ (1 / 2 : ℝ) ^ n * μT.real {t | (1 / 2 : ℝ) ^ n ≤ g_sum n t} :=
            mul_le_mul_of_nonneg_left
              (ENNReal.toReal_mono (measure_lt_top _ _).ne
                (measure_mono (Set.ofPred_subset_ofPred.2 fun _ ht ↦ le_of_lt ht))) (by positivity)
        _ ≤ ∫ t in Ioo 0 T, g_sum n t := hmarkov
        _ ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := hg_int_le
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    have hreal_bound : μT.real {t | (1 / 2 : ℝ) ^ n < g_sum n t} ≤ (1 / 2 : ℝ) ^ n :=
      le_of_mul_le_mul_left (by simpa only [sq] using hreal_le) hpos
    calc μT {t | (1 / 2 : ℝ) ^ n < g_sum n t}
        = ENNReal.ofReal (μT.real {t | (1 / 2 : ℝ) ^ n < g_sum n t}) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := ENNReal.ofReal_le_ofReal hreal_bound
  have htsum_ne : (∑' n : ℕ, μT {t | (1 / 2 : ℝ) ^ n < g_sum n t}) ≠ ⊤ := by
    have hsum_r : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hlt : (∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_r]
      exact ENNReal.ofReal_lt_top
    exact ne_of_lt ((tsum_le_tsum fun n ↦ hmeas_g n).trans_lt hlt)
  filter_upwards [ae_eventually_notMem htsum_ne] with t ht
  exact ht.mono fun n hn ↦ not_lt.1 hn

private lemma cauchySeq_of_tendsto_value_gradient
    {ψ_n : ℕ → H10Spatial Omega}
    {v_lim : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {g_lim : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {g_sum : ℕ → ℝ}
    (hdist_sq : ∀ n : ℕ,
      ‖W1p.value (ψ_n n : W1p volume Omega 2) - v_lim‖ ^ 2 +
        ‖W1p.gradient (ψ_n n : W1p volume Omega 2) - g_lim‖ ^ 2 = g_sum n)
    (ht_ev : ∀ᶠ n in atTop, g_sum n ≤ (1 / 2 : ℝ) ^ n) :
    CauchySeq ψ_n := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 ht_ev
  have ht0 : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 ht0 ((ε / 2) ^ 2) (by positivity)
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  have hm1 : g_sum m ≤ (1 / 2 : ℝ) ^ m := hN₁ m ((le_max_left _ _).trans hm)
  have hn1 : g_sum n ≤ (1 / 2 : ℝ) ^ n := hN₁ n ((le_max_left _ _).trans hn)
  have hm2 : (1 / 2 : ℝ) ^ m < (ε / 2) ^ 2 := by
    have h := hN₂ m ((le_max_right _ _).trans hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hn2 : (1 / 2 : ℝ) ^ n < (ε / 2) ^ 2 := by
    have h := hN₂ n ((le_max_right _ _).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hnorm_m : ‖(ψ_n m : W1p volume Omega 2) - (ψ_n n : W1p volume Omega 2)‖ ^ 2 ≤
      2 * (g_sum m + g_sum n) := by
    let dψ : W1p volume Omega 2 := (ψ_n m : W1p volume Omega 2) - (ψ_n n : W1p volume Omega 2)
    have hval_d : W1p.value dψ =
        (W1p.value (ψ_n m : W1p volume Omega 2) - v_lim) -
          (W1p.value (ψ_n n : W1p volume Omega 2) - v_lim) := by
      have hv_sub : W1p.value dψ =
          W1p.value (ψ_n m : W1p volume Omega 2) - W1p.value (ψ_n n : W1p volume Omega 2) := by
        simp only [dψ, ← W1p.valueL_apply, map_sub]
      rw [hv_sub]
      abel
    have hgrad_d : W1p.gradient dψ =
        (W1p.gradient (ψ_n m : W1p volume Omega 2) - g_lim) -
          (W1p.gradient (ψ_n n : W1p volume Omega 2) - g_lim) := by
      have hg_sub : W1p.gradient dψ =
          W1p.gradient (ψ_n m : W1p volume Omega 2) -
            W1p.gradient (ψ_n n : W1p volume Omega 2) := by
        simp only [dψ, ← W1p.gradientL_apply, map_sub]
      rw [hg_sub]
      abel
    have hsq_d : ‖dψ‖ ^ 2 = ‖W1p.value dψ‖ ^ 2 + ‖W1p.gradient dψ‖ ^ 2 :=
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq dψ
    let a : ℝ := ‖W1p.value (ψ_n m : W1p volume Omega 2) - v_lim‖
    let b : ℝ := ‖W1p.value (ψ_n n : W1p volume Omega 2) - v_lim‖
    let c : ℝ := ‖W1p.gradient (ψ_n m : W1p volume Omega 2) - g_lim‖
    let d' : ℝ := ‖W1p.gradient (ψ_n n : W1p volume Omega 2) - g_lim‖
    have ha_nn : 0 ≤ a := norm_nonneg _
    have hb_nn : 0 ≤ b := norm_nonneg _
    have hc_nn : 0 ≤ c := norm_nonneg _
    have hd_nn : 0 ≤ d' := norm_nonneg _
    have hv_le : ‖W1p.value dψ‖ ≤ a + b := by
      rw [hval_d]
      calc ‖(W1p.value (ψ_n m : W1p volume Omega 2) - v_lim) -
              (W1p.value (ψ_n n : W1p volume Omega 2) - v_lim)‖
          ≤ ‖W1p.value (ψ_n m : W1p volume Omega 2) - v_lim‖ +
              ‖W1p.value (ψ_n n : W1p volume Omega 2) - v_lim‖ := norm_sub_le _ _
        _ = a + b := rfl
    have hg_le : ‖W1p.gradient dψ‖ ≤ c + d' := by
      rw [hgrad_d]
      calc ‖(W1p.gradient (ψ_n m : W1p volume Omega 2) - g_lim) -
              (W1p.gradient (ψ_n n : W1p volume Omega 2) - g_lim)‖
          ≤ ‖W1p.gradient (ψ_n m : W1p volume Omega 2) - g_lim‖ +
              ‖W1p.gradient (ψ_n n : W1p volume Omega 2) - g_lim‖ := norm_sub_le _ _
        _ = c + d' := rfl
    have hv_tri : ‖W1p.value dψ‖ ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
      have h1 : ‖W1p.value dψ‖ ^ 2 ≤ (a + b) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv_le 2
      nlinarith [sq_nonneg (a - b)]
    have hg_tri : ‖W1p.gradient dψ‖ ^ 2 ≤ 2 * (c ^ 2 + d' ^ 2) := by
      have h1 : ‖W1p.gradient dψ‖ ^ 2 ≤ (c + d') ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hg_le 2
      nlinarith [sq_nonneg (c - d')]
    have hdm : a ^ 2 + c ^ 2 = g_sum m := hdist_sq m
    have hdn : b ^ 2 + d' ^ 2 = g_sum n := hdist_sq n
    rw [hsq_d]
    linarith
  rw [dist_eq_norm]
  have hcoe : ‖ψ_n m - ψ_n n‖ =
      ‖(ψ_n m : W1p volume Omega 2) - (ψ_n n : W1p volume Omega 2)‖ := rfl
  let x : ℝ := ‖ψ_n m - ψ_n n‖
  have hx_nn : 0 ≤ x := norm_nonneg _
  have hsq_lt : x ^ 2 < ε ^ 2 := by
    have hx_eq : x ^ 2 = ‖(ψ_n m : W1p volume Omega 2) - (ψ_n n : W1p volume Omega 2)‖ ^ 2 := by
      dsimp only [x]; rw [hcoe]
    nlinarith
  nlinarith

private lemma tendsto_w1p_value_and_gradient
    {ψ_n : ℕ → H10Spatial Omega} {ψ : H10Spatial Omega}
    (hψ_lim : Tendsto ψ_n atTop (nhds ψ)) :
    Tendsto (fun n : ℕ ↦ W1p.value (ψ_n n : W1p volume Omega 2)) atTop
      (nhds (W1p.value (ψ : W1p volume Omega 2))) ∧
    Tendsto (fun n : ℕ ↦ W1p.gradient (ψ_n n : W1p volume Omega 2)) atTop
      (nhds (W1p.gradient (ψ : W1p volume Omega 2))) := by
  let valL : W1p volume Omega 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    W1p.valueL
  let gradL : W1p volume Omega 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    W1p.gradientL
  refine ⟨?_, ?_⟩
  · have h := (valL.continuous.tendsto (ψ : W1p volume Omega 2)).comp
      ((continuous_subtype_val.tendsto ψ).comp hψ_lim)
    simpa only [Function.comp_def, valL, W1p.valueL_apply] using h
  · have h := (gradL.continuous.tendsto (ψ : W1p volume Omega 2)).comp
      ((continuous_subtype_val.tendsto ψ).comp hψ_lim)
    simpa only [Function.comp_def, gradL, W1p.gradientL_apply] using h

private lemma tendsto_lp_of_norm_sq_le
    {E : Type*} [NormedAddCommGroup E]
    {u_n : ℕ → Lp E 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {u_lim : Lp E 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {g_sum : ℕ → ℝ}
    (hbound : ∀ n : ℕ, ‖u_n n - u_lim‖ ^ 2 ≤ g_sum n)
    (ht_ev : ∀ᶠ n in atTop, g_sum n ≤ (1 / 2 : ℝ) ^ n) :
    Tendsto u_n atTop (nhds u_lim) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 ht_ev
  have ht0 : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 ht0 (ε ^ 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  let y : ℝ := ‖u_n n - u_lim‖
  have hy_nn : 0 ≤ y := norm_nonneg _
  have hsq : y ^ 2 < ε ^ 2 := by
    have h1 : y ^ 2 ≤ g_sum n := hbound n
    have h2 : g_sum n ≤ (1 / 2 : ℝ) ^ n := hN₁ n ((le_max_left _ _).trans hn)
    have h3 := hN₂ n ((le_max_right _ _).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
    linarith
  nlinarith

private lemma slice_norm_sq_eq
    {v_seq : ℕ → H1Cylinder Omega T} {u : H1Cylinder Omega T} {t : ℝ}
    {ψ_n : ℕ → H10Spatial Omega}
    {v_lim : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {g_lim : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    (hv_lim_ae : (v_lim : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
      (Omega : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ cylVal u (cylCoord x t))
    (hg_lim_ae : (g_lim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict
      (Omega : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ cylGradX u (cylCoord x t))
    (hψ_val : ∀ n : ℕ, (fun x ↦ cylVal (v_seq n) (cylCoord x t)) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
      (W1p.value (ψ_n n : W1p volume Omega 2)))
    (hψ_grad : ∀ n : ℕ, (fun x ↦ cylGradX (v_seq n) (cylCoord x t)) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
      (W1p.gradient (ψ_n n : W1p volume Omega 2)))
    (hsub_v : ∀ n : ℕ,
      (fun x ↦ cylVal (v_seq n - u) (cylCoord x t)) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ cylVal (v_seq n) (cylCoord x t) - cylVal u (cylCoord x t))
    (hsub_g : ∀ n : ℕ,
      (fun x ↦ cylGradX (v_seq n - u) (cylCoord x t)) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ cylGradX (v_seq n) (cylCoord x t) - cylGradX u (cylCoord x t))
    (n : ℕ) :
    ‖W1p.value (ψ_n n : W1p volume Omega 2) - v_lim‖ ^ 2 +
      ‖W1p.gradient (ψ_n n : W1p volume Omega 2) - g_lim‖ ^ 2 =
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          ‖cylVal (v_seq n - u) (cylCoord x t)‖ ^ 2) +
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          ‖cylGradX (v_seq n - u) (cylCoord x t)‖ ^ 2) := by
  let dval := W1p.value (ψ_n n : W1p volume Omega 2) - v_lim
  let dgrad := W1p.gradient (ψ_n n : W1p volume Omega 2) - g_lim
  have h1_ae : (fun x ↦ dval x) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ cylVal (v_seq n - u) (cylCoord x t) := by
    filter_upwards [Lp.coeFn_sub (W1p.value (ψ_n n : W1p volume Omega 2)) v_lim,
      hψ_val n, hv_lim_ae, hsub_v n] with x hsub1 hval1 hlim1 hsub2
    dsimp only [dval]
    simp only [Pi.sub_apply] at hsub1
    rw [hsub1, ← hval1, hlim1, ← hsub2]
  have h2_ae : (fun x ↦ dgrad x) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ cylGradX (v_seq n - u) (cylCoord x t) := by
    filter_upwards [Lp.coeFn_sub (W1p.gradient (ψ_n n : W1p volume Omega 2)) g_lim,
      hψ_grad n, hg_lim_ae, hsub_g n] with x hsub1 hgrad1 hlim1 hsub2
    dsimp only [dgrad]
    simp only [Pi.sub_apply] at hsub1
    rw [hsub1, ← hgrad1, hlim1, ← hsub2]
  have h1 : ‖dval‖ ^ 2 =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        ‖cylVal (v_seq n - u) (cylCoord x t)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (h1_ae.fun_comp fun v : ℝ ↦ ‖v‖ ^ 2)
  have h2 : ‖dgrad‖ ^ 2 =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        ‖cylGradX (v_seq n - u) (cylCoord x t)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (h2_ae.fun_comp fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2)
  exact congrArg₂ (· + ·) h1 h2

private lemma exists_h10_of_cauchy_slices
    {v_seq : ℕ → H1Cylinder Omega T} {u : H1Cylinder Omega T} {t : ℝ}
    {g_sum : ℕ → ℝ}
    (hg_sum_def : ∀ n : ℕ, g_sum n =
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          ‖cylVal (v_seq n - u) (cylCoord x t)‖ ^ 2) +
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          ‖cylGradX (v_seq n - u) (cylCoord x t)‖ ^ 2))
    (ht_n : ∀ n : ℕ, ∃ ψ : H10Spatial Omega,
      (fun x ↦ cylVal (v_seq n) (cylCoord x t)) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        (W1p.value (ψ : W1p volume Omega 2)) ∧
      (fun x ↦ cylGradX (v_seq n) (cylCoord x t)) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        (W1p.gradient (ψ : W1p volume Omega 2)))
    (ht_lim :
      MemLp (fun x ↦ cylVal u (cylCoord x t)) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) ∧
      MemLp (fun x ↦ cylGradX u (cylCoord x t)) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (ht_ev : ∀ᶠ n in atTop, g_sum n ≤ (1 / 2 : ℝ) ^ n)
    (hsub_v : ∀ n : ℕ,
      (fun x ↦ cylVal (v_seq n - u) (cylCoord x t)) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ cylVal (v_seq n) (cylCoord x t) - cylVal u (cylCoord x t))
    (hsub_g : ∀ n : ℕ,
      (fun x ↦ cylGradX (v_seq n - u) (cylCoord x t)) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ cylGradX (v_seq n) (cylCoord x t) - cylGradX u (cylCoord x t)) :
    ∃ ψ : H10Spatial Omega,
      (fun x ↦ cylVal u (cylCoord x t)) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        (W1p.value (ψ : W1p volume Omega 2)) ∧
      (fun x ↦ cylGradX u (cylCoord x t)) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        (W1p.gradient (ψ : W1p volume Omega 2)) := by
  choose ψ_n hψ_val hψ_grad using ht_n
  have hval_lim_mem := ht_lim.1
  have hgrad_lim_mem := ht_lim.2
  let v_lim := hval_lim_mem.toLp (fun x ↦ cylVal u (cylCoord x t))
  let g_lim := hgrad_lim_mem.toLp (fun x ↦ cylGradX u (cylCoord x t))
  have hdist_sq : ∀ n : ℕ,
      ‖W1p.value (ψ_n n : W1p volume Omega 2) - v_lim‖ ^ 2 +
        ‖W1p.gradient (ψ_n n : W1p volume Omega 2) - g_lim‖ ^ 2 = g_sum n := fun n ↦
    (slice_norm_sq_eq hval_lim_mem.coeFn_toLp hgrad_lim_mem.coeFn_toLp
      hψ_val hψ_grad hsub_v hsub_g n).trans (hg_sum_def n).symm
  have hcauchy : CauchySeq ψ_n :=
    cauchySeq_of_tendsto_value_gradient hdist_sq ht_ev
  obtain ⟨ψ, hψ_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨hv_tendsto, hg_tendsto⟩ := tendsto_w1p_value_and_gradient hψ_lim
  refine ⟨ψ, ?_, ?_⟩
  · have hv_tendsto2 := tendsto_lp_of_norm_sq_le (fun n ↦ by
      rw [← hdist_sq n]
      exact le_add_of_nonneg_right (sq_nonneg _)) ht_ev
    have heq_lp : W1p.value (ψ : W1p volume Omega 2) = v_lim :=
      tendsto_nhds_unique hv_tendsto hv_tendsto2
    rw [heq_lp]
    exact hval_lim_mem.coeFn_toLp.symm
  · have hg_tendsto2 := tendsto_lp_of_norm_sq_le (fun n ↦ by
      rw [← hdist_sq n]
      exact le_add_of_nonneg_left (sq_nonneg _)) ht_ev
    have heq_lp : W1p.gradient (ψ : W1p volume Omega 2) = g_lim :=
      tendsto_nhds_unique hg_tendsto hg_tendsto2
    rw [heq_lp]
    exact hgrad_lim_mem.coeFn_toLp.symm

/-- The set of $H^1(Q)$ functions with homogeneous lateral Dirichlet trace on $\partial\Omega \times
(0, T)$ is closed in $H^1(Q)$. -/
theorem isClosed_hasZeroLateralTrace :
    IsClosed {u : H1Cylinder Omega T | HasZeroLateralTrace u} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u_seq u hu_seq hu_tendsto
  let μΩ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  let μT := volume.restrict (Ioo 0 T)
  have hsubseq : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, ‖u_seq (φ n) - u‖ ≤ (1 / 2 : ℝ) ^ n := by
    have hball : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, ‖u_seq m - u‖ ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hu_tendsto ((1 / 2 : ℝ) ^ n) (by positivity)
      exact ⟨N, fun m hm ↦ by rw [← dist_eq_norm]; exact (hN m hm).le⟩
    choose N hN using hball
    let φ : ℕ → ℕ := Nat.rec (N 0) fun n prev ↦ max (prev + 1) (N (n + 1))
    refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ ?_⟩
    · dsimp only [φ]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · cases n with
      | zero => exact hN 0 (N 0) le_rfl
      | succ k => exact hN (k + 1) _ (le_max_right _ _)
  obtain ⟨φ, _, hφ_norm⟩ := hsubseq
  let v_seq : ℕ → H1Cylinder Omega T := fun n ↦ u_seq (φ n)
  have hslice_n_all : ∀ᵐ t ∂μT, ∀ n : ℕ, ∃ ψ : H10Spatial Omega,
      (fun x ↦ cylVal (v_seq n) (cylCoord x t)) =ᵐ[μΩ]
        (W1p.value (ψ : W1p volume Omega 2)) ∧
      (fun x ↦ cylGradX (v_seq n) (cylCoord x t)) =ᵐ[μΩ]
        (W1p.gradient (ψ : W1p volume Omega 2)) :=
    ae_all_iff.2 fun n ↦ (hasZeroLateralTrace_iff (v_seq n)).1 (hu_seq (φ n))
  have hlim_slice : ∀ᵐ t ∂μT,
      MemLp (fun x ↦ cylVal u (cylCoord x t)) 2 μΩ ∧
      MemLp (fun x ↦ cylGradX u (cylCoord x t)) 2 μΩ := by
    have hv_memLp := memLp_cylCoord_of_L2Cylinder (T := T) (cylVal u)
    have hg_memLp := memLp_cylCoord_of_L2Cylinder (T := T) (cylGradX u)
    filter_upwards [(MemLp.aestronglyMeasurable hv_memLp).prodMk_right,
      hv_memLp.norm.integrable_sq.prod_left_ae,
      (MemLp.aestronglyMeasurable hg_memLp).prodMk_right,
      hg_memLp.norm.integrable_sq.prod_left_ae] with t hmv hiv hmg hig
    rw [memLp_two_iff_integrable_sq_norm hmv, memLp_two_iff_integrable_sq_norm hmg]
    exact ⟨hiv, hig⟩
  have hsub_val_all : ∀ᵐ t ∂μT, ∀ n : ℕ,
      (fun x ↦ cylVal (v_seq n - u) (cylCoord x t)) =ᵐ[μΩ]
        fun x ↦ cylVal (v_seq n) (cylCoord x t) - cylVal u (cylCoord x t) := by
    refine ae_all_iff.2 fun n ↦ ?_
    have hae_Q : (cylVal (v_seq n - u) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
        volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        fun p ↦ cylVal (v_seq n) p - cylVal u p := by
      rw [cylVal_sub]
      exact Lp.coeFn_sub (cylVal (v_seq n)) (cylVal u)
    exact slice_ae_of_cyl_ae (T := T) hae_Q
  have hsub_grad_all : ∀ᵐ t ∂μT, ∀ n : ℕ,
      (fun x ↦ cylGradX (v_seq n - u) (cylCoord x t)) =ᵐ[μΩ]
        fun x ↦ cylGradX (v_seq n) (cylCoord x t) - cylGradX u (cylCoord x t) := by
    refine ae_all_iff.2 fun n ↦ ?_
    have hae_Q : (cylGradX (v_seq n - u) :
        EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        fun p ↦ cylGradX (v_seq n) p - cylGradX u p := by
      rw [cylGradX_sub]
      exact Lp.coeFn_sub (cylGradX (v_seq n)) (cylGradX u)
    exact slice_ae_of_cyl_ae (T := T) hae_Q
  change HasZeroLateralTrace u
  rw [hasZeroLateralTrace_iff]
  filter_upwards [hslice_n_all, hlim_slice, ae_eventually_cyl_sub_sq_le hφ_norm,
    hsub_val_all, hsub_grad_all] with t ht_n ht_lim ht_ev hsub_v hsub_g
  exact exists_h10_of_cauchy_slices (fun _ ↦ rfl) ht_n ht_lim ht_ev hsub_v hsub_g

/-- The subspace $H^{1,1}_{0;0,}(Q)$ is closed in $H^1(Q)$. -/
theorem isClosed_h11InitZeroSubmodule :
    IsClosed (h11InitZeroSubmodule Omega T : Set (H1Cylinder Omega T)) := by
  have hset : (h11InitZeroSubmodule Omega T : Set (H1Cylinder Omega T)) =
      {u | HasZeroLateralTrace u} ∩ {u | HasZeroInitTrace u} := by
    ext u; simp [mem_h11InitZeroSubmodule_iff]
  rw [hset]
  exact isClosed_hasZeroLateralTrace.inter isClosed_hasZeroInitTrace

/-- The subspace $H^{1,1}_{0;,0}(Q)$ is closed in $H^1(Q)$. -/
theorem isClosed_h11TermZeroSubmodule :
    IsClosed (h11TermZeroSubmodule Omega T : Set (H1Cylinder Omega T)) := by
  have hset : (h11TermZeroSubmodule Omega T : Set (H1Cylinder Omega T)) =
      {w | HasZeroLateralTrace w} ∩ {w | HasZeroTermTrace w} := by
    ext w; simp [mem_h11TermZeroSubmodule_iff]
  rw [hset]
  exact isClosed_hasZeroLateralTrace.inter isClosed_hasZeroTermTrace

instance instCompleteSpaceH11InitZeroSubmodule : CompleteSpace (h11InitZeroSubmodule Omega T) :=
  isClosed_h11InitZeroSubmodule.completeSpace_coe

instance instCompleteSpaceH11TermZeroSubmodule : CompleteSpace (h11TermZeroSubmodule Omega T) :=
  isClosed_h11TermZeroSubmodule.completeSpace_coe

/-- The Hilbert space $H^{1,1}_{0;0,}(Q) = H^1_{0,}(0, T; L^2(\Omega)) \cap
L^2(0, T; H^1_0(\Omega))$ endowed with the Hilbertian norm
$\|u\|_{H^{1,1}_{0;0,}(Q)} = \sqrt{\|\partial_t u\|_{L^2(Q)}^2 + \|\nabla_x u\|_{L^2(Q)^d}^2}$
(`zank:sec:FS`, lines 110–116). -/
structure H11InitZero (Omega : Opens (EuclideanSpace ℝ (Fin d))) (T : ℝ) where
  /-- Underlying element of the closed subspace $H^{1,1}_{0;0,}(Q) \subset H^1(Q)$. -/
  toSubmodule : h11InitZeroSubmodule Omega T

/-- The Hilbert space $H^{1,1}_{0;,0}(Q) = H^1_{,0}(0, T; L^2(\Omega)) \cap
L^2(0, T; H^1_0(\Omega))$ endowed with the Hilbertian norm
$\|w\|_{H^{1,1}_{0;,0}(Q)} = \sqrt{\|\partial_t w\|_{L^2(Q)}^2 + \|\nabla_x w\|_{L^2(Q)^d}^2}$
(`zank:sec:FS`, lines 111–116). -/
structure H11TermZero (Omega : Opens (EuclideanSpace ℝ (Fin d))) (T : ℝ) where
  /-- Underlying element of the closed subspace $H^{1,1}_{0;,0}(Q) \subset H^1(Q)$. -/
  toSubmodule : h11TermZeroSubmodule Omega T

@[ext]
theorem H11InitZero.ext {u v : H11InitZero Omega T}
    (h : u.toSubmodule = v.toSubmodule) : u = v := by
  cases u; cases v; congr 1

@[ext]
theorem H11TermZero.ext {u v : H11TermZero Omega T}
    (h : u.toSubmodule = v.toSubmodule) : u = v := by
  cases u; cases v; congr 1

/-- Underlying $H^1(Q)$ element of $u \in H^{1,1}_{0;0,}(Q)$. -/
def H11InitZero.toH1 (u : H11InitZero Omega T) : H1Cylinder Omega T := u.toSubmodule.1

/-- Underlying $H^1(Q)$ element of $w \in H^{1,1}_{0;,0}(Q)$. -/
def H11TermZero.toH1 (w : H11TermZero Omega T) : H1Cylinder Omega T := w.toSubmodule.1

@[simp]
theorem H11InitZero.toH1_mk (x : h11InitZeroSubmodule Omega T) :
    (H11InitZero.mk x).toH1 = x.1 := by rfl

@[simp]
theorem H11TermZero.toH1_mk (x : h11TermZeroSubmodule Omega T) :
    (H11TermZero.mk x).toH1 = x.1 := by rfl

theorem H11InitZero.ext_toH1 {u v : H11InitZero Omega T}
    (h : u.toH1 = v.toH1) : u = v :=
  H11InitZero.ext (Subtype.ext h)

theorem H11TermZero.ext_toH1 {u v : H11TermZero Omega T}
    (h : u.toH1 = v.toH1) : u = v :=
  H11TermZero.ext (Subtype.ext h)

theorem H11InitZero.hasZeroLateralTrace (u : H11InitZero Omega T) :
    HasZeroLateralTrace u.toH1 :=
  ((mem_h11InitZeroSubmodule_iff u.toH1).1 u.toSubmodule.2).1

theorem H11InitZero.hasZeroInitTrace (u : H11InitZero Omega T) :
    HasZeroInitTrace u.toH1 :=
  ((mem_h11InitZeroSubmodule_iff u.toH1).1 u.toSubmodule.2).2

theorem H11TermZero.hasZeroLateralTrace (w : H11TermZero Omega T) :
    HasZeroLateralTrace w.toH1 :=
  ((mem_h11TermZeroSubmodule_iff w.toH1).1 w.toSubmodule.2).1

theorem H11TermZero.hasZeroTermTrace (w : H11TermZero Omega T) :
    HasZeroTermTrace w.toH1 :=
  ((mem_h11TermZeroSubmodule_iff w.toH1).1 w.toSubmodule.2).2

section H11InnerProduct

/-- Additive commutative group structure on `H11InitZero Omega T`. -/
@[instance_reducible]
def h11InitZeroAddCommGroup : AddCommGroup (H11InitZero Omega T) where
  add u v := ⟨u.toSubmodule + v.toSubmodule⟩
  zero := ⟨0⟩
  neg u := ⟨-u.toSubmodule⟩
  sub u v := ⟨u.toSubmodule - v.toSubmodule⟩
  nsmul n u := ⟨n • u.toSubmodule⟩
  zsmul n u := ⟨n • u.toSubmodule⟩
  add_assoc _ _ _ := H11InitZero.ext (add_assoc _ _ _)
  zero_add _ := H11InitZero.ext (zero_add _)
  add_zero _ := H11InitZero.ext (add_zero _)
  nsmul_zero _ := H11InitZero.ext (zero_nsmul _)
  nsmul_succ n _ := H11InitZero.ext (succ_nsmul _ n)
  sub_eq_add_neg _ _ := H11InitZero.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := H11InitZero.ext (zero_zsmul _)
  zsmul_succ' n _ := H11InitZero.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := H11InitZero.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := H11InitZero.ext (neg_add_cancel _)
  add_comm _ _ := H11InitZero.ext (add_comm _ _)

/-- Real vector space structure on `H11InitZero Omega T`. -/
@[instance_reducible]
def h11InitZeroModule :
    @Module ℝ (H11InitZero Omega T) _ h11InitZeroAddCommGroup.toAddCommMonoid :=
  let _ := h11InitZeroAddCommGroup (Omega := Omega) (T := T)
  { smul := fun c u ↦ ⟨c • u.toSubmodule⟩
    one_smul := fun _ ↦ H11InitZero.ext (one_smul ℝ _)
    mul_smul := fun c₁ c₂ _ ↦ H11InitZero.ext (mul_smul c₁ c₂ _)
    smul_zero := fun c ↦ H11InitZero.ext (smul_zero c)
    smul_add := fun c _ _ ↦ H11InitZero.ext (smul_add c _ _)
    add_smul := fun c₁ c₂ _ ↦ H11InitZero.ext (add_smul c₁ c₂ _)
    zero_smul := fun _ ↦ H11InitZero.ext (zero_smul ℝ _) }

/-- Pre-Hilbert inner product core on `H11InitZero Omega T`. -/
@[instance_reducible]
def h11InitZeroCore :
    @InnerProductSpace.Core ℝ (H11InitZero Omega T) _
      h11InitZeroAddCommGroup (h11InitZeroModule (Omega := Omega) (T := T)) :=
  let _ := h11InitZeroAddCommGroup (Omega := Omega) (T := T)
  let _ := h11InitZeroModule (Omega := Omega) (T := T)
  { inner := fun u v ↦ ⟪cylDt u.toH1, cylDt v.toH1⟫_ℝ + ⟪cylGradX u.toH1, cylGradX v.toH1⟫_ℝ
    conj_inner_symm := fun _ _ ↦ by
      simp only [starRingEnd_apply, star_trivial, real_inner_comm]
    re_inner_nonneg := fun _ ↦ by
      simp only [RCLike.re_to_real, real_inner_self_eq_norm_sq]
      positivity
    definite := fun u hu ↦ by
      change ⟪cylDt u.toH1, cylDt u.toH1⟫_ℝ + ⟪cylGradX u.toH1, cylGradX u.toH1⟫_ℝ = 0 at hu
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hu
      have hdt0 : cylDt u.toH1 = 0 :=
        norm_eq_zero.1 (sq_eq_zero_iff.1
          (by linarith [sq_nonneg ‖cylDt u.toH1‖, sq_nonneg ‖cylGradX u.toH1‖]))
      have hgrad0 : cylGradX u.toH1 = 0 :=
        norm_eq_zero.1 (sq_eq_zero_iff.1
          (by linarith [sq_nonneg ‖cylDt u.toH1‖, sq_nonneg ‖cylGradX u.toH1‖]))
      have hval0 : cylVal u.toH1 = 0 := by
        have hp := norm_cylVal_sq_le_of_hasZeroInitTrace u.hasZeroInitTrace
        have hp0 : ‖cylVal u.toH1‖ ^ 2 ≤ 0 := by
          simpa only [hdt0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, mul_zero] using hp
        exact norm_eq_zero.1
          (le_antisymm (by nlinarith [norm_nonneg (cylVal u.toH1)]) (norm_nonneg _))
      exact H11InitZero.ext_toH1 (eq_zero_of_cylVal_cylGradX_cylDt_eq_zero hval0 hgrad0 hdt0)
    add_left := fun u v w ↦ by
      change ⟪cylDt (u.toSubmodule + v.toSubmodule).1, cylDt w.toH1⟫_ℝ +
          ⟪cylGradX (u.toSubmodule + v.toSubmodule).1, cylGradX w.toH1⟫_ℝ =
        (⟪cylDt u.toH1, cylDt w.toH1⟫_ℝ + ⟪cylGradX u.toH1, cylGradX w.toH1⟫_ℝ) +
        (⟪cylDt v.toH1, cylDt w.toH1⟫_ℝ + ⟪cylGradX v.toH1, cylGradX w.toH1⟫_ℝ)
      have hadd : (u.toSubmodule + v.toSubmodule).1 = u.toH1 + v.toH1 := rfl
      rw [hadd, cylDt_add, cylGradX_add, inner_add_left, inner_add_left]
      ring
    smul_left := fun u v c ↦ by
      change ⟪cylDt (c • u.toSubmodule).1, cylDt v.toH1⟫_ℝ +
          ⟪cylGradX (c • u.toSubmodule).1, cylGradX v.toH1⟫_ℝ =
        starRingEnd ℝ c * (⟪cylDt u.toH1, cylDt v.toH1⟫_ℝ + ⟪cylGradX u.toH1, cylGradX v.toH1⟫_ℝ)
      have hsmul : (c • u.toSubmodule).1 = c • u.toH1 := rfl
      rw [hsmul, cylDt_smul, cylGradX_smul, inner_smul_left, inner_smul_left]
      ring }

instance : NormedAddCommGroup (H11InitZero Omega T) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (H11InitZero Omega T) _
    h11InitZeroAddCommGroup (h11InitZeroModule (Omega := Omega) (T := T))
    (h11InitZeroCore (Omega := Omega) (T := T))

instance : Module ℝ (H11InitZero Omega T) :=
  h11InitZeroModule (Omega := Omega) (T := T)

instance : InnerProductSpace ℝ (H11InitZero Omega T) :=
  InnerProductSpace.ofCore
    (@InnerProductSpace.Core.toCore ℝ (H11InitZero Omega T) _
      h11InitZeroAddCommGroup (h11InitZeroModule (Omega := Omega) (T := T))
      (h11InitZeroCore (Omega := Omega) (T := T)))

@[simp]
theorem H11InitZero.toH1_add (u v : H11InitZero Omega T) :
    (u + v).toH1 = u.toH1 + v.toH1 := by
  change (u.toSubmodule + v.toSubmodule).1 = u.toH1 + v.toH1
  rfl

@[simp]
theorem H11InitZero.toH1_sub (u v : H11InitZero Omega T) :
    (u - v).toH1 = u.toH1 - v.toH1 := by
  change (u.toSubmodule - v.toSubmodule).1 = u.toH1 - v.toH1
  rfl

@[simp]
theorem H11InitZero.toH1_smul (c : ℝ) (u : H11InitZero Omega T) :
    (c • u).toH1 = c • u.toH1 := by
  change (c • u.toSubmodule).1 = c • u.toH1
  rfl

theorem norm_sq_h11InitZero_eq (u : H11InitZero Omega T) :
    ‖u‖ ^ 2 = ‖cylDt u.toH1‖ ^ 2 + ‖cylGradX u.toH1‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪cylDt u.toH1, cylDt u.toH1⟫_ℝ + ⟪cylGradX u.toH1, cylGradX u.toH1⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem norm_h11InitZero_eq (u : H11InitZero Omega T) :
    ‖u‖ = √(‖cylDt u.toH1‖ ^ 2 + ‖cylGradX u.toH1‖ ^ 2) := by
  rw [← norm_sq_h11InitZero_eq, Real.sqrt_sq (norm_nonneg u)]

/-- Additive commutative group structure on `H11TermZero Omega T`. -/
@[instance_reducible]
def h11TermZeroAddCommGroup : AddCommGroup (H11TermZero Omega T) where
  add u v := ⟨u.toSubmodule + v.toSubmodule⟩
  zero := ⟨0⟩
  neg u := ⟨-u.toSubmodule⟩
  sub u v := ⟨u.toSubmodule - v.toSubmodule⟩
  nsmul n u := ⟨n • u.toSubmodule⟩
  zsmul n u := ⟨n • u.toSubmodule⟩
  add_assoc _ _ _ := H11TermZero.ext (add_assoc _ _ _)
  zero_add _ := H11TermZero.ext (zero_add _)
  add_zero _ := H11TermZero.ext (add_zero _)
  nsmul_zero _ := H11TermZero.ext (zero_nsmul _)
  nsmul_succ n _ := H11TermZero.ext (succ_nsmul _ n)
  sub_eq_add_neg _ _ := H11TermZero.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := H11TermZero.ext (zero_zsmul _)
  zsmul_succ' n _ := H11TermZero.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := H11TermZero.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := H11TermZero.ext (neg_add_cancel _)
  add_comm _ _ := H11TermZero.ext (add_comm _ _)

/-- Real vector space structure on `H11TermZero Omega T`. -/
@[instance_reducible]
def h11TermZeroModule :
    @Module ℝ (H11TermZero Omega T) _ h11TermZeroAddCommGroup.toAddCommMonoid :=
  let _ := h11TermZeroAddCommGroup (Omega := Omega) (T := T)
  { smul := fun c u ↦ ⟨c • u.toSubmodule⟩
    one_smul := fun _ ↦ H11TermZero.ext (one_smul ℝ _)
    mul_smul := fun c₁ c₂ _ ↦ H11TermZero.ext (mul_smul c₁ c₂ _)
    smul_zero := fun c ↦ H11TermZero.ext (smul_zero c)
    smul_add := fun c _ _ ↦ H11TermZero.ext (smul_add c _ _)
    add_smul := fun c₁ c₂ _ ↦ H11TermZero.ext (add_smul c₁ c₂ _)
    zero_smul := fun _ ↦ H11TermZero.ext (zero_smul ℝ _) }

/-- Pre-Hilbert inner product core on `H11TermZero Omega T`. -/
@[instance_reducible]
def h11TermZeroCore :
    @InnerProductSpace.Core ℝ (H11TermZero Omega T) _
      h11TermZeroAddCommGroup (h11TermZeroModule (Omega := Omega) (T := T)) :=
  let _ := h11TermZeroAddCommGroup (Omega := Omega) (T := T)
  let _ := h11TermZeroModule (Omega := Omega) (T := T)
  { inner := fun u v ↦ ⟪cylDt u.toH1, cylDt v.toH1⟫_ℝ + ⟪cylGradX u.toH1, cylGradX v.toH1⟫_ℝ
    conj_inner_symm := fun _ _ ↦ by
      simp only [starRingEnd_apply, star_trivial, real_inner_comm]
    re_inner_nonneg := fun _ ↦ by
      simp only [RCLike.re_to_real, real_inner_self_eq_norm_sq]
      positivity
    definite := fun u hu ↦ by
      change ⟪cylDt u.toH1, cylDt u.toH1⟫_ℝ + ⟪cylGradX u.toH1, cylGradX u.toH1⟫_ℝ = 0 at hu
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hu
      have hdt0 : cylDt u.toH1 = 0 :=
        norm_eq_zero.1 (sq_eq_zero_iff.1
          (by linarith [sq_nonneg ‖cylDt u.toH1‖, sq_nonneg ‖cylGradX u.toH1‖]))
      have hgrad0 : cylGradX u.toH1 = 0 :=
        norm_eq_zero.1 (sq_eq_zero_iff.1
          (by linarith [sq_nonneg ‖cylDt u.toH1‖, sq_nonneg ‖cylGradX u.toH1‖]))
      have hval0 : cylVal u.toH1 = 0 := by
        have hp := norm_cylVal_sq_le_of_hasZeroTermTrace u.hasZeroTermTrace
        have hp0 : ‖cylVal u.toH1‖ ^ 2 ≤ 0 := by
          simpa only [hdt0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, mul_zero] using hp
        exact norm_eq_zero.1
          (le_antisymm (by nlinarith [norm_nonneg (cylVal u.toH1)]) (norm_nonneg _))
      exact H11TermZero.ext_toH1 (eq_zero_of_cylVal_cylGradX_cylDt_eq_zero hval0 hgrad0 hdt0)
    add_left := fun u v w ↦ by
      change ⟪cylDt (u.toSubmodule + v.toSubmodule).1, cylDt w.toH1⟫_ℝ +
          ⟪cylGradX (u.toSubmodule + v.toSubmodule).1, cylGradX w.toH1⟫_ℝ =
        (⟪cylDt u.toH1, cylDt w.toH1⟫_ℝ + ⟪cylGradX u.toH1, cylGradX w.toH1⟫_ℝ) +
        (⟪cylDt v.toH1, cylDt w.toH1⟫_ℝ + ⟪cylGradX v.toH1, cylGradX w.toH1⟫_ℝ)
      have hadd : (u.toSubmodule + v.toSubmodule).1 = u.toH1 + v.toH1 := rfl
      rw [hadd, cylDt_add, cylGradX_add, inner_add_left, inner_add_left]
      ring
    smul_left := fun u v c ↦ by
      change ⟪cylDt (c • u.toSubmodule).1, cylDt v.toH1⟫_ℝ +
          ⟪cylGradX (c • u.toSubmodule).1, cylGradX v.toH1⟫_ℝ =
        starRingEnd ℝ c * (⟪cylDt u.toH1, cylDt v.toH1⟫_ℝ + ⟪cylGradX u.toH1, cylGradX v.toH1⟫_ℝ)
      have hsmul : (c • u.toSubmodule).1 = c • u.toH1 := rfl
      rw [hsmul, cylDt_smul, cylGradX_smul, inner_smul_left, inner_smul_left]
      ring }

instance : NormedAddCommGroup (H11TermZero Omega T) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (H11TermZero Omega T) _
    h11TermZeroAddCommGroup (h11TermZeroModule (Omega := Omega) (T := T))
    (h11TermZeroCore (Omega := Omega) (T := T))

instance : Module ℝ (H11TermZero Omega T) :=
  h11TermZeroModule (Omega := Omega) (T := T)

instance : InnerProductSpace ℝ (H11TermZero Omega T) :=
  InnerProductSpace.ofCore
    (@InnerProductSpace.Core.toCore ℝ (H11TermZero Omega T) _
      h11TermZeroAddCommGroup (h11TermZeroModule (Omega := Omega) (T := T))
      (h11TermZeroCore (Omega := Omega) (T := T)))

@[simp]
theorem H11TermZero.toH1_add (u v : H11TermZero Omega T) :
    (u + v).toH1 = u.toH1 + v.toH1 := by
  change (u.toSubmodule + v.toSubmodule).1 = u.toH1 + v.toH1
  rfl

@[simp]
theorem H11TermZero.toH1_sub (u v : H11TermZero Omega T) :
    (u - v).toH1 = u.toH1 - v.toH1 := by
  change (u.toSubmodule - v.toSubmodule).1 = u.toH1 - v.toH1
  rfl

@[simp]
theorem H11TermZero.toH1_smul (c : ℝ) (u : H11TermZero Omega T) :
    (c • u).toH1 = c • u.toH1 := by
  change (c • u.toSubmodule).1 = c • u.toH1
  rfl

theorem norm_sq_h11TermZero_eq (w : H11TermZero Omega T) :
    ‖w‖ ^ 2 = ‖cylDt w.toH1‖ ^ 2 + ‖cylGradX w.toH1‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪cylDt w.toH1, cylDt w.toH1⟫_ℝ + ⟪cylGradX w.toH1, cylGradX w.toH1⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem norm_h11TermZero_eq (w : H11TermZero Omega T) :
    ‖w‖ = √(‖cylDt w.toH1‖ ^ 2 + ‖cylGradX w.toH1‖ ^ 2) := by
  rw [← norm_sq_h11TermZero_eq, Real.sqrt_sq (norm_nonneg w)]

instance : CompleteSpace (H11InitZero Omega T) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u_seq hu_cauchy ↦ ?_
  have hsub_cauchy : CauchySeq (fun n : ℕ ↦ (u_seq n).toSubmodule) := by
    rw [Metric.cauchySeq_iff] at hu_cauchy ⊢
    intro ε hε
    let C : ℝ := √(1 + T ^ 2 / 2)
    have hC_pos : 0 < C := Real.sqrt_pos.2 (by positivity)
    obtain ⟨N, hN⟩ := hu_cauchy (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff := hN m hm n hn
    rw [dist_eq_norm] at hdiff ⊢
    have hsq : ‖(u_seq m).toH1 - (u_seq n).toH1‖ ^ 2 ≤ (C * ‖u_seq m - u_seq n‖) ^ 2 := by
      let a : ℝ := ‖cylVal ((u_seq m).toH1 - (u_seq n).toH1)‖ ^ 2
      let b : ℝ := ‖cylGradX ((u_seq m).toH1 - (u_seq n).toH1)‖ ^ 2
      let c : ℝ := ‖cylDt ((u_seq m).toH1 - (u_seq n).toH1)‖ ^ 2
      have h1 : ‖(u_seq m).toH1 - (u_seq n).toH1‖ ^ 2 = a + b + c :=
        norm_sq_h1Cylinder_eq _
      have h2 : a ≤ T ^ 2 / 2 * c := by
        have h := norm_cylVal_sq_le_of_hasZeroInitTrace (u_seq m - u_seq n).hasZeroInitTrace
        rwa [H11InitZero.toH1_sub] at h
      have h3 : ‖u_seq m - u_seq n‖ ^ 2 = c + b := by
        have h := norm_sq_h11InitZero_eq (u_seq m - u_seq n)
        rwa [H11InitZero.toH1_sub] at h
      have hb_nn : 0 ≤ b := sq_nonneg _
      rw [mul_pow, Real.sq_sqrt (by positivity), h1, h3]
      nlinarith
    have hle : ‖(u_seq m).toH1 - (u_seq n).toH1‖ ≤ C * ‖u_seq m - u_seq n‖ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    calc ‖(u_seq m).toSubmodule - (u_seq n).toSubmodule‖
        = ‖(u_seq m).toH1 - (u_seq n).toH1‖ := rfl
      _ ≤ C * ‖u_seq m - u_seq n‖ := hle
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdiff hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hsub_cauchy
  refine ⟨⟨u_lim⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hu_lim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu_lim ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiff := hN n hn
  rw [dist_eq_norm] at hdiff ⊢
  have hsq : ‖u_seq n - ⟨u_lim⟩‖ ^ 2 ≤ ‖(u_seq n).toH1 - u_lim.1‖ ^ 2 := by
    let a : ℝ := ‖cylVal ((u_seq n).toH1 - u_lim.1)‖ ^ 2
    let b : ℝ := ‖cylGradX ((u_seq n).toH1 - u_lim.1)‖ ^ 2
    let c : ℝ := ‖cylDt ((u_seq n).toH1 - u_lim.1)‖ ^ 2
    have h1 : ‖(u_seq n).toH1 - u_lim.1‖ ^ 2 = a + b + c :=
      norm_sq_h1Cylinder_eq _
    have h3 : ‖u_seq n - ⟨u_lim⟩‖ ^ 2 = c + b := by
      have h := norm_sq_h11InitZero_eq (u_seq n - ⟨u_lim⟩)
      rwa [H11InitZero.toH1_sub] at h
    have ha_nn : 0 ≤ a := sq_nonneg _
    rw [h1, h3]
    linarith
  have hle : ‖u_seq n - ⟨u_lim⟩‖ ≤ ‖(u_seq n).toH1 - u_lim.1‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  exact hle.trans_lt hdiff

instance : CompleteSpace (H11TermZero Omega T) := by
  refine Metric.complete_of_cauchySeq_tendsto fun w_seq hw_cauchy ↦ ?_
  have hsub_cauchy : CauchySeq (fun n : ℕ ↦ (w_seq n).toSubmodule) := by
    rw [Metric.cauchySeq_iff] at hw_cauchy ⊢
    intro ε hε
    let C : ℝ := √(1 + T ^ 2 / 2)
    have hC_pos : 0 < C := Real.sqrt_pos.2 (by positivity)
    obtain ⟨N, hN⟩ := hw_cauchy (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff := hN m hm n hn
    rw [dist_eq_norm] at hdiff ⊢
    have hsq : ‖(w_seq m).toH1 - (w_seq n).toH1‖ ^ 2 ≤ (C * ‖w_seq m - w_seq n‖) ^ 2 := by
      let a : ℝ := ‖cylVal ((w_seq m).toH1 - (w_seq n).toH1)‖ ^ 2
      let b : ℝ := ‖cylGradX ((w_seq m).toH1 - (w_seq n).toH1)‖ ^ 2
      let c : ℝ := ‖cylDt ((w_seq m).toH1 - (w_seq n).toH1)‖ ^ 2
      have h1 : ‖(w_seq m).toH1 - (w_seq n).toH1‖ ^ 2 = a + b + c :=
        norm_sq_h1Cylinder_eq _
      have h2 : a ≤ T ^ 2 / 2 * c := by
        have h := norm_cylVal_sq_le_of_hasZeroTermTrace (w_seq m - w_seq n).hasZeroTermTrace
        rwa [H11TermZero.toH1_sub] at h
      have h3 : ‖w_seq m - w_seq n‖ ^ 2 = c + b := by
        have h := norm_sq_h11TermZero_eq (w_seq m - w_seq n)
        rwa [H11TermZero.toH1_sub] at h
      have hb_nn : 0 ≤ b := sq_nonneg _
      rw [mul_pow, Real.sq_sqrt (by positivity), h1, h3]
      nlinarith
    have hle : ‖(w_seq m).toH1 - (w_seq n).toH1‖ ≤ C * ‖w_seq m - w_seq n‖ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    calc ‖(w_seq m).toSubmodule - (w_seq n).toSubmodule‖
        = ‖(w_seq m).toH1 - (w_seq n).toH1‖ := rfl
      _ ≤ C * ‖w_seq m - w_seq n‖ := hle
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdiff hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  obtain ⟨w_lim, hw_lim⟩ := cauchySeq_tendsto_of_complete hsub_cauchy
  refine ⟨⟨w_lim⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hw_lim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hw_lim ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiff := hN n hn
  rw [dist_eq_norm] at hdiff ⊢
  have hsq : ‖w_seq n - ⟨w_lim⟩‖ ^ 2 ≤ ‖(w_seq n).toH1 - w_lim.1‖ ^ 2 := by
    let a : ℝ := ‖cylVal ((w_seq n).toH1 - w_lim.1)‖ ^ 2
    let b : ℝ := ‖cylGradX ((w_seq n).toH1 - w_lim.1)‖ ^ 2
    let c : ℝ := ‖cylDt ((w_seq n).toH1 - w_lim.1)‖ ^ 2
    have h1 : ‖(w_seq n).toH1 - w_lim.1‖ ^ 2 = a + b + c :=
      norm_sq_h1Cylinder_eq _
    have h3 : ‖w_seq n - ⟨w_lim⟩‖ ^ 2 = c + b := by
      have h := norm_sq_h11TermZero_eq (w_seq n - ⟨w_lim⟩)
      rwa [H11TermZero.toH1_sub] at h
    have ha_nn : 0 ≤ a := sq_nonneg _
    rw [h1, h3]
    linarith
  have hle : ‖w_seq n - ⟨w_lim⟩‖ ≤ ‖(w_seq n).toH1 - w_lim.1‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  exact hle.trans_lt hdiff

/-- The space-time bilinear form (`zank:einf:aH1`)
$a_{H^1}(v, w) = \int_0^T \int_\Omega (-\partial_t v(x,t)\partial_t w(x,t) +
\nabla_x v(x,t)\cdot\nabla_x w(x,t))\,dx\,dt$
for $v \in H^{1,1}_{0;0,}(Q)$ and $w \in H^{1,1}_{0;,0}(Q)$. -/
def aH1 (v : H11InitZero Omega T) (w : H11TermZero Omega T) : ℝ :=
  -⟪cylDt v.toH1, cylDt w.toH1⟫_ℝ + ⟪cylGradX v.toH1, cylGradX w.toH1⟫_ℝ

theorem abs_aH1_le (v : H11InitZero Omega T) (w : H11TermZero Omega T) :
    |aH1 v w| ≤ ‖v‖ * ‖w‖ := by
  have h1 : |aH1 v w| ≤
      ‖cylDt v.toH1‖ * ‖cylDt w.toH1‖ + ‖cylGradX v.toH1‖ * ‖cylGradX w.toH1‖ := by
    rw [aH1]
    calc |-⟪cylDt v.toH1, cylDt w.toH1⟫_ℝ + ⟪cylGradX v.toH1, cylGradX w.toH1⟫_ℝ|
        ≤ |-⟪cylDt v.toH1, cylDt w.toH1⟫_ℝ| + |⟪cylGradX v.toH1, cylGradX w.toH1⟫_ℝ| :=
          abs_add_le _ _
      _ = |⟪cylDt v.toH1, cylDt w.toH1⟫_ℝ| + |⟪cylGradX v.toH1, cylGradX w.toH1⟫_ℝ| := by
          rw [abs_neg]
      _ ≤ ‖cylDt v.toH1‖ * ‖cylDt w.toH1‖ + ‖cylGradX v.toH1‖ * ‖cylGradX w.toH1‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
  have hsq : (‖cylDt v.toH1‖ * ‖cylDt w.toH1‖ + ‖cylGradX v.toH1‖ * ‖cylGradX w.toH1‖) ^ 2 ≤
      (‖v‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, norm_sq_h11InitZero_eq, norm_sq_h11TermZero_eq]
    nlinarith [sq_nonneg (‖cylDt v.toH1‖ * ‖cylGradX w.toH1‖ - ‖cylGradX v.toH1‖ * ‖cylDt w.toH1‖)]
  have hpow : |aH1 v w| ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 :=
    (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans hsq
  nlinarith [abs_nonneg (aH1 v w), mul_nonneg (norm_nonneg v) (norm_nonneg w)]

/-- Continuous bilinear operator $a_{H^1} : H^{1,1}_{0;0,}(Q) \to_L (H^{1,1}_{0;,0}(Q) \to_L
\mathbb{R})$ (`zank:einf:aH1`). -/
def aH1Bilin : H11InitZero Omega T →L[ℝ] H11TermZero Omega T →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun v ↦
        { toFun := fun w ↦ aH1 v w
          map_add' := fun w₁ w₂ ↦ by
            simp only [aH1, H11TermZero.toH1_add, cylDt_add, cylGradX_add, inner_add_right]
            ring
          map_smul' := fun c w ↦ by
            simp only [aH1, H11TermZero.toH1_smul, cylDt_smul, cylGradX_smul, inner_smul_right,
              RingHom.id_apply]
            ring }
      map_add' := fun v₁ v₂ ↦ by
        refine LinearMap.ext fun w ↦ ?_
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        simp only [aH1, H11InitZero.toH1_add, cylDt_add, cylGradX_add, inner_add_left]
        ring
      map_smul' := fun c v ↦ by
        refine LinearMap.ext fun w ↦ ?_
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        simp only [aH1, H11InitZero.toH1_smul, cylDt_smul, cylGradX_smul, inner_smul_left,
          starRingEnd_apply, star_trivial]
        ring }
    1
    fun v w ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      simpa only [one_mul] using abs_aH1_le v w

theorem aH1Bilin_apply (v : H11InitZero Omega T) (w : H11TermZero Omega T) :
    aH1Bilin v w = aH1 v w := by
  rfl

theorem aH1Bilin_flip_apply (v : H11InitZero Omega T) (w : H11TermZero Omega T) :
    aH1Bilin.flip w v = aH1 v w := by
  rfl

/-- Standard $H^1(Q)$ space-time variational formulation (`zank:einf:VFH1`):
$u \in H^{1,1}_{0;0,}(Q)$ solves the wave equation with source term $f \in L^2(Q)$ if
$\forall w \in H^{1,1}_{0;,0}(Q),\; a_{H^1}(u, w) = \langle f, w \rangle_{L^2(Q)}$. -/
def IsWaveH1Solution (f : L2Cylinder Omega T) (u : H11InitZero Omega T) : Prop :=
  ∀ w : H11TermZero Omega T, aH1 u w = ⟪f, cylVal w.toH1⟫_ℝ

end H11InnerProduct

@[simp]
theorem aH1_def (v : H11InitZero Omega T) (w : H11TermZero Omega T) :
    aH1 v w = -⟪cylDt v.toH1, cylDt w.toH1⟫_ℝ + ⟪cylGradX v.toH1, cylGradX w.toH1⟫_ℝ := by
  rfl

@[simp]
theorem isWaveH1Solution_iff (f : L2Cylinder Omega T) (u : H11InitZero Omega T) :
    IsWaveH1Solution f u ↔ ∀ w : H11TermZero Omega T, aH1 u w = ⟪f, cylVal w.toH1⟫_ℝ := by
  rfl

end AnisotropicHilbert

end Papers.arxiv_2512_23807

end

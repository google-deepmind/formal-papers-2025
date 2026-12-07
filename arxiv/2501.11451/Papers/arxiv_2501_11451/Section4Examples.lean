module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, "A Novel Interpretation of
   the Radon Transform's Ray- and Pixel-Driven Discretizations under Balanced Resolutions",
   arXiv:2501.11451 (v1), https://arxiv.org/abs/2501.11451, DOI:
   https://doi.org/10.1007/978-3-031-92366-1_11. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11451.Defs
public import Papers.arxiv_2501_11451.GridGeometry
public import Papers.arxiv_2501_11451.WeightsAndLemma1
public import Papers.arxiv_2501_11451.ContinuousOperators

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 4: Insights into Weight Functions via Analytical Examples

This module formalizes the analytical examples and identities of Richard Huber's
*A Novel Interpretation of the Radon Transform's Ray- and Pixel-Driven Discretizations under
Balanced Resolutions* (`arXiv:2501.11451v1`), Section 4, using only standard Lean axioms.

## Main declarations

- `equispacedPhi`, `equispacedDiscretization`, `angleWidth_equispaced`: equispaced angular grid
  $\phi_q = \pi q / N_\phi$ and uniform angular width $|\Phi_q| = \pi / N_\phi$.
- `convBackprojFun_at_pixelCenter`: pointwise evaluation of the convolutional backprojection at
  spatial pixel centers $x_{ij}$.
- `example1_continuous_backproj`, `example1_convBackproj_at_center`,
  `example1_pixelBackproj_exact`: constant sinogram $g \equiv 1$.
- `example2Sinogram`, `example2_continuous_backproj`, `example2_convBackproj_at_center`,
  `example2_pixelBackproj_exact`, `example2_rayBackproj_asymptotic`: single-angle sinogram
  $g_{\hat q} = |\Phi_{\hat q}|^{-1} \chi_{\Phi_{\hat q} \times (-1, 1)}$.
- `example3Sinogram`, `example3_continuous_backproj`, `example3_pixelBackproj_at_center`,
  `example3_pixelBackproj_error`, `counterexample_example3_unscaled_formula`,
  `example3_unshifted_cos_sum`, `example3_shifted_cos_sum`: linear sinogram $g(\phi, s) = s$,
  sharp angular-width-weighted pixel-driven formulas, refutation of the unscaled formula omitting
  $|\Phi_q|$, and exact equispaced unshifted versus half-step shifted cosine sums.
-/

public section

namespace Papers.arxiv_2501_11451

open MeasureTheory Set Filter
open scoped Real ENNReal InnerProductSpace BigOperators

/-! ### Equispaced angular discretization -/

/-- Equispaced projection angle $\phi_q = \pi q / N_\phi$ for $q \in [N_\phi]$. -/
noncomputable def equispacedPhi (Nphi : ℕ) (q : Fin Nphi) : ℝ :=
  Real.pi * (q : ℝ) / (Nphi : ℝ)

lemma equispacedPhi_def (Nphi : ℕ) (q : Fin Nphi) :
    equispacedPhi Nphi q = Real.pi * (q : ℝ) / (Nphi : ℝ) := by rfl

/-- Discretization grid with equispaced angles $\phi_q = \pi q / N_\phi$. -/
@[expose] noncomputable def equispacedDiscretization (Nx Ns Nphi : ℕ)
    (hNx : 0 < Nx) (hNs : 0 < Ns) (hNphi : 0 < Nphi) : Discretization where
  Nx := Nx
  hNx := hNx
  Ns := Ns
  hNs := hNs
  Nphi := Nphi
  hNphi := hNphi
  phi := equispacedPhi Nphi
  hphi_strictMono := by
    intro a b hab
    have hN : (0 : ℝ) < (Nphi : ℝ) := Nat.cast_pos.mpr hNphi
    rw [equispacedPhi_def, equispacedPhi_def]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hab) Real.pi_pos) hN
  hphi_nonneg := fun q ↦ by
    rw [equispacedPhi_def]
    exact div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  hphi_lt_pi := fun q ↦ by
    have hN : (0 : ℝ) < (Nphi : ℝ) := Nat.cast_pos.mpr hNphi
    rw [equispacedPhi_def, div_lt_iff₀ hN]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr q.2) Real.pi_pos

@[simp]
theorem equispacedDiscretization_Nx (Nx Ns Nphi : ℕ)
    (hNx : 0 < Nx) (hNs : 0 < Ns) (hNphi : 0 < Nphi) :
    (equispacedDiscretization Nx Ns Nphi hNx hNs hNphi).Nx = Nx := by rfl

@[simp]
theorem equispacedDiscretization_Ns (Nx Ns Nphi : ℕ)
    (hNx : 0 < Nx) (hNs : 0 < Ns) (hNphi : 0 < Nphi) :
    (equispacedDiscretization Nx Ns Nphi hNx hNs hNphi).Ns = Ns := by rfl

@[simp]
theorem equispacedDiscretization_Nphi (Nx Ns Nphi : ℕ)
    (hNx : 0 < Nx) (hNs : 0 < Ns) (hNphi : 0 < Nphi) :
    (equispacedDiscretization Nx Ns Nphi hNx hNs hNphi).Nphi = Nphi := by rfl

@[simp]
theorem equispacedDiscretization_phi (Nx Ns Nphi : ℕ)
    (hNx : 0 < Nx) (hNs : 0 < Ns) (hNphi : 0 < Nphi) (q : Fin Nphi) :
    (equispacedDiscretization Nx Ns Nphi hNx hNs hNphi).phi q = equispacedPhi Nphi q := by rfl

private lemma angleLeft_equispaced (Nx Ns Nphi : ℕ)
    (hNx : 0 < Nx) (hNs : 0 < Ns) (hNphi : 0 < Nphi) (q : Fin Nphi) :
    (equispacedDiscretization Nx Ns Nphi hNx hNs hNphi).angleLeft q =
      Real.pi * ((q : ℝ) - 1 / 2) / (Nphi : ℝ) := by
  have hN : (Nphi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNphi.ne'
  have hphi : ∀ r : Fin (equispacedDiscretization Nx Ns Nphi hNx hNs hNphi).Nphi,
      (equispacedDiscretization Nx Ns Nphi hNx hNs hNphi).phi r =
        Real.pi * (r.1 : ℝ) / (Nphi : ℝ) := fun _ ↦ rfl
  rw [Discretization.angleLeft_def (equispacedDiscretization Nx Ns Nphi hNx hNs hNphi) q]
  split_ifs with hq0
  · simp only [hphi, equispacedDiscretization_phi, equispacedPhi_def, equispacedDiscretization_Nphi,
      hq0, Nat.cast_zero, Nat.cast_sub (Nat.succ_le_of_lt hNphi), Nat.cast_one]
    field_simp [hN]
    ring
  · have hq1 : 1 ≤ q.1 := Nat.pos_of_ne_zero hq0
    simp only [hphi, equispacedDiscretization_phi, equispacedPhi_def, Nat.cast_sub hq1,
      Nat.cast_one]
    field_simp [hN]
    ring

private lemma angleRight_equispaced (Nx Ns Nphi : ℕ)
    (hNx : 0 < Nx) (hNs : 0 < Ns) (hNphi : 0 < Nphi) (q : Fin Nphi) :
    (equispacedDiscretization Nx Ns Nphi hNx hNs hNphi).angleRight q =
      Real.pi * ((q : ℝ) + 1 / 2) / (Nphi : ℝ) := by
  have hN : (Nphi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNphi.ne'
  have hphi : ∀ r : Fin (equispacedDiscretization Nx Ns Nphi hNx hNs hNphi).Nphi,
      (equispacedDiscretization Nx Ns Nphi hNx hNs hNphi).phi r =
        Real.pi * (r.1 : ℝ) / (Nphi : ℝ) := fun _ ↦ rfl
  rw [Discretization.angleRight_def (equispacedDiscretization Nx Ns Nphi hNx hNs hNphi) q]
  split_ifs with hq
  · simp only [hphi, equispacedDiscretization_phi, equispacedPhi_def, Nat.cast_add, Nat.cast_one]
    field_simp [hN]
    ring
  · have hq_not : ¬ q.1 + 1 < Nphi := hq
    have hq_eq : (q : ℝ) + 1 = (Nphi : ℝ) := by
      have hval : q.1 + 1 = Nphi := by have := q.2; omega
      exact_mod_cast hval
    simp only [hphi, equispacedDiscretization_phi, equispacedPhi_def, Nat.cast_zero]
    field_simp [hN]
    linarith

/-- Every angular pixel of an equispaced discretization has width $\pi / N_\phi$. -/
theorem angleWidth_equispaced (Nx Ns Nphi : ℕ)
    (hNx : 0 < Nx) (hNs : 0 < Ns) (hNphi : 0 < Nphi) (q : Fin Nphi) :
    (equispacedDiscretization Nx Ns Nphi hNx hNs hNphi).angleWidth q = Real.pi / (Nphi : ℝ) := by
  have hN : (Nphi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNphi.ne'
  rw [Discretization.angleWidth_def (equispacedDiscretization Nx Ns Nphi hNx hNs hNphi) q,
    angleRight_equispaced, angleLeft_equispaced]
  field_simp [hN]
  ring

/-! ### Pointwise evaluation of convolutional backprojection at pixel centers -/

private lemma index_eq_of_center_mem_pixelSquare (d : Discretization) {i i' : Fin d.Nx}
    (h : |(((i : ℝ) + 1 / 2) * d.δx - 1) - (((i' : ℝ) + 1 / 2) * d.δx - 1)| ≤ d.δx / 2) :
    i' = i := by
  have hdx := d.δx_pos
  have hdiff : (((i : ℝ) + 1 / 2) * d.δx - 1) - (((i' : ℝ) + 1 / 2) * d.δx - 1) =
      ((i : ℝ) - (i' : ℝ)) * d.δx := by ring
  rw [hdiff, abs_mul, abs_of_pos hdx] at h
  have hlt : |(i : ℝ) - (i' : ℝ)| < 1 := by nlinarith
  rw [abs_lt] at hlt
  have h1 : i.1 < i'.1 + 1 := by exact_mod_cast (show (i : ℝ) < (i' : ℝ) + 1 by linarith)
  have h2 : i'.1 < i.1 + 1 := by exact_mod_cast (show (i' : ℝ) < (i : ℝ) + 1 by linarith)
  exact Fin.ext (by omega)

private lemma pixelCenter_mem_pixelSquare_iff (d : Discretization) (i j i' j' : Fin d.Nx) :
    d.pixelCenter i j ∈ d.pixelSquare i' j' ↔ i' = i ∧ j' = j := by
  constructor
  · intro h
    rw [d.mem_pixelSquare_iff, d.pixelCenter_ofLp_zero, d.pixelCenter_ofLp_zero,
      d.pixelCenter_ofLp_one, d.pixelCenter_ofLp_one] at h
    exact ⟨index_eq_of_center_mem_pixelSquare d h.1, index_eq_of_center_mem_pixelSquare d h.2⟩
  · rintro ⟨rfl, rfl⟩
    exact d.pixelCenter_mem_pixelSquare _ _

/-- Pointwise evaluation of the convolutional backprojection at a spatial pixel center $x_{ij}$. -/
theorem convBackprojFun_at_pixelCenter (d : Discretization) (ω : ℝ → ℝ → ℝ)
    (g : ℝ × ℝ → ℝ) (i j : Fin d.Nx) :
    convBackprojFun d ω g (d.pixelCenter i j) =
      ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns,
        ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
          ∫ ps in d.anglePixel q ×ˢ d.detPixel p, g ps ∂sinoMeasure := by
  rw [convBackprojFun_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [indicator_of_mem (d.pixelCenter_mem_pixelSquare i j), one_mul]
    · intro j' _ hj'
      have hnot : d.pixelCenter i j ∉ d.pixelSquare i j' :=
        fun h ↦ hj' ((pixelCenter_mem_pixelSquare_iff d i j i j').mp h).2
      rw [indicator_of_notMem hnot, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hnot : d.pixelCenter i j ∉ d.pixelSquare i' j' :=
      fun h ↦ hi' ((pixelCenter_mem_pixelSquare_iff d i j i' j').mp h).1
    rw [indicator_of_notMem hnot, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma detCenter_bounds_of_norm_le (d : Discretization) (q : Fin d.Nphi)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 1 - d.δs / 2) :
    d.detCenter ⟨0, d.hNs⟩ ≤ ⟪x, unitDir (d.phi q)⟫_ℝ ∧
      ⟪x, unitDir (d.phi q)⟫_ℝ ≤ d.detCenter ⟨d.Ns - 1, Nat.sub_lt d.hNs Nat.one_pos⟩ := by
  have habs : |⟪x, unitDir (d.phi q)⟫_ℝ| ≤ 1 - d.δs / 2 :=
    (abs_inner_unitDir_le_norm x (d.phi q)).trans hx
  rw [d.detCenter_zero, d.detCenter_last]
  exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩

private lemma sinoMeasure_real_prod_anglePixel_detPixel (d : Discretization)
    (q : Fin d.Nphi) (p : Fin d.Ns) :
    sinoMeasure.real (d.anglePixel q ×ˢ d.detPixel p) = d.angleWidth q * d.δs := by
  rw [Measure.real_def, d.sinoMeasure_prod_anglePixel_detPixel q p,
    ENNReal.toReal_ofReal (mul_nonneg (d.angleWidth_pos q).le d.δs_pos.le)]

/-! ### Example 1: Constant sinogram $g \equiv 1$ -/

/-- For the constant sinogram $g \equiv 1$, the continuous backprojection is identically $\pi$. -/
theorem example1_continuous_backproj (x : EuclideanSpace ℝ (Fin 2)) :
    backprojFun (fun _ ↦ (1 : ℝ)) x = Real.pi := by
  rw [backprojFun_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
    Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- At each pixel center $x_{ij}$, the convolutional backprojection of $g \equiv 1$ equals the
weighted angular-detector sum $\sum_{q,p} \delta_s |\Phi_q| \omega(\phi_q, x_{ij} \cdot
\vartheta_{\phi_q} - s_p)$. -/
theorem example1_convBackproj_at_center (d : Discretization) (ω : ℝ → ℝ → ℝ) (i j : Fin d.Nx) :
    convBackprojFun d ω (fun _ ↦ (1 : ℝ)) (d.pixelCenter i j) =
      ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns,
        d.δs * d.angleWidth q *
          ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) := by
  rw [convBackprojFun_at_pixelCenter d]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, sinoMeasure_real_prod_anglePixel_detPixel]
  ring

/-- The pixel-driven backprojection of $g \equiv 1$ is exact at every interior pixel center
satisfying $\|x_{ij}\| \le 1 - \delta_s / 2$. -/
theorem example1_pixelBackproj_exact (d : Discretization) (i j : Fin d.Nx)
    (hx : ‖d.pixelCenter i j‖ ≤ 1 - d.δs / 2) :
    pixelBackprojFun d (fun _ ↦ (1 : ℝ)) (d.pixelCenter i j) = Real.pi := by
  rw [pixelBackprojFun_def, example1_convBackproj_at_center]
  have hinner : ∀ q : Fin d.Nphi,
      ∑ p : Fin d.Ns, d.δs * d.angleWidth q *
          pixelWeight d (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) =
        d.angleWidth q := fun q ↦ by
    have ⟨hlo, hhi⟩ := detCenter_bounds_of_norm_le d q hx
    rw [← Finset.mul_sum, lemma1_pixel_sum_eq d hlo hhi]
    field_simp [d.δs_ne_zero]
  simp_rw [hinner]
  exact d.sum_angleWidth

/-! ### Example 2: Single-angle sinogram $g_{\hat q}$ -/

/-- Single-angle sinogram $g_{\hat q}(\phi, s) = |\Phi_{\hat q}|^{-1}$ on
$\Phi_{\hat q} \times (-1, 1)$ and $0$ elsewhere. -/
noncomputable def example2Sinogram (d : Discretization) (qHat : Fin d.Nphi) : ℝ × ℝ → ℝ :=
  fun ps ↦
    @ite _ (ps.1 ∈ d.anglePixel qHat ∧ ps.2 ∈ Ioo (-1 : ℝ) 1) (Classical.propDecidable _)
      (d.angleWidth qHat)⁻¹ 0

lemma example2Sinogram_def (d : Discretization) (qHat : Fin d.Nphi) :
    example2Sinogram d qHat =
      fun ps ↦
        @ite _ (ps.1 ∈ d.anglePixel qHat ∧ ps.2 ∈ Ioo (-1 : ℝ) 1) (Classical.propDecidable _)
          (d.angleWidth qHat)⁻¹ 0 := by rfl

theorem example2Sinogram_apply (d : Discretization) (qHat : Fin d.Nphi) (ps : ℝ × ℝ) :
    example2Sinogram d qHat ps =
      @ite _ (ps.1 ∈ d.anglePixel qHat ∧ ps.2 ∈ Ioo (-1 : ℝ) 1) (Classical.propDecidable _)
        (d.angleWidth qHat)⁻¹ 0 := by rfl

/-- For every point $x$ in the open unit disk $B(0, 1)$, the continuous backprojection of
$g_{\hat q}$ equals $1$. -/
theorem example2_continuous_backproj (d : Discretization) (qHat : Fin d.Nphi)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ < 1) :
    backprojFun (example2Sinogram d qHat) x = 1 := by
  classical
  rw [backprojFun_apply]
  have hfun : (fun φ : ℝ ↦ example2Sinogram d qHat (φ, ⟪x, unitDir φ⟫_ℝ)) =
      (d.anglePixel qHat).indicator (fun _ ↦ (d.angleWidth qHat)⁻¹) := by
    ext φ
    have hs : ⟪x, unitDir φ⟫_ℝ ∈ Ioo (-1 : ℝ) 1 :=
      mem_Ioo.mpr (abs_lt.mp ((abs_inner_unitDir_le_norm x φ).trans_lt hx))
    by_cases hφ : φ ∈ d.anglePixel qHat
    · simp [example2Sinogram_apply, hφ, hs]
    · simp [example2Sinogram_apply, hφ]
  rw [hfun, integral_indicator (d.measurableSet_anglePixel qHat),
    Measure.restrict_restrict (d.measurableSet_anglePixel qHat),
    Set.inter_eq_left.mpr (d.anglePixel_subset_Ico qHat),
    setIntegral_const, smul_eq_mul, Measure.real_def, d.volume_anglePixel qHat,
    ENNReal.toReal_ofReal (d.angleWidth_pos qHat).le,
    mul_inv_cancel₀ (d.angleWidth_pos qHat).ne']

private lemma setIntegral_example2Sinogram (d : Discretization) (qHat q : Fin d.Nphi)
    (p : Fin d.Ns) :
    ∫ ps in d.anglePixel q ×ˢ d.detPixel p, example2Sinogram d qHat ps ∂sinoMeasure =
      if q = qHat then d.δs else 0 := by
  have hmeas : MeasurableSet (d.anglePixel q ×ˢ d.detPixel p) :=
    (d.measurableSet_anglePixel q).prod (d.measurableSet_detPixel p)
  split_ifs with hq
  · subst hq
    have hae_sino : ∀ᵐ ps ∂sinoMeasure, ps ∈ sinoDomain := by
      rw [sinoMeasure_def]
      exact ae_restrict_mem measurableSet_sinoDomain
    have hae : ∀ᵐ ps ∂sinoMeasure, ps ∈ d.anglePixel q ×ˢ d.detPixel p →
        example2Sinogram d q ps = (d.angleWidth q)⁻¹ := by
      filter_upwards [hae_sino] with ps hps hmem
      rw [mem_sinoDomain_iff] at hps
      simp only [example2Sinogram_apply, hmem.1, mem_Ioo.mpr hps.2, and_self, ↓reduceIte]
    rw [setIntegral_congr_ae hmeas hae, setIntegral_const, smul_eq_mul,
      sinoMeasure_real_prod_anglePixel_detPixel]
    field_simp [(d.angleWidth_pos q).ne']
  · have hzero : ∀ ps ∈ d.anglePixel q ×ˢ d.detPixel p, example2Sinogram d qHat ps = 0 := by
      intro ps hps
      have hnot : ps.1 ∉ d.anglePixel qHat :=
        Set.disjoint_left.mp (d.anglePixel_pairwiseDisjoint hq) hps.1
      simp only [example2Sinogram_apply, hnot, false_and, ↓reduceIte]
    exact setIntegral_eq_zero_of_forall_eq_zero hzero

/-- At each pixel center $x_{ij}$, the convolutional backprojection of $g_{\hat q}$ reduces to
the single-angle detector sum $\sum_p \delta_s \omega(\phi_{\hat q}, x_{ij} \cdot
\vartheta_{\phi_{\hat q}} - s_p)$. -/
theorem example2_convBackproj_at_center (d : Discretization) (ω : ℝ → ℝ → ℝ)
    (qHat : Fin d.Nphi) (i j : Fin d.Nx) :
    convBackprojFun d ω (example2Sinogram d qHat) (d.pixelCenter i j) =
      ∑ p : Fin d.Ns,
        d.δs * ω (d.phi qHat) (⟪d.pixelCenter i j, unitDir (d.phi qHat)⟫_ℝ - d.detCenter p) := by
  rw [convBackprojFun_at_pixelCenter d, Finset.sum_eq_single qHat]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [setIntegral_example2Sinogram, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_comm]
  · intro q _ hq
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [setIntegral_example2Sinogram, ite_eq_right_iff.mpr fun h ↦ absurd h hq, mul_zero]
  · intro hq; exact absurd (Finset.mem_univ qHat) hq

/-- The pixel-driven backprojection of $g_{\hat q}$ is exact at every interior pixel center
satisfying $\|x_{ij}\| \le 1 - \delta_s / 2$. -/
theorem example2_pixelBackproj_exact (d : Discretization) (qHat : Fin d.Nphi) (i j : Fin d.Nx)
    (hx : ‖d.pixelCenter i j‖ ≤ 1 - d.δs / 2) :
    pixelBackprojFun d (example2Sinogram d qHat) (d.pixelCenter i j) = 1 := by
  rw [pixelBackprojFun_def, example2_convBackproj_at_center, ← Finset.mul_sum]
  have ⟨hlo, hhi⟩ := detCenter_bounds_of_norm_le d qHat hx
  rw [lemma1_pixel_sum_eq d hlo hhi, mul_one_div_cancel d.δs_ne_zero]

/-- Asymptotic accuracy of the ray-driven backprojection of $g_{\hat q}$ in the regime
$\delta_s \ll \delta_x$: the pointwise error at an interior pixel center is bounded by
$\sqrt{2}\,\delta_s / \delta_x$. -/
theorem example2_rayBackproj_asymptotic (d : Discretization) (qHat : Fin d.Nphi) (i j : Fin d.Nx)
    (hx : ‖d.pixelCenter i j‖ + Real.sqrt 2 / 2 * d.δx + d.δs ≤ 1) :
    |rayBackprojFun d (example2Sinogram d qHat) (d.pixelCenter i j) - 1| ≤
      Real.sqrt 2 * (d.δs / d.δx) := by
  rw [rayBackprojFun_def, example2_convBackproj_at_center]
  have hφ : d.phi qHat ∈ Ico 0 Real.pi := ⟨d.hphi_nonneg qHat, d.hphi_lt_pi qHat⟩
  have ht₀ : |⟪d.pixelCenter i j, unitDir (d.phi qHat)⟫_ℝ| + Real.sqrt 2 / 2 * d.δx + d.δs ≤ 1 :=
    by linarith [abs_inner_unitDir_le_norm (d.pixelCenter i j) (d.phi qHat)]
  have hbound := abs_unimodal_riemann_sum_sub_one_le
    (w := rayWeight d (d.phi qHat))
    (M := Real.sqrt 2 / d.δx)
    (R := Real.sqrt 2 / 2 * d.δx)
    (rayWeight_neg d (d.phi qHat))
    (rayWeight_nonneg d (d.phi qHat))
    (rayWeight_antitoneOn_Ici d hφ)
    (rayWeight_le_sqrt_two_div d (d.phi qHat))
    (integrable_rayWeight d hφ)
    (integral_rayWeight d hφ)
    (mul_nonneg (by positivity) d.δx_pos.le)
    (fun t ht ↦ rayWeight_eq_zero_of_sBar_lt d (d.phi qHat)
      ((sBar_le_sqrt_two_div_two d (d.phi qHat)).trans_lt ht))
    d ⟪d.pixelCenter i j, unitDir (d.phi qHat)⟫_ℝ ht₀
  calc |∑ p : Fin d.Ns, d.δs *
          rayWeight d (d.phi qHat)
            (⟪d.pixelCenter i j, unitDir (d.phi qHat)⟫_ℝ - d.detCenter p) - 1|
      ≤ d.δs * (Real.sqrt 2 / d.δx) := hbound
    _ = Real.sqrt 2 * (d.δs / d.δx) := by ring

/-! ### Example 3: Linear sinogram $g(\phi, s) = s$ -/

/-- Linear sinogram $g(\phi, s) = s$. -/
def example3Sinogram : ℝ × ℝ → ℝ := fun ps ↦ ps.2

lemma example3Sinogram_def : example3Sinogram = fun ps ↦ ps.2 := by rfl

@[simp]
theorem example3Sinogram_apply (ps : ℝ × ℝ) : example3Sinogram ps = ps.2 := by rfl

/-- The continuous backprojection of $g(\phi, s) = s$ evaluates to $2 x_1$. -/
theorem example3_continuous_backproj (x : EuclideanSpace ℝ (Fin 2)) :
    backprojFun example3Sinogram x = 2 * x.ofLp 1 := by
  rw [backprojFun_eq_intervalIntegral]
  simp_rw [example3Sinogram_apply, inner_eq_coord]
  have hcos : IntervalIntegrable (fun φ : ℝ ↦ x.ofLp 0 * Real.cos φ) volume 0 Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hsin : IntervalIntegrable (fun φ : ℝ ↦ x.ofLp 1 * Real.sin φ) volume 0 Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add hcos hsin,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_sin, Real.sin_pi, Real.sin_zero, Real.cos_zero, Real.cos_pi]
  ring

private lemma sinoMeasure_restrict_prod_eq (d : Discretization)
    (q : Fin d.Nphi) (p : Fin d.Ns) :
    sinoMeasure.restrict (d.anglePixel q ×ˢ d.detPixel p) =
      (volume.restrict (d.anglePixel q)).prod (volume.restrict (d.detPixel p)) := by
  have hdet_sub : d.detPixel p ⊆ Ico (-1 : ℝ) 1 := d.iUnion_detPixel ▸ subset_iUnion _ p
  have hae : (d.detPixel p ∩ Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] d.detPixel p := by
    rw [ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty],
      measure_mono_null (t := {(-1 : ℝ)}) (fun x ⟨hx1, hx2⟩ ↦ ?_) Real.volume_singleton⟩
    have hx_ico := hdet_sub hx1
    rw [mem_singleton_iff]
    by_contra hne
    exact hx2 ⟨hx1, lt_of_le_of_ne hx_ico.1 (Ne.symm hne), hx_ico.2⟩
  rw [sinoMeasure_def, Measure.restrict_restrict
      ((d.measurableSet_anglePixel q).prod (d.measurableSet_detPixel p)),
    sinoDomain_def, Set.prod_inter_prod, Set.inter_eq_left.mpr (d.anglePixel_subset_Ico q),
    Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_congr_set hae]

private lemma setIntegral_example3Sinogram (d : Discretization)
    (q : Fin d.Nphi) (p : Fin d.Ns) :
    ∫ ps in d.anglePixel q ×ˢ d.detPixel p, example3Sinogram ps ∂sinoMeasure =
      d.angleWidth q * (d.δs * d.detCenter p) := by
  rw [sinoMeasure_restrict_prod_eq]
  have hmul : (fun ps : ℝ × ℝ ↦ example3Sinogram ps) = fun ps ↦ (1 : ℝ) * ps.2 := by
    ext ps; simp
  rw [hmul, integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun s : ℝ ↦ s)]
  have h1 : ∫ _ in d.anglePixel q, (1 : ℝ) = d.angleWidth q := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, d.volume_anglePixel q,
      ENNReal.toReal_ofReal (d.angleWidth_pos q).le]
  have h2 : ∫ s in d.detPixel p, s = d.δs * d.detCenter p := by
    rw [d.detPixel_def, setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [d.δs_pos])]
    rw [integral_id]
    ring
  rw [h1, h2]

/-- Sharp angular-width-weighted pixel-driven backprojection formula for $g(\phi, s) = s$ at
every interior pixel center satisfying $\|x_{ij}\| \le 1 - \delta_s / 2$. -/
theorem example3_pixelBackproj_at_center (d : Discretization) (i j : Fin d.Nx)
    (hx : ‖d.pixelCenter i j‖ ≤ 1 - d.δs / 2) :
    pixelBackprojFun d example3Sinogram (d.pixelCenter i j) =
      ∑ q : Fin d.Nphi, d.angleWidth q *
        ((d.pixelCenter i j).ofLp 0 * Real.cos (d.phi q) +
          (d.pixelCenter i j).ofLp 1 * Real.sin (d.phi q)) := by
  rw [pixelBackprojFun_def, convBackprojFun_at_pixelCenter]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have ⟨hlo, hhi⟩ := detCenter_bounds_of_norm_le d q hx
  calc ∑ p : Fin d.Ns,
        pixelWeight d (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
          ∫ ps in d.anglePixel q ×ˢ d.detPixel p, example3Sinogram ps ∂sinoMeasure
      = ∑ p : Fin d.Ns, d.angleWidth q *
          (d.δs * pixelWeight d (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
            d.detCenter p) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [setIntegral_example3Sinogram]; ring
    _ = d.angleWidth q *
          ∑ p : Fin d.Ns, d.δs *
            pixelWeight d (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
              d.detCenter p := (Finset.mul_sum _ _ _).symm
    _ = d.angleWidth q * ⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ := by
          rw [lemma1_pixel_linear_interp d hlo hhi]
    _ = d.angleWidth q *
          ((d.pixelCenter i j).ofLp 0 * Real.cos (d.phi q) +
            (d.pixelCenter i j).ofLp 1 * Real.sin (d.phi q)) := by
          rw [inner_eq_coord]

/-- Exact error decomposition of the pixel-driven backprojection for $g(\phi, s) = s$ in terms of
the angular Riemann sums for $\cos$ and $\sin$. -/
theorem example3_pixelBackproj_error (d : Discretization) (i j : Fin d.Nx)
    (hx : ‖d.pixelCenter i j‖ ≤ 1 - d.δs / 2) :
    backprojFun example3Sinogram (d.pixelCenter i j) -
        pixelBackprojFun d example3Sinogram (d.pixelCenter i j) =
      -(d.pixelCenter i j).ofLp 0 * (∑ q : Fin d.Nphi, d.angleWidth q * Real.cos (d.phi q)) +
        (d.pixelCenter i j).ofLp 1 * (2 - ∑ q : Fin d.Nphi, d.angleWidth q * Real.sin (d.phi q)) :=
  by
  rw [example3_continuous_backproj, example3_pixelBackproj_at_center d i j hx]
  have hsplit : (∑ q : Fin d.Nphi, d.angleWidth q *
        ((d.pixelCenter i j).ofLp 0 * Real.cos (d.phi q) +
          (d.pixelCenter i j).ofLp 1 * Real.sin (d.phi q))) =
      (d.pixelCenter i j).ofLp 0 * (∑ q : Fin d.Nphi, d.angleWidth q * Real.cos (d.phi q)) +
        (d.pixelCenter i j).ofLp 1 * (∑ q : Fin d.Nphi, d.angleWidth q * Real.sin (d.phi q)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsplit]
  ring

/-- Counterexample refuting the unscaled formula for the pixel-driven backprojection of
$g(\phi, s) = s$ omitting the angular pixel width factors $|\Phi_q|$. -/
theorem counterexample_example3_unscaled_formula :
    ∃ (d : Discretization) (i j : Fin d.Nx),
      ‖d.pixelCenter i j‖ ≤ 1 - d.δs / 2 ∧
      pixelBackprojFun d example3Sinogram (d.pixelCenter i j) ≠
        ∑ q : Fin d.Nphi,
          ((d.pixelCenter i j).ofLp 0 * Real.cos (d.phi q) +
            (d.pixelCenter i j).ofLp 1 * Real.sin (d.phi q)) := by
  let d := equispacedDiscretization 4 4 2 (by decide) (by decide) (by decide)
  let i : Fin d.Nx := ⟨2, by decide⟩
  let j : Fin d.Nx := ⟨2, by decide⟩
  have hδx : d.δx = 1 / 2 := by
    simp only [d, Discretization.δx_def, equispacedDiscretization_Nx]; norm_num
  have hδs : d.δs = 1 / 2 := by
    simp only [d, Discretization.δs_def, equispacedDiscretization_Ns]; norm_num
  have hx0 : (d.pixelCenter i j).ofLp 0 = 1 / 4 := by
    simp only [d, i, Discretization.pixelCenter_ofLp_zero, hδx]; norm_num
  have hx1 : (d.pixelCenter i j).ofLp 1 = 1 / 4 := by
    simp only [d, j, Discretization.pixelCenter_ofLp_one, hδx]; norm_num
  have hnorm : ‖d.pixelCenter i j‖ ≤ 1 - d.δs / 2 := by
    have hsq : ‖d.pixelCenter i j‖ ^ 2 ≤ (1 - d.δs / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hx0, hx1, hδs]
      norm_num
    nlinarith [norm_nonneg (d.pixelCenter i j), hδs]
  refine ⟨d, i, j, hnorm, ?_⟩
  rw [example3_pixelBackproj_at_center d i j hnorm]
  have hw : ∀ q : Fin 2, d.angleWidth q = Real.pi / 2 := fun q ↦ by
    simpa [d] using angleWidth_equispaced 4 4 2 (by decide) (by decide) (by decide) q
  have hphi0 : d.phi (0 : Fin 2) = 0 := by
    simp [d, equispacedPhi_def]
  have hphi1 : d.phi (1 : Fin 2) = Real.pi / 2 := by
    simp [d, equispacedPhi_def]
  have hlhs : (∑ q : Fin d.Nphi, d.angleWidth q *
      ((d.pixelCenter i j).ofLp 0 * Real.cos (d.phi q) +
        (d.pixelCenter i j).ofLp 1 * Real.sin (d.phi q))) = Real.pi / 4 := by
    change (∑ q : Fin 2, _) = _
    rw [Fin.sum_univ_two]
    simp only [hw, hphi0, hphi1, hx0, hx1, Real.cos_zero, Real.sin_zero,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hrhs : (∑ q : Fin d.Nphi,
      ((d.pixelCenter i j).ofLp 0 * Real.cos (d.phi q) +
        (d.pixelCenter i j).ofLp 1 * Real.sin (d.phi q))) = 1 / 2 := by
    change (∑ q : Fin 2, _) = _
    rw [Fin.sum_univ_two]
    simp only [hphi0, hphi1, hx0, hx1, Real.cos_zero, Real.sin_zero,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  rw [hlhs, hrhs]
  linarith [Real.pi_gt_three]

/-- For equispaced unshifted angles $\phi_q = \pi q / N_\phi$, the unweighted cosine sum equals
$1$ (so the angular Riemann sum $\sum_q |\Phi_q| \cos(\phi_q) = \pi / N_\phi$). -/
theorem example3_unshifted_cos_sum {Nphi : ℕ} (hNphi : 0 < Nphi) :
    ∑ q : Fin Nphi, Real.cos (Real.pi * (q : ℝ) / (Nphi : ℝ)) = 1 := by
  set θ : ℝ := Real.pi / (Nphi : ℝ)
  have hN : (0 : ℝ) < (Nphi : ℝ) := Nat.cast_pos.mpr hNphi
  have hN_ge : (1 : ℝ) ≤ (Nphi : ℝ) := by exact_mod_cast hNphi
  have hsin_pos : 0 < Real.sin (θ / 2) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have hle : θ / 2 ≤ Real.pi / 2 := by
      have : Real.pi / (2 * (Nphi : ℝ)) ≤ Real.pi / (2 * 1) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
      simpa [θ, div_div, mul_comm] using this
    linarith [Real.pi_pos]
  have h2sin_ne : 2 * Real.sin (θ / 2) ≠ 0 := (mul_pos two_pos hsin_pos).ne'
  have htele : 2 * Real.sin (θ / 2) *
      ∑ q : Fin Nphi, Real.cos (Real.pi * (q : ℝ) / (Nphi : ℝ)) = 2 * Real.sin (θ / 2) := by
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ 2 * Real.sin (θ / 2) * Real.cos (Real.pi * (k : ℝ) / (Nphi : ℝ))) Nphi]
    have hterm : ∀ k ∈ Finset.range Nphi,
        2 * Real.sin (θ / 2) * Real.cos (Real.pi * (k : ℝ) / (Nphi : ℝ)) =
          Real.sin (((k + 1 : ℕ) : ℝ) * θ - θ / 2) - Real.sin ((k : ℝ) * θ - θ / 2) := by
      intro k _
      have harg : Real.pi * (k : ℝ) / (Nphi : ℝ) = (k : ℝ) * θ := by
        simp only [θ]; ring
      have harg1 : ((k + 1 : ℕ) : ℝ) * θ - θ / 2 = (k : ℝ) * θ + θ / 2 := by
        push_cast; ring
      rw [harg, harg1, Real.sin_add, Real.sin_sub]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun k : ℕ ↦ Real.sin ((k : ℝ) * θ -
      θ / 2))]
    have hNθ : (Nphi : ℝ) * θ = Real.pi := mul_div_cancel₀ Real.pi hN.ne'
    rw [hNθ, Nat.cast_zero, zero_mul, zero_sub, Real.sin_pi_sub, Real.sin_neg]
    ring
  exact mul_left_cancel₀ h2sin_ne (by simpa [mul_one] using htele)

/-- For half-step shifted equispaced angles $\phi_q = \pi (q + 1/2) / N_\phi$, the cosine sum
vanishes identically by midpoint symmetry about $\pi / 2$. -/
theorem example3_shifted_cos_sum {Nphi : ℕ} (hNphi : 0 < Nphi) :
    ∑ q : Fin Nphi, Real.cos (Real.pi * ((q : ℝ) + 1 / 2) / (Nphi : ℝ)) = 0 := by
  have hN : (Nphi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNphi.ne'
  have hsym : ∑ q : Fin Nphi, Real.cos (Real.pi * ((q : ℝ) + 1 / 2) / (Nphi : ℝ)) =
      -(∑ q : Fin Nphi, Real.cos (Real.pi * ((q : ℝ) + 1 / 2) / (Nphi : ℝ))) := by
    calc ∑ q : Fin Nphi, Real.cos (Real.pi * ((q : ℝ) + 1 / 2) / (Nphi : ℝ))
        = ∑ q : Fin Nphi, Real.cos (Real.pi * ((q.rev : ℝ) + 1 / 2) / (Nphi : ℝ)) :=
            (Equiv.sum_comp Fin.revPerm _).symm
      _ = ∑ q : Fin Nphi, -Real.cos (Real.pi * ((q : ℝ) + 1 / 2) / (Nphi : ℝ)) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            have hrev : (q.rev : ℝ) = (Nphi : ℝ) - 1 - (q : ℝ) := by
              rw [Fin.val_rev, Nat.cast_sub q.2, Nat.cast_succ]
              ring
            have harg : Real.pi * ((q.rev : ℝ) + 1 / 2) / (Nphi : ℝ) =
                Real.pi - Real.pi * ((q : ℝ) + 1 / 2) / (Nphi : ℝ) := by
              rw [hrev]; field_simp [hN]; ring
            rw [harg, Real.cos_pi_sub]
      _ = -(∑ q : Fin Nphi, Real.cos (Real.pi * ((q : ℝ) + 1 / 2) / (Nphi : ℝ))) := by
            rw [Finset.sum_neg_distrib]
  linarith

end Papers.arxiv_2501_11451

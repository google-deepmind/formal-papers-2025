module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingliang Du, Hua Wang, "Homogeneous
   fractional integral operators on weighted Lebesgue, Morrey and Campanato spaces",
   arXiv:2510.00426v1, https://arxiv.org/abs/2510.00426. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00426.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Kernel Estimates for Homogeneous Fractional Integrals

Polar-coordinate integration, local $L^\ell$ kernel bounds, annulus translation bounds under the
$L^s$-Dini condition $\mathfrak{D}_s$, and dyadic annulus difference bounds under the
$L^{s;\beta}$-Dini condition $\mathfrak{D}_{s;\beta}$ for homogeneous fractional integral kernels
$\Omega(x - y) / |x - y|^{n - \alpha}$ on $\mathbb{R}^n$.

## Main declarations

* `Papers.arxiv_2510_00426.ae_volume_of_ae_sphereMeasure_of_isHomogeneousDegZero`,
  `Papers.arxiv_2510_00426.lintegral_mul_norm_of_isHomogeneousDegZero`,
  `Papers.arxiv_2510_00426.eLpNorm_ball_of_isHomogeneousDegZero`: polar-coordinate
  factorization and ball $L^s$ bounds for degree-zero homogeneous functions.
* `Papers.arxiv_2510_00426.eLpNorm_div_rpow_ball_eq`,
  `Papers.arxiv_2510_00426.exists_eLpNorm_div_rpow_ball_le`,
  `Papers.arxiv_2510_00426.exists_setLIntegral_div_rpow_ball_rpow_le`: local $L^\ell$
  estimates for $\Omega(x - y) / |x - y|^{n - \alpha}$ on balls.
* `Papers.arxiv_2510_00426.exists_eLpNorm_kernel_sub_annulus_le`,
  `Papers.arxiv_2510_00426.exists_setLIntegral_kernel_sub_annulus_rpow_le`: $L^s$ annulus
  translation estimate under the $L^s$-Dini condition $\mathfrak{D}_s$.
* `Papers.arxiv_2510_00426.exists_eLpNorm_kernel_sub_center_dyadicAnnulus_le`,
  `Papers.arxiv_2510_00426.exists_eLpNorm_kernel_sub_dyadicAnnulus_le`: dyadic annulus
  difference estimates under the $L^{s;\beta}$-Dini condition $\mathfrak{D}_{s;\beta}$.

## Source correspondence

* Section 3, Lemma 3.1 (`Yang2.tex:268--274`):
  `eLpNorm_div_rpow_ball_eq`, `exists_eLpNorm_div_rpow_ball_le`, and
  `exists_setLIntegral_div_rpow_ball_rpow_le`.
* Section 3, Lemma 3.2 (`Yang2.tex:297--308`):
  `exists_eLpNorm_kernel_sub_annulus_le` and `exists_setLIntegral_kernel_sub_annulus_rpow_le`.
* Section 3, Lemma 3.3 (`Yang2.tex:311--325`):
  `exists_eLpNorm_kernel_sub_center_dyadicAnnulus_le` and
  `exists_eLpNorm_kernel_sub_dyadicAnnulus_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology RealInnerProductSpace

namespace Papers.arxiv_2510_00426

/-! ### 1. Polar-Coordinate Integration and Ball $L^s$ Bounds -/

private theorem eLpNorm_eq_lintegral_rpow_enorm' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ = (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_eLpNorm' hp0 hptop hf, eLpNorm'_eq_lintegral_eNorm]

private theorem aestronglyMeasurable_kernel_sub_right {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ_homog : IsHomogeneousDegZero Ω)
    (hΩ_meas : AEStronglyMeasurable Ω (sphereMeasure n)) (y : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable (fun x ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α)) volume := by
  have hvol := AEStronglyMeasurable.aestronglyMeasurable_volume_of_isHomogeneousDegZero
    hn hΩ_homog hΩ_meas
  exact ((hvol.comp_measurePreserving (measurePreserving_sub_right volume y)).aemeasurable.div
    ((measurable_norm.comp (measurable_id.sub measurable_const)).pow_const
      ((n : ℝ) - α)).aemeasurable).aestronglyMeasurable

/-- A degree-zero homogeneous predicate that holds almost everywhere with respect to
`sphereMeasure n` ($n \ge 1$) also holds almost everywhere with respect to Lebesgue measure. -/
theorem ae_volume_of_ae_sphereMeasure_of_isHomogeneousDegZero {n : ℕ} (hn : 1 ≤ n)
    {P : EuclideanSpace ℝ (Fin n) → Prop}
    (hP_homog : ∀ (t : ℝ), 0 < t → ∀ x, P (t • x) ↔ P x)
    (hP : ∀ᵐ x' ∂sphereMeasure n, P x') :
    ∀ᵐ x ∂volume, P x := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hpush : sphereMeasure n = (volume : Measure E).toSphere.map (↑) := by
    have h := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)
    rw [finrank_euclideanSpace_fin] at h; exact h
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  let N_sph : Set (Metric.sphere (0 : E) 1) := ((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' N
  have hN_sph_null : (volume : Measure E).toSphere N_sph = 0 := by
    rw [← Measure.map_apply measurable_subtype_coe hN_meas, ← hpush]; exact hN_null
  let Mp : Set (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) := N_sph ×ˢ Set.univ
  have hMp_meas : MeasurableSet Mp :=
    (hN_meas.preimage measurable_subtype_coe).prod MeasurableSet.univ
  have hpre_null :
      (volume : Measure E).comap ((↑) : ({0}ᶜ : Set E) → E)
        (homeomorphUnitSphereProd E ⁻¹' Mp) = 0 := by
    rw [(volume : Measure E).measurePreserving_homeomorphUnitSphereProd.measure_preimage
        hMp_meas.nullMeasurableSet, Measure.prod_prod, hN_sph_null, zero_mul]
  let C : Set E := ((↑) : ({0}ᶜ : Set E) → E) '' (homeomorphUnitSphereProd E ⁻¹' Mp)
  have hC_null : volume C = 0 := by
    rwa [(MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl).comap_apply]
      at hpre_null
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_)
    (measure_union_null (measure_singleton (0 : E)) hC_null)
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  · refine Or.inr ⟨⟨x, hx0⟩, ⟨hN_sub ?_, trivial⟩, rfl⟩
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, homeomorphUnitSphereProd_apply_fst_coe,
      hP_homog ‖x‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hx0)) x] using hx

/-- Polar-coordinate factorization of the lower Lebesgue integral of a product $g(x) \varphi(\|x\|)$
on $\mathbb{R}^n$ ($n \ge 1$), where $g : \mathbb{R}^n \to [0, \infty]$ is measurable and
homogeneous of degree zero and $\varphi : \mathbb{R} \to [0, \infty]$ is measurable. -/
theorem lintegral_mul_norm_of_isHomogeneousDegZero {n : ℕ} (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hg_meas : Measurable g)
    (hg_homog : ∀ (t : ℝ), 0 < t → ∀ x, g (t • x) = g x)
    {φ : ℝ → ℝ≥0∞} (hφ_meas : Measurable φ) :
    ∫⁻ x, g x * φ ‖x‖ ∂volume =
      (∫⁻ x', g x' ∂sphereMeasure n) *
        ∫⁻ r in Set.Ioi (0 : ℝ), φ r * ENNReal.ofReal (r ^ (n - 1)) ∂volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hpush : sphereMeasure n = (volume : Measure E).toSphere.map (↑) := by
    have h := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)
    rw [finrank_euclideanSpace_fin] at h; exact h
  have hcompl_eq : ∫⁻ x : E, g x * φ ‖x‖ ∂volume =
      ∫⁻ x : ({0}ᶜ : Set E), g (x : E) * φ ‖(x : E)‖
        ∂((volume : Measure E).comap ((↑) : ({0}ᶜ : Set E) → E)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl
        (fun x : E ↦ g x * φ ‖x‖)]
    have h0 : ∫⁻ x in ({0} : Set E), g x * φ ‖x‖ ∂volume = 0 :=
      setLIntegral_measure_zero ({0} : Set E) (fun x : E ↦ g x * φ ‖x‖) (measure_singleton (0 : E))
    have hadd := lintegral_add_compl (μ := (volume : Measure E))
      (fun x : E ↦ g x * φ ‖x‖) (measurableSet_singleton (0 : E))
    rw [h0, zero_add] at hadd
    exact hadd.symm
  rw [hcompl_eq]
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  let F : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun p ↦ g (p.1 : E) * φ (p.2 : ℝ)
  have hcomp : ∀ x : ({0}ᶜ : Set E), g (x : E) * φ ‖(x : E)‖ =
      F (homeomorphUnitSphereProd E x) := fun x ↦ by
    simp only [F, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    rw [hg_homog ‖(x : E)‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr x.2)) (x : E)]
  simp_rw [hcomp]
  rw [hmp.lintegral_comp_emb (homeomorphUnitSphereProd E).measurableEmbedding]
  have hprod := lintegral_prod_mul (μ := (volume : Measure E).toSphere)
    (ν := Measure.volumeIoiPow (n - 1))
    (hg_meas.comp measurable_subtype_coe).aemeasurable
    (hφ_meas.comp measurable_subtype_coe).aemeasurable
  dsimp only [F]
  rw [show (fun b : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ g (b.1 : E) * φ (b.2 : ℝ)) =
      fun b ↦ (g ∘ Subtype.val) b.1 * (φ ∘ Subtype.val) b.2 from rfl, hprod]
  congr 1
  · rw [hpush, lintegral_map hg_meas measurable_subtype_coe]; rfl
  · rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀
      ((measurable_subtype_coe.pow_const (n - 1)).ennreal_ofReal.aemeasurable)
      (hφ_meas.comp measurable_subtype_coe).aemeasurable,
      ← lintegral_subtype_comap measurableSet_Ioi (fun r ↦ φ r * ENNReal.ofReal (r ^ (n - 1)))]
    exact lintegral_congr fun r ↦ by simp [mul_comm]

/-- Ball $L^s$ estimate for a degree-zero homogeneous function on $\mathbb{R}^n$ ($n \ge 1$) for
all $1 \le s \le \infty$ and $R > 0$. At $s = \infty$, $(1 / s.\mathrm{toReal}) = 0$, so both the
dimension prefactor and the radial power reduce to $1$. -/
theorem eLpNorm_ball_of_isHomogeneousDegZero {n : ℕ} (hn : 1 ≤ n) {s : ℝ≥0∞} (hs : 1 ≤ s)
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsHomogeneousDegZero Ω)
    (hmeas : AEStronglyMeasurable Ω (sphereMeasure n)) {R : ℝ} (hR : 0 < R) :
    eLpNorm Ω s (volume.restrict (Metric.ball 0 R)) ≤
      ENNReal.ofReal ((n : ℝ)⁻¹ ^ (1 / s.toReal)) *
        eLpNorm Ω s (sphereMeasure n) *
        ENNReal.ofReal (R ^ ((n : ℝ) / s.toReal)) := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨Ω₀, hΩ₀_meas, hΩ₀_homog, hΩ₀_sph, hΩ₀_vol⟩ := hΩ.exists_measurable_ae_eq hn hmeas
  rw [eLpNorm_congr_ae (ae_restrict_of_ae hΩ₀_vol.symm), eLpNorm_congr_ae hΩ₀_sph.symm]
  by_cases hstop : s = ∞
  · subst hstop
    simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul, mul_one]
    rw [eLpNorm_exponent_top hΩ₀_meas.aestronglyMeasurable,
      eLpNorm_exponent_top hΩ₀_meas.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le _ (ae_restrict_of_ae ?_)
    exact ae_volume_of_ae_sphereMeasure_of_isHomogeneousDegZero hn
      (fun t ht x ↦ by simp only [hΩ₀_homog t ht x]) ae_le_eLpNormEssSup
  · have hp_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hstop
    rw [eLpNorm_eq_lintegral_rpow_enorm' hs0 hstop hΩ₀_meas.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm' hs0 hstop hΩ₀_meas.aestronglyMeasurable]
    have hball_eq :
        ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖Ω₀ x‖ₑ ^ s.toReal ∂volume =
          ∫⁻ x, (‖Ω₀ x‖ₑ ^ s.toReal) *
            ((Set.Iio R).indicator (fun _ ↦ (1 : ℝ≥0∞)) ‖x‖) ∂volume := by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
      · simp [hx, show ‖x‖ < R by simpa [Metric.mem_ball, dist_zero_right] using hx]
      · simp [hx, show ¬ ‖x‖ < R by simpa [Metric.mem_ball, dist_zero_right] using hx]
    rw [hball_eq, lintegral_mul_norm_of_isHomogeneousDegZero hn
      (hΩ₀_meas.eNorm.pow_const s.toReal) (fun t ht x ↦ by rw [hΩ₀_homog t ht x])
      (measurable_const.indicator measurableSet_Iio)]
    have hrad :
        ∫⁻ r in Set.Ioi (0 : ℝ),
            (Set.Iio R).indicator (fun _ ↦ (1 : ℝ≥0∞)) r * ENNReal.ofReal (r ^ (n - 1)) ∂volume =
          ENNReal.ofReal (R ^ n / n) := by
      have hcongr :
          ∫⁻ r in Set.Ioi (0 : ℝ),
              (Set.Iio R).indicator (fun _ ↦ (1 : ℝ≥0∞)) r *
                ENNReal.ofReal (r ^ (n - 1)) ∂volume =
            ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (n - 1)) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun r ↦ ?_
        by_cases h1 : 0 < r <;> by_cases h2 : r < R <;> simp [h1, h2]
      rw [hcongr, TauCeti.lintegral_ofReal_pow_Ioo (n - 1) hR.le, Nat.sub_add_cancel hn]
      congr 2; exact_mod_cast Nat.sub_add_cancel hn
    rw [hrad, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le)]
    have hrpow : ENNReal.ofReal (R ^ n / n) ^ (1 / s.toReal) =
        ENNReal.ofReal ((n : ℝ)⁻¹ ^ (1 / s.toReal)) *
          ENNReal.ofReal (R ^ ((n : ℝ) / s.toReal)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg (pow_nonneg hR.le n) hn_pos.le)
            (one_div_nonneg.mpr hp_pos.le),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hn_pos.le) _)]
      congr 1
      rw [div_eq_mul_inv, Real.mul_rpow (pow_nonneg hR.le n) (inv_nonneg.mpr hn_pos.le), mul_comm,
        ← Real.rpow_natCast R n, ← Real.rpow_mul hR.le, mul_one_div]
    rw [hrpow, mul_left_comm, ← mul_assoc]

/-- Simplified ball $L^s$ bound dropping the dimension prefactor $(1 / n)^{1 / s} \le 1$. -/
theorem eLpNorm_ball_of_isHomogeneousDegZero_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ≥0∞} (hs : 1 ≤ s)
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsHomogeneousDegZero Ω)
    (hmeas : AEStronglyMeasurable Ω (sphereMeasure n)) {R : ℝ} (hR : 0 < R) :
    eLpNorm Ω s (volume.restrict (Metric.ball 0 R)) ≤
      eLpNorm Ω s (sphereMeasure n) * ENNReal.ofReal (R ^ ((n : ℝ) / s.toReal)) := by
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hpref : ENNReal.ofReal ((n : ℝ)⁻¹ ^ (1 / s.toReal)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one (inv_nonneg.mpr (by linarith))
      (inv_le_one_of_one_le₀ hn_ge1) (one_div_nonneg.mpr ENNReal.toReal_nonneg))
  calc eLpNorm Ω s (volume.restrict (Metric.ball 0 R))
      ≤ ENNReal.ofReal ((n : ℝ)⁻¹ ^ (1 / s.toReal)) * eLpNorm Ω s (sphereMeasure n) *
          ENNReal.ofReal (R ^ ((n : ℝ) / s.toReal)) :=
        eLpNorm_ball_of_isHomogeneousDegZero hn hs hΩ hmeas hR
    _ ≤ 1 * eLpNorm Ω s (sphereMeasure n) * ENNReal.ofReal (R ^ ((n : ℝ) / s.toReal)) := by gcongr
    _ = eLpNorm Ω s (sphereMeasure n) * ENNReal.ofReal (R ^ ((n : ℝ) / s.toReal)) := by
        rw [one_mul]

/-! ### 2. Local $L^\ell$ Integrability of Homogeneous Fractional Kernels -/

/-- Exact polar-coordinate evaluation of the $L^\ell$ seminorm of
$x \mapsto \Omega(x - y) / \|x - y\|^{n - \alpha}$ on the ball $B(y, R)$ for
$0 < \alpha < n$ and $1 \le \ell < n / (n - \alpha)$. -/
theorem eLpNorm_div_rpow_ball_eq {n : ℕ} {α ℓ : ℝ}
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ_homog : IsHomogeneousDegZero Ω)
    (hΩ_meas : AEStronglyMeasurable Ω (sphereMeasure n))
    (hα0 : 0 < α) (hαn : α < n) (hℓ1 : 1 ≤ ℓ)
    (hℓn : ℓ < (n : ℝ) / ((n : ℝ) - α))
    (y : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    eLpNorm (fun x ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α)) (ENNReal.ofReal ℓ)
        (volume.restrict (Metric.ball y R)) =
      ENNReal.ofReal (((n : ℝ) - ((n : ℝ) - α) * ℓ)⁻¹ ^ (1 / ℓ)) *
        eLpNorm Ω (ENNReal.ofReal ℓ) (sphereMeasure n) *
        ENNReal.ofReal (R ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  have hsub_pos : 0 < (n : ℝ) - α := sub_pos.mpr hαn
  have hℓ_pos : 0 < ℓ := zero_lt_one.trans_le hℓ1
  have hdenom_pos : 0 < (n : ℝ) - ((n : ℝ) - α) * ℓ := by
    have := (lt_div_iff₀ hsub_pos).mp hℓn; linarith
  have hp0 : ENNReal.ofReal ℓ ≠ 0 := (ENNReal.ofReal_pos.mpr hℓ_pos).ne'
  obtain ⟨Ω₀, hΩ₀_meas, hΩ₀_homog, hΩ₀_sph, hΩ₀_vol⟩ := hΩ_homog.exists_measurable_ae_eq hn hΩ_meas
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ Ω₀ z / ‖z‖ ^ ((n : ℝ) - α)
  have hf₀_meas : Measurable f₀ := hΩ₀_meas.div (measurable_norm.pow_const ((n : ℝ) - α))
  have hmp_sub := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin n))) y
  have hcongr_vol : (fun x ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α)) =ᵐ[volume]
      (fun x ↦ f₀ (x - y)) := by
    filter_upwards [hmp_sub.quasiMeasurePreserving.ae_eq_comp hΩ₀_vol] with x hx
    dsimp only [Function.comp_apply] at hx; dsimp only [f₀]; rw [hx]
  rw [eLpNorm_congr_ae (ae_restrict_of_ae hcongr_vol), eLpNorm_congr_ae hΩ₀_sph.symm]
  have hpre_ball : (fun x ↦ x - y) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R =
      Metric.ball y R := by ext x; simp [Metric.mem_ball, dist_eq_norm]
  have hmp_ball : MeasurePreserving (fun x ↦ x - y)
      (volume.restrict (Metric.ball y R)) (volume.restrict (Metric.ball 0 R)) :=
    hpre_ball ▸ hmp_sub.restrict_preimage measurableSet_ball
  rw [show (fun x ↦ f₀ (x - y)) = f₀ ∘ (fun x ↦ x - y) from rfl,
    eLpNorm_comp_measurePreserving hf₀_meas.aestronglyMeasurable hmp_ball,
    eLpNorm_eq_lintegral_rpow_enorm' hp0 ENNReal.ofReal_ne_top hf₀_meas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm' hp0 ENNReal.ofReal_ne_top hΩ₀_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hℓ_pos.le]
  let φ : ℝ → ℝ≥0∞ :=
    (Set.Ioo (0 : ℝ) R).indicator (fun r ↦ ENNReal.ofReal (r ^ (-(((n : ℝ) - α) * ℓ))))
  have hφ_meas : Measurable φ :=
    (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Ioo
  have hball_eq :
      ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖f₀ z‖ₑ ^ ℓ ∂volume =
        ∫⁻ z, (‖Ω₀ z‖ₑ ^ ℓ) * φ ‖z‖ ∂volume := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr_ae ?_
    have hne0 : ∀ᵐ z : EuclideanSpace ℝ (Fin n) ∂volume, z ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne0] with z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    by_cases hzb : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
    · have hmem : ‖z‖ ∈ Set.Ioo (0 : ℝ) R :=
        ⟨hz_pos, by simpa [Metric.mem_ball, dist_zero_right] using hzb⟩
      simp only [Set.indicator_of_mem hzb, φ, Set.indicator_of_mem hmem, f₀]
      have hpow_pos : 0 < ‖z‖ ^ ((n : ℝ) - α) := Real.rpow_pos_of_pos hz_pos _
      rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hpow_pos, div_eq_mul_inv,
        ENNReal.ofReal_mul (abs_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ hℓ_pos.le,
        ← Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hpow_pos.le) hℓ_pos.le,
        ← Real.rpow_neg hz_pos.le, ← Real.rpow_mul hz_pos.le, neg_mul]
    · have hge : ¬ ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hzb
      have hnmem : ‖z‖ ∉ Set.Ioo (0 : ℝ) R := fun h ↦ hge h.2
      simp [hzb, φ, hnmem]
  rw [hball_eq, lintegral_mul_norm_of_isHomogeneousDegZero hn (hΩ₀_meas.eNorm.pow_const ℓ)
    (fun t ht x ↦ by rw [hΩ₀_homog t ht x]) hφ_meas]
  have hrad :
      ∫⁻ r in Set.Ioi (0 : ℝ), φ r * ENNReal.ofReal (r ^ (n - 1)) ∂volume =
        ENNReal.ofReal (R ^ ((n : ℝ) - ((n : ℝ) - α) * ℓ) / ((n : ℝ) - ((n : ℝ) - α) * ℓ)) := by
    have hcongr :
        ∫⁻ r in Set.Ioi (0 : ℝ), φ r * ENNReal.ofReal (r ^ (n - 1)) ∂volume =
          ∫⁻ r in Set.Ioo (0 : ℝ) R,
            ENNReal.ofReal (r ^ ((n : ℝ) - 1 - ((n : ℝ) - α) * ℓ)) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      by_cases h1 : 0 < r <;> by_cases h2 : r < R
      · simp only [Set.indicator_of_mem (show r ∈ Set.Ioi (0 : ℝ) from h1),
          Set.indicator_of_mem (show r ∈ Set.Ioo (0 : ℝ) R from ⟨h1, h2⟩), φ]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h1.le _), ← Real.rpow_natCast r (n - 1),
          Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_add h1]
        congr 2; ring
      all_goals simp [h1, h2, φ]
    rw [hcongr, TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hR.le]
    have hadd : (n : ℝ) - 1 - ((n : ℝ) - α) * ℓ + 1 = (n : ℝ) - ((n : ℝ) - α) * ℓ := by ring
    rw [hadd]
  rw [hrad, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hℓ_pos.le)]
  have hfactor :
      ENNReal.ofReal (R ^ ((n : ℝ) - ((n : ℝ) - α) * ℓ) / ((n : ℝ) - ((n : ℝ) - α) * ℓ)) ^
          (1 / ℓ) =
        ENNReal.ofReal (((n : ℝ) - ((n : ℝ) - α) * ℓ)⁻¹ ^ (1 / ℓ)) *
          ENNReal.ofReal (R ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg (Real.rpow_nonneg hR.le _) hdenom_pos.le)
          (one_div_nonneg.mpr hℓ_pos.le),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hdenom_pos.le) _)]
    congr 1
    rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hR.le _) (inv_nonneg.mpr hdenom_pos.le),
      mul_comm, ← Real.rpow_mul hR.le]
    congr 2; field_simp [hℓ_pos.ne']
  rw [hfactor, mul_left_comm, ← mul_assoc]

/-- Local $L^\ell$ bound for the homogeneous fractional kernel
$x \mapsto \Omega(x - y) / \|x - y\|^{n - \alpha}$ on balls $B(y, R)$ in terms of
$\|\Omega\|_{L^s(\mathbb{S}^{n-1})}$ for $0 < \alpha < n$ and
$1 \le \ell < n / (n - \alpha) \le s \le \infty$. -/
theorem exists_eLpNorm_div_rpow_ball_le {n : ℕ} {α ℓ : ℝ} {s : ℝ≥0∞}
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ_homog : IsHomogeneousDegZero Ω) (hΩ_lp : MemLp Ω s (sphereMeasure n))
    (hα0 : 0 < α) (hαn : α < n) (hℓ1 : 1 ≤ ℓ)
    (hℓn : ℓ < (n : ℝ) / ((n : ℝ) - α))
    (hs : ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α)) ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : EuclideanSpace ℝ (Fin n)) {R : ℝ}, 0 < R →
      eLpNorm (fun x ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α)) (ENNReal.ofReal ℓ)
          (volume.restrict (Metric.ball y R)) ≤
        ENNReal.ofReal C * eLpNorm Ω s (sphereMeasure n) *
          ENNReal.ofReal (R ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  have hℓ_pos : 0 < ℓ := zero_lt_one.trans_le hℓ1
  have hdenom_pos : 0 < (n : ℝ) - ((n : ℝ) - α) * ℓ := by
    have := (lt_div_iff₀ (sub_pos.mpr hαn)).mp hℓn; linarith
  have hvol_pos : 0 < (sphereMeasure n Set.univ).toReal :=
    ENNReal.toReal_pos (sphereMeasure_univ_pos hn).ne' (measure_ne_top _ _)
  let C : ℝ := ((n : ℝ) - ((n : ℝ) - α) * ℓ)⁻¹ ^ (1 / ℓ) *
    (sphereMeasure n Set.univ).toReal ^ (1 / ℓ - 1 / s.toReal)
  refine ⟨C, mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr hdenom_pos) _)
    (Real.rpow_pos_of_pos hvol_pos _), fun y R hR ↦ ?_⟩
  rw [eLpNorm_div_rpow_ball_eq hΩ_homog hΩ_lp.aestronglyMeasurable hα0 hαn hℓ1 hℓn y hR]
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    ((ENNReal.ofReal_le_ofReal hℓn.le).trans hs) hΩ_lp.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hℓ_pos.le,
    show (sphereMeasure n Set.univ) ^ (1 / ℓ - 1 / s.toReal) =
      ENNReal.ofReal ((sphereMeasure n Set.univ).toReal ^ (1 / ℓ - 1 / s.toReal)) by
        rw [← ENNReal.ofReal_rpow_of_pos hvol_pos, ENNReal.ofReal_toReal (measure_ne_top _ _)]]
    at hholder
  calc ENNReal.ofReal (((n : ℝ) - ((n : ℝ) - α) * ℓ)⁻¹ ^ (1 / ℓ)) *
          eLpNorm Ω (ENNReal.ofReal ℓ) (sphereMeasure n) *
          ENNReal.ofReal (R ^ ((n : ℝ) / ℓ - ((n : ℝ) - α)))
      ≤ ENNReal.ofReal (((n : ℝ) - ((n : ℝ) - α) * ℓ)⁻¹ ^ (1 / ℓ)) *
          (eLpNorm Ω s (sphereMeasure n) *
            ENNReal.ofReal ((sphereMeasure n Set.univ).toReal ^ (1 / ℓ - 1 / s.toReal))) *
          ENNReal.ofReal (R ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) := by gcongr
    _ = ENNReal.ofReal C * eLpNorm Ω s (sphereMeasure n) *
          ENNReal.ofReal (R ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hdenom_pos.le) _)]; ring

/-- Explicit lower-Lebesgue-integral $1 / \ell$-power form of the local ball kernel estimate for
$0 < \alpha < n$ and $1 \le \ell < n / (n - \alpha) \le s \le \infty$. -/
theorem exists_setLIntegral_div_rpow_ball_rpow_le {n : ℕ} {α ℓ : ℝ} {s : ℝ≥0∞}
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ_homog : IsHomogeneousDegZero Ω) (hΩ_lp : MemLp Ω s (sphereMeasure n))
    (hα0 : 0 < α) (hαn : α < n) (hℓ1 : 1 ≤ ℓ)
    (hℓn : ℓ < (n : ℝ) / ((n : ℝ) - α))
    (hs : ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α)) ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : EuclideanSpace ℝ (Fin n)) {R : ℝ}, 0 < R →
      (∫⁻ x in Metric.ball y R, ‖Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α)‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) ≤
        ENNReal.ofReal C * eLpNorm Ω s (sphereMeasure n) *
          ENNReal.ofReal (R ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  have hℓ_pos : 0 < ℓ := zero_lt_one.trans_le hℓ1
  obtain ⟨C, hC, hbound⟩ := exists_eLpNorm_div_rpow_ball_le hΩ_homog hΩ_lp hα0 hαn hℓ1 hℓn hs
  refine ⟨C, hC, fun y R hR ↦ ?_⟩
  have hmeas := (aestronglyMeasurable_kernel_sub_right hn α hΩ_homog
    hΩ_lp.aestronglyMeasurable y).restrict (s := Metric.ball y R)
  have heq := eLpNorm_eq_lintegral_rpow_enorm' (ENNReal.ofReal_pos.mpr hℓ_pos).ne'
    ENNReal.ofReal_ne_top hmeas
  rw [ENNReal.toReal_ofReal hℓ_pos.le] at heq
  rw [← heq]
  exact hbound y hR

/-! ### 3. Annulus Translation Estimate Under the $L^s$-Dini Condition -/

/-- Auxiliary rotation in $\mathrm{SO}(\mathbb{R}^n)$ built as the product of hyperplane
reflections orthogonal to $v'$ and to $v' + u'$. -/
private noncomputable def pairRotationSO {n : ℕ}
    {v' u' : EuclideanSpace ℝ (Fin n)} (hv' : ‖v'‖ = 1) (hsum : v' + u' ≠ 0) :
    TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let e : E ≃ₗᵢ[ℝ] E := (ℝ ∙ v')ᗮ.reflection.trans (ℝ ∙ (v' + u'))ᗮ.reflection
  refine ⟨Unitary.linearIsometryEquiv.symm e, ?_⟩
  rw [TauCeti.mem_specialOrthogonalGroup_iff, Unitary.coe_symm_linearIsometryEquiv_apply,
    ContinuousLinearMap.det]
  change LinearMap.det (e.toLinearEquiv : E →ₗ[ℝ] E) = 1
  rw [← LinearEquiv.coe_det, LinearIsometryEquiv.toLinearEquiv_trans, LinearEquiv.det_trans,
    Units.val_mul, TauCeti.linearEquiv_det_reflection_orthogonal_singleton hsum,
    TauCeti.linearEquiv_det_reflection_orthogonal_singleton (fun h ↦ by simp [h] at hv')]
  norm_num

private theorem pairRotationSO_apply {n : ℕ}
    {v' u' : EuclideanSpace ℝ (Fin n)} (hv' : ‖v'‖ = 1) (hu' : ‖u'‖ = 1) (hsum : v' + u' ≠ 0) :
    ((pairRotationSO hv' hsum :
        unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) v' = u' := by
  change ((ℝ ∙ v')ᗮ.reflection.trans (ℝ ∙ (v' + u'))ᗮ.reflection) v' = u'
  rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  exact TauCeti.reflection_orthogonal_singleton_add_apply_neg (hv'.trans hu'.symm)

private theorem rotationDist_pairRotationSO_le {n : ℕ}
    {v' u' : EuclideanSpace ℝ (Fin n)} (hv' : ‖v'‖ = 1) (hu' : ‖u'‖ = 1) (hsum : v' + u' ≠ 0) :
    rotationDist (pairRotationSO hv' hsum) ≤ 4 * ‖u' - v'‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let m : E := ‖v' + u'‖⁻¹ • (v' + u')
  have hsum_pos : 0 < ‖v' + u'‖ := norm_pos_iff.mpr hsum
  have hm_norm : ‖m‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsum_pos.le), inv_mul_cancel₀ hsum_pos.ne']
  have hspan : ℝ ∙ m = ℝ ∙ (v' + u') :=
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hsum_pos.ne')) (v' + u')
  have hm_sub : ‖m - v'‖ ≤ ‖u' - v'‖ := by
    have hinner : 2 * ⟪m, v'⟫ = ‖v' + u'‖ := by
      have hsum_sq : ‖v' + u'‖ ^ 2 = 2 * (1 + ⟪u', v'⟫) := by
        rw [norm_add_sq_real, hv', hu', real_inner_comm v' u']; ring
      have hdot : ⟪v' + u', v'⟫ = 1 + ⟪u', v'⟫ := by
        rw [inner_add_left, real_inner_self_eq_norm_sq, hv', one_pow]
      calc 2 * ⟪m, v'⟫ = ‖v' + u'‖⁻¹ * (2 * (1 + ⟪u', v'⟫)) := by
            rw [real_inner_smul_left, hdot]; ring
        _ = ‖v' + u'‖⁻¹ * ‖v' + u'‖ ^ 2 := by rw [hsum_sq]
        _ = ‖v' + u'‖ := by field_simp [hsum_pos.ne']
    have hsq_m : ‖m - v'‖ ^ 2 = 2 - ‖v' + u'‖ := by
      rw [norm_sub_sq_real, hm_norm, hv', hinner]; ring
    have hpara : ‖v' + u'‖ ^ 2 + ‖u' - v'‖ ^ 2 = 4 := by
      rw [norm_add_sq_real, norm_sub_sq_real, hv', hu', real_inner_comm u' v']; ring
    have hsum_le : ‖v' + u'‖ ≤ 2 := (norm_add_le v' u').trans (by rw [hv', hu']; norm_num)
    exact le_of_sq_le_sq (by nlinarith [norm_nonneg (v' + u')]) (norm_nonneg _)
  rw [rotationDist_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  change ‖(ℝ ∙ (v' + u'))ᗮ.reflection ((ℝ ∙ v')ᗮ.reflection x) - x‖ ≤ 4 * ‖u' - v'‖ * ‖x‖
  have hrefl_m : (ℝ ∙ (v' + u'))ᗮ.reflection ((ℝ ∙ v')ᗮ.reflection x) =
      (ℝ ∙ m)ᗮ.reflection ((ℝ ∙ v')ᗮ.reflection x) := by congr! 2; rw [hspan]
  have hisom : ‖(ℝ ∙ m)ᗮ.reflection ((ℝ ∙ v')ᗮ.reflection x) - x‖ =
      ‖(ℝ ∙ v')ᗮ.reflection x - (ℝ ∙ m)ᗮ.reflection x‖ := by
    calc ‖(ℝ ∙ m)ᗮ.reflection ((ℝ ∙ v')ᗮ.reflection x) - x‖
        = ‖(ℝ ∙ m)ᗮ.reflection ((ℝ ∙ m)ᗮ.reflection ((ℝ ∙ v')ᗮ.reflection x) - x)‖ :=
          ((ℝ ∙ m)ᗮ.reflection.norm_map _).symm
      _ = ‖(ℝ ∙ v')ᗮ.reflection x - (ℝ ∙ m)ᗮ.reflection x‖ := by
          rw [map_sub, Submodule.reflection_reflection]
  rw [hrefl_m, hisom, TauCeti.reflection_orthogonal_singleton_apply hv' x,
    TauCeti.reflection_orthogonal_singleton_apply hm_norm x]
  have hdecomp : (x - (2 * ⟪v', x⟫) • v') - (x - (2 * ⟪m, x⟫) • m) =
      (2 * ⟪m - v', x⟫) • m + (2 * ⟪v', x⟫) • (m - v') := by
    rw [inner_sub_left, mul_sub, sub_smul, smul_sub]; abel
  rw [hdecomp]
  calc ‖(2 * ⟪m - v', x⟫) • m + (2 * ⟪v', x⟫) • (m - v')‖
      ≤ ‖(2 * ⟪m - v', x⟫) • m‖ + ‖(2 * ⟪v', x⟫) • (m - v')‖ := norm_add_le _ _
    _ = 2 * |⟪m - v', x⟫| * ‖m‖ + 2 * |⟪v', x⟫| * ‖m - v'‖ := by simp [norm_smul]
    _ ≤ 2 * (‖m - v'‖ * ‖x‖) * 1 + 2 * (‖v'‖ * ‖x‖) * ‖m - v'‖ := by
        rw [hm_norm]; gcongr <;> exact abs_real_inner_le_norm _ _
    _ = 4 * ‖m - v'‖ * ‖x‖ := by rw [hv']; ring
    _ ≤ 4 * ‖u' - v'‖ * ‖x‖ := by gcongr

/-- Compactness of `TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))`. -/
private theorem compactSpace_specialOrthogonalGroup (n : ℕ) :
    CompactSpace (TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hcomp_u : IsCompact (unitary (E →L[ℝ] E) : Set (E →L[ℝ] E)) := by
    have hclosed : IsClosed (unitary (E →L[ℝ] E) : Set (E →L[ℝ] E)) := by
      have hset : (unitary (E →L[ℝ] E) : Set (E →L[ℝ] E)) =
          {T | star T * T = 1} ∩ {T | T * star T = 1} := by ext T; exact Unitary.mem_iff
      rw [hset]
      exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
        (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
    have hsub : (unitary (E →L[ℝ] E) : Set (E →L[ℝ] E)) ⊆ Metric.closedBall 0 1 := fun T hT ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      simpa using (Unitary.norm_map (⟨T, hT⟩ : unitary (E →L[ℝ] E)) x).le
    exact (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset hclosed hsub
  have : CompactSpace (unitary (E →L[ℝ] E)) := isCompact_iff_compactSpace.mp hcomp_u
  have hclosed_so : IsClosed (TauCeti.specialOrthogonalGroup E : Set (unitary (E →L[ℝ] E))) := by
    have hset : (TauCeti.specialOrthogonalGroup E : Set (unitary (E →L[ℝ] E))) =
        {u : unitary (E →L[ℝ] E) | ((u : E →L[ℝ] E).det) = 1} := by
      ext u; exact TauCeti.mem_specialOrthogonalGroup_iff
    rw [hset]
    exact isClosed_eq ((ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := E)).comp
      continuous_subtype_val) continuous_const
  exact isCompact_iff_compactSpace.mp hclosed_so.isCompact

/-- Volume-packing doubling bound for a right-invariant measure on $\mathrm{SO}(\mathbb{R}^n)$. -/
private theorem rightHaar_doubling_rotationDist {n : ℕ}
    [MeasurableSpace (TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n)))]
    [BorelSpace (TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n)))]
    (μR : Measure (TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))))
    (hmp : ∀ g, MeasurePreserving (· * g) μR μR) {δ : ℝ} (hδ : 0 < δ) :
    μR {τ | rotationDist τ < δ / 2} ≤
      (5 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) : ℕ) *
        μR {ρ | rotationDist ρ < δ / 4} := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let X := E →L[ℝ] E
  let G := TauCeti.specialOrthogonalGroup E
  let coeX : G → X := fun g ↦ ((g : unitary X) : X)
  let U : Set G := {ρ | rotationDist ρ < δ / 4}
  let V : Set G := {τ | rotationDist τ < δ / 2}
  let d : ℕ := Module.finrank ℝ X
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let μX : Measure X := Measure.addHaar
  let P : Finset G → Prop := fun S ↦
    (∀ a ∈ S, a ∈ V) ∧ (S : Set G).Pairwise fun a b ↦ δ / 4 ≤ ‖coeX a - coeX b‖
  have hcard_le : ∀ S : Finset G, P S → S.card ≤ 5 ^ d := by
    intro S ⟨hSV, hsep⟩
    have hdisj : (S : Set G).PairwiseDisjoint (fun a ↦ Metric.ball (coeX a) (δ / 8)) := by
      intro a ha b hb hab
      rw [Function.onFun, Set.disjoint_left]
      intro z hza hzb
      have hlt : ‖coeX a - coeX b‖ < δ / 4 := by
        calc ‖coeX a - coeX b‖ = dist (coeX a) (coeX b) := (dist_eq_norm _ _).symm
          _ ≤ dist (coeX a) z + dist z (coeX b) := dist_triangle _ _ _
          _ = dist z (coeX a) + dist z (coeX b) := by rw [dist_comm]
          _ < δ / 8 + δ / 8 := add_lt_add (Metric.mem_ball.mp hza) (Metric.mem_ball.mp hzb)
          _ = δ / 4 := by ring
      exact not_lt_of_ge (hsep ha hb hab) hlt
    have hsub : ⋃ a ∈ S, Metric.ball (coeX a) (δ / 8) ⊆
        Metric.ball (ContinuousLinearMap.id ℝ E) (5 * δ / 8) := by
      intro z hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨a, ha, hza⟩ := hz
      rw [Metric.mem_ball] at hza ⊢
      calc dist z (ContinuousLinearMap.id ℝ E)
          ≤ dist z (coeX a) + dist (coeX a) (ContinuousLinearMap.id ℝ E) := dist_triangle _ _ _
        _ < δ / 8 + δ / 2 := add_lt_add hza (by rw [dist_eq_norm]; exact hSV a ha)
        _ = 5 * δ / 8 := by ring
    have hmeas_sum : (S.card : ℝ≥0∞) * μX (Metric.ball 0 (δ / 8)) ≤
        μX (Metric.ball 0 (5 * δ / 8)) := by
      calc (S.card : ℝ≥0∞) * μX (Metric.ball 0 (δ / 8))
          = ∑ a ∈ S, μX (Metric.ball (coeX a) (δ / 8)) := by
            simp [Measure.addHaar_ball_center]
        _ = μX (⋃ a ∈ S, Metric.ball (coeX a) (δ / 8)) :=
            (measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)).symm
        _ ≤ μX (Metric.ball (ContinuousLinearMap.id ℝ E) (5 * δ / 8)) := measure_mono hsub
        _ = μX (Metric.ball 0 (5 * δ / 8)) := Measure.addHaar_ball_center μX _ _
    have hball5 : Metric.ball (0 : X) (5 * δ / 8) = (5 : ℝ) • Metric.ball (0 : X) (δ / 8) := by
      rw [smul_ball (by norm_num : (5 : ℝ) ≠ 0) (0 : X) (δ / 8), smul_zero, Real.norm_ofNat]
      congr 1; ring
    rw [hball5, Measure.addHaar_smul_of_nonneg μX (by norm_num : (0 : ℝ) ≤ 5)] at hmeas_sum
    have hcard_enn : (S.card : ℝ≥0∞) ≤ ENNReal.ofReal ((5 : ℝ) ^ d) :=
      (ENNReal.mul_le_mul_iff_left (measure_ball_pos μX 0 (by positivity)).ne'
        measure_ball_lt_top.ne).mp hmeas_sum
    have h5d : ENNReal.ofReal ((5 : ℝ) ^ d) = ((5 ^ d : ℕ) : ℝ≥0∞) := by
      rw [← Nat.cast_ofNat (n := 5), ← Nat.cast_pow, ENNReal.ofReal_natCast]
    exact Nat.cast_le.mp (h5d ▸ hcard_enn)
  let Q : ℕ → Prop := fun k ↦ ∃ S : Finset G, P S ∧ S.card = k
  let m : ℕ := Nat.findGreatest Q (5 ^ d)
  obtain ⟨S, hPS, hScard⟩ := Nat.findGreatest_spec (P := Q) (m := 0) (Nat.zero_le _)
    ⟨∅, ⟨fun _ h ↦ by simp at h, by simp⟩, rfl⟩
  have hcover : V ⊆ ⋃ a ∈ S, (fun ρ : G ↦ ρ * a⁻¹) ⁻¹' U := by
    intro τ hτV
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_preimage, not_exists] at hnot
    have hτ_not_mem : τ ∉ S := fun hτS ↦ hnot τ hτS (by
      simpa [U, mul_inv_cancel, rotationDist_one] using div_pos hδ (by norm_num : (0 : ℝ) < 4))
    have hsep_new : ∀ a ∈ S, δ / 4 ≤ ‖coeX τ - coeX a‖ := by
      intro a ha; by_contra hlt; push Not at hlt
      have hdist_mul : rotationDist (τ * a⁻¹) ≤ ‖coeX τ - coeX a‖ := by
        rw [rotationDist_def]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
        let ea : E ≃ₗᵢ[ℝ] E := Unitary.linearIsometryEquiv (a : unitary X)
        change ‖coeX τ (ea.symm x) - x‖ ≤ ‖coeX τ - coeX a‖ * ‖x‖
        calc ‖coeX τ (ea.symm x) - x‖ = ‖(coeX τ - coeX a) (ea.symm x)‖ := by
              rw [sub_apply, show coeX a (ea.symm x) = x from ea.apply_symm_apply x]
          _ ≤ ‖coeX τ - coeX a‖ * ‖ea.symm x‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖coeX τ - coeX a‖ * ‖x‖ := by rw [ea.symm.norm_map]
      exact hnot a ha (hdist_mul.trans_lt hlt)
    have hP_ins : P (insert τ S) := by
      refine ⟨fun a ha ↦ (Finset.mem_insert.mp ha).elim (· ▸ hτV) (hPS.1 a), ?_⟩
      rw [Finset.coe_insert, Set.pairwise_insert]
      exact ⟨hPS.2, fun a ha _ ↦ ⟨hsep_new a ha, by rw [norm_sub_rev]; exact hsep_new a ha⟩⟩
    have hcard_ins : (insert τ S).card = m + 1 := by
      rw [Finset.card_insert_of_notMem hτ_not_mem, hScard]
    have hle_m : m + 1 ≤ m :=
      Nat.le_findGreatest (hcard_ins ▸ hcard_le (insert τ S) hP_ins) ⟨insert τ S, hP_ins, hcard_ins⟩
    omega
  have hU_meas : MeasurableSet U :=
    (isOpen_lt ((continuous_subtype_val.comp continuous_subtype_val).sub
      continuous_const).norm continuous_const).measurableSet
  calc μR V ≤ μR (⋃ a ∈ S, (fun ρ : G ↦ ρ * a⁻¹) ⁻¹' U) := measure_mono hcover
    _ ≤ ∑ a ∈ S, μR ((fun ρ : G ↦ ρ * a⁻¹) ⁻¹' U) := measure_biUnion_finset_le S _
    _ = (S.card : ℝ≥0∞) * μR U := by
        rw [Finset.sum_congr rfl fun a _ ↦ (hmp a⁻¹).measure_preimage hU_meas.nullMeasurableSet,
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((5 ^ d : ℕ) : ℝ≥0∞) * μR U := by gcongr; exact Nat.cast_le.mpr (hcard_le S hPS)

/-- Small-step angular translation estimate on the annulus $1/2 \le \|v\| < 3$ for a measurable
degree-zero homogeneous kernel $\Omega_0$, uniformly in $h$ with $\|h\| = \delta / 128$ and
$0 < \delta < 1 / 2$. -/
private theorem eLpNorm_sub_step_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ≥0∞} (hs : 1 < s)
    {Ω₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ₀_meas : Measurable Ω₀)
    (hΩ₀_homog : IsHomogeneousDegZero Ω₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
      ∀ h : EuclideanSpace ℝ (Fin n), ‖h‖ = δ / 128 →
      eLpNorm (fun v ↦ Ω₀ (v - h) - Ω₀ v) s
          (volume.restrict {v | 1 / 2 ≤ ‖v‖ ∧ ‖v‖ < 3}) ≤
        ENNReal.ofReal C * rotationModulus s Ω₀ (δ / 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let G := TauCeti.specialOrthogonalGroup E
  let X := E →L[ℝ] E
  let act : G → E → E := fun g x ↦ ((g : unitary X) : X) x
  let B : Set E := {v | 1 / 2 ≤ ‖v‖ ∧ ‖v‖ < 3}
  have hB_meas : MeasurableSet B :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have _ : CompactSpace G := compactSpace_specialOrthogonalGroup n
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts G := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μL : Measure G := Measure.haarMeasure K₀
  let μR : Measure G := μL.map Inv.inv
  have _ : IsFiniteMeasure μR := ⟨by
    rw [Measure.map_apply continuous_inv.measurable MeasurableSet.univ, Set.preimage_univ]
    exact Measure.haarMeasure_self.trans_lt ENNReal.one_lt_top⟩
  have hmp_right : ∀ g : G, MeasurePreserving (· * g) μR μR := fun g ↦ by
    refine ⟨(continuous_mul_const g).measurable, ?_⟩
    rw [Measure.map_map (continuous_mul_const g).measurable continuous_inv.measurable]
    have hcomp : ((· * g) ∘ Inv.inv : G → G) = Inv.inv ∘ (g⁻¹ * ·) := by ext x; simp
    rw [hcomp, ← Measure.map_map continuous_inv.measurable (continuous_const_mul g⁻¹).measurable,
      MeasureTheory.map_mul_left_eq_self μL g⁻¹]
  have hcont_dist : Continuous (rotationDist (n := n)) :=
    ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).norm
  have hcont_act : Continuous (fun p : G × E ↦ act p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk
        continuous_snd)
  have hμR_open_pos : ∀ {U : Set G}, IsOpen U → U.Nonempty → 0 < μR U := fun hU ⟨g, hg⟩ ↦ by
    rw [Measure.map_apply continuous_inv.measurable hU.measurableSet]
    exact (hU.preimage continuous_inv).measure_pos μL ⟨g⁻¹, by simpa using hg⟩
  have hrot_step : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 → ∀ {h : E}, ‖h‖ = δ / 128 →
      ∀ v ∈ B, ∃ σ : G, rotationDist σ ≤ δ / 8 ∧
        ∀ ρ : G, Ω₀ (act (ρ * σ⁻¹) (v - h)) = Ω₀ (act ρ v) := by
    intro δ hδ0 hδ12 h hh v hv
    have hv_pos : 0 < ‖v‖ := by linarith [hv.1]
    have hvh_pos : 0 < ‖v - h‖ := by have := norm_sub_norm_le v h; linarith [hv.1]
    let v' : E := ‖v‖⁻¹ • v
    let u' : E := ‖v - h‖⁻¹ • (v - h)
    have hv'_norm : ‖v'‖ = 1 := by simp [v', norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hu'_norm : ‖u'‖ = 1 := by simp [u', norm_smul, inv_mul_cancel₀ hvh_pos.ne']
    have huv_dist : ‖u' - v'‖ ≤ δ / 32 := by
      have hdecomp : u' - v' = ‖v‖⁻¹ • (-h) + ((‖v‖ - ‖v - h‖) / ‖v‖) • u' := by
        simp only [u', v', smul_smul]
        rw [show (‖v‖ - ‖v - h‖) / ‖v‖ * ‖v - h‖⁻¹ = ‖v - h‖⁻¹ - ‖v‖⁻¹ by
          field_simp [hv_pos.ne', hvh_pos.ne'], sub_smul, smul_sub, smul_sub, smul_neg]
        abel
      rw [hdecomp]
      calc ‖‖v‖⁻¹ • (-h) + ((‖v‖ - ‖v - h‖) / ‖v‖) • u'‖
          ≤ ‖‖v‖⁻¹ • (-h)‖ + ‖((‖v‖ - ‖v - h‖) / ‖v‖) • u'‖ := norm_add_le _ _
        _ = ‖v‖⁻¹ * ‖h‖ + |‖v‖ - ‖v - h‖| / ‖v‖ := by
            rw [norm_smul, norm_smul, norm_neg, hu'_norm, mul_one, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), abs_div, abs_of_pos hv_pos]
        _ ≤ ‖v‖⁻¹ * ‖h‖ + ‖h‖ / ‖v‖ := by
            gcongr
            exact (abs_norm_sub_norm_le v (v - h)).trans_eq (by rw [sub_sub_cancel])
        _ = 2 * ‖h‖ / ‖v‖ := by rw [inv_mul_eq_div]; ring
        _ ≤ 2 * (δ / 128) / (1 / 2) := by
            rw [hh]; exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hv.1
        _ = δ / 32 := by ring
    have hsum_ne : v' + u' ≠ 0 := fun h0 ↦ by
      have hu'_eq : u' = -v' := eq_neg_of_add_eq_zero_right h0
      have h2 : ‖u' - v'‖ = 2 := by
        rw [hu'_eq, ← neg_add', norm_neg, ← two_smul ℝ v', norm_smul, hv'_norm]; norm_num
      linarith
    let σ : G := pairRotationSO hv'_norm hsum_ne
    refine ⟨σ, (rotationDist_pairRotationSO_le hv'_norm hu'_norm hsum_ne).trans (by linarith),
      fun ρ ↦ ?_⟩
    let eσ : E ≃ₗᵢ[ℝ] E := Unitary.linearIsometryEquiv (σ : unitary X)
    have hσ_inv_u' : eσ.symm u' = v' := by
      rw [← pairRotationSO_apply hv'_norm hu'_norm hsum_ne]; exact eσ.symm_apply_apply v'
    have hσ_inv_vh : act σ⁻¹ (v - h) = (‖v - h‖ / ‖v‖) • v := by
      have hvh_eq : v - h = ‖v - h‖ • u' := by simp [u', smul_smul, mul_inv_cancel₀ hvh_pos.ne']
      change eσ.symm (v - h) = (‖v - h‖ / ‖v‖) • v
      conv_lhs => rw [hvh_eq]
      rw [map_smul, hσ_inv_u', smul_smul, div_eq_mul_inv]
    have hact_mul : act (ρ * σ⁻¹) (v - h) = (‖v - h‖ / ‖v‖) • act ρ v := by
      change ((ρ : unitary X) : X) (act σ⁻¹ (v - h)) = (‖v - h‖ / ‖v‖) • ((ρ : unitary X) : X) v
      rw [hσ_inv_vh, map_smul]
    rw [hact_mul]
    exact hΩ₀_homog (‖v - h‖ / ‖v‖) (div_pos hvh_pos hv_pos) (act ρ v)
  by_cases hstop : s = ∞
  · subst hstop
    refine ⟨2, by norm_num, fun {δ} hδ0 hδ12 h hh ↦ ?_⟩
    let U : Set G := {ρ | rotationDist ρ < δ / 4}
    let V : Set G := {τ | rotationDist τ < δ / 2}
    have hU_open : IsOpen U := isOpen_lt hcont_dist continuous_const
    have hV_open : IsOpen V := isOpen_lt hcont_dist continuous_const
    have hU_pos : 0 < μR U := hμR_open_pos hU_open ⟨1, by
      simpa [U, rotationDist_one] using div_pos hδ0 (by norm_num : (0 : ℝ) < 4)⟩
    let M : ℝ≥0∞ := rotationModulus ∞ Ω₀ (δ / 2)
    let bad : E × G → ℝ≥0∞ := fun p ↦ if M < ‖Ω₀ (act p.2 p.1) - Ω₀ p.1‖ₑ then 1 else 0
    have hbad_meas : Measurable bad :=
      Measurable.ite (measurableSet_lt measurable_const
        (((hΩ₀_meas.comp (hcont_act.measurable.comp measurable_swap)).sub
          (hΩ₀_meas.comp measurable_fst)).eNorm)) measurable_const measurable_const
    have hbad_zero : ∫⁻ u : E, ∫⁻ τ in V, bad (u, τ) ∂μR ∂volume = 0 := by
      rw [lintegral_lintegral_swap hbad_meas.aemeasurable]
      refine (lintegral_eq_zero_iff' hbad_meas.lintegral_prod_left'.aemeasurable).mpr ?_
      filter_upwards [ae_restrict_mem hV_open.measurableSet] with τ hτ
      have hτ_le : eLpNorm (fun x' ↦ Ω₀ (act τ x') - Ω₀ x') ∞ (sphereMeasure n) ≤ M := by
        dsimp only [M]; rw [rotationModulus_def]; exact le_iSup₂_of_le τ hτ le_rfl
      have hτ_meas : Measurable (fun x : E ↦ Ω₀ (act τ x) - Ω₀ x) :=
        (hΩ₀_meas.comp (hcont_act.comp (continuous_const.prodMk continuous_id)).measurable).sub
          hΩ₀_meas
      have hae_sph : ∀ᵐ x' ∂sphereMeasure n, ‖Ω₀ (act τ x') - Ω₀ x'‖ₑ ≤ M := by
        rw [eLpNorm_exponent_top hτ_meas.aestronglyMeasurable] at hτ_le
        filter_upwards [ae_le_eLpNormEssSup (f := fun x' ↦ Ω₀ (act τ x') - Ω₀ x')
          (μ := sphereMeasure n)] with x' hx'
        exact hx'.trans hτ_le
      have hae_vol : ∀ᵐ u : E ∂volume, ‖Ω₀ (act τ u) - Ω₀ u‖ₑ ≤ M :=
        ae_volume_of_ae_sphereMeasure_of_isHomogeneousDegZero hn (fun t ht u ↦ by
          have hs' : act τ (t • u) = t • act τ u := map_smul ((τ : unitary X) : X) t u
          rw [hs', hΩ₀_homog t ht (act τ u), hΩ₀_homog t ht u]) hae_sph
      refine (lintegral_eq_zero_iff (hbad_meas.comp (measurable_id.prodMk measurable_const))).mpr ?_
      filter_upwards [hae_vol] with u hu; simp [bad, not_lt.mpr hu]
    have hae_u : ∀ᵐ u : E ∂volume, ∀ᵐ τ ∂(μR.restrict V), ‖Ω₀ (act τ u) - Ω₀ u‖ₑ ≤ M := by
      filter_upwards [(lintegral_eq_zero_iff hbad_meas.lintegral_prod_right').mp hbad_zero]
        with u hu
      filter_upwards [(lintegral_eq_zero_iff
        (hbad_meas.comp (measurable_const.prodMk measurable_id))).mp hu] with τ hτ
      by_contra hnot
      simp [bad, lt_of_not_ge hnot] at hτ
    have hae_sub : ∀ᵐ v : E ∂volume,
        ∀ᵐ τ ∂(μR.restrict V), ‖Ω₀ (act τ (v - h)) - Ω₀ (v - h)‖ₑ ≤ M :=
      (measurePreserving_sub_right volume h).quasiMeasurePreserving.ae hae_u
    have hmeas_diff : Measurable (fun v : E ↦ Ω₀ (v - h) - Ω₀ v) :=
      (hΩ₀_meas.comp (measurable_id.sub measurable_const)).sub hΩ₀_meas
    rw [eLpNorm_exponent_top hmeas_diff.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_restrict_mem hB_meas, ae_restrict_of_ae hae_u, ae_restrict_of_ae hae_sub]
      with v hv hvu hvsub
    obtain ⟨σ, hσ_dist, hσ_homog⟩ := hrot_step hδ0 hδ12 hh v hv
    have hU_sub_V : U ⊆ V := fun ρ hρ ↦ by
      change rotationDist ρ < δ / 2; change rotationDist ρ < δ / 4 at hρ; linarith
    have hmap_sub : U ⊆ (fun ρ : G ↦ ρ * σ⁻¹) ⁻¹' V := fun ρ hρ ↦ by
      change rotationDist (ρ * σ⁻¹) < δ / 2; change rotationDist ρ < δ / 4 at hρ
      have := (rotationDist_mul_le ρ σ⁻¹).trans_eq (by rw [rotationDist_inv]); linarith
    have hvu_U := ae_restrict_of_ae_restrict_of_subset hU_sub_V hvu
    have hvsub_U := ae_restrict_of_ae_restrict_of_subset hmap_sub
      (((hmp_right σ⁻¹).restrict_preimage hV_open.measurableSet).quasiMeasurePreserving.ae hvsub)
    have : NeZero (μR.restrict U) := ⟨fun h0 ↦ by
      have hzero : (μR.restrict U) Set.univ = 0 := by rw [h0]; rfl
      rw [Measure.restrict_apply_univ] at hzero
      exact hU_pos.ne' hzero⟩
    obtain ⟨ρ, hρ1, hρ2⟩ := (hvu_U.and hvsub_U).exists
    rw [hσ_homog ρ] at hρ2
    have htri : ‖Ω₀ (v - h) - Ω₀ v‖ₑ ≤
        ‖Ω₀ (act ρ v) - Ω₀ (v - h)‖ₑ + ‖Ω₀ (act ρ v) - Ω₀ v‖ₑ := by
      rw [show Ω₀ (v - h) - Ω₀ v = -(Ω₀ (act ρ v) - Ω₀ (v - h)) + (Ω₀ (act ρ v) - Ω₀ v) by ring]
      exact (eNorm_add_le _ _).trans_eq (by rw [eNorm_neg])
    calc ‖Ω₀ (v - h) - Ω₀ v‖ₑ ≤ M + M := htri.trans (add_le_add hρ2 hρ1)
      _ = ENNReal.ofReal 2 * M := by rw [ENNReal.ofReal_ofNat, two_mul]
  · have hs0 : s ≠ 0 := (zero_lt_one.trans hs).ne'
    have hp_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hstop
    let p : ℝ := s.toReal
    let d : ℕ := Module.finrank ℝ X
    let C : ℝ := 2 * ((2 * (5 : ℝ) ^ d * (4 ^ n / (n : ℝ))) ^ (1 / p))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun {δ} hδ0 hδ12 h hh ↦ ?_⟩
    let U : Set G := {ρ | rotationDist ρ < δ / 4}
    let V : Set G := {τ | rotationDist τ < δ / 2}
    have hU_open : IsOpen U := isOpen_lt hcont_dist continuous_const
    have hV_open : IsOpen V := isOpen_lt hcont_dist continuous_const
    have hU_pos : 0 < μR U := hμR_open_pos hU_open ⟨1, by
      simpa [U, rotationDist_one] using div_pos hδ0 (by norm_num : (0 : ℝ) < 4)⟩
    have hmeas_diff : Measurable (fun v : E ↦ Ω₀ (v - h) - Ω₀ v) :=
      (hΩ₀_meas.comp (measurable_id.sub measurable_const)).sub hΩ₀_meas
    rw [eLpNorm_eq_lintegral_rpow_enorm' hs0 hstop hmeas_diff.aestronglyMeasurable]
    have hadd_rpow : ∀ a b : ℝ≥0∞, (a + b) ^ p ≤ 2 ^ p * a ^ p + 2 ^ p * b ^ p := fun a b ↦ by
      calc (a + b) ^ p ≤ (2 * max a b) ^ p := by
            gcongr; rw [two_mul]; exact add_le_add (le_max_left a b) (le_max_right a b)
        _ = 2 ^ p * (max a b) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
        _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
            gcongr
            rcases le_total a b with h | h
            · simp [max_eq_right h]
            · simp [max_eq_left h]
        _ = 2 ^ p * a ^ p + 2 ^ p * b ^ p := mul_add _ _ _
    have hpw : ∀ v ∈ B,
        ‖Ω₀ (v - h) - Ω₀ v‖ₑ ^ p * μR U ≤
          2 ^ p * (∫⁻ τ in V, ‖Ω₀ (act τ (v - h)) - Ω₀ (v - h)‖ₑ ^ p ∂μR) +
          2 ^ p * (∫⁻ ρ in U, ‖Ω₀ (act ρ v) - Ω₀ v‖ₑ ^ p ∂μR) := by
      intro v hv
      obtain ⟨σ, hσ_dist, hσ_homog⟩ := hrot_step hδ0 hδ12 hh v hv
      have hmap_sub : U ⊆ (fun ρ : G ↦ ρ * σ⁻¹) ⁻¹' V := fun ρ hρ ↦ by
        change rotationDist (ρ * σ⁻¹) < δ / 2; change rotationDist ρ < δ / 4 at hρ
        have := (rotationDist_mul_le ρ σ⁻¹).trans_eq (by rw [rotationDist_inv]); linarith
      rw [← setLIntegral_const]
      have hm1 : Measurable (fun ρ : G ↦ ‖Ω₀ (act (ρ * σ⁻¹) (v - h)) - Ω₀ (v - h)‖ₑ ^ p) :=
        (((hΩ₀_meas.comp (hcont_act.comp
          ((continuous_mul_const σ⁻¹).prodMk continuous_const)).measurable).sub
          measurable_const).eNorm).pow_const p
      have hm2 : Measurable (fun ρ : G ↦ ‖Ω₀ (act ρ v) - Ω₀ v‖ₑ ^ p) :=
        (((hΩ₀_meas.comp (hcont_act.comp
          (continuous_id.prodMk continuous_const)).measurable).sub
          measurable_const).eNorm).pow_const p
      have hstep1 :
          ∫⁻ _ρ in U, ‖Ω₀ (v - h) - Ω₀ v‖ₑ ^ p ∂μR ≤
            2 ^ p * ∫⁻ ρ in U, ‖Ω₀ (act (ρ * σ⁻¹) (v - h)) - Ω₀ (v - h)‖ₑ ^ p ∂μR +
            2 ^ p * ∫⁻ ρ in U, ‖Ω₀ (act ρ v) - Ω₀ v‖ₑ ^ p ∂μR := by
        rw [← lintegral_const_mul _ hm1, ← lintegral_const_mul _ hm2,
          ← lintegral_add_left (hm1.const_mul _)]
        refine setLIntegral_mono' hU_open.measurableSet fun ρ _ ↦ ?_
        have htri : ‖Ω₀ (v - h) - Ω₀ v‖ₑ ≤
            ‖Ω₀ (act (ρ * σ⁻¹) (v - h)) - Ω₀ (v - h)‖ₑ + ‖Ω₀ (act ρ v) - Ω₀ v‖ₑ := by
          rw [hσ_homog ρ,
            show Ω₀ (v - h) - Ω₀ v = -(Ω₀ (act ρ v) - Ω₀ (v - h)) + (Ω₀ (act ρ v) - Ω₀ v) by ring]
          exact (eNorm_add_le _ _).trans_eq (by rw [eNorm_neg])
        exact (ENNReal.rpow_le_rpow htri hp_pos.le).trans (hadd_rpow _ _)
      have hterm1 :
          ∫⁻ ρ in U, ‖Ω₀ (act (ρ * σ⁻¹) (v - h)) - Ω₀ (v - h)‖ₑ ^ p ∂μR ≤
            ∫⁻ τ in V, ‖Ω₀ (act τ (v - h)) - Ω₀ (v - h)‖ₑ ^ p ∂μR :=
        (lintegral_mono_set hmap_sub).trans_eq
          (((hmp_right σ⁻¹).restrict_preimage hV_open.measurableSet).lintegral_comp
            ((((hΩ₀_meas.comp (hcont_act.comp
              (continuous_id.prodMk continuous_const)).measurable).sub
              measurable_const).eNorm).pow_const p))
      exact hstep1.trans (by gcongr)
    have hprod_meas1 : Measurable (fun q : E × G ↦
        ‖Ω₀ (act q.2 (q.1 - h)) - Ω₀ (q.1 - h)‖ₑ ^ p) :=
      (((hΩ₀_meas.comp (hcont_act.measurable.comp
        (measurable_snd.prodMk (measurable_fst.sub measurable_const)))).sub
        (hΩ₀_meas.comp (measurable_fst.sub measurable_const))).eNorm).pow_const p
    have hprod_meas2 : Measurable (fun q : E × G ↦ ‖Ω₀ (act q.2 q.1) - Ω₀ q.1‖ₑ ^ p) :=
      (((hΩ₀_meas.comp (hcont_act.measurable.comp
        (measurable_snd.prodMk measurable_fst))).sub
        (hΩ₀_meas.comp measurable_fst)).eNorm).pow_const p
    have hball_rot : ∀ τ ∈ V,
        ∫⁻ u in Metric.ball (0 : E) 4, ‖Ω₀ (act τ u) - Ω₀ u‖ₑ ^ p ∂volume ≤
          ENNReal.ofReal ((4 : ℝ) ^ n / (n : ℝ)) * (rotationModulus s Ω₀ (δ / 2)) ^ p := by
      intro τ hτ
      have hτ_homog : IsHomogeneousDegZero (fun u : E ↦ Ω₀ (act τ u) - Ω₀ u) := fun t ht u ↦ by
        dsimp only
        have hs' : act τ (t • u) = t • act τ u := map_smul ((τ : unitary X) : X) t u
        rw [hs', hΩ₀_homog t ht (act τ u), hΩ₀_homog t ht u]
      have hτ_meas : Measurable (fun u : E ↦ Ω₀ (act τ u) - Ω₀ u) :=
        (hΩ₀_meas.comp (hcont_act.comp (continuous_const.prodMk continuous_id)).measurable).sub
          hΩ₀_meas
      have hb := eLpNorm_ball_of_isHomogeneousDegZero hn hs.le hτ_homog
        hτ_meas.aestronglyMeasurable (by norm_num : (0 : ℝ) < 4)
      rw [eLpNorm_eq_lintegral_rpow_enorm' hs0 hstop hτ_meas.aestronglyMeasurable] at hb
      have hpow_le := ENNReal.rpow_le_rpow hb hp_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow_le
      have hmod_le : eLpNorm (fun x' ↦ Ω₀ (act τ x') - Ω₀ x') s (sphereMeasure n) ≤
          rotationModulus s Ω₀ (δ / 2) := by
        rw [rotationModulus_def]; exact le_iSup₂_of_le τ hτ le_rfl
      refine hpow_le.trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hn_pos.le) _) hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by norm_num) _) hp_pos.le,
        ← Real.rpow_mul (inv_nonneg.mpr hn_pos.le), one_div_mul_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), div_mul_cancel₀ _ hp_pos.ne',
        Real.rpow_natCast, mul_right_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
        ← div_eq_inv_mul]
      gcongr
    have hI1 :
        ∫⁻ v in B, (∫⁻ τ in V, ‖Ω₀ (act τ (v - h)) - Ω₀ (v - h)‖ₑ ^ p ∂μR) ∂volume ≤
          ENNReal.ofReal ((4 : ℝ) ^ n / (n : ℝ)) * (rotationModulus s Ω₀ (δ / 2)) ^ p * μR V := by
      rw [lintegral_lintegral_swap hprod_meas1.aemeasurable, ← setLIntegral_const]
      refine setLIntegral_mono' hV_open.measurableSet fun τ hτ ↦ ?_
      have hB_sub : B ⊆ (fun v : E ↦ v - h) ⁻¹' Metric.ball (0 : E) 4 := fun v hv ↦ by
        rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
        have := norm_sub_le v h; rw [hh] at this; linarith [hv.2]
      have hmp_sub := (measurePreserving_sub_right volume h).restrict_preimage
        (measurableSet_ball (x := (0 : E)) (ε := (4 : ℝ)))
      exact (lintegral_mono_set hB_sub).trans_eq
        (hmp_sub.lintegral_comp
          (((hΩ₀_meas.comp (hcont_act.comp
            (continuous_const.prodMk continuous_id)).measurable).sub hΩ₀_meas).eNorm.pow_const p))
        |>.trans (hball_rot τ hτ)
    have hI2 :
        ∫⁻ v in B, (∫⁻ ρ in U, ‖Ω₀ (act ρ v) - Ω₀ v‖ₑ ^ p ∂μR) ∂volume ≤
          ENNReal.ofReal ((4 : ℝ) ^ n / (n : ℝ)) * (rotationModulus s Ω₀ (δ / 2)) ^ p * μR V := by
      rw [lintegral_lintegral_swap hprod_meas2.aemeasurable]
      have hB_ball4 : B ⊆ Metric.ball (0 : E) 4 := fun v hv ↦ by
        rw [Metric.mem_ball, dist_zero_right]; linarith [hv.2]
      have hU_sub_V : U ⊆ V := fun ρ hρ ↦ by
        change rotationDist ρ < δ / 2; change rotationDist ρ < δ / 4 at hρ; linarith
      calc ∫⁻ ρ in U, (∫⁻ v in B, ‖Ω₀ (act ρ v) - Ω₀ v‖ₑ ^ p ∂volume) ∂μR
          ≤ ∫⁻ _ρ in U, ENNReal.ofReal ((4 : ℝ) ^ n / (n : ℝ)) *
              (rotationModulus s Ω₀ (δ / 2)) ^ p ∂μR :=
            setLIntegral_mono' hU_open.measurableSet fun ρ hρ ↦
              (lintegral_mono_set hB_ball4).trans (hball_rot ρ (hU_sub_V hρ))
        _ = ENNReal.ofReal ((4 : ℝ) ^ n / (n : ℝ)) * (rotationModulus s Ω₀ (δ / 2)) ^ p * μR U := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal ((4 : ℝ) ^ n / (n : ℝ)) * (rotationModulus s Ω₀ (δ / 2)) ^ p * μR V := by
            gcongr
    have htot_mul :
        (∫⁻ v in B, ‖Ω₀ (v - h) - Ω₀ v‖ₑ ^ p ∂volume) * μR U ≤
          (ENNReal.ofReal (C ^ p) * (rotationModulus s Ω₀ (δ / 2)) ^ p) * μR U := by
      have hdoub := rightHaar_doubling_rotationDist μR hmp_right hδ0
      have hCp : ENNReal.ofReal (C ^ p) =
          2 * 2 ^ p * ENNReal.ofReal ((4 : ℝ) ^ n / (n : ℝ)) * ((5 ^ d : ℕ) : ℝ≥0∞) := by
        have hC_real : C ^ p = 2 ^ p * (2 * (5 : ℝ) ^ d * ((4 : ℝ) ^ n / (n : ℝ))) := by
          dsimp only [C]
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        rw [hC_real, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
          ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp_pos.le, ENNReal.ofReal_ofNat,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat, ← Nat.cast_ofNat (n := 5), ← Nat.cast_pow, ENNReal.ofReal_natCast]
        ring
      calc (∫⁻ v in B, ‖Ω₀ (v - h) - Ω₀ v‖ₑ ^ p ∂volume) * μR U
          = ∫⁻ v in B, ‖Ω₀ (v - h) - Ω₀ v‖ₑ ^ p * μR U ∂volume :=
            (lintegral_mul_const _ (hmeas_diff.eNorm.pow_const p)).symm
        _ ≤ 2 ^ p * ∫⁻ v in B, (∫⁻ τ in V, ‖Ω₀ (act τ (v - h)) - Ω₀ (v - h)‖ₑ ^ p ∂μR) ∂volume +
              2 ^ p * ∫⁻ v in B, (∫⁻ ρ in U, ‖Ω₀ (act ρ v) - Ω₀ v‖ₑ ^ p ∂μR) ∂volume := by
            rw [← lintegral_const_mul _ hprod_meas1.lintegral_prod_right',
              ← lintegral_const_mul _ hprod_meas2.lintegral_prod_right',
              ← lintegral_add_left (hprod_meas1.lintegral_prod_right'.const_mul _)]
            exact setLIntegral_mono' hB_meas hpw
        _ ≤ 2 * 2 ^ p * ENNReal.ofReal ((4 : ℝ) ^ n / (n : ℝ)) *
              (rotationModulus s Ω₀ (δ / 2)) ^ p * μR V := by
            calc _ ≤ 2 ^ p * (ENNReal.ofReal ((4 : ℝ) ^ n / (n : ℝ)) *
                    (rotationModulus s Ω₀ (δ / 2)) ^ p * μR V) +
                  2 ^ p * (ENNReal.ofReal ((4 : ℝ) ^ n / (n : ℝ)) *
                    (rotationModulus s Ω₀ (δ / 2)) ^ p * μR V) :=
                  add_le_add (by gcongr) (by gcongr)
              _ = _ := by ring
        _ ≤ 2 * 2 ^ p * ENNReal.ofReal ((4 : ℝ) ^ n / (n : ℝ)) *
              (rotationModulus s Ω₀ (δ / 2)) ^ p * (((5 ^ d : ℕ) : ℝ≥0∞) * μR U) := by gcongr
        _ = (ENNReal.ofReal (C ^ p) * (rotationModulus s Ω₀ (δ / 2)) ^ p) * μR U := by
            rw [hCp]; ring
    have htot := (ENNReal.mul_le_mul_iff_left hU_pos.ne' (measure_ne_top μR U)).mp htot_mul
    calc (∫⁻ v in B, ‖Ω₀ (v - h) - Ω₀ v‖ₑ ^ p ∂volume) ^ (1 / p)
        ≤ (ENNReal.ofReal (C ^ p) * (rotationModulus s Ω₀ (δ / 2)) ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow htot (one_div_nonneg.mpr hp_pos.le)
      _ = ENNReal.ofReal C * rotationModulus s Ω₀ (δ / 2) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC_pos.le _)
              (one_div_nonneg.mpr hp_pos.le),
            ← Real.rpow_mul hC_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
            ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- Unit-scale annulus estimate for a Borel-measurable degree-zero homogeneous kernel. -/
private theorem eLpNorm_kernel_sub_unitAnnulus_le {n : ℕ} {α ϑ : ℝ} {s : ℝ≥0∞}
    {Ω₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hΩ₀_meas : Measurable Ω₀)
    (hΩ₀_homog : IsHomogeneousDegZero Ω₀) (hΩ₀_lp : MemLp Ω₀ s (sphereMeasure n))
    (hs : 1 < s) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : EuclideanSpace ℝ (Fin n), 0 < ‖y‖ → ‖y‖ < ϑ →
      eLpNorm (fun w ↦ Ω₀ (w - y) / ‖w - y‖ ^ ((n : ℝ) - α) - Ω₀ w / ‖w‖ ^ ((n : ℝ) - α)) s
          (volume.restrict {w | 1 ≤ ‖w‖ ∧ ‖w‖ < 2}) ≤
        ENNReal.ofReal C * (ENNReal.ofReal ‖y‖ + rotationModulus s Ω₀ (‖y‖ / 2)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let A₁ : Set E := {w | 1 ≤ ‖w‖ ∧ ‖w‖ < 2}
  have hA₁_meas : MeasurableSet A₁ :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  have hsub_pos : 0 < (n : ℝ) - α := sub_pos.mpr hαn
  have h1ϑ_pos : 0 < 1 - ϑ := by linarith
  obtain ⟨Cstep, hCstep_pos, hstep⟩ := eLpNorm_sub_step_le hn hs hΩ₀_meas hΩ₀_homog
  let L : ℝ := ((n : ℝ) - α) * (1 - ϑ) ^ (-((n : ℝ) - α) - 1)
  have hL_nonneg : 0 ≤ L := by positivity
  let Crad : ℝ := L * (3 : ℝ) ^ ((n : ℝ) / s.toReal) * (eLpNorm Ω₀ s (sphereMeasure n)).toReal
  let C : ℝ := max Crad (128 * Cstep)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun y hy0 hyϑ ↦ ?_⟩
  let g₁ : E → ℝ := fun w ↦ Ω₀ (w - y) * (‖w - y‖ ^ (-((n : ℝ) - α)) - ‖w‖ ^ (-((n : ℝ) - α)))
  let g₂ : E → ℝ := fun w ↦ (Ω₀ (w - y) - Ω₀ w) / ‖w‖ ^ ((n : ℝ) - α)
  have hg₁_meas : Measurable g₁ :=
    (hΩ₀_meas.comp (measurable_id.sub measurable_const)).mul
      (((measurable_norm.comp (measurable_id.sub measurable_const)).pow_const _).sub
        (measurable_norm.pow_const _))
  have hg₂_meas : Measurable g₂ :=
    ((hΩ₀_meas.comp (measurable_id.sub measurable_const)).sub hΩ₀_meas).div
      (measurable_norm.pow_const _)
  have hsplit : (fun w ↦ Ω₀ (w - y) / ‖w - y‖ ^ ((n : ℝ) - α) - Ω₀ w / ‖w‖ ^ ((n : ℝ) - α)) =ᵐ[
      volume.restrict A₁] (g₁ + g₂) := by
    filter_upwards [ae_restrict_mem hA₁_meas] with w hw
    have hw_pos : 0 < ‖w‖ := by linarith [hw.1]
    have hwy_pos : 0 < ‖w - y‖ := by have := norm_sub_norm_le w y; linarith [hw.1]
    dsimp only [Pi.add_apply, g₁, g₂]
    rw [Real.rpow_neg hwy_pos.le, Real.rpow_neg hw_pos.le, div_eq_mul_inv, div_eq_mul_inv,
      div_eq_mul_inv]
    ring
  have hrad_bound :
      eLpNorm g₁ s (volume.restrict A₁) ≤ ENNReal.ofReal Crad * ENNReal.ofReal ‖y‖ := by
    have hmvt : ∀ w ∈ A₁, ‖g₁ w‖ ≤ (L * ‖y‖) * ‖Ω₀ (w - y)‖ := fun w hw ↦ by
      have hwy_mem : ‖w - y‖ ∈ Set.Ici (1 - ϑ) := by
        have := norm_sub_norm_le w y; change 1 - ϑ ≤ ‖w - y‖; linarith [hw.1]
      have hw_mem : ‖w‖ ∈ Set.Ici (1 - ϑ) := by change 1 - ϑ ≤ ‖w‖; linarith [hw.1]
      have hdiff_pow : ‖‖w - y‖ ^ (-((n : ℝ) - α)) - ‖w‖ ^ (-((n : ℝ) - α))‖ ≤
          L * ‖‖w - y‖ - ‖w‖‖ :=
        (convex_Ici (1 - ϑ)).norm_image_sub_le_of_norm_deriv_le
          (f := fun t : ℝ ↦ t ^ (-((n : ℝ) - α)))
          (fun t ht ↦ (Real.hasDerivAt_rpow_const
            (Or.inl (lt_of_lt_of_le h1ϑ_pos ht).ne')).differentiableAt)
          (fun t ht ↦ by
            have ht_pos : 0 < t := lt_of_lt_of_le h1ϑ_pos ht
            rw [(Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).deriv, Real.norm_eq_abs, abs_mul,
              abs_neg, abs_of_pos hsub_pos, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos h1ϑ_pos ht (by linarith)) hsub_pos.le)
          hw_mem hwy_mem
      have hnorm_sub : ‖‖w - y‖ - ‖w‖‖ ≤ ‖y‖ := by
        simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le (w - y) w
      calc ‖g₁ w‖ = ‖Ω₀ (w - y)‖ * ‖‖w - y‖ ^ (-((n : ℝ) - α)) - ‖w‖ ^ (-((n : ℝ) - α))‖ :=
            norm_mul _ _
        _ ≤ ‖Ω₀ (w - y)‖ * (L * ‖y‖) :=
            mul_le_mul_of_nonneg_left
              (hdiff_pow.trans (mul_le_mul_of_nonneg_left hnorm_sub hL_nonneg)) (norm_nonneg _)
        _ = (L * ‖y‖) * ‖Ω₀ (w - y)‖ := mul_comm _ _
    have hA₁_sub : A₁ ⊆ (fun w : E ↦ w - y) ⁻¹' Metric.ball (0 : E) 3 := fun w hw ↦ by
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
      have := norm_sub_le w y; linarith [hw.2]
    have htrans : eLpNorm (fun w ↦ Ω₀ (w - y)) s (volume.restrict A₁) ≤
        eLpNorm Ω₀ s (volume.restrict (Metric.ball 0 3)) :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono hA₁_sub le_rfl)).trans_eq
        (eLpNorm_comp_measurePreserving hΩ₀_meas.aestronglyMeasurable
          ((measurePreserving_sub_right volume y).restrict_preimage measurableSet_ball))
    calc eLpNorm g₁ s (volume.restrict A₁)
        ≤ eLpNorm ((L * ‖y‖) • (fun w : E ↦ Ω₀ (w - y))) s (volume.restrict A₁) := by
          refine eLpNorm_mono_ae hg₁_meas.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem hA₁_meas] with w hw
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul,
            Real.norm_of_nonneg (mul_nonneg hL_nonneg (norm_nonneg y))]
          exact hmvt w hw
      _ = ENNReal.ofReal (L * ‖y‖) * eLpNorm (fun w ↦ Ω₀ (w - y)) s (volume.restrict A₁) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (mul_nonneg hL_nonneg (norm_nonneg y))]
      _ ≤ ENNReal.ofReal (L * ‖y‖) *
            (eLpNorm Ω₀ s (sphereMeasure n) * ENNReal.ofReal ((3 : ℝ) ^ ((n : ℝ) / s.toReal))) := by
          gcongr
          exact htrans.trans (eLpNorm_ball_of_isHomogeneousDegZero_le hn hs.le hΩ₀_homog
            hΩ₀_meas.aestronglyMeasurable (by norm_num))
      _ = ENNReal.ofReal Crad * ENNReal.ofReal ‖y‖ := by
          rw [← ENNReal.ofReal_toReal hΩ₀_lp.eLpNorm_lt_top.ne, ENNReal.ofReal_mul hL_nonneg]
          dsimp only [Crad]
          rw [ENNReal.ofReal_mul (mul_nonneg hL_nonneg (by positivity)),
            ENNReal.ofReal_mul hL_nonneg]
          ring
  have hang_bound : eLpNorm g₂ s (volume.restrict A₁) ≤
      ENNReal.ofReal (128 * Cstep) * rotationModulus s Ω₀ (‖y‖ / 2) := by
    have hg₂_le : eLpNorm g₂ s (volume.restrict A₁) ≤
        eLpNorm (fun w ↦ Ω₀ (w - y) - Ω₀ w) s (volume.restrict A₁) := by
      refine eLpNorm_mono_ae hg₂_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hA₁_meas] with w hw
      dsimp only [g₂]
      rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)]
      exact div_le_self (norm_nonneg _) (Real.one_le_rpow hw.1 hsub_pos.le)
    let h : E := (1 / 128 : ℝ) • y
    have hh_norm : ‖h‖ = ‖y‖ / 128 := by simp [h, norm_smul, div_eq_inv_mul]
    have hteles : (fun w : E ↦ Ω₀ (w - y) - Ω₀ w) =
        ∑ k ∈ Finset.range 128,
          fun w : E ↦ Ω₀ (w - ((k + 1 : ℕ) : ℝ) • h) - Ω₀ (w - (k : ℝ) • h) := by
      ext w; rw [Finset.sum_apply, Finset.sum_range_sub (fun k ↦ Ω₀ (w - (k : ℝ) • h)) 128]
      simp [h, smul_smul]
    let B : Set E := {v | 1 / 2 ≤ ‖v‖ ∧ ‖v‖ < 3}
    have hB_meas : MeasurableSet B :=
      (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    have hterm_le : ∀ k ∈ Finset.range 128,
        eLpNorm (fun w : E ↦ Ω₀ (w - ((k + 1 : ℕ) : ℝ) • h) - Ω₀ (w - (k : ℝ) • h)) s
            (volume.restrict A₁) ≤
          ENNReal.ofReal Cstep * rotationModulus s Ω₀ (‖y‖ / 2) := by
      intro k hk
      have hk_lt : (k : ℝ) < 128 := Nat.cast_lt.mpr (Finset.mem_range.mp hk)
      have hA_sub_B : A₁ ⊆ (fun w : E ↦ w - (k : ℝ) • h) ⁻¹' B := fun w hw ↦ by
        have hkh : ‖(k : ℝ) • h‖ < 1 / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k), hh_norm]; nlinarith
        exact ⟨by have := norm_sub_norm_le w ((k : ℝ) • h); linarith [hw.1],
          by have := norm_sub_le w ((k : ℝ) • h); linarith [hw.2]⟩
      rw [show (fun w : E ↦ Ω₀ (w - ((k + 1 : ℕ) : ℝ) • h) - Ω₀ (w - (k : ℝ) • h)) =
          (fun v : E ↦ Ω₀ (v - h) - Ω₀ v) ∘ (fun w : E ↦ w - (k : ℝ) • h) by
        ext w; simp [Nat.cast_add, add_smul, sub_sub]]
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono hA_sub_B le_rfl)).trans_eq
        (eLpNorm_comp_measurePreserving
          ((hΩ₀_meas.comp (measurable_id.sub measurable_const)).sub hΩ₀_meas).aestronglyMeasurable
          ((measurePreserving_sub_right volume ((k : ℝ) • h)).restrict_preimage hB_meas))
        |>.trans (hstep hy0 (hyϑ.trans hϑ) h hh_norm)
    calc eLpNorm g₂ s (volume.restrict A₁)
        ≤ eLpNorm (fun w ↦ Ω₀ (w - y) - Ω₀ w) s (volume.restrict A₁) := hg₂_le
      _ ≤ ∑ k ∈ Finset.range 128,
            eLpNorm (fun w ↦ Ω₀ (w - ((k + 1 : ℕ) : ℝ) • h) - Ω₀ (w - (k : ℝ) • h)) s
              (volume.restrict A₁) := by rw [hteles]; exact eLpNorm_sum_le hs.le
      _ ≤ ∑ _k ∈ Finset.range 128, ENNReal.ofReal Cstep * rotationModulus s Ω₀ (‖y‖ / 2) :=
          Finset.sum_le_sum hterm_le
      _ = ENNReal.ofReal (128 * Cstep) * rotationModulus s Ω₀ (‖y‖ / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_ofNat]
  calc eLpNorm (fun w ↦ Ω₀ (w - y) / ‖w - y‖ ^ ((n : ℝ) - α) - Ω₀ w / ‖w‖ ^ ((n : ℝ) - α)) s
          (volume.restrict A₁)
      = eLpNorm (g₁ + g₂) s (volume.restrict A₁) := eLpNorm_congr_ae hsplit
    _ ≤ eLpNorm g₁ s (volume.restrict A₁) + eLpNorm g₂ s (volume.restrict A₁) :=
        eLpNorm_add_le hs.le
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal ‖y‖ +
          ENNReal.ofReal C * rotationModulus s Ω₀ (‖y‖ / 2) := by
        refine add_le_add (hrad_bound.trans ?_) (hang_bound.trans ?_) <;> gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = ENNReal.ofReal C * (ENNReal.ofReal ‖y‖ + rotationModulus s Ω₀ (‖y‖ / 2)) :=
        (mul_add _ _ _).symm

/-- Monotonicity lower bound comparing the rotation modulus at $t / 2$ to its logarithmic average
over $(t / 2, t)$. -/
private theorem rotationModulus_half_le_two_mul_setLIntegral {n : ℕ} (s : ℝ≥0∞)
    (Ω : EuclideanSpace ℝ (Fin n) → ℝ) {t : ℝ} (ht : 0 < t) :
    rotationModulus s Ω (t / 2) ≤
      2 * ∫⁻ δ in Set.Ioo (t / 2) t, rotationModulus s Ω δ / ENNReal.ofReal δ ∂volume := by
  have hle :
      rotationModulus s Ω (t / 2) / ENNReal.ofReal t * ENNReal.ofReal (t / 2) ≤
        ∫⁻ δ in Set.Ioo (t / 2) t, rotationModulus s Ω δ / ENNReal.ofReal δ ∂volume := by
    have hvol : volume (Set.Ioo (t / 2) t) = ENNReal.ofReal (t / 2) := by
      rw [Real.volume_Ioo]; congr 1; ring
    rw [← hvol, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ioo fun δ hδ ↦ ?_
    exact ENNReal.div_le_div (rotationModulus_mono s Ω hδ.1.le) (ENNReal.ofReal_le_ofReal hδ.2.le)
  have hcancel :
      2 * (rotationModulus s Ω (t / 2) / ENNReal.ofReal t * ENNReal.ofReal (t / 2)) =
        rotationModulus s Ω (t / 2) := by
    have h2_mul : (2 : ℝ≥0∞) * ENNReal.ofReal (t / 2) = ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    rw [ENNReal.div_eq_inv_mul]
    calc (2 : ℝ≥0∞) * ((ENNReal.ofReal t)⁻¹ * rotationModulus s Ω (t / 2) * ENNReal.ofReal (t / 2))
        = ((ENNReal.ofReal t)⁻¹ * (2 * ENNReal.ofReal (t / 2))) * rotationModulus s Ω (t / 2) := by
          ring
      _ = rotationModulus s Ω (t / 2) := by
          rw [h2_mul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,
            one_mul]
  rw [← hcancel]; gcongr

/-- Annulus $L^s$ translation estimate for homogeneous fractional integral kernels satisfying the
$L^s$-Dini condition $\mathfrak{D}_s$ ($1 < s \le \infty$, $0 < \alpha < n$, $0 < \vartheta < 1/2$).
-/
theorem exists_eLpNorm_kernel_sub_annulus_le {n : ℕ} {α ϑ : ℝ} {s : ℝ≥0∞}
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hΩ : SatisfiesLsDini s Ω) (hs : 1 < s)
    (hϑ0 : 0 < ϑ) (hϑ : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 < R → ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < ϑ * R →
      eLpNorm (fun z ↦ Ω (z - x) / ‖z - x‖ ^ ((n : ℝ) - α) - Ω z / ‖z‖ ^ ((n : ℝ) - α)) s
          (volume.restrict {z | R ≤ ‖z‖ ∧ ‖z‖ < 2 * R}) ≤
        ENNReal.ofReal C * ENNReal.ofReal (R ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
          (ENNReal.ofReal (‖x‖ / R) +
            ∫⁻ δ in Set.Ioo (‖x‖ / (2 * R)) (‖x‖ / R),
              rotationModulus s Ω δ / ENNReal.ofReal δ ∂volume) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  obtain ⟨Ω₀, hΩ₀_meas, hΩ₀_homog, hΩ₀_sph, hΩ₀_vol⟩ :=
    hΩ.1.exists_measurable_ae_eq hn hΩ.2.1.aestronglyMeasurable
  obtain ⟨C₁, hC₁_pos, hunit⟩ := eLpNorm_kernel_sub_unitAnnulus_le hα0 hαn hΩ₀_meas hΩ₀_homog
    (hΩ.2.1.ae_eq hΩ₀_sph.symm) hs hϑ0 hϑ
  refine ⟨2 * C₁, by positivity, fun {R} hR x hx ↦ ?_⟩
  let A_R : Set E := {z | R ≤ ‖z‖ ∧ ‖z‖ < 2 * R}
  let A₁ : Set E := {w | 1 ≤ ‖w‖ ∧ ‖w‖ < 2}
  by_cases hx0 : x = 0
  · subst hx0
    have hzero : (fun z : E ↦ Ω (z - 0) / ‖z - 0‖ ^ ((n : ℝ) - α) - Ω z / ‖z‖ ^ ((n : ℝ) - α)) =
        0 := by ext z; simp
    rw [hzero, eLpNorm_zero]; exact bot_le
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hcongr_vol :
        (fun z : E ↦ Ω (z - x) / ‖z - x‖ ^ ((n : ℝ) - α) - Ω z / ‖z‖ ^ ((n : ℝ) - α)) =ᵐ[volume]
        (fun z : E ↦ Ω₀ (z - x) / ‖z - x‖ ^ ((n : ℝ) - α) - Ω₀ z / ‖z‖ ^ ((n : ℝ) - α)) := by
      filter_upwards [(measurePreserving_sub_right volume x).quasiMeasurePreserving.ae_eq_comp
        hΩ₀_vol, hΩ₀_vol] with z hz1 hz2
      dsimp only [Function.comp_apply] at hz1; rw [hz1, hz2]
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hcongr_vol)]
    let fR : E → ℝ := fun z ↦
      Ω₀ (z - x) / ‖z - x‖ ^ ((n : ℝ) - α) - Ω₀ z / ‖z‖ ^ ((n : ℝ) - α)
    have hfR_meas : Measurable fR :=
      ((hΩ₀_meas.comp (measurable_id.sub measurable_const)).div
        ((measurable_norm.comp (measurable_id.sub measurable_const)).pow_const _)).sub
        (hΩ₀_meas.div (measurable_norm.pow_const _))
    have hmap_eq : volume.restrict A_R =
        ENNReal.ofReal (R ^ n) • ((volume.restrict A₁).map (R • ·)) := by
      ext S hS
      rw [Measure.restrict_apply hS, smul_apply,
        Measure.map_apply (measurable_const_smul R) hS,
        Measure.restrict_apply ((measurable_const_smul R) hS), smul_eq_mul]
      have hpre_A : (R • · : E → E) ⁻¹' A_R = A₁ := by
        ext w
        simp only [Set.mem_preimage, A_R, A₁, Set.mem_ofPred_eq, norm_smul,
          Real.norm_of_nonneg hR.le]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
      have himage : S ∩ A_R = R • ((R • · : E → E) ⁻¹' S ∩ A₁) := by
        rw [← hpre_A, ← Set.preimage_inter]
        ext z; simp only [Set.mem_smul_set, Set.mem_preimage]
        exact ⟨fun hz ↦ ⟨R⁻¹ • z, by simpa [smul_inv_smul₀ hR.ne'] using hz,
          smul_inv_smul₀ hR.ne' z⟩, fun ⟨w, hw, h⟩ ↦ h ▸ hw⟩
      rw [himage, Measure.addHaar_smul_of_nonneg volume hR.le, finrank_euclideanSpace_fin]
    have hscale_eLp : eLpNorm fR s (volume.restrict A_R) =
        ENNReal.ofReal (R ^ ((n : ℝ) / s.toReal)) *
          eLpNorm (fR ∘ (R • ·)) s (volume.restrict A₁) := by
      rw [hmap_eq, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hR n)).ne',
        smul_eq_mul,
        eLpNorm_map_measure hfR_meas.aestronglyMeasurable (measurable_const_smul R).aemeasurable]
      congr 1
      rw [one_div, ENNReal.toReal_inv,
        ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hR.le n) (inv_nonneg.mpr ENNReal.toReal_nonneg),
        ← Real.rpow_natCast R n, ← Real.rpow_mul hR.le, div_eq_mul_inv]
    let y : E := R⁻¹ • x
    have hy_norm : ‖y‖ = ‖x‖ / R := by simp [y, norm_smul, abs_of_pos hR, inv_mul_eq_div]
    have hcomp_eq : fR ∘ (R • ·) = (R ^ (-((n : ℝ) - α))) •
        (fun w ↦ Ω₀ (w - y) / ‖w - y‖ ^ ((n : ℝ) - α) - Ω₀ w / ‖w‖ ^ ((n : ℝ) - α)) := by
      ext w
      simp only [Function.comp_apply, Pi.smul_apply, fR, smul_eq_mul]
      rw [show R • w - x = R • (w - y) by rw [smul_sub, smul_inv_smul₀ hR.ne'],
        hΩ₀_homog R hR (w - y), hΩ₀_homog R hR w, norm_smul, norm_smul,
        Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg _),
        Real.mul_rpow hR.le (norm_nonneg _), Real.rpow_neg hR.le]
      field_simp [(Real.rpow_pos_of_pos hR _).ne']
    rw [hscale_eLp, hcomp_eq, eLpNorm_const_smul,
      Real.eNorm_eq_ofReal (Real.rpow_nonneg hR.le _), ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_add hR, ← sub_eq_add_neg]
    have hmod_int : rotationModulus s Ω₀ (‖y‖ / 2) ≤
        2 * ∫⁻ δ in Set.Ioo (‖x‖ / (2 * R)) (‖x‖ / R),
          rotationModulus s Ω δ / ENNReal.ofReal δ ∂volume := by
      rw [rotationModulus_congr_ae s hΩ₀_sph, hy_norm,
        show ‖x‖ / (2 * R) = ‖x‖ / R / 2 by ring]
      exact rotationModulus_half_le_two_mul_setLIntegral s Ω (div_pos hx_pos hR)
    calc ENNReal.ofReal (R ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
            eLpNorm (fun w ↦ Ω₀ (w - y) / ‖w - y‖ ^ ((n : ℝ) - α) - Ω₀ w / ‖w‖ ^ ((n : ℝ) - α))
              s (volume.restrict A₁)
        ≤ ENNReal.ofReal (R ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
            (ENNReal.ofReal C₁ * (ENNReal.ofReal ‖y‖ + rotationModulus s Ω₀ (‖y‖ / 2))) := by
          gcongr
          exact hunit y (by rw [hy_norm]; exact div_pos hx_pos hR)
            (by rw [hy_norm]; exact (div_lt_iff₀ hR).mpr hx)
      _ ≤ ENNReal.ofReal (R ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
            (ENNReal.ofReal C₁ * (2 * ENNReal.ofReal (‖x‖ / R) +
              2 * ∫⁻ δ in Set.Ioo (‖x‖ / (2 * R)) (‖x‖ / R),
                rotationModulus s Ω δ / ENNReal.ofReal δ ∂volume)) := by
          gcongr
          · rw [hy_norm]; exact le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ = ENNReal.ofReal (2 * C₁) * ENNReal.ofReal (R ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
            (ENNReal.ofReal (‖x‖ / R) +
              ∫⁻ δ in Set.Ioo (‖x‖ / (2 * R)) (‖x‖ / R),
                rotationModulus s Ω δ / ENNReal.ofReal δ ∂volume) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← mul_add]; ring

/-- Explicit lower-Lebesgue-integral $1 / s$-power form of the annulus translation estimate when
$1 < s < \infty$. -/
theorem exists_setLIntegral_kernel_sub_annulus_rpow_le {n : ℕ} {α ϑ : ℝ} {s : ℝ≥0∞}
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hΩ : SatisfiesLsDini s Ω) (hs : 1 < s) (hstop : s ≠ ∞)
    (hϑ0 : 0 < ϑ) (hϑ : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 < R → ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < ϑ * R →
      (∫⁻ z in {z | R ≤ ‖z‖ ∧ ‖z‖ < 2 * R},
          ‖Ω (z - x) / ‖z - x‖ ^ ((n : ℝ) - α) - Ω z / ‖z‖ ^ ((n : ℝ) - α)‖ₑ ^ s.toReal
            ∂volume) ^ (1 / s.toReal) ≤
        ENNReal.ofReal C * ENNReal.ofReal (R ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
          (ENNReal.ofReal (‖x‖ / R) +
            ∫⁻ δ in Set.Ioo (‖x‖ / (2 * R)) (‖x‖ / R),
              rotationModulus s Ω δ / ENNReal.ofReal δ ∂volume) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  obtain ⟨C, hC, hbound⟩ := exists_eLpNorm_kernel_sub_annulus_le hα0 hαn hΩ hs hϑ0 hϑ
  refine ⟨C, hC, fun {R} hR x hx ↦ ?_⟩
  have hmeas0 : AEStronglyMeasurable (fun z ↦ Ω z / ‖z‖ ^ ((n : ℝ) - α)) volume := by
    simpa using aestronglyMeasurable_kernel_sub_right hn α hΩ.1 hΩ.2.1.aestronglyMeasurable 0
  have hmeas_diff : AEStronglyMeasurable
      (fun z ↦ Ω (z - x) / ‖z - x‖ ^ ((n : ℝ) - α) - Ω z / ‖z‖ ^ ((n : ℝ) - α))
      (volume.restrict {z | R ≤ ‖z‖ ∧ ‖z‖ < 2 * R}) :=
    ((aestronglyMeasurable_kernel_sub_right hn α hΩ.1 hΩ.2.1.aestronglyMeasurable x).sub
      hmeas0).restrict
  rw [← eLpNorm_eq_lintegral_rpow_enorm' (zero_lt_one.trans hs).ne' hstop hmeas_diff]
  exact hbound hR x hx

/-! ### 4. Dyadic Annulus Difference Estimates Under the $L^{s;\beta}$-Dini Condition -/

/-- Single-point dyadic annulus difference estimate comparing the kernel at $x \in B(x_0, r)$ with
its value at the ball center $x_0$, under the $L^{s;\beta}$-Dini condition $\mathfrak{D}_{s;\beta}$
($1 < s \le \infty$, $\beta > 0$, in particular $0 < \beta \le 1$, $0 < \alpha < n$, $j \ge 2$). -/
theorem exists_eLpNorm_kernel_sub_center_dyadicAnnulus_le {n : ℕ} {α β : ℝ} {s : ℝ≥0∞}
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hΩ : SatisfiesLsBetaDini s β Ω) (hs : 1 < s) (hβ0 : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      ∀ x ∈ Metric.ball x₀ r, ∀ {j : ℕ}, 2 ≤ j →
      eLpNorm (fun z ↦ Ω (x - z) / ‖x - z‖ ^ ((n : ℝ) - α) - Ω (x₀ - z) / ‖x₀ - z‖ ^ ((n : ℝ) - α))
          s (volume.restrict (Metric.ball x₀ (2 ^ (j + 1) * r) \ Metric.ball x₀ (2 ^ j * r))) ≤
        ENNReal.ofReal C * ENNReal.ofReal ((2 ^ j * r) ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
          (ENNReal.ofReal ((1 : ℝ) / 2 ^ j) +
            ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β)) *
              ∫⁻ δ in Set.Ioo (‖x - x₀‖ / (2 ^ (j + 1) * r)) (‖x - x₀‖ / (2 ^ j * r)),
                rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  obtain ⟨C, hC, hann⟩ := exists_eLpNorm_kernel_sub_annulus_le hα0 hαn
    (hΩ.satisfiesLsDini hβ0.le) hs (ϑ := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun x₀ {r} hr x hx {j} hj ↦ ?_⟩
  let R : ℝ := (2 : ℝ) ^ j * r
  have hR_pos : 0 < R := by positivity
  have h2R : 2 * R = (2 : ℝ) ^ (j + 1) * r := by dsimp only [R]; rw [pow_succ]; ring
  let u : EuclideanSpace ℝ (Fin n) := x₀ - x
  have hu_norm : ‖u‖ = ‖x - x₀‖ := norm_sub_rev x₀ x
  have hx_lt_r : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ j := by
    have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj
    linarith
  have hu_lt : ‖u‖ < (1 / 4 : ℝ) * R := by
    rw [hu_norm]
    calc ‖x - x₀‖ < r := hx_lt_r
      _ = (1 / 4 : ℝ) * (4 * r) := by ring
      _ ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ j * r) := by gcongr
  let A_R : Set (EuclideanSpace ℝ (Fin n)) := {w | R ≤ ‖w‖ ∧ ‖w‖ < 2 * R}
  have hA_R_meas : MeasurableSet A_R :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hpre : (fun z ↦ x₀ - z) ⁻¹' A_R =
      Metric.ball x₀ (2 ^ (j + 1) * r) \ Metric.ball x₀ (2 ^ j * r) := by
    ext z
    simp only [Set.mem_preimage, A_R, Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball,
      dist_eq_norm, norm_sub_rev z x₀, not_lt, h2R]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
  have hmp_ref : MeasurePreserving (fun z ↦ x₀ - z)
      (volume.restrict (Metric.ball x₀ (2 ^ (j + 1) * r) \ Metric.ball x₀ (2 ^ j * r)))
      (volume.restrict A_R) :=
    hpre ▸ (volume.measurePreserving_sub_left x₀).restrict_preimage hA_R_meas
  have hmeas0 : AEStronglyMeasurable (fun w ↦ Ω w / ‖w‖ ^ ((n : ℝ) - α)) volume := by
    simpa using aestronglyMeasurable_kernel_sub_right hn α hΩ.1 hΩ.2.1.aestronglyMeasurable 0
  have hmeas_w : AEStronglyMeasurable
      (fun w ↦ Ω (w - u) / ‖w - u‖ ^ ((n : ℝ) - α) - Ω w / ‖w‖ ^ ((n : ℝ) - α))
      (volume.restrict A_R) :=
    ((aestronglyMeasurable_kernel_sub_right hn α hΩ.1 hΩ.2.1.aestronglyMeasurable u).sub
      hmeas0).restrict
  have hcomp_eq :
      (fun z ↦ Ω (x - z) / ‖x - z‖ ^ ((n : ℝ) - α) - Ω (x₀ - z) / ‖x₀ - z‖ ^ ((n : ℝ) - α)) =
        (fun w ↦ Ω (w - u) / ‖w - u‖ ^ ((n : ℝ) - α) - Ω w / ‖w‖ ^ ((n : ℝ) - α)) ∘
          (fun z ↦ x₀ - z) := by
    ext z; simp only [Function.comp_apply, show x₀ - z - u = x - z by dsimp only [u]; abel]
  rw [hcomp_eq, eLpNorm_comp_measurePreserving hmeas_w hmp_ref]
  have h1 : ‖x - x₀‖ / R ≤ (1 : ℝ) / 2 ^ j := by
    dsimp only [R]
    calc ‖x - x₀‖ / ((2 : ℝ) ^ j * r) ≤ r / ((2 : ℝ) ^ j * r) := by gcongr
      _ = (1 : ℝ) / 2 ^ j := by field_simp [hr.ne']
  have h2 :
      ∫⁻ δ in Set.Ioo (‖x - x₀‖ / (2 ^ (j + 1) * r)) (‖x - x₀‖ / (2 ^ j * r)),
          rotationModulus s Ω δ / ENNReal.ofReal δ ∂volume ≤
        ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β)) *
          ∫⁻ δ in Set.Ioo (‖x - x₀‖ / (2 ^ (j + 1) * r)) (‖x - x₀‖ / (2 ^ j * r)),
            rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun δ hδ ↦ ?_
    have hδ_pos : 0 < δ := lt_of_le_of_lt (by positivity) hδ.1
    have hpow_le : δ ^ β ≤ (1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β) := by
      calc δ ^ β ≤ ((1 : ℝ) / 2 ^ j) ^ β :=
            Real.rpow_le_rpow hδ_pos.le (hδ.2.le.trans h1) hβ0.le
        _ = (1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β) := by
            rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
              ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num)]
    have hδ_split : ENNReal.ofReal (δ ^ (1 + β)) = ENNReal.ofReal δ * ENNReal.ofReal (δ ^ β) := by
      rw [Real.rpow_add hδ_pos, Real.rpow_one, ENNReal.ofReal_mul hδ_pos.le]
    have heq_div : rotationModulus s Ω δ / ENNReal.ofReal δ =
        ENNReal.ofReal (δ ^ β) * (rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β))) := by
      rw [hδ_split, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hδ_pos).ne') (Or.inl ENNReal.ofReal_ne_top)]
      calc (ENNReal.ofReal δ)⁻¹ * rotationModulus s Ω δ
          = (ENNReal.ofReal (δ ^ β) * (ENNReal.ofReal (δ ^ β))⁻¹) *
              ((ENNReal.ofReal δ)⁻¹ * rotationModulus s Ω δ) := by
            rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ_pos β)).ne'
              ENNReal.ofReal_ne_top, one_mul]
        _ = ENNReal.ofReal (δ ^ β) *
              ((ENNReal.ofReal δ)⁻¹ * (ENNReal.ofReal (δ ^ β))⁻¹ * rotationModulus s Ω δ) := by
            ring
    rw [heq_div]; gcongr
  calc eLpNorm (fun w ↦ Ω (w - u) / ‖w - u‖ ^ ((n : ℝ) - α) - Ω w / ‖w‖ ^ ((n : ℝ) - α)) s
          (volume.restrict A_R)
      ≤ ENNReal.ofReal C * ENNReal.ofReal (R ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
          (ENNReal.ofReal (‖u‖ / R) +
            ∫⁻ δ in Set.Ioo (‖u‖ / (2 * R)) (‖u‖ / R),
              rotationModulus s Ω δ / ENNReal.ofReal δ ∂volume) := hann hR_pos u hu_lt
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal ((2 ^ j * r) ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
          (ENNReal.ofReal ((1 : ℝ) / 2 ^ j) +
            ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β)) *
              ∫⁻ δ in Set.Ioo (‖x - x₀‖ / (2 ^ (j + 1) * r)) (‖x - x₀‖ / (2 ^ j * r)),
                rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume) := by
        rw [hu_norm, h2R]; gcongr

/-- Two-point dyadic annulus difference estimate for homogeneous fractional integral kernels
satisfying the $L^{s;\beta}$-Dini condition $\mathfrak{D}_{s;\beta}$ ($1 < s \le \infty$,
$\beta > 0$, in particular $0 < \beta \le 1$, $0 < \alpha < n$, $j \ge 2$). -/
theorem exists_eLpNorm_kernel_sub_dyadicAnnulus_le {n : ℕ} {α β : ℝ} {s : ℝ≥0∞}
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hΩ : SatisfiesLsBetaDini s β Ω) (hs : 1 < s) (hβ0 : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, ∀ {j : ℕ}, 2 ≤ j →
      eLpNorm (fun z ↦ Ω (x - z) / ‖x - z‖ ^ ((n : ℝ) - α) - Ω (y - z) / ‖y - z‖ ^ ((n : ℝ) - α))
          s (volume.restrict (Metric.ball x₀ (2 ^ (j + 1) * r) \ Metric.ball x₀ (2 ^ j * r))) ≤
        ENNReal.ofReal C * ENNReal.ofReal ((2 ^ j * r) ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
          (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j - 1)) +
            ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β)) *
              ∫⁻ δ in Set.Ioo (‖x - x₀‖ / (2 ^ (j + 1) * r)) (‖x - x₀‖ / (2 ^ j * r)),
                rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume +
            ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β)) *
              ∫⁻ δ in Set.Ioo (‖y - x₀‖ / (2 ^ (j + 1) * r)) (‖y - x₀‖ / (2 ^ j * r)),
                rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume) := by
  obtain ⟨C, hC, hcenter⟩ :=
    exists_eLpNorm_kernel_sub_center_dyadicAnnulus_le hα0 hαn hΩ hs hβ0
  refine ⟨C, hC, fun x₀ {r} hr x hx y hy {j} hj ↦ ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.ball x₀ (2 ^ (j + 1) * r) \ Metric.ball x₀ (2 ^ j * r)
  let fx : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    Ω (x - z) / ‖x - z‖ ^ ((n : ℝ) - α) - Ω (x₀ - z) / ‖x₀ - z‖ ^ ((n : ℝ) - α)
  let fy : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    Ω (y - z) / ‖y - z‖ ^ ((n : ℝ) - α) - Ω (x₀ - z) / ‖x₀ - z‖ ^ ((n : ℝ) - α)
  have hsplit :
      (fun z ↦ Ω (x - z) / ‖x - z‖ ^ ((n : ℝ) - α) - Ω (y - z) / ‖y - z‖ ^ ((n : ℝ) - α)) =
        fx + (-fy) := by
    ext z; simp only [Pi.add_apply, Pi.neg_apply, fx, fy]; ring
  have hpow_add : ENNReal.ofReal ((1 : ℝ) / 2 ^ j) + ENNReal.ofReal ((1 : ℝ) / 2 ^ j) =
      ENNReal.ofReal ((1 : ℝ) / 2 ^ (j - 1)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel (by omega)
    conv_lhs => rw [← hj1, pow_succ]
    ring
  calc eLpNorm (fun z ↦ Ω (x - z) / ‖x - z‖ ^ ((n : ℝ) - α) -
            Ω (y - z) / ‖y - z‖ ^ ((n : ℝ) - α)) s (volume.restrict S)
      = eLpNorm (fx + (-fy)) s (volume.restrict S) := by rw [hsplit]
    _ ≤ eLpNorm fx s (volume.restrict S) + eLpNorm (-fy) s (volume.restrict S) :=
        eLpNorm_add_le hs.le
    _ = eLpNorm fx s (volume.restrict S) + eLpNorm fy s (volume.restrict S) := by rw [eLpNorm_neg]
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal ((2 ^ j * r) ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
          (ENNReal.ofReal ((1 : ℝ) / 2 ^ j) +
            ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β)) *
              ∫⁻ δ in Set.Ioo (‖x - x₀‖ / (2 ^ (j + 1) * r)) (‖x - x₀‖ / (2 ^ j * r)),
                rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume) +
        ENNReal.ofReal C * ENNReal.ofReal ((2 ^ j * r) ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
          (ENNReal.ofReal ((1 : ℝ) / 2 ^ j) +
            ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β)) *
              ∫⁻ δ in Set.Ioo (‖y - x₀‖ / (2 ^ (j + 1) * r)) (‖y - x₀‖ / (2 ^ j * r)),
                rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume) :=
        add_le_add (hcenter x₀ hr x hx hj) (hcenter x₀ hr y hy hj)
    _ = ENNReal.ofReal C * ENNReal.ofReal ((2 ^ j * r) ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
          (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j - 1)) +
            ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β)) *
              ∫⁻ δ in Set.Ioo (‖x - x₀‖ / (2 ^ (j + 1) * r)) (‖x - x₀‖ / (2 ^ j * r)),
                rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume +
            ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β)) *
              ∫⁻ δ in Set.Ioo (‖y - x₀‖ / (2 ^ (j + 1) * r)) (‖y - x₀‖ / (2 ^ j * r)),
                rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume) := by
        rw [← mul_add, ← hpow_add]; ring

end Papers.arxiv_2510_00426

end

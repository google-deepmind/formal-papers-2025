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

public import Papers.arxiv_2506_04809.RotatedSphericalReduction

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Surface Integral Reduction and Outer-Derivative Equivalence

Completes the full 2D-to-1D surface integral reduction of the time-domain Kirchhoff--Helmholtz
boundary integrals over $S_a$ (Eqs. (14)-(15), `Manuscript.tex:479-563`) via rotational invariance
of `(volume : Measure E3).toSphere` under any `RotatedSphereFrame x`, and proves Leibniz
differentiation-under-the-integral equivalence with `kirchhoffReducedOuterDeriv` and
`kirchhoffNormalReducedOuterDeriv`.

## Main declarations

* `RotatedSphereFrame.toLinearIsometryEquiv`,
  `measurePreserving_toSphere_of_linearIsometryEquiv`, `integral_toSphere_rotatedSphereFrame`:
  $O(3)$-invariance of spherical surface measure and rotated spherical change of variables.
* `kirchhoffSphereIntegral_eq_reduced`, `kirchhoffNormalSphereIntegral_eq_reduced`: full
  2D-to-1D surface integral reductions (Eqs. (14)-(15), `Manuscript.tex:479-563`).
* `hasDerivAt_azimuthalMoment0`, `hasDerivAt_azimuthalMomentC`, `hasDerivAt_azimuthalMomentS`:
  Leibniz time-differentiation of azimuthal Fourier moments.
* `kirchhoffReducedOuterDeriv_eq_reduced`, `kirchhoffSphereIntegral_eq_reduced_outerDeriv`,
  `kirchhoffNormalReducedOuterDeriv_eq_reduced`,
  `kirchhoffNormalSphereIntegral_eq_reduced_outerDeriv`, `kirchhoffReducedOuterDeriv_witness`:
  exact outer-derivative equivalences and concrete non-vacuity witness.

## Formalization notes

None; all identities in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped Real Topology Pointwise

namespace Papers.arxiv_2506_04809

/-! ### Linear isometry of a rotated sphere frame and spherical surface measure invariance -/

private def frameLinearIsometry {x : E3} (F : RotatedSphereFrame x) : E3 →ₗᵢ[ℝ] E3 where
  toFun v := v 0 • F.e₁ + v 1 • F.e₂ + v 2 • F.e₃
  map_add' u v := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' r v := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
  norm_map' v := by
    have he11 : inner ℝ F.e₁ F.e₁ = 1 := by rw [real_inner_self_eq_norm_sq, F.norm_e₁, one_pow]
    have he22 : inner ℝ F.e₂ F.e₂ = 1 := by rw [real_inner_self_eq_norm_sq, F.norm_e₂, one_pow]
    have he33 : inner ℝ F.e₃ F.e₃ = 1 := by rw [real_inner_self_eq_norm_sq, F.norm_e₃, one_pow]
    have he21 : inner ℝ F.e₂ F.e₁ = 0 := by rw [real_inner_comm, F.inner_e₁_e₂]
    have he31 : inner ℝ F.e₃ F.e₁ = 0 := by rw [real_inner_comm, F.inner_e₁_e₃]
    have he32 : inner ℝ F.e₃ F.e₂ = 0 := by rw [real_inner_comm, F.inner_e₂_e₃]
    have hsq : ‖v 0 • F.e₁ + v 1 • F.e₂ + v 2 • F.e₃‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, Real.norm_eq_abs, sq_abs,
        he11, he22, he33, F.inner_e₁_e₂, F.inner_e₁_e₃, F.inner_e₂_e₃, he21, he31, he32]
      ring
    change ‖v 0 • F.e₁ + v 1 • F.e₂ + v 2 • F.e₃‖ = ‖v‖
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Linear isometry equivalence of $\mathbb{R}^3$ mapping the standard basis vectors
$(\mathbf{e}_0, \mathbf{e}_1, \mathbf{e}_2)$ to the orthonormal frame `(F.e₁, F.e₂, F.e₃)`. -/
def RotatedSphereFrame.toLinearIsometryEquiv {x : E3} (F : RotatedSphereFrame x) :
    E3 ≃ₗᵢ[ℝ] E3 :=
  { LinearEquiv.ofInjectiveEndo (frameLinearIsometry F).toLinearMap
      (frameLinearIsometry F).injective with
    norm_map' := (frameLinearIsometry F).norm_map' }

/-- Coordinate formula for `F.toLinearIsometryEquiv`. -/
@[simp]
theorem RotatedSphereFrame.toLinearIsometryEquiv_apply {x : E3} (F : RotatedSphereFrame x)
    (v : E3) : F.toLinearIsometryEquiv v = v 0 • F.e₁ + v 1 • F.e₂ + v 2 • F.e₃ := by rfl

/-- `F.toLinearIsometryEquiv` maps the first standard basis vector to `F.e₁`. -/
theorem RotatedSphereFrame.toLinearIsometryEquiv_single_zero {x : E3}
    (F : RotatedSphereFrame x) :
    F.toLinearIsometryEquiv (EuclideanSpace.single 0 1) = F.e₁ := by simp [EuclideanSpace.single]

/-- `F.toLinearIsometryEquiv` maps the second standard basis vector to `F.e₂`. -/
theorem RotatedSphereFrame.toLinearIsometryEquiv_single_one {x : E3}
    (F : RotatedSphereFrame x) :
    F.toLinearIsometryEquiv (EuclideanSpace.single 1 1) = F.e₂ := by simp [EuclideanSpace.single]

/-- `F.toLinearIsometryEquiv` maps the third standard basis vector to `F.e₃`. -/
theorem RotatedSphereFrame.toLinearIsometryEquiv_single_two {x : E3}
    (F : RotatedSphereFrame x) :
    F.toLinearIsometryEquiv (EuclideanSpace.single 2 1) = F.e₃ := by simp [EuclideanSpace.single]

/-- The frame isometry maps standard colatitude spherical coordinates to `rotatedUnitVec F ψ γ`. -/
theorem RotatedSphereFrame.toLinearIsometryEquiv_sphereParam {x : E3}
    (F : RotatedSphereFrame x) (ψ γ : ℝ) :
    F.toLinearIsometryEquiv (PaperLib.SphericalHarmonic.sphereParam γ (Real.pi / 2 - ψ)) =
      rotatedUnitVec F ψ γ := by
  rw [RotatedSphereFrame.toLinearIsometryEquiv_apply,
    PaperLib.SphericalHarmonic.sphereParam_colatitude, rotatedUnitVec_def]; rfl

private def sphereMeasurableEquiv (L : E3 ≃ₗᵢ[ℝ] E3) : S2 ≃ᵐ S2 where
  toFun u := ⟨L (u : E3), mem_sphere_zero_iff_norm.mpr (by
    rw [L.norm_map, mem_sphere_zero_iff_norm.mp u.2])⟩
  invFun u := ⟨L.symm (u : E3), mem_sphere_zero_iff_norm.mpr (by
    rw [L.symm.norm_map, mem_sphere_zero_iff_norm.mp u.2])⟩
  left_inv u := Subtype.ext (L.symm_apply_apply u.1)
  right_inv u := Subtype.ext (L.apply_symm_apply u.1)
  measurable_toFun := (L.continuous.comp continuous_subtype_val).measurable.subtype_mk
  measurable_invFun := (L.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk

/-- Every linear isometry equivalence of $\mathbb{R}^3$ preserves the spherical surface measure
`(volume : Measure E3).toSphere` on $\mathbb{S}^2$. -/
theorem measurePreserving_toSphere_of_linearIsometryEquiv (L : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving
      (fun u : S2 ↦ (⟨L (u : E3), mem_sphere_zero_iff_norm.mpr (by
        rw [L.norm_map, mem_sphere_zero_iff_norm.mp u.2])⟩ : S2))
      (volume : Measure E3).toSphere (volume : Measure E3).toSphere := by
  have hmeas : Measurable (sphereMeasurableEquiv L) := (sphereMeasurableEquiv L).measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  change (Measure.map (sphereMeasurableEquiv L) (volume : Measure E3).toSphere) s = _
  rw [Measure.map_apply hmeas hs, Measure.toSphere_apply' (volume : Measure E3) (hmeas hs),
    Measure.toSphere_apply' (volume : Measure E3) hs]
  congr 1
  have hpre : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereMeasurableEquiv L ⁻¹' s)) =
      L ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext y; constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨r, hr, L (u : E3), ⟨sphereMeasurableEquiv L u, hu, rfl⟩, by simp [map_smul]⟩
    · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, hy⟩
      refine ⟨r, hr, L.symm (v : E3), ⟨(sphereMeasurableEquiv L).symm v, by simpa using hv, rfl⟩,
        L.injective (by simp [map_smul, hy])⟩
  rw [hpre]
  exact L.measurePreserving.measure_preimage_emb
    L.toHomeomorph.toMeasurableEquiv.measurableEmbedding _

/-- Surface integrals over $\mathbb{S}^2$ are invariant under linear isometries of
$\mathbb{R}^3$. -/
theorem integral_toSphere_comp_linearIsometryEquiv (L : E3 ≃ₗᵢ[ℝ] E3) (g : E3 → ℝ) :
    ∫ u : S2, g (L (u : E3)) ∂(volume : Measure E3).toSphere =
      ∫ u : S2, g (u : E3) ∂(volume : Measure E3).toSphere := by
  have hmp : MeasurePreserving (sphereMeasurableEquiv L)
      (volume : Measure E3).toSphere (volume : Measure E3).toSphere :=
    measurePreserving_toSphere_of_linearIsometryEquiv L
  exact hmp.integral_comp' (fun u : S2 ↦ g (u : E3))

/-- Orthogonal frame change-of-variables for surface integrals on $\mathbb{S}^2$: for any
field-point-aligned orthonormal frame `F : RotatedSphereFrame x` and integrable `g` on
$\mathbb{S}^2$,
$$\int_{\mathbb{S}^2} g(\mathbf{u})\,d\sigma(\mathbf{u}) =
  \int_0^\pi \left(\int_0^{2\pi} g(\hat{\mathbf{u}}(\psi, \gamma))\,d\gamma\right)
  \sin\psi\,d\psi.$$ -/
theorem integral_toSphere_rotatedSphereFrame {x : E3} (F : RotatedSphereFrame x) {g : E3 → ℝ}
    (hg : Integrable (fun u : S2 ↦ g (u : E3)) (volume : Measure E3).toSphere) :
    ∫ u : S2, g (u : E3) ∂(volume : Measure E3).toSphere =
      ∫ ψ in (0 : ℝ)..Real.pi,
        (∫ γ in (0 : ℝ)..(2 * Real.pi), g (rotatedUnitVec F ψ γ)) * Real.sin ψ := by
  have hmp : MeasurePreserving (sphereMeasurableEquiv F.toLinearIsometryEquiv)
      (volume : Measure E3).toSphere (volume : Measure E3).toSphere :=
    measurePreserving_toSphere_of_linearIsometryEquiv F.toLinearIsometryEquiv
  have hg' : Integrable (fun u : S2 ↦ g (F.toLinearIsometryEquiv (u : E3)))
      (volume : Measure E3).toSphere :=
    (hmp.integrable_comp_emb
      (sphereMeasurableEquiv F.toLinearIsometryEquiv).measurableEmbedding).mpr hg
  rw [← integral_toSphere_comp_linearIsometryEquiv F.toLinearIsometryEquiv g,
    PaperLib.SphericalHarmonic.integral_toSphere_fin_three_real
      (f := fun v : E3 ↦ g (F.toLinearIsometryEquiv v)) hg']
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun φ ↦ Real.cos φ * ∫ γ in (-Real.pi)..Real.pi,
      g (F.toLinearIsometryEquiv (PaperLib.SphericalHarmonic.sphereParam γ φ)))
    (Real.pi / 2) (a := (0 : ℝ)) (b := Real.pi)
  rw [show Real.pi / 2 - Real.pi = -Real.pi / 2 by ring,
    show Real.pi / 2 - (0 : ℝ) = Real.pi / 2 by ring] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
  rw [Real.cos_pi_div_two_sub, mul_comm]; congr 1
  rw [show (fun γ : ℝ ↦
      g (F.toLinearIsometryEquiv (PaperLib.SphericalHarmonic.sphereParam γ (Real.pi / 2 - ψ)))) =
      fun γ : ℝ ↦ g (rotatedUnitVec F ψ γ) from
    funext fun γ ↦ by rw [F.toLinearIsometryEquiv_sphereParam]]
  have hper : Function.Periodic (fun γ : ℝ ↦ g (rotatedUnitVec F ψ γ)) (2 * Real.pi) := fun γ ↦ by
    simp only [rotatedUnitVec_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    hper.intervalIntegral_add_eq (-Real.pi) 0

/-! ### Full 2D-to-1D surface integral reductions (Eqs. (14)–(15), `Manuscript.tex:479–563`) -/

/-- Full 2D-to-1D surface integral reduction for the time-domain Kirchhoff--Helmholtz boundary
integral (Eq. (14), `Manuscript.tex:479-499`). -/
theorem kirchhoffSphereIntegral_eq_reduced {x : E3} (F : RotatedSphereFrame x) (a c t : ℝ)
    {p dpdt dpdn : E3 → ℝ → ℝ}
    (hint : Integrable
      (fun u : S2 ↦ kirchhoffIntegrand c p dpdt dpdn (u : E3) x (a • (u : E3)) t)
      (volume : Measure E3).toSphere)
    (hintP : ∀ ψ ∈ Set.uIcc (0 : ℝ) Real.pi, IntervalIntegrable
      (fun γ ↦ p (rotatedSpherePoint F a ψ γ) (t - rotatedDist a F.ρ ψ / c)) volume 0 (2 * Real.pi))
    (hintdP : ∀ ψ ∈ Set.uIcc (0 : ℝ) Real.pi, IntervalIntegrable
      (fun γ ↦ dpdt (rotatedSpherePoint F a ψ γ) (t - rotatedDist a F.ρ ψ / c))
      volume 0 (2 * Real.pi))
    (hintN : ∀ ψ ∈ Set.uIcc (0 : ℝ) Real.pi, IntervalIntegrable
      (fun γ ↦ dpdn (rotatedSpherePoint F a ψ γ) (t - rotatedDist a F.ρ ψ / c))
      volume 0 (2 * Real.pi)) :
    kirchhoffSphereIntegral a c p dpdt dpdn x t =
      kirchhoffReducedIntegral a c F.ρ
        (azimuthalMoment0 (fun ψ γ τ ↦ p (rotatedSpherePoint F a ψ γ) τ))
        (azimuthalMoment0 (fun ψ γ τ ↦ dpdt (rotatedSpherePoint F a ψ γ) τ))
        (azimuthalMoment0 (fun ψ γ τ ↦ dpdn (rotatedSpherePoint F a ψ γ) τ)) t := by
  rw [kirchhoffSphereIntegral_def, kirchhoffReducedIntegral_def,
    integral_toSphere_rotatedSphereFrame F
      (g := fun u ↦ kirchhoffIntegrand c p dpdt dpdn u x (a • u) t) hint]
  congr 1; refine intervalIntegral.integral_congr fun ψ hψ ↦ ?_; dsimp only; congr 1
  exact kirchhoffIntegrand_azimuthal_eq F a c ψ t (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (hintP ψ hψ) (hintdP ψ hψ) (hintN ψ hψ)

/-- Full 2D-to-1D surface integral reduction for the normal derivative of the time-domain
Kirchhoff--Helmholtz boundary integral (Eq. (15), `Manuscript.tex:501-563`). -/
theorem kirchhoffNormalSphereIntegral_eq_reduced {x : E3} (F : RotatedSphereFrame x) (a c t : ℝ)
    (n : E3) {p dpdt d2pdt2 dpdn d2pdtdn : E3 → ℝ → ℝ}
    (hint : Integrable
      (fun u : S2 ↦
        kirchhoffNormalIntegrand c p dpdt d2pdt2 dpdn d2pdtdn (u : E3) n x (a • (u : E3)) t)
      (volume : Measure E3).toSphere)
    (hintP : ∀ ψ ∈ Set.uIcc (0 : ℝ) Real.pi, IntervalIntegrable
      (fun γ ↦ p (rotatedSpherePoint F a ψ γ) (t - rotatedDist a F.ρ ψ / c)) volume 0 (2 * Real.pi))
    (hintdP : ∀ ψ ∈ Set.uIcc (0 : ℝ) Real.pi, IntervalIntegrable
      (fun γ ↦ dpdt (rotatedSpherePoint F a ψ γ) (t - rotatedDist a F.ρ ψ / c))
      volume 0 (2 * Real.pi))
    (hintd2P : ∀ ψ ∈ Set.uIcc (0 : ℝ) Real.pi, IntervalIntegrable
      (fun γ ↦ d2pdt2 (rotatedSpherePoint F a ψ γ) (t - rotatedDist a F.ρ ψ / c))
      volume 0 (2 * Real.pi))
    (hintN : ∀ ψ ∈ Set.uIcc (0 : ℝ) Real.pi, IntervalIntegrable
      (fun γ ↦ dpdn (rotatedSpherePoint F a ψ γ) (t - rotatedDist a F.ρ ψ / c))
      volume 0 (2 * Real.pi))
    (hintdN : ∀ ψ ∈ Set.uIcc (0 : ℝ) Real.pi, IntervalIntegrable
      (fun γ ↦ d2pdtdn (rotatedSpherePoint F a ψ γ) (t - rotatedDist a F.ρ ψ / c))
      volume 0 (2 * Real.pi)) :
    let pRot := fun ψ γ τ ↦ p (rotatedSpherePoint F a ψ γ) τ
    let dpdtRot := fun ψ γ τ ↦ dpdt (rotatedSpherePoint F a ψ γ) τ
    let d2pdt2Rot := fun ψ γ τ ↦ d2pdt2 (rotatedSpherePoint F a ψ γ) τ
    let dpdnRot := fun ψ γ τ ↦ dpdn (rotatedSpherePoint F a ψ γ) τ
    let d2pdtdnRot := fun ψ γ τ ↦ d2pdtdn (rotatedSpherePoint F a ψ γ) τ
    kirchhoffNormalSphereIntegral a c p dpdt d2pdt2 dpdn d2pdtdn n x t =
      kirchhoffNormalReducedIntegral a c F.ρ
        (inner ℝ n F.e₁) (inner ℝ n F.e₂) (inner ℝ n F.e₃)
        (azimuthalMoment0 pRot) (azimuthalMomentC pRot) (azimuthalMomentS pRot)
        (azimuthalMoment0 dpdtRot) (azimuthalMomentC dpdtRot) (azimuthalMomentS dpdtRot)
        (azimuthalMoment0 d2pdt2Rot) (azimuthalMomentC d2pdt2Rot) (azimuthalMomentS d2pdt2Rot)
        (azimuthalMoment0 dpdnRot) (azimuthalMomentC dpdnRot) (azimuthalMomentS dpdnRot)
        (azimuthalMoment0 d2pdtdnRot) (azimuthalMomentC d2pdtdnRot)
        (azimuthalMomentS d2pdtdnRot) t := by
  dsimp only
  rw [kirchhoffNormalSphereIntegral_def, kirchhoffNormalReducedIntegral_def,
    integral_toSphere_rotatedSphereFrame F
      (g := fun u ↦ kirchhoffNormalIntegrand c p dpdt d2pdt2 dpdn d2pdtdn u n x (a • u) t) hint]
  congr 1; refine intervalIntegral.integral_congr fun ψ hψ ↦ ?_; dsimp only; congr 1
  have mc := fun {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 (2 * Real.pi)) ↦
    hf.mul_continuousOn Real.continuous_cos.continuousOn
  have ms := fun {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 (2 * Real.pi)) ↦
    hf.mul_continuousOn Real.continuous_sin.continuousOn
  exact kirchhoffNormalIntegrand_azimuthal_eq F a c ψ t n
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (hintP ψ hψ) (mc (hintP ψ hψ)) (ms (hintP ψ hψ))
    (hintdP ψ hψ) (mc (hintdP ψ hψ)) (ms (hintdP ψ hψ))
    (hintd2P ψ hψ) (mc (hintd2P ψ hψ)) (ms (hintd2P ψ hψ))
    (hintN ψ hψ) (mc (hintN ψ hψ)) (ms (hintN ψ hψ))
    (hintdN ψ hψ) (mc (hintdN ψ hψ)) (ms (hintdN ψ hψ))

/-! ### Leibniz differentiation of azimuthal moments and outer-derivative reductions -/

private lemma hasDerivAt_intervalIntegral_of_continuous {a b t₀ : ℝ} (hab : a ≤ b)
    {F F' : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry) (hF' : Continuous F'.uncurry)
    (hderiv : ∀ x ∈ Set.Icc a b, ∀ t : ℝ, HasDerivAt (fun s ↦ F s x) (F' t x) t) :
    HasDerivAt (fun s : ℝ ↦ ∫ x in a..b, F s x) (∫ x in a..b, F' t₀ x) t₀ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
    hF'.continuousOn
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Filter.Eventually.of_forall fun t ↦
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (((hF.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self)
    (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx t ht ↦
      hM (t, x) ⟨Metric.ball_subset_closedBall ht, Set.Ioc_subset_Icc_self hx⟩)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx t _ ↦
      hderiv x (Set.Ioc_subset_Icc_self hx) t)).2
  simpa only [μ, ← intervalIntegral.integral_of_le hab] using hmain

private lemma hasDerivAt_azimuthalWeighted {g dg : ℝ → ℝ → ℝ → ℝ} (w : ℝ → ℝ) (hw : Continuous w)
    (ψ τ₀ : ℝ) (hg : Continuous (fun q : ℝ × ℝ ↦ g ψ q.1 q.2))
    (hdg : Continuous (fun q : ℝ × ℝ ↦ dg ψ q.1 q.2))
    (hderiv : ∀ γ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ τ : ℝ, HasDerivAt (g ψ γ) (dg ψ γ τ) τ) :
    HasDerivAt (fun τ ↦ ∫ γ in (0 : ℝ)..(2 * Real.pi), g ψ γ τ * w γ)
      (∫ γ in (0 : ℝ)..(2 * Real.pi), dg ψ γ τ₀ * w γ) τ₀ :=
  hasDerivAt_intervalIntegral_of_continuous (by positivity)
    (F := fun τ γ ↦ g ψ γ τ * w γ) (F' := fun τ γ ↦ dg ψ γ τ * w γ)
    ((hg.comp (continuous_snd.prodMk continuous_fst)).mul (hw.comp continuous_snd))
    ((hdg.comp (continuous_snd.prodMk continuous_fst)).mul (hw.comp continuous_snd))
    (fun γ hγ τ ↦ (hderiv γ hγ τ).mul_const (w γ))

/-- Leibniz time-differentiation of the zeroth azimuthal Fourier moment `azimuthalMoment0`. -/
theorem hasDerivAt_azimuthalMoment0 {g dg : ℝ → ℝ → ℝ → ℝ} (ψ τ₀ : ℝ)
    (hg : Continuous (fun q : ℝ × ℝ ↦ g ψ q.1 q.2))
    (hdg : Continuous (fun q : ℝ × ℝ ↦ dg ψ q.1 q.2))
    (hderiv : ∀ γ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ τ : ℝ, HasDerivAt (g ψ γ) (dg ψ γ τ) τ) :
    HasDerivAt (azimuthalMoment0 g ψ) (azimuthalMoment0 dg ψ τ₀) τ₀ := by
  rw [show azimuthalMoment0 g ψ = fun τ ↦ ∫ γ in (0 : ℝ)..(2 * Real.pi), g ψ γ τ * 1 from
      funext fun τ ↦ by rw [azimuthalMoment0_def]; simp only [mul_one], azimuthalMoment0_def]
  simpa only [mul_one] using
    hasDerivAt_azimuthalWeighted (fun _ ↦ 1) continuous_const ψ τ₀ hg hdg hderiv

/-- Leibniz time-differentiation of the cosine azimuthal Fourier moment `azimuthalMomentC`. -/
theorem hasDerivAt_azimuthalMomentC {g dg : ℝ → ℝ → ℝ → ℝ} (ψ τ₀ : ℝ)
    (hg : Continuous (fun q : ℝ × ℝ ↦ g ψ q.1 q.2))
    (hdg : Continuous (fun q : ℝ × ℝ ↦ dg ψ q.1 q.2))
    (hderiv : ∀ γ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ τ : ℝ, HasDerivAt (g ψ γ) (dg ψ γ τ) τ) :
    HasDerivAt (azimuthalMomentC g ψ) (azimuthalMomentC dg ψ τ₀) τ₀ := by
  rw [show azimuthalMomentC g ψ = fun τ ↦ ∫ γ in (0 : ℝ)..(2 * Real.pi), g ψ γ τ * Real.cos γ from
      funext (azimuthalMomentC_def g ψ), azimuthalMomentC_def]
  exact hasDerivAt_azimuthalWeighted Real.cos Real.continuous_cos ψ τ₀ hg hdg hderiv

/-- Leibniz time-differentiation of the sine azimuthal Fourier moment `azimuthalMomentS`. -/
theorem hasDerivAt_azimuthalMomentS {g dg : ℝ → ℝ → ℝ → ℝ} (ψ τ₀ : ℝ)
    (hg : Continuous (fun q : ℝ × ℝ ↦ g ψ q.1 q.2))
    (hdg : Continuous (fun q : ℝ × ℝ ↦ dg ψ q.1 q.2))
    (hderiv : ∀ γ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ τ : ℝ, HasDerivAt (g ψ γ) (dg ψ γ τ) τ) :
    HasDerivAt (azimuthalMomentS g ψ) (azimuthalMomentS dg ψ τ₀) τ₀ := by
  rw [show azimuthalMomentS g ψ = fun τ ↦ ∫ γ in (0 : ℝ)..(2 * Real.pi), g ψ γ τ * Real.sin γ from
      funext (azimuthalMomentS_def g ψ), azimuthalMomentS_def]
  exact hasDerivAt_azimuthalWeighted Real.sin Real.continuous_sin ψ τ₀ hg hdg hderiv

private lemma rotatedDist_pos_of_abs_ne {a ρ : ℝ} (ha : 0 < a) (hρ : |ρ| ≠ a) (ψ : ℝ) :
    0 < rotatedDist a ρ ψ := by
  rw [rotatedDist_def]; apply Real.sqrt_pos.mpr
  have hmul : 2 * ρ * a * Real.cos ψ ≤ 2 * |ρ| * a := calc
    2 * ρ * a * Real.cos ψ ≤ |2 * ρ * a * Real.cos ψ| := le_abs_self _
    _ = 2 * |ρ| * a * |Real.cos ψ| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ha]
    _ ≤ 2 * |ρ| * a * 1 := by gcongr; exact Real.abs_cos_le_one ψ
    _ = 2 * |ρ| * a := mul_one _
  have hsq : 0 < (|ρ| - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hρ)
  have habs : |ρ| ^ 2 = ρ ^ 2 := sq_abs ρ
  nlinarith

private lemma continuous_rotatedDist (a ρ : ℝ) : Continuous (rotatedDist a ρ) := by
  rw [show rotatedDist a ρ = fun ψ ↦ Real.sqrt (ρ ^ 2 + a ^ 2 - 2 * ρ * a * Real.cos ψ) from
    funext (rotatedDist_def a ρ)]; fun_prop

private lemma continuous_geomFactors {a ρ : ℝ} (ha : 0 < a) (hρ : |ρ| ≠ a) (nx ny nz : ℝ) :
    Continuous (geomFactorF0 a ρ) ∧ Continuous (geomFactorF1 a ρ nx) ∧
    Continuous (geomFactorF2 a ρ ny) ∧ Continuous (geomFactorF3 a ρ nz) := by
  have hR := continuous_rotatedDist a ρ
  have hdiv : ∀ {f : ℝ → ℝ}, Continuous f → Continuous (fun ψ ↦ f ψ / rotatedDist a ρ ψ) :=
    fun hf ↦ hf.div hR fun ψ ↦ (rotatedDist_pos_of_abs_ne ha hρ ψ).ne'
  exact ⟨by rw [show geomFactorF0 a ρ = _ from funext (geomFactorF0_def a ρ)]
            exact hdiv (by fun_prop),
    by rw [show geomFactorF1 a ρ nx = _ from funext (geomFactorF1_def a ρ nx)]
       exact continuous_const.mul (hdiv (by fun_prop)),
    by rw [show geomFactorF2 a ρ ny = _ from funext (geomFactorF2_def a ρ ny)]
       exact continuous_const.mul (hdiv (by fun_prop)),
    by rw [show geomFactorF3 a ρ nz = _ from funext (geomFactorF3_def a ρ nz)]
       exact continuous_const.mul (hdiv (by fun_prop))⟩

private lemma hasDerivAt_retardedElevation {a c ρ : ℝ} {w : ℝ → ℝ} {Q dQ : ℝ → ℝ → ℝ}
    (hw : Continuous w) (hQ : Continuous Q.uncurry) (hdQ : Continuous dQ.uncurry)
    (hderiv : ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ τ : ℝ, HasDerivAt (Q ψ) (dQ ψ τ) τ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ ψ in (0 : ℝ)..Real.pi, w ψ * Q ψ (s - rotatedDist a ρ ψ / c) * Real.sin ψ)
      (∫ ψ in (0 : ℝ)..Real.pi, w ψ * dQ ψ (t - rotatedDist a ρ ψ / c) * Real.sin ψ) t := by
  have harg : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1 - rotatedDist a ρ q.2 / c)) :=
    continuous_snd.prodMk (continuous_fst.sub
      (((continuous_rotatedDist a ρ).comp continuous_snd).div_const c))
  refine hasDerivAt_intervalIntegral_of_continuous Real.pi_pos.le
    (F := fun s ψ ↦ w ψ * Q ψ (s - rotatedDist a ρ ψ / c) * Real.sin ψ)
    (F' := fun s ψ ↦ w ψ * dQ ψ (s - rotatedDist a ρ ψ / c) * Real.sin ψ)
    (((hw.comp continuous_snd).mul (hQ.comp harg)).mul (Real.continuous_sin.comp continuous_snd))
    (((hw.comp continuous_snd).mul (hdQ.comp harg)).mul (Real.continuous_sin.comp continuous_snd))
    fun ψ hψ s ↦ ?_
  have hcomp : HasDerivAt (fun r ↦ Q ψ (r - rotatedDist a ρ ψ / c))
      (dQ ψ (s - rotatedDist a ρ ψ / c)) s := by
    simpa only [Function.comp_def, smul_eq_mul, one_mul] using
      (hderiv ψ hψ (s - rotatedDist a ρ ψ / c)).scomp s ((hasDerivAt_id' s).sub_const _)
  exact (hcomp.const_mul (w ψ)).mul_const _

private lemma iteratedDeriv_two_retardedElevation {a c ρ : ℝ} {w : ℝ → ℝ}
    {Q dQ d2Q : ℝ → ℝ → ℝ} (hw : Continuous w) (hQ : Continuous Q.uncurry)
    (hdQ : Continuous dQ.uncurry) (hd2Q : Continuous d2Q.uncurry)
    (h1 : ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ τ : ℝ, HasDerivAt (Q ψ) (dQ ψ τ) τ)
    (h2 : ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ τ : ℝ, HasDerivAt (dQ ψ) (d2Q ψ τ) τ) (t : ℝ) :
    iteratedDeriv 2
      (fun s : ℝ ↦ ∫ ψ in (0 : ℝ)..Real.pi, w ψ * Q ψ (s - rotatedDist a ρ ψ / c) * Real.sin ψ) t =
      ∫ ψ in (0 : ℝ)..Real.pi, w ψ * d2Q ψ (t - rotatedDist a ρ ψ / c) * Real.sin ψ := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
    Filter.EventuallyEq.deriv_eq (Filter.Eventually.of_forall fun s ↦
      (hasDerivAt_retardedElevation (a := a) (c := c) (ρ := ρ) hw hQ hdQ h1 s).deriv)]
  exact (hasDerivAt_retardedElevation hw hdQ hd2Q h2 t).deriv

private lemma intervalIntegrable_retardedTerm (a c ρ t : ℝ) {w : ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
    (hw : Continuous w) (hQ : Continuous Q.uncurry) :
    IntervalIntegrable (fun ψ ↦ w ψ * Q ψ (t - rotatedDist a ρ ψ / c) * Real.sin ψ)
      volume 0 Real.pi :=
  ((hw.mul (hQ.comp (continuous_id.prodMk
    (continuous_const.sub ((continuous_rotatedDist a ρ).div_const c))))).mul
    Real.continuous_sin).intervalIntegrable 0 Real.pi

/-- Exact equivalence between the outer-derivative pressure integral `kirchhoffReducedOuterDeriv`
and `kirchhoffReducedIntegral` (Eq. (14), `Manuscript.tex:479-499`). -/
theorem kirchhoffReducedOuterDeriv_eq_reduced {a c ρ : ℝ} (ha : 0 < a) (hc : c ≠ 0)
    (hρ : |ρ| ≠ a) {P₀ dP₀dt N₀ : ℝ → ℝ → ℝ} (t : ℝ)
    (hP₀ : Continuous P₀.uncurry) (hdP₀ : Continuous dP₀dt.uncurry) (hN₀ : Continuous N₀.uncurry)
    (hderivP₀ : ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ τ : ℝ, HasDerivAt (P₀ ψ) (dP₀dt ψ τ) τ) :
    kirchhoffReducedOuterDeriv a c ρ P₀ N₀ t = kirchhoffReducedIntegral a c ρ P₀ dP₀dt N₀ t := by
  rw [kirchhoffReducedOuterDeriv_def, kirchhoffReducedIntegral_def]
  have hR := continuous_rotatedDist a ρ
  have hRne : ∀ ψ, rotatedDist a ρ ψ ≠ 0 := fun ψ ↦ (rotatedDist_pos_of_abs_ne ha hρ ψ).ne'
  have hf₀ := (continuous_geomFactors ha hρ 0 0 0).1
  have hw1 : Continuous (fun ψ ↦ geomFactorF0 a ρ ψ / (rotatedDist a ρ ψ * c)) :=
    hf₀.div (hR.mul continuous_const) (fun ψ ↦ mul_ne_zero (hRne ψ) hc)
  rw [(hasDerivAt_retardedElevation (a := a) (c := c) (ρ := ρ) hw1 hP₀ hdP₀ hderivP₀ t).deriv]
  congr 1
  have hcont2 : Continuous (fun ψ ↦
      (geomFactorF0 a ρ ψ / rotatedDist a ρ ψ ^ 2 * P₀ ψ (t - rotatedDist a ρ ψ / c) -
        N₀ ψ (t - rotatedDist a ρ ψ / c) / rotatedDist a ρ ψ) * Real.sin ψ) := by
    have harg : Continuous (fun ψ : ℝ ↦ (ψ, t - rotatedDist a ρ ψ / c)) :=
      continuous_id.prodMk ((continuous_const (y := t)).sub (hR.div_const c))
    exact (((hf₀.div (hR.pow 2) (fun ψ ↦ pow_ne_zero 2 (hRne ψ))).mul (hP₀.comp harg)).sub
      ((hN₀.comp harg).div hR hRne)).mul Real.continuous_sin
  rw [← intervalIntegral.integral_add (intervalIntegrable_retardedTerm a c ρ t hw1 hdP₀)
    (hcont2.intervalIntegrable 0 Real.pi)]
  exact intervalIntegral.integral_congr fun ψ _ ↦ by dsimp only; ring

private lemma continuous_linComb3 {c₁ c₂ c₃ : ℝ → ℝ} {A B C : ℝ → ℝ → ℝ}
    (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (hc₃ : Continuous c₃)
    (hA : Continuous A.uncurry) (hB : Continuous B.uncurry) (hC : Continuous C.uncurry) :
    Continuous (fun ψ τ ↦ c₁ ψ * A ψ τ + c₂ ψ * B ψ τ + c₃ ψ * C ψ τ).uncurry :=
  (((hc₁.comp continuous_fst).mul hA).add ((hc₂.comp continuous_fst).mul hB)).add
    ((hc₃.comp continuous_fst).mul hC)

private lemma hasDerivAt_linComb3 (c₁ c₂ c₃ : ℝ → ℝ) {A B C dA dB dC : ℝ → ℝ → ℝ}
    (h : ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ τ : ℝ, HasDerivAt (C ψ) (dC ψ τ) τ ∧
      HasDerivAt (A ψ) (dA ψ τ) τ ∧ HasDerivAt (B ψ) (dB ψ τ) τ) :
    ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ τ : ℝ,
      HasDerivAt (fun s ↦ c₁ ψ * A ψ s + c₂ ψ * B ψ s + c₃ ψ * C ψ s)
        (c₁ ψ * dA ψ τ + c₂ ψ * dB ψ τ + c₃ ψ * dC ψ τ) τ :=
  fun ψ hψ τ ↦ ((((h ψ hψ τ).2.1.const_mul (c₁ ψ)).add ((h ψ hψ τ).2.2.const_mul (c₂ ψ))).add
    ((h ψ hψ τ).1.const_mul (c₃ ψ)))

/-- Exact equivalence between the outer-derivative normal integral
`kirchhoffNormalReducedOuterDeriv` and `kirchhoffNormalReducedIntegral`
(Eq. (15), `Manuscript.tex:501-563`). -/
theorem kirchhoffNormalReducedOuterDeriv_eq_reduced {a c ρ : ℝ} (ha : 0 < a) (hc : c ≠ 0)
    (hρ : |ρ| ≠ a) (nx ny nz : ℝ)
    {P₀ P_C P_S dP₀dt dP_Cdt dP_Sdt d2P₀dt2 d2P_Cdt2 d2P_Sdt2
     N₀ N_C N_S dN₀dt dN_Cdt dN_Sdt : ℝ → ℝ → ℝ} (t : ℝ)
    (hP : Continuous P₀.uncurry ∧ Continuous P_C.uncurry ∧ Continuous P_S.uncurry)
    (hdP : Continuous dP₀dt.uncurry ∧ Continuous dP_Cdt.uncurry ∧ Continuous dP_Sdt.uncurry)
    (hd2P : Continuous d2P₀dt2.uncurry ∧ Continuous d2P_Cdt2.uncurry ∧ Continuous d2P_Sdt2.uncurry)
    (hN : Continuous N₀.uncurry ∧ Continuous N_C.uncurry ∧ Continuous N_S.uncurry)
    (hdN : Continuous dN₀dt.uncurry ∧ Continuous dN_Cdt.uncurry ∧ Continuous dN_Sdt.uncurry)
    (hderivP : ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ τ : ℝ, HasDerivAt (P₀ ψ) (dP₀dt ψ τ) τ ∧
      HasDerivAt (P_C ψ) (dP_Cdt ψ τ) τ ∧ HasDerivAt (P_S ψ) (dP_Sdt ψ τ) τ)
    (hderivdP : ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ τ : ℝ, HasDerivAt (dP₀dt ψ) (d2P₀dt2 ψ τ) τ ∧
      HasDerivAt (dP_Cdt ψ) (d2P_Cdt2 ψ τ) τ ∧ HasDerivAt (dP_Sdt ψ) (d2P_Sdt2 ψ τ) τ)
    (hderivN : ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ τ : ℝ, HasDerivAt (N₀ ψ) (dN₀dt ψ τ) τ ∧
      HasDerivAt (N_C ψ) (dN_Cdt ψ τ) τ ∧ HasDerivAt (N_S ψ) (dN_Sdt ψ τ) τ) :
    kirchhoffNormalReducedOuterDeriv a c ρ nx ny nz P₀ P_C P_S N₀ N_C N_S t =
      kirchhoffNormalReducedIntegral a c ρ nx ny nz
        P₀ P_C P_S dP₀dt dP_Cdt dP_Sdt d2P₀dt2 d2P_Cdt2 d2P_Sdt2
        N₀ N_C N_S dN₀dt dN_Cdt dN_Sdt t := by
  rw [kirchhoffNormalReducedOuterDeriv_def, kirchhoffNormalReducedIntegral_def]
  have hR := continuous_rotatedDist a ρ
  have hRne : ∀ ψ, rotatedDist a ρ ψ ≠ 0 := fun ψ ↦ (rotatedDist_pos_of_abs_ne ha hρ ψ).ne'
  obtain ⟨hf₀, hf₁, hf₂, hf₃⟩ := continuous_geomFactors ha hρ nx ny nz
  have hnx : Continuous (fun ψ ↦ nx * Real.sin ψ) := continuous_const.mul Real.continuous_sin
  have hny : Continuous (fun ψ ↦ ny * Real.sin ψ) := continuous_const.mul Real.continuous_sin
  have hnz : Continuous (fun ψ ↦ nz * Real.cos ψ) := continuous_const.mul Real.continuous_cos
  have hPlin := continuous_linComb3 hf₁ hf₂ hf₃ hP.2.1 hP.2.2 hP.1
  have hdPlin := continuous_linComb3 hf₁ hf₂ hf₃ hdP.2.1 hdP.2.2 hdP.1
  have hd2Plin := continuous_linComb3 hf₁ hf₂ hf₃ hd2P.2.1 hd2P.2.2 hd2P.1
  have hPn := continuous_linComb3 hnx hny hnz hP.2.1 hP.2.2 hP.1
  have hdPn := continuous_linComb3 hnx hny hnz hdP.2.1 hdP.2.2 hdP.1
  have hNlin := continuous_linComb3 hf₁ hf₂ hf₃ hN.2.1 hN.2.2 hN.1
  have hdNlin := continuous_linComb3 hf₁ hf₂ hf₃ hdN.2.1 hdN.2.2 hdN.1
  have hw1 : Continuous (fun ψ ↦ geomFactorF0 a ρ ψ / (rotatedDist a ρ ψ * c ^ 2)) :=
    hf₀.div (hR.mul continuous_const) (fun ψ ↦ mul_ne_zero (hRne ψ) (pow_ne_zero 2 hc))
  have hw2 : Continuous (fun ψ ↦ (1 : ℝ) / (rotatedDist a ρ ψ ^ 2 * c)) :=
    continuous_const.div ((hR.pow 2).mul continuous_const)
      (fun ψ ↦ mul_ne_zero (pow_ne_zero 2 (hRne ψ)) hc)
  have hw3 : Continuous (fun ψ ↦ 3 * geomFactorF0 a ρ ψ / (rotatedDist a ρ ψ ^ 2 * c)) :=
    (continuous_const.mul hf₀).div ((hR.pow 2).mul continuous_const)
      (fun ψ ↦ mul_ne_zero (pow_ne_zero 2 (hRne ψ)) hc)
  have hw4 : Continuous (fun ψ ↦ (1 : ℝ) / rotatedDist a ρ ψ ^ 3) :=
    continuous_const.div (hR.pow 3) (fun ψ ↦ pow_ne_zero 3 (hRne ψ))
  have hw5 : Continuous (fun ψ ↦ 3 * geomFactorF0 a ρ ψ / rotatedDist a ρ ψ ^ 3) :=
    (continuous_const.mul hf₀).div (hR.pow 3) (fun ψ ↦ pow_ne_zero 3 (hRne ψ))
  have hw6 : Continuous (fun ψ ↦ (1 : ℝ) / (rotatedDist a ρ ψ * c)) :=
    continuous_const.div (hR.mul continuous_const) (fun ψ ↦ mul_ne_zero (hRne ψ) hc)
  have hw7 : Continuous (fun ψ ↦ (1 : ℝ) / rotatedDist a ρ ψ ^ 2) :=
    continuous_const.div (hR.pow 2) (fun ψ ↦ pow_ne_zero 2 (hRne ψ))
  dsimp only
  rw [iteratedDeriv_two_retardedElevation hw1 hPlin hdPlin hd2Plin
      (hasDerivAt_linComb3 _ _ _ hderivP) (hasDerivAt_linComb3 _ _ _ hderivdP) t,
    (hasDerivAt_retardedElevation hw2 hPn hdPn (hasDerivAt_linComb3 _ _ _ hderivP) t).deriv,
    (hasDerivAt_retardedElevation hw3 hPlin hdPlin (hasDerivAt_linComb3 _ _ _ hderivP) t).deriv,
    (hasDerivAt_retardedElevation hw6 hNlin hdNlin (hasDerivAt_linComb3 _ _ _ hderivN) t).deriv]
  congr 1
  have hI1 := intervalIntegrable_retardedTerm a c ρ t hw1 hd2Plin
  have hI2 := intervalIntegrable_retardedTerm a c ρ t hw2 hdPn
  have hI3 := intervalIntegrable_retardedTerm a c ρ t hw3 hdPlin
  have hI4 := intervalIntegrable_retardedTerm a c ρ t hw4 hPn
  have hI5 := intervalIntegrable_retardedTerm a c ρ t hw5 hPlin
  have hI6 := intervalIntegrable_retardedTerm a c ρ t hw6 hdNlin
  have hI7 := intervalIntegrable_retardedTerm a c ρ t hw7 hNlin
  rw [← intervalIntegral.integral_add hI1 hI2, ← intervalIntegral.integral_add (hI1.add hI2) hI3,
    ← intervalIntegral.integral_add ((hI1.add hI2).add hI3) hI4,
    ← intervalIntegral.integral_add (((hI1.add hI2).add hI3).add hI4) hI5,
    ← intervalIntegral.integral_sub ((((hI1.add hI2).add hI3).add hI4).add hI5) hI6,
    ← intervalIntegral.integral_sub (((((hI1.add hI2).add hI3).add hI4).add hI5).sub hI6) hI7]
  exact intervalIntegral.integral_congr fun ψ _ ↦ by ring

private def rotatedUnitVecS2 {x : E3} (F : RotatedSphereFrame x) (ψ γ : ℝ) : S2 :=
  ⟨rotatedUnitVec F ψ γ, mem_sphere_zero_iff_norm.mpr (norm_rotatedUnitVec F ψ γ)⟩

private lemma continuous_rot_map {α : Type*} [TopologicalSpace α] {x : E3}
    (F : RotatedSphereFrame x) (a : ℝ) {p : E3 → ℝ → ℝ}
    (hp : Continuous (fun q : S2 × ℝ ↦ p (a • (q.1 : E3)) q.2))
    {f₀ f₁ g : α → ℝ} (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) (hg : Continuous g) :
    Continuous (fun t : α ↦ p (rotatedSpherePoint F a (f₀ t) (f₁ t)) (g t)) := by
  have hc : Continuous (fun t : α ↦ rotatedUnitVecS2 F (f₀ t) (f₁ t)) :=
    Continuous.subtype_mk (by
      rw [show (fun t : α ↦ rotatedUnitVec F (f₀ t) (f₁ t)) = fun t ↦
        (Real.sin (f₀ t) * Real.cos (f₁ t)) • F.e₁ +
          (Real.sin (f₀ t) * Real.sin (f₁ t)) • F.e₂ + Real.cos (f₀ t) • F.e₃ from
        funext fun t ↦ rotatedUnitVec_def F (f₀ t) (f₁ t)]
      fun_prop) _
  rw [show (fun t : α ↦ p (rotatedSpherePoint F a (f₀ t) (f₁ t)) (g t)) =
    fun t ↦ p (a • (rotatedUnitVecS2 F (f₀ t) (f₁ t) : E3)) (g t) from
    funext fun t ↦ by rw [rotatedSpherePoint_def]; rfl]
  exact hp.comp (hc.prodMk hg)

private lemma abs_frame_rho_eq_norm {x : E3} (F : RotatedSphereFrame x) : |F.ρ| = ‖x‖ := calc
  |F.ρ| = ‖F.ρ • F.e₃‖ := by rw [norm_smul, Real.norm_eq_abs, F.norm_e₃, mul_one]
  _ = ‖x‖ := congrArg norm F.x_eq.symm

private lemma continuous_azimuthalMoments_sphere {x : E3} (F : RotatedSphereFrame x) (a : ℝ)
    {p : E3 → ℝ → ℝ} (hp : Continuous (fun q : S2 × ℝ ↦ p (a • (q.1 : E3)) q.2)) :
    let pRot := fun ψ γ τ ↦ p (rotatedSpherePoint F a ψ γ) τ
    Continuous (azimuthalMoment0 pRot).uncurry ∧ Continuous (azimuthalMomentC pRot).uncurry ∧
      Continuous (azimuthalMomentS pRot).uncurry := by
  have hrot := continuous_rot_map F a hp (continuous_fst.comp continuous_fst) continuous_snd
    (continuous_snd.comp continuous_fst)
  have hbase : ∀ (w : ℝ → ℝ), Continuous w → Continuous (fun q : ℝ × ℝ ↦
      ∫ γ in (0 : ℝ)..(2 * Real.pi), p (rotatedSpherePoint F a q.1 γ) q.2 * w γ) := fun w hw ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun q : ℝ × ℝ ↦ fun γ : ℝ ↦ p (rotatedSpherePoint F a q.1 γ) q.2 * w γ)
      (hrot.mul (hw.comp continuous_snd)) 0 (2 * Real.pi)
  refine ⟨?_, ?_, ?_⟩
  · convert hbase (fun _ ↦ 1) continuous_const using 1
    ext ⟨ψ, τ⟩; rw [Function.uncurry_apply_pair, azimuthalMoment0_def]; simp only [mul_one]
  · convert hbase Real.cos Real.continuous_cos using 1
    ext ⟨ψ, τ⟩; exact azimuthalMomentC_def _ ψ τ
  · convert hbase Real.sin Real.continuous_sin using 1
    ext ⟨ψ, τ⟩; exact azimuthalMomentS_def _ ψ τ

private lemma intervalIntegrable_rot_of_sphere {x : E3} (F : RotatedSphereFrame x) (a : ℝ)
    {p : E3 → ℝ → ℝ} (hp : Continuous (fun q : S2 × ℝ ↦ p (a • (q.1 : E3)) q.2)) (ψ τ : ℝ) :
    IntervalIntegrable (fun γ ↦ p (rotatedSpherePoint F a ψ γ) τ) volume 0 (2 * Real.pi) :=
  (continuous_rot_map F a hp (continuous_const (y := ψ))
    (continuous_id : Continuous (fun γ : ℝ ↦ γ)) (continuous_const (y := τ))).intervalIntegrable
    _ _

private lemma hasDerivAt_azimuthalMoments_sphere {x : E3} (F : RotatedSphereFrame x) (a : ℝ)
    {g dg : E3 → ℝ → ℝ} (hg : Continuous (fun q : S2 × ℝ ↦ g (a • (q.1 : E3)) q.2))
    (hdg : Continuous (fun q : S2 × ℝ ↦ dg (a • (q.1 : E3)) q.2))
    (hderiv : ∀ u : S2, ∀ τ : ℝ, HasDerivAt (g (a • (u : E3))) (dg (a • (u : E3)) τ) τ) :
    let gRot := fun ψ γ τ ↦ g (rotatedSpherePoint F a ψ γ) τ
    let dgRot := fun ψ γ τ ↦ dg (rotatedSpherePoint F a ψ γ) τ
    ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ τ : ℝ,
      HasDerivAt (azimuthalMoment0 gRot ψ) (azimuthalMoment0 dgRot ψ τ) τ ∧
      HasDerivAt (azimuthalMomentC gRot ψ) (azimuthalMomentC dgRot ψ τ) τ ∧
      HasDerivAt (azimuthalMomentS gRot ψ) (azimuthalMomentS dgRot ψ τ) τ := fun ψ _ τ ↦ by
  have h1 := continuous_rot_map F a hg (continuous_const (y := ψ)) continuous_fst continuous_snd
  have h2 := continuous_rot_map F a hdg (continuous_const (y := ψ)) continuous_fst continuous_snd
  have hpt : ∀ γ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ s : ℝ,
      HasDerivAt (fun r ↦ g (rotatedSpherePoint F a ψ γ) r)
        (dg (rotatedSpherePoint F a ψ γ) s) s := fun γ _ s ↦ by
    simp_rw [rotatedSpherePoint_def]; exact hderiv (rotatedUnitVecS2 F ψ γ) s
  exact ⟨hasDerivAt_azimuthalMoment0 ψ τ h1 h2 hpt, hasDerivAt_azimuthalMomentC ψ τ h1 h2 hpt,
    hasDerivAt_azimuthalMomentS ψ τ h1 h2 hpt⟩

private lemma sphere_dist_ne_zero {a : ℝ} (ha : 0 < a) {x : E3} (hx : ‖x‖ ≠ a) (u : S2) :
    ‖x - a • (u : E3)‖ ≠ 0 := by
  refine norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ hx ?_)
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mem_sphere_zero_iff_norm.mp u.2, mul_one]

private lemma integrable_kirchhoffIntegrand_sphere {a c : ℝ} (ha : 0 < a) (hc : c ≠ 0)
    {p dpdt dpdn : E3 → ℝ → ℝ} {x : E3} (hx : ‖x‖ ≠ a) (t : ℝ)
    (hp : Continuous (fun q : S2 × ℝ ↦ p (a • (q.1 : E3)) q.2))
    (hdp : Continuous (fun q : S2 × ℝ ↦ dpdt (a • (q.1 : E3)) q.2))
    (hdpn : Continuous (fun q : S2 × ℝ ↦ dpdn (a • (q.1 : E3)) q.2)) :
    Integrable (fun u : S2 ↦ kirchhoffIntegrand c p dpdt dpdn (u : E3) x (a • (u : E3)) t)
      (volume : Measure E3).toSphere := by
  have hsub : Continuous (fun u : S2 ↦ x - a • (u : E3)) :=
    continuous_const.sub (continuous_subtype_val.const_smul a)
  have hRne := sphere_dist_ne_zero ha hx
  have hpair : Continuous (fun u : S2 ↦ (u, t - ‖x - a • (u : E3)‖ / c)) :=
    continuous_id.prodMk ((continuous_const (y := t)).sub (hsub.norm.div_const c))
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  simp_rw [kirchhoffIntegrand_def, unitDir_apply, dispDist_apply, retardedTime_apply]
  exact ((((hsub.norm.inv₀ hRne).smul hsub).inner (𝕜 := ℝ) continuous_subtype_val).mul
    (((hdp.comp hpair).div (hsub.norm.mul (continuous_const (y := c)))
      (fun u ↦ mul_ne_zero (hRne u) hc)).add
      ((hp.comp hpair).div (hsub.norm.pow 2) (fun u ↦ pow_ne_zero 2 (hRne u))))).sub
    ((hdpn.comp hpair).div hsub.norm hRne)

private lemma integrable_kirchhoffNormalIntegrand_sphere {a c : ℝ} (ha : 0 < a) (hc : c ≠ 0)
    {p dpdt d2pdt2 dpdn d2pdtdn : E3 → ℝ → ℝ} {n x : E3} (hx : ‖x‖ ≠ a) (t : ℝ)
    (hp : Continuous (fun q : S2 × ℝ ↦ p (a • (q.1 : E3)) q.2))
    (hdp : Continuous (fun q : S2 × ℝ ↦ dpdt (a • (q.1 : E3)) q.2))
    (hd2p : Continuous (fun q : S2 × ℝ ↦ d2pdt2 (a • (q.1 : E3)) q.2))
    (hdpn : Continuous (fun q : S2 × ℝ ↦ dpdn (a • (q.1 : E3)) q.2))
    (hd2pn : Continuous (fun q : S2 × ℝ ↦ d2pdtdn (a • (q.1 : E3)) q.2)) :
    Integrable (fun u : S2 ↦
        kirchhoffNormalIntegrand c p dpdt d2pdt2 dpdn d2pdtdn (u : E3) n x (a • (u : E3)) t)
      (volume : Measure E3).toSphere := by
  have hsub : Continuous (fun u : S2 ↦ x - a • (u : E3)) :=
    continuous_const.sub (continuous_subtype_val.const_smul a)
  have hR := hsub.norm; have hRne := sphere_dist_ne_zero ha hx
  have hrhat := (hR.inv₀ hRne).smul hsub
  have hpair : Continuous (fun u : S2 ↦ (u, t - ‖x - a • (u : E3)‖ / c)) :=
    continuous_id.prodMk ((continuous_const (y := t)).sub (hR.div_const c))
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  simp_rw [kirchhoffNormalIntegrand_def, unitDir_apply, dispDist_apply, retardedTime_apply]
  have h1 := ((hdp.comp hpair).div ((hR.pow 2).mul (continuous_const (y := c)))
    (fun u ↦ mul_ne_zero (pow_ne_zero 2 (hRne u)) hc)).add
    ((hp.comp hpair).div (hR.pow 3) (fun u ↦ pow_ne_zero 3 (hRne u)))
  have h2 := (((hd2p.comp hpair).div (hR.mul (continuous_const (y := c ^ 2)))
    (fun u ↦ mul_ne_zero (hRne u) (pow_ne_zero 2 hc))).add
    (((continuous_const (y := (3 : ℝ))).mul (hdp.comp hpair)).div
      ((hR.pow 2).mul (continuous_const (y := c)))
      (fun u ↦ mul_ne_zero (pow_ne_zero 2 (hRne u)) hc))).add
    (((continuous_const (y := (3 : ℝ))).mul (hp.comp hpair)).div (hR.pow 3)
      (fun u ↦ pow_ne_zero 3 (hRne u)))
  have h3 := ((hdpn.comp hpair).div (hR.pow 2) (fun u ↦ pow_ne_zero 2 (hRne u))).add
    ((hd2pn.comp hpair).div (hR.mul (continuous_const (y := c)))
      (fun u ↦ mul_ne_zero (hRne u) hc))
  exact ((h1.mul ((continuous_const (y := n)).inner (𝕜 := ℝ) continuous_subtype_val)).sub
    (h2.mul ((hrhat.inner (𝕜 := ℝ) continuous_subtype_val).mul
      (hrhat.inner (𝕜 := ℝ) (continuous_const (y := n)))))).add
    (h3.mul (hrhat.inner (𝕜 := ℝ) (continuous_const (y := n))))

/-- Full 2D-to-1D surface integral reduction to the outer-derivative pressure form
(Eq. (14), `Manuscript.tex:479-499`). -/
theorem kirchhoffSphereIntegral_eq_reduced_outerDeriv {x : E3} (F : RotatedSphereFrame x)
    {a c : ℝ} (ha : 0 < a) (hc : c ≠ 0) (hx : ‖x‖ ≠ a) (t : ℝ) {p dpdt dpdn : E3 → ℝ → ℝ}
    (hp : ∀ u : S2, ∀ τ : ℝ, HasDerivAt (p (a • (u : E3))) (dpdt (a • (u : E3)) τ) τ)
    (hcont_p : Continuous (fun q : S2 × ℝ ↦ p (a • (q.1 : E3)) q.2))
    (hcont_dp : Continuous (fun q : S2 × ℝ ↦ dpdt (a • (q.1 : E3)) q.2))
    (hcont_dpn : Continuous (fun q : S2 × ℝ ↦ dpdn (a • (q.1 : E3)) q.2)) :
    kirchhoffSphereIntegral a c p dpdt dpdn x t =
      kirchhoffReducedOuterDeriv a c F.ρ
        (azimuthalMoment0 (fun ψ γ τ ↦ p (rotatedSpherePoint F a ψ γ) τ))
        (azimuthalMoment0 (fun ψ γ τ ↦ dpdn (rotatedSpherePoint F a ψ γ) τ)) t := by
  have hρ : |F.ρ| ≠ a := by rwa [abs_frame_rho_eq_norm F]
  rw [kirchhoffSphereIntegral_eq_reduced F a c t
    (integrable_kirchhoffIntegrand_sphere ha hc hx t hcont_p hcont_dp hcont_dpn)
    (fun ψ _ ↦ intervalIntegrable_rot_of_sphere F a hcont_p ψ _)
    (fun ψ _ ↦ intervalIntegrable_rot_of_sphere F a hcont_dp ψ _)
    (fun ψ _ ↦ intervalIntegrable_rot_of_sphere F a hcont_dpn ψ _)]
  exact (kirchhoffReducedOuterDeriv_eq_reduced ha hc hρ t
    (continuous_azimuthalMoments_sphere F a hcont_p).1
    (continuous_azimuthalMoments_sphere F a hcont_dp).1
    (continuous_azimuthalMoments_sphere F a hcont_dpn).1
    fun ψ hψ τ ↦ (hasDerivAt_azimuthalMoments_sphere F a hcont_p hcont_dp hp ψ hψ τ).1).symm

/-- Full 2D-to-1D surface integral reduction to the outer-derivative normal-derivative form
(Eq. (15), `Manuscript.tex:501-563`). -/
theorem kirchhoffNormalSphereIntegral_eq_reduced_outerDeriv {x : E3} (F : RotatedSphereFrame x)
    {a c : ℝ} (ha : 0 < a) (hc : c ≠ 0) (hx : ‖x‖ ≠ a) (n : E3) (t : ℝ)
    {p dpdt d2pdt2 dpdn d2pdtdn : E3 → ℝ → ℝ}
    (hp : ∀ u : S2, ∀ τ : ℝ, HasDerivAt (p (a • (u : E3))) (dpdt (a • (u : E3)) τ) τ)
    (hdp : ∀ u : S2, ∀ τ : ℝ, HasDerivAt (dpdt (a • (u : E3))) (d2pdt2 (a • (u : E3)) τ) τ)
    (hdpn : ∀ u : S2, ∀ τ : ℝ, HasDerivAt (dpdn (a • (u : E3))) (d2pdtdn (a • (u : E3)) τ) τ)
    (hcont_p : Continuous (fun q : S2 × ℝ ↦ p (a • (q.1 : E3)) q.2))
    (hcont_dp : Continuous (fun q : S2 × ℝ ↦ dpdt (a • (q.1 : E3)) q.2))
    (hcont_d2p : Continuous (fun q : S2 × ℝ ↦ d2pdt2 (a • (q.1 : E3)) q.2))
    (hcont_dpn : Continuous (fun q : S2 × ℝ ↦ dpdn (a • (q.1 : E3)) q.2))
    (hcont_d2pn : Continuous (fun q : S2 × ℝ ↦ d2pdtdn (a • (q.1 : E3)) q.2)) :
    let pRot := fun ψ γ τ ↦ p (rotatedSpherePoint F a ψ γ) τ
    let dpdnRot := fun ψ γ τ ↦ dpdn (rotatedSpherePoint F a ψ γ) τ
    kirchhoffNormalSphereIntegral a c p dpdt d2pdt2 dpdn d2pdtdn n x t =
      kirchhoffNormalReducedOuterDeriv a c F.ρ
        (inner ℝ n F.e₁) (inner ℝ n F.e₂) (inner ℝ n F.e₃)
        (azimuthalMoment0 pRot) (azimuthalMomentC pRot) (azimuthalMomentS pRot)
        (azimuthalMoment0 dpdnRot) (azimuthalMomentC dpdnRot) (azimuthalMomentS dpdnRot) t := by
  dsimp only
  have hρ : |F.ρ| ≠ a := by rwa [abs_frame_rho_eq_norm F]
  rw [kirchhoffNormalSphereIntegral_eq_reduced F a c t n
    (integrable_kirchhoffNormalIntegrand_sphere ha hc hx t hcont_p hcont_dp hcont_d2p
      hcont_dpn hcont_d2pn)
    (fun ψ _ ↦ intervalIntegrable_rot_of_sphere F a hcont_p ψ _)
    (fun ψ _ ↦ intervalIntegrable_rot_of_sphere F a hcont_dp ψ _)
    (fun ψ _ ↦ intervalIntegrable_rot_of_sphere F a hcont_d2p ψ _)
    (fun ψ _ ↦ intervalIntegrable_rot_of_sphere F a hcont_dpn ψ _)
    (fun ψ _ ↦ intervalIntegrable_rot_of_sphere F a hcont_d2pn ψ _)]
  exact (kirchhoffNormalReducedOuterDeriv_eq_reduced ha hc hρ
    (inner ℝ n F.e₁) (inner ℝ n F.e₂) (inner ℝ n F.e₃) t
    (continuous_azimuthalMoments_sphere F a hcont_p)
    (continuous_azimuthalMoments_sphere F a hcont_dp)
    (continuous_azimuthalMoments_sphere F a hcont_d2p)
    (continuous_azimuthalMoments_sphere F a hcont_dpn)
    (continuous_azimuthalMoments_sphere F a hcont_d2pn)
    (hasDerivAt_azimuthalMoments_sphere F a hcont_p hcont_dp hp)
    (hasDerivAt_azimuthalMoments_sphere F a hcont_dp hcont_d2p hdp)
    (hasDerivAt_azimuthalMoments_sphere F a hcont_dpn hcont_d2pn hdpn)).symm

/-- Concrete non-vacuity witness instantiating both `kirchhoffSphereIntegral_eq_reduced_outerDeriv`
and `kirchhoffNormalSphereIntegral_eq_reduced_outerDeriv` at $a = 1$, $c = 1$,
$\mathbf{x} = (0, 0, 2)$, $\hat{\mathbf{n}} = (0, 0, 1)$, $p(\mathbf{y}, \tau) = \tau^2$, and
$\partial p / \partial n_1(\mathbf{y}, \tau) = \tau$. -/
theorem kirchhoffReducedOuterDeriv_witness (t : ℝ) :
    let F := standardRotatedSphereFrame 2
    let n : E3 := EuclideanSpace.single 2 1
    let pRot := fun ψ γ τ ↦ (fun (_ : E3) (s : ℝ) ↦ s ^ 2) (rotatedSpherePoint F 1 ψ γ) τ
    let dpdnRot := fun ψ γ τ ↦ (fun (_ : E3) (s : ℝ) ↦ s) (rotatedSpherePoint F 1 ψ γ) τ
    kirchhoffSphereIntegral 1 1 (fun _ τ ↦ τ ^ 2) (fun _ τ ↦ 2 * τ) (fun _ τ ↦ τ)
        ((2 : ℝ) • EuclideanSpace.single 2 1) t =
      kirchhoffReducedOuterDeriv 1 1 F.ρ
        (azimuthalMoment0 pRot) (azimuthalMoment0 dpdnRot) t ∧
    kirchhoffNormalSphereIntegral 1 1 (fun _ τ ↦ τ ^ 2) (fun _ τ ↦ 2 * τ) (fun _ _ ↦ 2)
        (fun _ τ ↦ τ) (fun _ _ ↦ 1) n ((2 : ℝ) • EuclideanSpace.single 2 1) t =
      kirchhoffNormalReducedOuterDeriv 1 1 F.ρ
        (inner ℝ n F.e₁) (inner ℝ n F.e₂) (inner ℝ n F.e₃)
        (azimuthalMoment0 pRot) (azimuthalMomentC pRot) (azimuthalMomentS pRot)
        (azimuthalMoment0 dpdnRot) (azimuthalMomentC dpdnRot) (azimuthalMomentS dpdnRot) t := by
  have hx : ‖(2 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ ≠ (1 : ℝ) := by
    rw [norm_smul]; simp
  have hp : ∀ u : S2, ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * τ) τ := fun _ τ ↦ by
    simpa using hasDerivAt_pow 2 τ
  have hdp : ∀ u : S2, ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * s) 2 τ := fun _ τ ↦ by
    simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
  exact ⟨kirchhoffSphereIntegral_eq_reduced_outerDeriv (standardRotatedSphereFrame 2)
      (by norm_num) (by norm_num) hx t hp
      (continuous_snd.pow 2) (continuous_const.mul continuous_snd) continuous_snd,
    kirchhoffNormalSphereIntegral_eq_reduced_outerDeriv (standardRotatedSphereFrame 2)
      (by norm_num) (by norm_num) hx (EuclideanSpace.single 2 1) t hp hdp
      (fun _ τ ↦ hasDerivAt_id τ) (continuous_snd.pow 2) (continuous_const.mul continuous_snd)
      continuous_const continuous_snd continuous_const⟩

end Papers.arxiv_2506_04809

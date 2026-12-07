module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Dong-ha Kim, Dowan Koo,
   Eitan Tadmor, "Large-time behavior of pressureless Euler--Poisson equations with background
   states", arXiv:2506.07812, https://arxiv.org/abs/2506.07812, DOI:
   https://doi.org/10.1016/j.physd.2025.134979. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.TorusSpacetimeCalculus
public import Papers.arxiv_2506_07812.Defs

import PaperLib.Analysis.Sobolev.VerticalAverageOscillation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Damped Pressureless Euler–Poisson Systems on the 1D Torus

This module develops projections, conservation laws, mean-velocity decay, uniform `L^∞` bounds,
and active/negative witnesses for classical solutions on `[0, ∞) × UnitAddCircle` to the damped
pressureless Euler–Poisson system and its cold-ion Maxwell–Boltzmann specialization.

## Main declarations

* `Papers.arxiv_2506_07812.IsClassicalEulerPoisson` projections,
  `IsClassicalEulerPoisson.of_pos_time`, `neutrality`, `background_eq`,
  `continuousOn_background`, `mass_conserved`, `mean_velocity_hasDerivAt`, `mean_velocity_eq`,
  and `abs_mean_velocity_le`.
* `Papers.arxiv_2506_07812.IsClassicalColdIonEulerPoisson` projections, `mass_eq_one`,
  `exp_phi_neutrality`, `exists_phi_eq_zero`, and `timeDeriv_poisson`.
* `Papers.arxiv_2506_07812.HasDensityVelBounds` and
  `Papers.arxiv_2506_07812.HasBackgroundBounds` projections,
  `HasDensityVelBounds.eLpNorm_spaceDeriv_u_le`, `hasDensityVelBounds_iff_eLpNorm`,
  `IsClassicalColdIonEulerPoisson.rhoMin_le_one`, `IsClassicalColdIonEulerPoisson.one_le_rhoMax`,
  and `generalQuantNorm5_*` / `coldIonQuantNorm6_*` norm estimates.
* `Papers.arxiv_2506_07812.isClassicalColdIonEulerPoisson_dampedConst`,
  `Papers.arxiv_2506_07812.not_isClassicalEulerPoisson_of_nu_nonpos`, and
  `Papers.arxiv_2506_07812.not_isClassicalColdIonEulerPoisson_of_mass_ne_one`.

## Source correspondence

* Formalizes Section 1 of
  `arXiv:2506.07812v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open UnitAddCircle (spaceTimeLift spaceDeriv timeDeriv torusLInfNorm)
open scoped ContDiff

namespace Papers.arxiv_2506_07812

/-! ### Private calculus, integration, and measure helpers -/

private lemma integrable_circle {g : UnitAddCircle → ℝ} (hg : Continuous g) : Integrable g :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma integral_const_unitAddCircle (a : ℝ) : ∫ _x : UnitAddCircle, a = a := by
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

private lemma continuous_slice {F : ℝ → UnitAddCircle → ℝ} {s : Set ℝ} {t : ℝ}
    (hF : ContinuousOn (spaceTimeLift F) (s ×ˢ univ)) (ht : t ∈ s) :
    Continuous (F t) :=
  (UnitAddCircle.continuousOn_of_continuousOn_spaceTimeLift hF).comp_continuous
    (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩

private lemma continuousOn_time_slice {F : ℝ → UnitAddCircle → ℝ}
    (hF : ContinuousOn (spaceTimeLift F) (Ici 0 ×ˢ univ)) (y : ℝ) :
    ContinuousOn (fun τ : ℝ ↦ F τ (y : UnitAddCircle)) (Ici 0) := by
  simpa only [Function.comp_def, id_eq, UnitAddCircle.spaceTimeLift_apply] using
    hF.comp (continuous_id.prodMk continuous_const).continuousOn
      fun τ hτ ↦ ⟨hτ, mem_univ y⟩

private lemma hasDerivAt_integral_of_contDiffOn {F : ℝ → UnitAddCircle → ℝ} {t : ℝ}
    (ht : 0 < t) (hF_cont : ContinuousOn (spaceTimeLift F) (Ici 0 ×ˢ univ))
    (hF_cd : ContDiffOn ℝ 1 (spaceTimeLift F) (Ioi 0 ×ˢ univ)) :
    HasDerivAt (fun τ : ℝ ↦ ∫ x : UnitAddCircle, F τ x)
      (∫ x : UnitAddCircle, timeDeriv F t x) t :=
  UnitAddCircle.hasDerivAt_integral (a := 0) (b := t + 1) ⟨ht, by linarith⟩
    (hF_cont.mono fun p hp ↦ ⟨mem_Ici.2 (mem_Ioo.1 (mem_prod.1 hp).1).1.le, mem_univ _⟩)
    ((UnitAddCircle.continuousOn_spaceTimeLift_timeDeriv hF_cd).mono fun p hp ↦
      ⟨mem_Ioi.2 (mem_Ioo.1 (mem_prod.1 hp).1).1, mem_univ _⟩)
    fun _ hτ _ ↦ UnitAddCircle.hasDerivAt_spaceTimeLift_time
      (UnitAddCircle.differentiableAt_spaceTimeLift_of_contDiffOn hF_cd (mem_Ioo.1 hτ).1)

private lemma eq_at_zero_of_hasDerivAt_zero {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_deriv : ∀ τ : ℝ, 0 < τ → HasDerivAt g 0 τ) :
    g t = g 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_pos
      (hg_cont.mono Icc_subset_Ici_self) fun τ hτ ↦ hg_deriv τ hτ.1
    have hsub : t - 0 ≠ 0 := sub_ne_zero.2 ht_pos.ne'
    have hnum : g t - g 0 = 0 := by
      have hc' := hc.symm
      rw [div_eq_zero_iff] at hc'
      exact hc'.resolve_right hsub
    linarith

private lemma hasDerivAt_exp_const_mul (a t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (a * τ)) (Real.exp (a * t) * a) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ a * τ) a t := by
    simpa only [zero_mul, zero_add, mul_one] using
      (hasDerivAt_const t a).fun_mul (hasDerivAt_id' t)
  simpa only [Function.comp_def] using (Real.hasDerivAt_exp (a * t)).comp t hlin

private lemma circleDeriv_const (c : ℝ) (x : UnitAddCircle) :
    VerticalOscillation.circleDeriv 1 (fun _ : UnitAddCircle ↦ c) x = 0 := by
  rw [VerticalOscillation.circleDeriv_apply]
  exact deriv_const 0 c

private lemma circleDeriv_mul {f g : UnitAddCircle → ℝ} {x : UnitAddCircle}
    (hf : DifferentiableAt ℝ (fun s : ℝ ↦ f (x + (s : UnitAddCircle))) 0)
    (hg : DifferentiableAt ℝ (fun s : ℝ ↦ g (x + (s : UnitAddCircle))) 0) :
    VerticalOscillation.circleDeriv 1 (fun z ↦ f z * g z) x =
      VerticalOscillation.circleDeriv 1 f x * g x +
        f x * VerticalOscillation.circleDeriv 1 g x := by
  have h0 : x + ((0 : ℝ) : UnitAddCircle) = x := by simp
  simpa only [VerticalOscillation.circleDeriv_apply, h0] using deriv_fun_mul hf hg

private lemma forall_mem_Ici_prod_univ_of_continuousOn_of_ae {g : ℝ × UnitAddCircle → ℝ} {M : ℝ}
    (hg_cont : ContinuousOn g (Ici 0 ×ˢ univ))
    (hae : ∀ᵐ p ∂(volume.restrict (Ici 0 ×ˢ univ)), |g p| ≤ M) :
    ∀ t, 0 ≤ t → ∀ x : UnitAddCircle, |g (t, x)| ≤ M := by
  intro t ht x
  by_contra hlt
  push Not at hlt
  have hae' : ∀ᵐ p ∂volume, p ∈ Ici 0 ×ˢ univ → |g p| ≤ M :=
    (ae_restrict_iff' (measurableSet_Ici.prod MeasurableSet.univ)).1 hae
  obtain ⟨W, hW_open, htxW, hW_sub⟩ :=
    mem_nhdsWithin.1 (hg_cont.abs (t, x) ⟨ht, mem_univ x⟩ (isOpen_Ioi.mem_nhds hlt))
  obtain ⟨U, V, hU_open, hV_open, htU, hxV, hUV⟩ := isOpen_prod_iff.1 hW_open t x htxW
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.1 hU_open t htU
  let U' : Set ℝ := U ∩ Ioi 0
  have hU'_open : IsOpen U' := hU_open.inter isOpen_Ioi
  have hmid_mem : t + ε / 2 ∈ U' := by
    refine ⟨hball (Metric.mem_ball.2 ?_), mem_Ioi.2 (by linarith)⟩
    rw [Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (half_pos hε_pos)]
    linarith
  have hsub_null : U' ×ˢ V ⊆ {p : ℝ × UnitAddCircle | ¬ (p ∈ Ici 0 ×ˢ univ → |g p| ≤ M)} := by
    rintro ⟨τ, y⟩ ⟨hτ, hy⟩
    have hmem_dom : (τ, y) ∈ Ici (0 : ℝ) ×ˢ (univ : Set UnitAddCircle) :=
      ⟨mem_Ici.2 (mem_Ioi.1 hτ.2).le, mem_univ y⟩
    exact fun h_imp ↦ not_lt_of_ge (h_imp hmem_dom) (hW_sub ⟨hUV ⟨hτ.1, hy⟩, hmem_dom⟩)
  have hzero : volume (U' ×ˢ V) = 0 :=
    measure_mono_null hsub_null (by simpa only [ae_iff] using hae')
  have hvol_circle : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hU'_ne : (volume : Measure ℝ) U' ≠ 0 := hU'_open.measure_ne_zero volume ⟨t + ε / 2, hmid_mem⟩
  have hV_ne : (volume : Measure UnitAddCircle) V ≠ 0 := by
    rw [hvol_circle]
    exact hV_open.measure_ne_zero AddCircle.haarAddCircle ⟨x, hxV⟩
  have hprod_ne : volume (U' ×ˢ V) ≠ 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact mul_ne_zero hU'_ne hV_ne
  exact hprod_ne hzero

/-! ### Classical damped pressureless Euler–Poisson solutions -/

section ClassicalEulerPoisson

section Projections

variable {ν k : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ}

/-- Positivity of the damping coefficient `ν`. -/
theorem IsClassicalEulerPoisson.nu_pos (h : IsClassicalEulerPoisson ν k ρ u φ c) : 0 < ν :=
  (isClassicalEulerPoisson_iff.1 h).1

/-- Continuity of `spaceTimeLift ρ` on `[0, ∞) × ℝ`. -/
theorem IsClassicalEulerPoisson.continuousOn_rho (h : IsClassicalEulerPoisson ν k ρ u φ c) :
    ContinuousOn (spaceTimeLift ρ) (Ici 0 ×ˢ univ) :=
  (isClassicalEulerPoisson_iff.1 h).2.1

/-- Continuity of `spaceTimeLift u` on `[0, ∞) × ℝ`. -/
theorem IsClassicalEulerPoisson.continuousOn_u (h : IsClassicalEulerPoisson ν k ρ u φ c) :
    ContinuousOn (spaceTimeLift u) (Ici 0 ×ˢ univ) :=
  (isClassicalEulerPoisson_iff.1 h).2.2.1

/-- Continuity of `spaceTimeLift (spaceDeriv u)` on `[0, ∞) × ℝ`. -/
theorem IsClassicalEulerPoisson.continuousOn_spaceDeriv_u
    (h : IsClassicalEulerPoisson ν k ρ u φ c) :
    ContinuousOn (spaceTimeLift (spaceDeriv u)) (Ici 0 ×ˢ univ) :=
  (isClassicalEulerPoisson_iff.1 h).2.2.2.1

/-- Continuity of `spaceTimeLift (spaceDeriv φ)` on `[0, ∞) × ℝ`. -/
theorem IsClassicalEulerPoisson.continuousOn_spaceDeriv_phi
    (h : IsClassicalEulerPoisson ν k ρ u φ c) :
    ContinuousOn (spaceTimeLift (spaceDeriv φ)) (Ici 0 ×ˢ univ) :=
  (isClassicalEulerPoisson_iff.1 h).2.2.2.2.1

/-- Continuity of `spaceTimeLift (spaceDeriv (spaceDeriv φ))` on `[0, ∞) × ℝ`. -/
theorem IsClassicalEulerPoisson.continuousOn_spaceDeriv2_phi
    (h : IsClassicalEulerPoisson ν k ρ u φ c) :
    ContinuousOn (spaceTimeLift (spaceDeriv (spaceDeriv φ))) (Ici 0 ×ˢ univ) :=
  (isClassicalEulerPoisson_iff.1 h).2.2.2.2.2.1

/-- `C¹` regularity of `spaceTimeLift ρ` on `(0, ∞) × ℝ`. -/
theorem IsClassicalEulerPoisson.contDiffOn_rho (h : IsClassicalEulerPoisson ν k ρ u φ c) :
    ContDiffOn ℝ 1 (spaceTimeLift ρ) (Ioi 0 ×ˢ univ) :=
  (isClassicalEulerPoisson_iff.1 h).2.2.2.2.2.2.1

/-- `C¹` regularity of `spaceTimeLift u` on `(0, ∞) × ℝ`. -/
theorem IsClassicalEulerPoisson.contDiffOn_u (h : IsClassicalEulerPoisson ν k ρ u φ c) :
    ContDiffOn ℝ 1 (spaceTimeLift u) (Ioi 0 ×ˢ univ) :=
  (isClassicalEulerPoisson_iff.1 h).2.2.2.2.2.2.2.1

/-- `C¹` regularity of `spaceTimeLift (spaceDeriv u)` on `(0, ∞) × ℝ`. -/
theorem IsClassicalEulerPoisson.contDiffOn_spaceDeriv_u
    (h : IsClassicalEulerPoisson ν k ρ u φ c) :
    ContDiffOn ℝ 1 (spaceTimeLift (spaceDeriv u)) (Ioi 0 ×ˢ univ) :=
  (isClassicalEulerPoisson_iff.1 h).2.2.2.2.2.2.2.2.1

/-- `C²` spatial regularity of `x ↦ φ t (x : UnitAddCircle)` for all `t ≥ 0`. -/
theorem IsClassicalEulerPoisson.contDiff_phi (h : IsClassicalEulerPoisson ν k ρ u φ c)
    {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ 2 fun x : ℝ ↦ φ t (x : UnitAddCircle) :=
  (isClassicalEulerPoisson_iff.1 h).2.2.2.2.2.2.2.2.2.1 t ht

/-- Pointwise continuity equation for `t > 0`. -/
theorem IsClassicalEulerPoisson.continuity_eq (h : IsClassicalEulerPoisson ν k ρ u φ c)
    {t : ℝ} (ht : 0 < t) (x : UnitAddCircle) :
    timeDeriv ρ t x + spaceDeriv (fun τ y ↦ ρ τ y * u τ y) t x = 0 :=
  (isClassicalEulerPoisson_iff.1 h).2.2.2.2.2.2.2.2.2.2.1 t ht x

/-- Pointwise momentum equation for `t > 0`. -/
theorem IsClassicalEulerPoisson.momentum_eq (h : IsClassicalEulerPoisson ν k ρ u φ c)
    {t : ℝ} (ht : 0 < t) (x : UnitAddCircle) :
    timeDeriv u t x + u t x * spaceDeriv u t x = -ν * u t x - k * spaceDeriv φ t x :=
  (isClassicalEulerPoisson_iff.1 h).2.2.2.2.2.2.2.2.2.2.2.1 t ht x

/-- Pointwise Poisson equation for `t ≥ 0`. -/
theorem IsClassicalEulerPoisson.poisson_eq (h : IsClassicalEulerPoisson ν k ρ u φ c)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddCircle) :
    -(spaceDeriv (spaceDeriv φ) t x) = ρ t x - c t x :=
  (isClassicalEulerPoisson_iff.1 h).2.2.2.2.2.2.2.2.2.2.2.2 t ht x

end Projections

/-- Constructor for `IsClassicalEulerPoisson` when the Poisson equation is verified for `t > 0`
and `spaceTimeLift c` is continuous on `[0, ∞) × ℝ` (extending to `t = 0` by continuity). -/
theorem IsClassicalEulerPoisson.of_pos_time {ν k : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ}
    (hν : 0 < ν)
    (hρ_cont : ContinuousOn (spaceTimeLift ρ) (Ici 0 ×ˢ univ))
    (hu_cont : ContinuousOn (spaceTimeLift u) (Ici 0 ×ˢ univ))
    (hux_cont : ContinuousOn (spaceTimeLift (spaceDeriv u)) (Ici 0 ×ˢ univ))
    (hφx_cont : ContinuousOn (spaceTimeLift (spaceDeriv φ)) (Ici 0 ×ˢ univ))
    (hφxx_cont : ContinuousOn (spaceTimeLift (spaceDeriv (spaceDeriv φ))) (Ici 0 ×ˢ univ))
    (hρ_cd : ContDiffOn ℝ 1 (spaceTimeLift ρ) (Ioi 0 ×ˢ univ))
    (hu_cd : ContDiffOn ℝ 1 (spaceTimeLift u) (Ioi 0 ×ˢ univ))
    (hux_cd : ContDiffOn ℝ 1 (spaceTimeLift (spaceDeriv u)) (Ioi 0 ×ˢ univ))
    (hφ_cd : ∀ t, 0 ≤ t → ContDiff ℝ 2 fun x : ℝ ↦ φ t (x : UnitAddCircle))
    (hcont_eq : ∀ t, 0 < t → ∀ x : UnitAddCircle,
      timeDeriv ρ t x + spaceDeriv (fun τ y ↦ ρ τ y * u τ y) t x = 0)
    (hmom_eq : ∀ t, 0 < t → ∀ x : UnitAddCircle,
      timeDeriv u t x + u t x * spaceDeriv u t x = -ν * u t x - k * spaceDeriv φ t x)
    (hpois_eq : ∀ t, 0 < t → ∀ x : UnitAddCircle,
      -(spaceDeriv (spaceDeriv φ) t x) = ρ t x - c t x)
    (hc_cont : ContinuousOn (spaceTimeLift c) (Ici 0 ×ˢ univ)) :
    IsClassicalEulerPoisson ν k ρ u φ c := by
  refine isClassicalEulerPoisson_iff.2 ⟨hν, hρ_cont, hu_cont, hux_cont, hφx_cont, hφxx_cont,
    hρ_cd, hu_cd, hux_cd, hφ_cd, hcont_eq, hmom_eq, fun t ht x ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hlhs : ContinuousWithinAt
        (fun τ : ℝ ↦ -(spaceDeriv (spaceDeriv φ) τ (y : UnitAddCircle))) (Ioi 0) 0 :=
      ((continuousOn_time_slice hφxx_cont y).neg 0 (mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self
    have hrhs : ContinuousWithinAt
        (fun τ : ℝ ↦ ρ τ (y : UnitAddCircle) - c τ (y : UnitAddCircle)) (Ioi 0) 0 :=
      (((continuousOn_time_slice hρ_cont y).sub (continuousOn_time_slice hc_cont y))
        0 (mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self
    have hev : (fun τ : ℝ ↦ -(spaceDeriv (spaceDeriv φ) τ (y : UnitAddCircle))) =ᶠ[𝓝[>] 0]
        fun τ : ℝ ↦ ρ τ (y : UnitAddCircle) - c τ (y : UnitAddCircle) :=
      eventually_nhdsWithin_of_forall fun τ hτ ↦ hpois_eq τ (mem_Ioi.1 hτ) (y : UnitAddCircle)
    exact tendsto_nhds_unique hlhs (hrhs.congr' hev.symm)
  · exact hpois_eq t ht_pos x

section ConservationAndMeanVelocity

variable {ν k : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ}

/-- Global neutrality condition `∫ (ρ(t, x) - c(t, x)) dx = 0` for all `t ≥ 0`. -/
theorem IsClassicalEulerPoisson.neutrality (h : IsClassicalEulerPoisson ν k ρ u φ c)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : UnitAddCircle, (ρ t x - c t x) = 0 := by
  have hcd1 : ContDiff ℝ 1 fun x : ℝ ↦ spaceDeriv φ t (x : UnitAddCircle) := by
    rw [show (fun x : ℝ ↦ spaceDeriv φ t (x : UnitAddCircle)) =
        deriv (fun x : ℝ ↦ φ t (x : UnitAddCircle)) from funext fun y ↦ by
      rw [UnitAddCircle.spaceDeriv_apply, VerticalOscillation.circleDeriv_coe]]
    exact (h.contDiff_phi ht).deriv'
  have hzero : ∫ x : UnitAddCircle, spaceDeriv (spaceDeriv φ) t x = 0 := by
    simp_rw [UnitAddCircle.spaceDeriv_apply]
    exact VerticalOscillation.integral_circleDeriv_eq_zero hcd1
  have hfun : (fun x : UnitAddCircle ↦ ρ t x - c t x) =
      fun x : UnitAddCircle ↦ -(spaceDeriv (spaceDeriv φ) t x) :=
    funext fun x ↦ (h.poisson_eq ht x).symm
  rw [hfun, integral_neg, hzero, neg_zero]

/-- Background representation `c(t, x) = ρ(t, x) + ∂_x^2 φ(t, x)` for all `t ≥ 0`. -/
theorem IsClassicalEulerPoisson.background_eq (h : IsClassicalEulerPoisson ν k ρ u φ c)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddCircle) :
    c t x = ρ t x + spaceDeriv (spaceDeriv φ) t x := by
  linarith [h.poisson_eq ht x]

/-- Continuity of `spaceTimeLift c` on `[0, ∞) × ℝ`. -/
theorem IsClassicalEulerPoisson.continuousOn_background
    (h : IsClassicalEulerPoisson ν k ρ u φ c) :
    ContinuousOn (spaceTimeLift c) (Ici 0 ×ˢ univ) := by
  refine (h.continuousOn_rho.add h.continuousOn_spaceDeriv2_phi).congr fun p hp ↦ ?_
  have ht : 0 ≤ p.1 := mem_Ici.1 (mem_prod.1 hp).1
  simp only [Pi.add_apply, UnitAddCircle.spaceTimeLift_apply]
  exact h.background_eq ht (p.2 : UnitAddCircle)

/-- Conservation of total mass `∫ ρ(t, x) dx = ∫ ρ(0, x) dx` for all `t ≥ 0`. -/
theorem IsClassicalEulerPoisson.mass_conserved (h : IsClassicalEulerPoisson ν k ρ u φ c)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : UnitAddCircle, ρ t x = ∫ x : UnitAddCircle, ρ 0 x := by
  refine eq_at_zero_of_hasDerivAt_zero ht
    (UnitAddCircle.continuousOn_integral h.continuousOn_rho) fun τ hτ ↦ ?_
  have hderiv := hasDerivAt_integral_of_contDiffOn hτ h.continuousOn_rho h.contDiffOn_rho
  have hcd_prod : ContDiff ℝ 1 fun x : ℝ ↦ ρ τ (x : UnitAddCircle) * u τ (x : UnitAddCircle) :=
    (UnitAddCircle.contDiff_circleLift_of_contDiffOn_spaceTimeLift h.contDiffOn_rho hτ).mul
      (UnitAddCircle.contDiff_circleLift_of_contDiffOn_spaceTimeLift h.contDiffOn_u hτ)
  have hzero : ∫ x : UnitAddCircle, timeDeriv ρ τ x = 0 := by
    have hfun : (fun x : UnitAddCircle ↦ timeDeriv ρ τ x) =
        fun x : UnitAddCircle ↦ -(spaceDeriv (fun s y ↦ ρ s y * u s y) τ x) :=
      funext fun x ↦ eq_neg_of_add_eq_zero_left (h.continuity_eq hτ x)
    rw [hfun, integral_neg]
    simp_rw [UnitAddCircle.spaceDeriv_apply]
    rw [VerticalOscillation.integral_circleDeriv_eq_zero hcd_prod, neg_zero]
  simpa only [hzero] using hderiv

/-- Time derivative of the mean velocity: `(d/dt) ∫ u(t, x) dx = -ν ∫ u(t, x) dx` for `t > 0`. -/
theorem IsClassicalEulerPoisson.mean_velocity_hasDerivAt
    (h : IsClassicalEulerPoisson ν k ρ u φ c) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ ∫ x : UnitAddCircle, u τ x) (-ν * ∫ x : UnitAddCircle, u t x) t := by
  have hderiv := hasDerivAt_integral_of_contDiffOn ht h.continuousOn_u h.contDiffOn_u
  have hu1 : ContDiff ℝ 1 fun x : ℝ ↦ u t (x : UnitAddCircle) :=
    UnitAddCircle.contDiff_circleLift_of_contDiffOn_spaceTimeLift h.contDiffOn_u ht
  have hφ1 : ContDiff ℝ 1 fun x : ℝ ↦ φ t (x : UnitAddCircle) :=
    (h.contDiff_phi ht.le).of_le (by norm_num)
  have hu_cont : Continuous (u t) :=
    VerticalOscillation.continuous_of_continuous_lift hu1.continuous
  have hux_cont : Continuous (spaceDeriv u t) :=
    UnitAddCircle.continuous_spaceDeriv_of_contDiffOn h.contDiffOn_u ht
  have hφx_cont : Continuous (spaceDeriv φ t) := by
    rw [UnitAddCircle.spaceDeriv_def]
    exact VerticalOscillation.continuous_circleDeriv hφ1
  have hu_sq_deriv : ∀ x : UnitAddCircle,
      u t x * spaceDeriv u t x =
        (1 / 2 : ℝ) * VerticalOscillation.circleDeriv 1 (fun y ↦ u t y * u t y) x := by
    intro x
    have hdx := (VerticalOscillation.hasDerivAt_circle_add hu1 x 0).differentiableAt
    have hmul := circleDeriv_mul hdx hdx
    rw [← UnitAddCircle.spaceDeriv_apply] at hmul
    linarith
  have hint_sq : ∫ x : UnitAddCircle, u t x * spaceDeriv u t x = 0 := by
    simp_rw [hu_sq_deriv]
    rw [integral_const_mul, VerticalOscillation.integral_circleDeriv_eq_zero (hu1.mul hu1),
      mul_zero]
  have hint_phi : ∫ x : UnitAddCircle, k * spaceDeriv φ t x = 0 := by
    rw [integral_const_mul]
    simp_rw [UnitAddCircle.spaceDeriv_apply]
    rw [VerticalOscillation.integral_circleDeriv_eq_zero hφ1, mul_zero]
  have hint_eq : ∫ x : UnitAddCircle, timeDeriv u t x = -ν * ∫ x : UnitAddCircle, u t x := by
    have hfun : (fun x : UnitAddCircle ↦ timeDeriv u t x) =
        fun x : UnitAddCircle ↦ (-ν * u t x - u t x * spaceDeriv u t x) - k * spaceDeriv φ t x :=
      funext fun x ↦ by linarith [h.momentum_eq ht x]
    rw [hfun, integral_sub
      (f := fun x : UnitAddCircle ↦ -ν * u t x - u t x * spaceDeriv u t x)
      (g := fun x : UnitAddCircle ↦ k * spaceDeriv φ t x)
      (integrable_circle ((continuous_const.mul hu_cont).sub (hu_cont.mul hux_cont)))
      (integrable_circle (continuous_const.mul hφx_cont)),
      integral_sub
        (f := fun x : UnitAddCircle ↦ -ν * u t x)
        (g := fun x : UnitAddCircle ↦ u t x * spaceDeriv u t x)
        (integrable_circle (continuous_const.mul hu_cont))
        (integrable_circle (hu_cont.mul hux_cont)),
      integral_const_mul, hint_sq, hint_phi, sub_zero, sub_zero]
  simpa only [hint_eq] using hderiv

/-- Explicit exponential formula `∫ u(t, x) dx = (∫ u(0, x) dx) * exp (-ν * t)` for `t ≥ 0`. -/
theorem IsClassicalEulerPoisson.mean_velocity_eq (h : IsClassicalEulerPoisson ν k ρ u φ c)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : UnitAddCircle, u t x = (∫ x : UnitAddCircle, u 0 x) * Real.exp (-ν * t) := by
  let m : ℝ → ℝ := fun τ ↦ ∫ x : UnitAddCircle, u τ x
  let g : ℝ → ℝ := fun τ ↦ Real.exp (ν * τ) * m τ
  have hm_cont : ContinuousOn m (Ici 0) :=
    UnitAddCircle.continuousOn_integral h.continuousOn_u
  have hg_cont : ContinuousOn g (Ici 0) :=
    ((continuous_const.mul continuous_id).rexp.continuousOn).mul hm_cont
  have hg_deriv : ∀ τ : ℝ, 0 < τ → HasDerivAt g 0 τ := fun τ hτ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (ν * s)) (Real.exp (ν * τ) * ν) τ :=
      hasDerivAt_exp_const_mul ν τ
    have hm_deriv : HasDerivAt m (-ν * m τ) τ := h.mean_velocity_hasDerivAt hτ
    have hmul : HasDerivAt g ((Real.exp (ν * τ) * ν) * m τ + Real.exp (ν * τ) * (-ν * m τ)) τ :=
      hexp.fun_mul hm_deriv
    have hzero : (Real.exp (ν * τ) * ν) * m τ + Real.exp (ν * τ) * (-ν * m τ) = 0 := by ring
    simpa only [hzero] using hmul
  have hgt : g t = g 0 := eq_at_zero_of_hasDerivAt_zero ht hg_cont hg_deriv
  have hg0 : g 0 = m 0 := by simp only [g, mul_zero, Real.exp_zero, one_mul]
  have hprod : Real.exp (-ν * t) * (Real.exp (ν * t) * m t) = m t := by
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  calc
    m t = Real.exp (-ν * t) * g t := hprod.symm
    _ = Real.exp (-ν * t) * m 0 := by rw [hgt, hg0]
    _ = m 0 * Real.exp (-ν * t) := mul_comm _ _

/-- Exponential decay bound `|∫ u(t, x) dx| ≤ (∫ |u(0, x)| dx) * exp (-ν * t)` for `t ≥ 0`. -/
theorem IsClassicalEulerPoisson.abs_mean_velocity_le
    (h : IsClassicalEulerPoisson ν k ρ u φ c) {t : ℝ} (ht : 0 ≤ t) :
    |∫ x : UnitAddCircle, u t x| ≤ (∫ x : UnitAddCircle, |u 0 x|) * Real.exp (-ν * t) := by
  rw [h.mean_velocity_eq ht, abs_mul, abs_of_pos (Real.exp_pos (-ν * t))]
  exact mul_le_mul_of_nonneg_right abs_integral_le_integral_abs (Real.exp_pos (-ν * t)).le

end ConservationAndMeanVelocity

end ClassicalEulerPoisson

/-! ### Cold-ion Maxwell–Boltzmann Euler–Poisson solutions -/

section ColdIonEulerPoisson

section ColdIonProjections

variable {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}

/-- Underlying general Euler–Poisson solution with `k = 1` and `c = exp φ`. -/
theorem IsClassicalColdIonEulerPoisson.isClassicalEulerPoisson
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) :
    IsClassicalEulerPoisson ν 1 ρ u φ (fun t x ↦ Real.exp (φ t x)) :=
  (isClassicalColdIonEulerPoisson_iff.1 h).1

/-- Continuity of `spaceTimeLift φ` on `[0, ∞) × ℝ`. -/
theorem IsClassicalColdIonEulerPoisson.continuousOn_phi
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) :
    ContinuousOn (spaceTimeLift φ) (Ici 0 ×ˢ univ) :=
  (isClassicalColdIonEulerPoisson_iff.1 h).2.1

/-- `C¹` regularity of `spaceTimeLift φ` on `(0, ∞) × ℝ`. -/
theorem IsClassicalColdIonEulerPoisson.contDiffOn_phi
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) :
    ContDiffOn ℝ 1 (spaceTimeLift φ) (Ioi 0 ×ˢ univ) :=
  (isClassicalColdIonEulerPoisson_iff.1 h).2.2.1

/-- `C¹` regularity of `spaceTimeLift (spaceDeriv φ)` on `(0, ∞) × ℝ`. -/
theorem IsClassicalColdIonEulerPoisson.contDiffOn_spaceDeriv_phi
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) :
    ContDiffOn ℝ 1 (spaceTimeLift (spaceDeriv φ)) (Ioi 0 ×ˢ univ) :=
  (isClassicalColdIonEulerPoisson_iff.1 h).2.2.2.1

/-- `C¹` regularity of `spaceTimeLift (spaceDeriv (spaceDeriv φ))` on `(0, ∞) × ℝ`. -/
theorem IsClassicalColdIonEulerPoisson.contDiffOn_spaceDeriv2_phi
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) :
    ContDiffOn ℝ 1 (spaceTimeLift (spaceDeriv (spaceDeriv φ))) (Ioi 0 ×ˢ univ) :=
  (isClassicalColdIonEulerPoisson_iff.1 h).2.2.2.2.1

/-- `C²` spatial regularity of `x ↦ timeDeriv φ t (x : UnitAddCircle)` for `t > 0`. -/
theorem IsClassicalColdIonEulerPoisson.contDiff_timeDeriv_phi
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 fun x : ℝ ↦ timeDeriv φ t (x : UnitAddCircle) :=
  (isClassicalColdIonEulerPoisson_iff.1 h).2.2.2.2.2.1 t ht

/-- Unit total mass of the initial density `∫ ρ(0, x) dx = 1`. -/
theorem IsClassicalColdIonEulerPoisson.initial_mass_eq_one
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) :
    ∫ x : UnitAddCircle, ρ 0 x = 1 :=
  (isClassicalColdIonEulerPoisson_iff.1 h).2.2.2.2.2.2

/-- Unit total mass `∫ ρ(t, x) dx = 1` for all `t ≥ 0`. -/
theorem IsClassicalColdIonEulerPoisson.mass_eq_one
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : UnitAddCircle, ρ t x = 1 :=
  (h.isClassicalEulerPoisson.mass_conserved ht).trans h.initial_mass_eq_one

end ColdIonProjections

section ColdIonProperties

variable {ν : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}

/-- Maxwell–Boltzmann neutrality `∫ (exp (φ(t, x)) - 1) dx = 0` for all `t ≥ 0`. -/
theorem IsClassicalColdIonEulerPoisson.exp_phi_neutrality
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : UnitAddCircle, (Real.exp (φ t x) - 1) = 0 := by
  have hrho_cont : Continuous (ρ t) :=
    continuous_slice h.isClassicalEulerPoisson.continuousOn_rho (mem_Ici.2 ht)
  have hφ_cont : Continuous (φ t) :=
    VerticalOscillation.continuous_of_continuous_lift
      (h.isClassicalEulerPoisson.contDiff_phi ht).continuous
  have hexp_cont : Continuous fun x : UnitAddCircle ↦ Real.exp (φ t x) := hφ_cont.rexp
  have hneu := h.isClassicalEulerPoisson.neutrality ht
  rw [integral_sub (integrable_circle hrho_cont) (integrable_circle hexp_cont),
    h.mass_eq_one ht, sub_eq_zero] at hneu
  rw [integral_sub (integrable_circle hexp_cont) (integrable_const _),
    integral_const_unitAddCircle, ← hneu, sub_self]

/-- At each time `t ≥ 0`, `φ(t, x₀) = 0` at some point `x₀ : UnitAddCircle`. -/
theorem IsClassicalColdIonEulerPoisson.exists_phi_eq_zero
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ x₀ : UnitAddCircle, φ t x₀ = 0 := by
  have hφ_cont : Continuous (φ t) :=
    VerticalOscillation.continuous_of_continuous_lift
      (h.isClassicalEulerPoisson.contDiff_phi ht).continuous
  obtain ⟨x₀, hx₀⟩ :=
    UnitAddCircle.exists_eq_zero_of_integral_eq_zero (hφ_cont.rexp.sub continuous_const)
      (h.exp_phi_neutrality ht)
  exact ⟨x₀, (Real.exp_eq_one_iff (φ t x₀)).1 (sub_eq_zero.1 hx₀)⟩

/-- Time-differentiated Poisson–Boltzmann equation:
`-∂_x^2 ∂_t φ(t, x) + exp (φ(t, x)) * ∂_t φ(t, x) = ∂_t ρ(t, x)` for all `t > 0`. -/
theorem IsClassicalColdIonEulerPoisson.timeDeriv_poisson
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ) {t : ℝ} (ht : 0 < t) (x : UnitAddCircle) :
    -(spaceDeriv (spaceDeriv (timeDeriv φ)) t x) + Real.exp (φ t x) * timeDeriv φ t x =
      timeDeriv ρ t x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hrho_t : HasDerivAt (fun τ ↦ ρ τ (y : UnitAddCircle))
      (timeDeriv ρ t (y : UnitAddCircle)) t :=
    UnitAddCircle.hasDerivAt_spaceTimeLift_time
      (UnitAddCircle.differentiableAt_spaceTimeLift_of_contDiffOn
        h.isClassicalEulerPoisson.contDiffOn_rho ht)
  have hφ_t : HasDerivAt (fun τ ↦ φ τ (y : UnitAddCircle))
      (timeDeriv φ t (y : UnitAddCircle)) t :=
    UnitAddCircle.hasDerivAt_spaceTimeLift_time
      (UnitAddCircle.differentiableAt_spaceTimeLift_of_contDiffOn h.contDiffOn_phi ht)
  have hexp_t : HasDerivAt (fun τ ↦ Real.exp (φ τ (y : UnitAddCircle)))
      (Real.exp (φ t (y : UnitAddCircle)) * timeDeriv φ t (y : UnitAddCircle)) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_exp (φ t (y : UnitAddCircle))).comp t hφ_t
  have hφxx_t : HasDerivAt (fun τ ↦ spaceDeriv (spaceDeriv φ) τ (y : UnitAddCircle))
      (timeDeriv (spaceDeriv (spaceDeriv φ)) t (y : UnitAddCircle)) t :=
    UnitAddCircle.hasDerivAt_spaceTimeLift_time
      (UnitAddCircle.differentiableAt_spaceTimeLift_of_contDiffOn h.contDiffOn_spaceDeriv2_phi ht)
  have hlhs_t : HasDerivAt
      (fun τ ↦ -(spaceDeriv (spaceDeriv φ) τ (y : UnitAddCircle)) +
        Real.exp (φ τ (y : UnitAddCircle)))
      (-(timeDeriv (spaceDeriv (spaceDeriv φ)) t (y : UnitAddCircle)) +
        Real.exp (φ t (y : UnitAddCircle)) * timeDeriv φ t (y : UnitAddCircle)) t :=
    hφxx_t.neg.add hexp_t
  have hev : (fun τ ↦ ρ τ (y : UnitAddCircle)) =ᶠ[𝓝 t]
      fun τ ↦ -(spaceDeriv (spaceDeriv φ) τ (y : UnitAddCircle)) +
        Real.exp (φ τ (y : UnitAddCircle)) := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    linarith [h.isClassicalEulerPoisson.poisson_eq (mem_Ioi.1 hτ).le (y : UnitAddCircle)]
  have hdiff_eq := (hrho_t.congr_of_eventuallyEq hev.symm).unique hlhs_t
  have hslice_eq : timeDeriv (spaceDeriv φ) t = spaceDeriv (timeDeriv φ) t := by
    funext u
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective u
    exact (UnitAddCircle.spaceDeriv_timeDeriv_eq_timeDeriv_spaceDeriv h.contDiffOn_phi
      h.contDiffOn_spaceDeriv_phi ht).symm
  have hcomm : timeDeriv (spaceDeriv (spaceDeriv φ)) t (y : UnitAddCircle) =
      spaceDeriv (spaceDeriv (timeDeriv φ)) t (y : UnitAddCircle) := by
    rw [← UnitAddCircle.spaceDeriv_timeDeriv_eq_timeDeriv_spaceDeriv h.contDiffOn_spaceDeriv_phi
      h.contDiffOn_spaceDeriv2_phi ht, UnitAddCircle.spaceDeriv_apply, hslice_eq,
      ← UnitAddCircle.spaceDeriv_apply]
  rw [← hcomm]
  exact hdiff_eq.symm

end ColdIonProperties

end ColdIonEulerPoisson

/-! ### Uniform bounds and `L^∞` product norms -/

section BoundsAndNorms

section DensityVelProjections

variable {ρ u : ℝ → UnitAddCircle → ℝ} {ρMin ρMax M : ℝ}

/-- Positivity of the lower density bound `ρMin`. -/
theorem HasDensityVelBounds.rhoMin_pos (h : HasDensityVelBounds ρ u ρMin ρMax M) : 0 < ρMin :=
  (hasDensityVelBounds_iff.1 h).1

/-- Ordering `ρMin ≤ ρMax`. -/
theorem HasDensityVelBounds.rhoMin_le_rhoMax (h : HasDensityVelBounds ρ u ρMin ρMax M) :
    ρMin ≤ ρMax :=
  (hasDensityVelBounds_iff.1 h).2.1

/-- Positivity of the upper density bound `ρMax`. -/
theorem HasDensityVelBounds.rhoMax_pos (h : HasDensityVelBounds ρ u ρMin ρMax M) : 0 < ρMax :=
  lt_of_lt_of_le h.rhoMin_pos h.rhoMin_le_rhoMax

/-- Positivity of the velocity-gradient bound `M`. -/
theorem HasDensityVelBounds.M_pos (h : HasDensityVelBounds ρ u ρMin ρMax M) : 0 < M :=
  (hasDensityVelBounds_iff.1 h).2.2.1

/-- Lower density bound `ρMin ≤ ρ(t, x)` for `t ≥ 0`. -/
theorem HasDensityVelBounds.le_rho (h : HasDensityVelBounds ρ u ρMin ρMax M)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddCircle) : ρMin ≤ ρ t x :=
  ((hasDensityVelBounds_iff.1 h).2.2.2.1 t ht x).1

/-- Upper density bound `ρ(t, x) ≤ ρMax` for `t ≥ 0`. -/
theorem HasDensityVelBounds.rho_le (h : HasDensityVelBounds ρ u ρMin ρMax M)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddCircle) : ρ t x ≤ ρMax :=
  ((hasDensityVelBounds_iff.1 h).2.2.2.1 t ht x).2

/-- Positivity `0 < ρ(t, x)` for `t ≥ 0`. -/
theorem HasDensityVelBounds.rho_pos (h : HasDensityVelBounds ρ u ρMin ρMax M)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddCircle) : 0 < ρ t x :=
  lt_of_lt_of_le h.rhoMin_pos (h.le_rho ht x)

/-- Interval membership `ρ(t, x) ∈ [ρMin, ρMax]` for `t ≥ 0`. -/
theorem HasDensityVelBounds.rho_mem_Icc (h : HasDensityVelBounds ρ u ρMin ρMax M)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddCircle) : ρ t x ∈ Icc ρMin ρMax :=
  (hasDensityVelBounds_iff.1 h).2.2.2.1 t ht x

/-- Velocity-gradient bound `|∂_x u(t, x)| ≤ M` for `t ≥ 0`. -/
theorem HasDensityVelBounds.spaceDeriv_u_abs_le (h : HasDensityVelBounds ρ u ρMin ρMax M)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddCircle) : |spaceDeriv u t x| ≤ M :=
  (hasDensityVelBounds_iff.1 h).2.2.2.2 t ht x

/-- Essential supremum bound `‖∂_x u‖_{L^∞([0, ∞) × 𝕋)} ≤ ENNReal.ofReal M` from
`HasDensityVelBounds` and spacetime continuity of `∂_x u`. -/
theorem HasDensityVelBounds.eLpNorm_spaceDeriv_u_le
    (h : HasDensityVelBounds ρ u ρMin ρMax M)
    (hux : ContinuousOn (spaceTimeLift (spaceDeriv u)) (Ici 0 ×ˢ univ)) :
    MeasureTheory.eLpNorm (Function.uncurry (spaceDeriv u)) ⊤
      (volume.restrict (Ici 0 ×ˢ univ)) ≤ ENNReal.ofReal M := by
  have hg_cont : ContinuousOn (Function.uncurry (spaceDeriv u)) (Ici 0 ×ˢ univ) :=
    UnitAddCircle.continuousOn_of_continuousOn_spaceTimeLift hux
  have hg_aesm : AEStronglyMeasurable (Function.uncurry (spaceDeriv u))
      (volume.restrict (Ici 0 ×ˢ univ)) :=
    hg_cont.aestronglyMeasurable (measurableSet_Ici.prod MeasurableSet.univ)
  rw [MeasureTheory.eLpNorm_exponent_top hg_aesm]
  refine MeasureTheory.eLpNormEssSup_le_of_ae_bound ?_
  rw [ae_restrict_iff' (measurableSet_Ici.prod MeasurableSet.univ)]
  exact Eventually.of_forall fun p hp ↦
    h.spaceDeriv_u_abs_le (mem_Ici.1 (mem_prod.1 hp).1) p.2

end DensityVelProjections

/-- Equivalence between `HasDensityVelBounds` and the `L^∞([0, ∞) × 𝕋)` velocity-gradient
formulation `\eqref{eq:asm}` for continuous `∂_x u`. -/
theorem hasDensityVelBounds_iff_eLpNorm {ρ u : ℝ → UnitAddCircle → ℝ} {ρMin ρMax M : ℝ}
    (hux : ContinuousOn (spaceTimeLift (spaceDeriv u)) (Ici 0 ×ˢ univ)) :
    HasDensityVelBounds ρ u ρMin ρMax M ↔
      0 < ρMin ∧ ρMin ≤ ρMax ∧ 0 < M ∧
        (∀ t, 0 ≤ t → ∀ x : UnitAddCircle, ρMin ≤ ρ t x ∧ ρ t x ≤ ρMax) ∧
        MeasureTheory.eLpNorm (Function.uncurry (spaceDeriv u)) ⊤
          (volume.restrict (Ici 0 ×ˢ univ)) ≤ ENNReal.ofReal M := by
  constructor
  · intro h
    exact ⟨h.rhoMin_pos, h.rhoMin_le_rhoMax, h.M_pos, fun t ht x ↦ h.rho_mem_Icc ht x,
      h.eLpNorm_spaceDeriv_u_le hux⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hg_cont : ContinuousOn (Function.uncurry (spaceDeriv u)) (Ici 0 ×ˢ univ) :=
      UnitAddCircle.continuousOn_of_continuousOn_spaceTimeLift hux
    have hg_aesm : AEStronglyMeasurable (Function.uncurry (spaceDeriv u))
        (volume.restrict (Ici 0 ×ˢ univ)) :=
      hg_cont.aestronglyMeasurable (measurableSet_Ici.prod MeasurableSet.univ)
    rw [MeasureTheory.eLpNorm_exponent_top hg_aesm] at h5
    have hae : ∀ᵐ p ∂(volume.restrict (Ici 0 ×ˢ univ)),
        |Function.uncurry (spaceDeriv u) p| ≤ M := by
      refine (eNorm_ae_le_eLpNormEssSup (Function.uncurry (spaceDeriv u))
        (volume.restrict (Ici 0 ×ˢ univ))).mono fun p hp ↦ ?_
      have hp' := hp.trans h5
      rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff h3.le] at hp'
    exact hasDensityVelBounds_iff.2
      ⟨h1, h2, h3, h4, forall_mem_Ici_prod_univ_of_continuousOn_of_ae hg_cont hae⟩

section BackgroundProjections

variable {c : ℝ → UnitAddCircle → ℝ} {cMin cMax : ℝ}

/-- Positivity of the lower background bound `cMin`. -/
theorem HasBackgroundBounds.cMin_pos (h : HasBackgroundBounds c cMin cMax) : 0 < cMin :=
  (hasBackgroundBounds_iff.1 h).1

/-- Ordering `cMin ≤ cMax`. -/
theorem HasBackgroundBounds.cMin_le_cMax (h : HasBackgroundBounds c cMin cMax) : cMin ≤ cMax :=
  (hasBackgroundBounds_iff.1 h).2.1

/-- Positivity of the upper background bound `cMax`. -/
theorem HasBackgroundBounds.cMax_pos (h : HasBackgroundBounds c cMin cMax) : 0 < cMax :=
  lt_of_lt_of_le h.cMin_pos h.cMin_le_cMax

/-- Lower background bound `cMin ≤ c(t, x)` for `t ≥ 0`. -/
theorem HasBackgroundBounds.le_c (h : HasBackgroundBounds c cMin cMax)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddCircle) : cMin ≤ c t x :=
  ((hasBackgroundBounds_iff.1 h).2.2 t ht x).1

/-- Upper background bound `c(t, x) ≤ cMax` for `t ≥ 0`. -/
theorem HasBackgroundBounds.c_le (h : HasBackgroundBounds c cMin cMax)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddCircle) : c t x ≤ cMax :=
  ((hasBackgroundBounds_iff.1 h).2.2 t ht x).2

/-- Positivity `0 < c(t, x)` for `t ≥ 0`. -/
theorem HasBackgroundBounds.c_pos (h : HasBackgroundBounds c cMin cMax)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddCircle) : 0 < c t x :=
  lt_of_lt_of_le h.cMin_pos (h.le_c ht x)

/-- Interval membership `c(t, x) ∈ [cMin, cMax]` for `t ≥ 0`. -/
theorem HasBackgroundBounds.c_mem_Icc (h : HasBackgroundBounds c cMin cMax)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddCircle) : c t x ∈ Icc cMin cMax :=
  (hasBackgroundBounds_iff.1 h).2.2 t ht x

end BackgroundProjections

/-- For unit-mass cold-ion solutions with uniform density bounds, `ρMin ≤ 1`. -/
theorem IsClassicalColdIonEulerPoisson.rhoMin_le_one {ν ρMin ρMax M : ℝ}
    {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) :
    ρMin ≤ 1 := by
  have hrho_cont : Continuous (ρ 0) :=
    continuous_slice h.isClassicalEulerPoisson.continuousOn_rho (mem_Ici.2 le_rfl)
  have hmono : ∫ _x : UnitAddCircle, ρMin ≤ ∫ x : UnitAddCircle, ρ 0 x :=
    integral_mono (integrable_const ρMin) (integrable_circle hrho_cont) (hb.le_rho le_rfl)
  rwa [integral_const_unitAddCircle, h.initial_mass_eq_one] at hmono

/-- For unit-mass cold-ion solutions with uniform density bounds, `1 ≤ ρMax`. -/
theorem IsClassicalColdIonEulerPoisson.one_le_rhoMax {ν ρMin ρMax M : ℝ}
    {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) :
    1 ≤ ρMax := by
  have hrho_cont : Continuous (ρ 0) :=
    continuous_slice h.isClassicalEulerPoisson.continuousOn_rho (mem_Ici.2 le_rfl)
  have hmono : ∫ x : UnitAddCircle, ρ 0 x ≤ ∫ _x : UnitAddCircle, ρMax :=
    integral_mono (integrable_circle hrho_cont) (integrable_const ρMax) (hb.rho_le le_rfl)
  rwa [integral_const_unitAddCircle, h.initial_mass_eq_one] at hmono

/-- Nonnegativity of `generalQuantNorm5`. -/
theorem generalQuantNorm5_nonneg (f₁ f₂ f₃ f₄ f₅ : UnitAddCircle → ℝ) :
    0 ≤ generalQuantNorm5 f₁ f₂ f₃ f₄ f₅ := by
  rw [generalQuantNorm5_def]
  exact (UnitAddCircle.torusLInfNorm_nonneg f₁).trans (le_max_left _ _)

/-- Upper bound on `generalQuantNorm5` from componentwise `L^∞` bounds. -/
theorem generalQuantNorm5_le {f₁ f₂ f₃ f₄ f₅ : UnitAddCircle → ℝ} {C : ℝ}
    (h₁ : torusLInfNorm f₁ ≤ C) (h₂ : torusLInfNorm f₂ ≤ C)
    (h₃ : torusLInfNorm f₃ ≤ C) (h₄ : torusLInfNorm f₄ ≤ C)
    (h₅ : torusLInfNorm f₅ ≤ C) :
    generalQuantNorm5 f₁ f₂ f₃ f₄ f₅ ≤ C := by
  simp only [generalQuantNorm5_def, max_le_iff]
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

/-- Equivalence characterizing `generalQuantNorm5 f₁ f₂ f₃ f₄ f₅ ≤ C`. -/
theorem generalQuantNorm5_le_iff {f₁ f₂ f₃ f₄ f₅ : UnitAddCircle → ℝ} {C : ℝ} :
    generalQuantNorm5 f₁ f₂ f₃ f₄ f₅ ≤ C ↔
      torusLInfNorm f₁ ≤ C ∧ torusLInfNorm f₂ ≤ C ∧ torusLInfNorm f₃ ≤ C ∧
        torusLInfNorm f₄ ≤ C ∧ torusLInfNorm f₅ ≤ C := by
  simp only [generalQuantNorm5_def, max_le_iff]

/-- Nonnegativity of `coldIonQuantNorm6`. -/
theorem coldIonQuantNorm6_nonneg (f₁ f₂ f₃ f₄ f₅ f₆ : UnitAddCircle → ℝ) :
    0 ≤ coldIonQuantNorm6 f₁ f₂ f₃ f₄ f₅ f₆ := by
  rw [coldIonQuantNorm6_def]
  exact (UnitAddCircle.torusLInfNorm_nonneg f₁).trans (le_max_left _ _)

/-- Upper bound on `coldIonQuantNorm6` from componentwise `L^∞` bounds. -/
theorem coldIonQuantNorm6_le {f₁ f₂ f₃ f₄ f₅ f₆ : UnitAddCircle → ℝ} {C : ℝ}
    (h₁ : torusLInfNorm f₁ ≤ C) (h₂ : torusLInfNorm f₂ ≤ C)
    (h₃ : torusLInfNorm f₃ ≤ C) (h₄ : torusLInfNorm f₄ ≤ C)
    (h₅ : torusLInfNorm f₅ ≤ C) (h₆ : torusLInfNorm f₆ ≤ C) :
    coldIonQuantNorm6 f₁ f₂ f₃ f₄ f₅ f₆ ≤ C := by
  rw [coldIonQuantNorm6_def]
  exact max_le h₁ (generalQuantNorm5_le h₂ h₃ h₄ h₅ h₆)

/-- Equivalence characterizing `coldIonQuantNorm6 f₁ f₂ f₃ f₄ f₅ f₆ ≤ C`. -/
theorem coldIonQuantNorm6_le_iff {f₁ f₂ f₃ f₄ f₅ f₆ : UnitAddCircle → ℝ} {C : ℝ} :
    coldIonQuantNorm6 f₁ f₂ f₃ f₄ f₅ f₆ ≤ C ↔
      torusLInfNorm f₁ ≤ C ∧ torusLInfNorm f₂ ≤ C ∧ torusLInfNorm f₃ ≤ C ∧
        torusLInfNorm f₄ ≤ C ∧ torusLInfNorm f₅ ≤ C ∧ torusLInfNorm f₆ ≤ C := by
  rw [coldIonQuantNorm6_def, max_le_iff, generalQuantNorm5_le_iff]

end BoundsAndNorms

/-! ### Active and negative witnesses -/

section Witnesses

/-- Active witness: for any `ν > 0`, the spatially homogeneous damped profile `ρ(t, x) = 1`,
`u(t, x) = exp (-ν * t)`, `φ(t, x) = 0` is a classical cold-ion Euler–Poisson solution. -/
theorem isClassicalColdIonEulerPoisson_dampedConst {ν : ℝ} (hν : 0 < ν) :
    IsClassicalColdIonEulerPoisson ν (fun _ _ ↦ 1) (fun t _ ↦ Real.exp (-ν * t))
      (fun _ _ ↦ 0) := by
  have hu_cd : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ Real.exp (-ν * p.1) := by fun_prop
  have hux : spaceDeriv (fun t _ ↦ Real.exp (-ν * t)) = fun _ _ ↦ 0 := by
    funext t x; rw [UnitAddCircle.spaceDeriv_apply]; exact circleDeriv_const _ x
  have hφx : spaceDeriv (fun _ _ ↦ (0 : ℝ)) = fun _ _ ↦ 0 := by
    funext t x; rw [UnitAddCircle.spaceDeriv_apply]; exact circleDeriv_const 0 x
  have hφt : timeDeriv (fun _ _ ↦ (0 : ℝ)) = fun _ _ ↦ 0 := by
    funext t x; rw [UnitAddCircle.timeDeriv_apply]; exact deriv_const t 0
  have hrho_lift : spaceTimeLift (fun _ _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    rw [UnitAddCircle.spaceTimeLift_def]
  have hu_lift : spaceTimeLift (fun t _ ↦ Real.exp (-ν * t)) =
      fun p : ℝ × ℝ ↦ Real.exp (-ν * p.1) := by
    rw [UnitAddCircle.spaceTimeLift_def]
  have hφ_lift : spaceTimeLift (fun _ _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    rw [UnitAddCircle.spaceTimeLift_def]
  have hux_lift : spaceTimeLift (spaceDeriv fun t _ ↦ Real.exp (-ν * t)) = fun _ ↦ 0 := by
    rw [hux, UnitAddCircle.spaceTimeLift_def]
  have hφx_lift : spaceTimeLift (spaceDeriv fun _ _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    rw [hφx, UnitAddCircle.spaceTimeLift_def]
  have hφxx_lift : spaceTimeLift (spaceDeriv (spaceDeriv fun _ _ ↦ (0 : ℝ))) = fun _ ↦ 0 := by
    rw [hφx]; exact hφx_lift
  refine isClassicalColdIonEulerPoisson_iff.2 ⟨isClassicalEulerPoisson_iff.2
    ⟨hν, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ ↦ contDiff_const, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrho_lift]; exact continuousOn_const
  · rw [hu_lift]; exact hu_cd.continuous.continuousOn
  · rw [hux_lift]; exact continuousOn_const
  · rw [hφx_lift]; exact continuousOn_const
  · rw [hφxx_lift]; exact continuousOn_const
  · rw [hrho_lift]; exact contDiffOn_const
  · rw [hu_lift]; exact hu_cd.contDiffOn
  · rw [hux_lift]; exact contDiffOn_const
  · intro t _ x
    rw [UnitAddCircle.timeDeriv_apply, deriv_const', UnitAddCircle.spaceDeriv_apply,
      circleDeriv_const, add_zero]
  · intro t _ x
    have hdu : timeDeriv (fun τ _ ↦ Real.exp (-ν * τ)) t x = -ν * Real.exp (-ν * t) := by
      rw [UnitAddCircle.timeDeriv_apply, (hasDerivAt_exp_const_mul (-ν) t).deriv, mul_comm]
    rw [hdu, hux, hφx]; ring
  · intro t _ x; rw [hφx, hφx]; simp only [Real.exp_zero, sub_self, neg_zero]
  · rw [hφ_lift]; exact continuousOn_const
  · rw [hφ_lift]; exact contDiffOn_const
  · rw [hφx_lift]; exact contDiffOn_const
  · rw [hφxx_lift]; exact contDiffOn_const
  · intro t _; rw [hφt]; exact contDiff_const
  · exact integral_const_unitAddCircle 1

/-- Negative sharpness witness: nonpositive damping `ν ≤ 0` precludes
`IsClassicalEulerPoisson`. -/
theorem not_isClassicalEulerPoisson_of_nu_nonpos {ν k : ℝ}
    {ρ u φ c : ℝ → UnitAddCircle → ℝ} (hν : ν ≤ 0) :
    ¬ IsClassicalEulerPoisson ν k ρ u φ c :=
  fun h ↦ not_lt_of_ge hν h.nu_pos

/-- Negative sharpness witness: initial total mass different from `1` precludes
`IsClassicalColdIonEulerPoisson`. -/
theorem not_isClassicalColdIonEulerPoisson_of_mass_ne_one {ν : ℝ}
    {ρ u φ : ℝ → UnitAddCircle → ℝ} (hm : ∫ x : UnitAddCircle, ρ 0 x ≠ 1) :
    ¬ IsClassicalColdIonEulerPoisson ν ρ u φ :=
  fun h ↦ hm h.initial_mass_eq_one

end Witnesses

end Papers.arxiv_2506_07812

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Nedeljkov, Sanja Ružičić,
   "Spherically symmetric collapsing solution in the form of shadow wave", arXiv:2508.12492,
   https://arxiv.org/abs/2508.12492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12492.ShadowWaveAsymptotics

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Shadow Wave Spherical Dipole Expansion and Momentum Core Integrability

Formalizes the spherical dipole expansion on `S²` together with the spacetime integrability and
exterior continuity lemmas used for the weak momentum residual in Section 2 of Nedeljkov and
Ružičić (`arXiv:2508.12492v1`, `Gravitational_collapse_HE_v2.tex` lines 350–460):

- `sphere_coord_mul_testFunction_bound`: proves
  `|(∫ θ : S², θ_i φ(R θ, t)) - (4 π / 3) R ∂_{x_i} φ(0, t)| ≤ 4 π M₂ R²` for `R ≥ 0`.
- `sdwMom_core_integrable`: establishes spacetime and slicewise integrability of the core momentum
  residual integrand on `‖x‖ < ε t` (including the `1 / ‖x‖` viscous stress singularity).
- `sdwMom_ext_continuousOn`: establishes continuity of the exterior momentum residual integrand on
  compact intersections with `{ (x, t) | 0 < t ∧ ε t ≤ ‖x‖ }`.

## Main declarations

- `Papers.arxiv_2508_12492.sphere_coord_mul_testFunction_bound`
- `Papers.arxiv_2508_12492.sdwMom_core_integrable`
- `Papers.arxiv_2508_12492.sdwMom_ext_continuousOn`

## Source correspondence

Corresponds to `Gravitational_collapse_HE_v2.tex` Section 2:
- Spherical dipole moment expansion and weak momentum integrability:
  `sphere_coord_mul_testFunction_bound`, `sdwMom_core_integrable`, `sdwMom_ext_continuousOn`.

## Formalization Notes

None (the core viscous stress singularity `O(1 / ‖x‖)` and the exterior continuity bounds enter the
repaired momentum asymptotics proved in `Papers.arxiv_2508_12492.ShadowWaveMomentum`).
-/

namespace Papers.arxiv_2508_12492

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Asymptotics
open scoped Real ENNReal Distributions

/-! ### 1. Spherical Dipole Expansion and Core Momentum Integrability -/

section MomentumCore

private lemma abs_radialUnitDir_coord_le_one (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    |(CompressibleEuler.radialUnitDir x).ofLp j| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le _ j).trans ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp [CompressibleEuler.radialUnitDir_zero]
  · exact (CompressibleEuler.norm_radialUnitDir hx).le

private lemma norm_radialUnitDir_le_one (x : EuclideanSpace ℝ (Fin 3)) :
    ‖CompressibleEuler.radialUnitDir x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [CompressibleEuler.radialUnitDir_zero]
  · exact (CompressibleEuler.norm_radialUnitDir hx).le

private lemma measurable_radialUnitDir :
    Measurable (CompressibleEuler.radialUnitDir (d := 3)) :=
  (continuous_norm.measurable.inv).smul measurable_id

private lemma fderiv_testFunction_smul_radialUnitDir (φ : 𝓓(spacetimeDomain, ℝ))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (x : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    fderiv ℝ φ p (c • CompressibleEuler.radialUnitDir x, 0) =
      ∑ j : Fin 3, (c * (CompressibleEuler.radialUnitDir x).ofLp j) *
        fderiv ℝ φ p (EuclideanSpace.single j 1, 0) := by
  have hv : (c • CompressibleEuler.radialUnitDir x, (0 : ℝ)) =
      ∑ j : Fin 3, (c * (CompressibleEuler.radialUnitDir x).ofLp j) •
        (EuclideanSpace.single j (1 : ℝ), (0 : ℝ)) := by
    refine Prod.ext ?_ (by simp [Prod.snd_sum])
    ext k
    simp only [Prod.fst_sum, WithLp.ofLp_sum, Finset.sum_apply, Prod.smul_fst,
      PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp [EuclideanSpace.single]
    · intro j _ hjk; simp [EuclideanSpace.single, Ne.symm hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hv, map_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [map_smul, smul_eq_mul]

private lemma fderiv_testFunction_smul_sphere (φ : 𝓓(spacetimeDomain, ℝ))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (θ : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    fderiv ℝ φ p (R • θ, 0) =
      ∑ k : Fin 3, (R * θ.ofLp k) * fderiv ℝ φ p (EuclideanSpace.single k 1, 0) := by
  have hv : (R • θ, (0 : ℝ)) =
      ∑ k : Fin 3, (R * θ.ofLp k) • (EuclideanSpace.single k (1 : ℝ), (0 : ℝ)) := by
    refine Prod.ext ?_ (by simp [Prod.snd_sum])
    ext j
    simp only [Prod.fst_sum, WithLp.ofLp_sum, Finset.sum_apply, Prod.smul_fst,
      PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [EuclideanSpace.single]
    · intro k _ hkj; simp [EuclideanSpace.single, Ne.symm hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hv, map_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- Quantitative `O(R²)` dipole expansion on `S²`: for `R ≥ 0`, `t : ℝ`, `i : Fin 3`, and any
test function `φ ∈ 𝓓(spacetimeDomain, ℝ)` with quadratic spatial Taylor bound `M₂`,
`|(∫ θ : S², θ_i φ(R θ, t)) - (4 π / 3) R ∂_{x_i} φ(0, t)| ≤ 4 π M₂ R²`. -/
theorem sphere_coord_mul_testFunction_bound {R : ℝ} (hR : 0 ≤ R) (t : ℝ) (i : Fin 3)
    (φ : 𝓓(spacetimeDomain, ℝ)) {M₂ : ℝ}
    (htaylor : ∀ x τ, |φ (x, τ) - φ (0, τ) - fderiv ℝ φ (0, τ) (x, 0)| ≤ M₂ * ‖x‖ ^ 2) :
    |(∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (θ : EuclideanSpace ℝ (Fin 3)).ofLp i *
          φ (R • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere) -
      (4 * Real.pi / 3) * R * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)| ≤
      4 * Real.pi * M₂ * R ^ 2 := by
  let g₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun θ ↦
    (θ : EuclideanSpace ℝ (Fin 3)).ofLp i * φ (0, t)
  let g₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun θ ↦
    (θ : EuclideanSpace ℝ (Fin 3)).ofLp i *
      fderiv ℝ φ (0, t) (R • (θ : EuclideanSpace ℝ (Fin 3)), 0)
  let rem : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun θ ↦
    (θ : EuclideanSpace ℝ (Fin 3)).ofLp i *
      (φ (R • (θ : EuclideanSpace ℝ (Fin 3)), t) - φ (0, t) -
        fderiv ℝ φ (0, t) (R • (θ : EuclideanSpace ℝ (Fin 3)), 0))
  have hc_coord : ∀ k : Fin 3, Continuous (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (θ : EuclideanSpace ℝ (Fin 3)).ofLp k) := fun k ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).comp continuous_subtype_val
  have hg₀_int : Integrable g₀ volume.toSphere :=
    ((hc_coord i).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg₁_int : Integrable g₁ volume.toSphere := by
    have hcont : Continuous g₁ := (hc_coord i).mul
      (((fderiv ℝ φ (0, t)).continuous).comp
        (((continuous_const (y := R)).smul continuous_subtype_val).prodMk
          (continuous_const (y := (0 : ℝ)))))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrem_int : Integrable rem volume.toSphere := by
    have hφ_c : Continuous (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        φ (R • (θ : EuclideanSpace ℝ (Fin 3)), t)) :=
      φ.continuous.comp
        (((continuous_const (y := R)).smul continuous_subtype_val).prodMk
          (continuous_const (y := t)))
    have hlin_c : Continuous (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        fderiv ℝ φ (0, t) (R • (θ : EuclideanSpace ℝ (Fin 3)), 0)) :=
      ((fderiv ℝ φ (0, t)).continuous).comp
        (((continuous_const (y := R)).smul continuous_subtype_val).prodMk
          (continuous_const (y := (0 : ℝ))))
    exact ((hc_coord i).mul
      ((hφ_c.sub continuous_const).sub hlin_c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdecomp : (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (θ : EuclideanSpace ℝ (Fin 3)).ofLp i *
        φ (R • (θ : EuclideanSpace ℝ (Fin 3)), t)) = (g₀ + g₁) + rem := by
    ext θ; dsimp [g₀, g₁, rem]; ring
  have h0 : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, g₀ θ ∂volume.toSphere = 0 := by
    dsimp [g₀]
    rw [integral_mul_const, integral_toSphere_coord_eq_zero i, zero_mul]
  have h1 : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, g₁ θ ∂volume.toSphere =
      (4 * Real.pi / 3) * R * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0) := by
    have hsum_fn : g₁ = fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ ∑ k : Fin 3,
        (R * fderiv ℝ φ (0, t) (EuclideanSpace.single k 1, 0)) *
          ((θ : EuclideanSpace ℝ (Fin 3)).ofLp i *
            (θ : EuclideanSpace ℝ (Fin 3)).ofLp k) := by
      ext θ; dsimp [g₁]
      rw [fderiv_testFunction_smul_sphere, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_k : ∀ k : Fin 3, Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (R * fderiv ℝ φ (0, t) (EuclideanSpace.single k 1, 0)) *
          ((θ : EuclideanSpace ℝ (Fin 3)).ofLp i *
            (θ : EuclideanSpace ℝ (Fin 3)).ofLp k)) volume.toSphere := fun k ↦
      (continuous_const.mul ((hc_coord i).mul (hc_coord k))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hsum_fn, integral_finsetSum _ fun k _ ↦ hint_k k, Finset.sum_eq_single i]
    · rw [integral_const_mul]
      have hsq_eq : (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (θ : EuclideanSpace ℝ (Fin 3)).ofLp i * (θ : EuclideanSpace ℝ (Fin 3)).ofLp i) =
          fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            ((θ : EuclideanSpace ℝ (Fin 3)).ofLp i) ^ 2 := by ext θ; ring
      rw [hsq_eq, integral_toSphere_sq_eq i]; ring
    · intro k _ hki
      rw [integral_const_mul, integral_toSphere_coord_mul_eq_zero hki.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hrem_bd : |∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, rem θ ∂volume.toSphere| ≤
      4 * Real.pi * M₂ * R ^ 2 := by
    have hni := norm_integral_le_of_norm_le_const (μ := volume.toSphere) (f := rem)
      (C := M₂ * R ^ 2) (ae_of_all _ fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ by
        rw [Real.norm_eq_abs]; dsimp [rem]; rw [abs_mul]
        have hθ_le : |(θ : EuclideanSpace ℝ (Fin 3)).ofLp i| ≤ 1 := by
          rw [← Real.norm_eq_abs]
          exact (PiLp.norm_apply_le _ i).trans_eq (norm_eq_of_mem_sphere θ)
        have hnR : ‖R • (θ : EuclideanSpace ℝ (Fin 3))‖ = R := by
          rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hR]
        have ht_bd : |φ (R • (θ : EuclideanSpace ℝ (Fin 3)), t) - φ (0, t) -
            fderiv ℝ φ (0, t) (R • (θ : EuclideanSpace ℝ (Fin 3)), 0)| ≤ M₂ * R ^ 2 := by
          simpa [hnR] using htaylor (R • (θ : EuclideanSpace ℝ (Fin 3))) t
        calc |(θ : EuclideanSpace ℝ (Fin 3)).ofLp i| * _
            ≤ 1 * (M₂ * R ^ 2) := mul_le_mul hθ_le ht_bd (abs_nonneg _) zero_le_one
          _ = M₂ * R ^ 2 := one_mul _)
    rw [Real.norm_eq_abs, volume_toSphere_fin_three] at hni
    linarith
  have hint_sum : (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (θ : EuclideanSpace ℝ (Fin 3)).ofLp i *
        φ (R • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere) =
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, g₀ θ ∂volume.toSphere) +
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, g₁ θ ∂volume.toSphere) +
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, rem θ ∂volume.toSphere) := by
    rw [hdecomp]
    trans (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (g₀ + g₁) θ ∂volume.toSphere) +
        (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, rem θ ∂volume.toSphere)
    · exact integral_add (hg₀_int.add hg₁_int) hrem_int
    · congr 1; exact integral_add hg₀_int hg₁_int
  rw [hint_sum, h0, h1, zero_add]
  simpa [add_sub_cancel_left] using hrem_bd

private lemma integrable_ball_prod_inv_norm (R a b : ℝ) :
    Integrable
      ((ball (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Set.Ioc a b).indicator
        (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ‖p.1‖⁻¹)) volume := by
  let f1 : EuclideanSpace ℝ (Fin 3) → ℝ := (ball 0 R).indicator (fun x ↦ ‖x‖⁻¹)
  let f2 : ℝ → ℝ := (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ))
  have hf1 : Integrable f1 volume := (integrableOn_ball_inv_norm R).integrable_indicator
    measurableSet_ball
  have hf2 : Integrable f2 volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ f1 p.1 * f2 p.2) volume := by
    rw [Measure.volume_eq_prod]
    exact hf1.mul_prod hf2
  refine hprod.congr (ae_of_all _ fun p ↦ ?_)
  by_cases h1 : p.1 ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R <;>
    by_cases h2 : p.2 ∈ Set.Ioc a b <;>
    simp [f1, f2, h1, h2]

/-- Spacetime product integrability and `t`-slice integrability of the core momentum residual
integrand on `{ (x, t) | 0 < t ∧ ‖x‖ < ε t }`, handling the `1 / ‖x‖` singularity in
`viscousCoreStress`. -/
theorem sdwMom_core_integrable {cVisc eps R₀ a b ν Cα Cβ : ℝ}
    (heps : 0 < eps) (ha : 0 < a) (hab : a < b) (hCα0 : 0 ≤ Cα) (hCβ0 : 0 ≤ Cβ)
    {α β : ℝ → ℝ} (hα_cont : ContinuousOn α (Set.Icc a b))
    (hβ_cont : ContinuousOn β (Set.Icc a b))
    (hα_bd : ∀ t ∈ Set.Icc a b, |α t| ≤ Cα) (hβ_bd : ∀ t ∈ Set.Icc a b, |β t| ≤ Cβ)
    (φ : 𝓓(spacetimeDomain, ℝ)) {M₀ M₁ : ℝ}
    (hφ_bd : ∀ p, |φ p| ≤ M₀) (hdφ_bd : ∀ p, ‖fderiv ℝ φ p‖ ≤ M₁)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hsupp : (tsupport φ : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) ⊆
      closedBall 0 R₀ ×ˢ Set.Ioo a b) (i : Fin 3) :
    let ρEps : ℝ → ℝ := fun t ↦ α t * eps ^ (-3 : ℝ)
    let uEps : ℝ → ℝ := fun t ↦ β t * eps ^ ν
    let F_core : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦
      ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
          fderiv ℝ φ p (0, 1) +
        ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
          fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0) -
        (∑ j : Fin 3,
          (viscousCoreStress cVisc p.2 (ρEps p.2) (uEps p.2) p.1 i j -
            (if i = j then coreHydrostaticPressure ρEps eps ‖p.1‖ p.2 else 0)) *
            fderiv ℝ φ p (EuclideanSpace.single j 1, 0)) +
        ρEps p.2 * (coreGravity ρEps p.1 p.2).ofLp i * φ p
    Integrable ({p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ ‖p.1‖ < eps * p.2}.indicator
        F_core) volume ∧
      (∀ t > 0, IntegrableOn (fun x ↦ F_core (x, t)) (ball 0 (eps * t)) volume) := by
  intro ρEps uEps F_core
  let F_bdd : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦
    ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
        fderiv ℝ φ p (0, 1) +
      ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
        fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0) +
      (∑ j : Fin 3, (if i = j then coreHydrostaticPressure ρEps eps ‖p.1‖ p.2 else 0) *
        fderiv ℝ φ p (EuclideanSpace.single j 1, 0)) +
      ρEps p.2 * (coreGravity ρEps p.1 p.2).ofLp i * φ p
  let F_visc : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦
    -(∑ j : Fin 3, viscousCoreStress cVisc p.2 (ρEps p.2) (uEps p.2) p.1 i j *
      fderiv ℝ φ p (EuclideanSpace.single j 1, 0))
  have hF_split : F_core = fun p ↦ F_bdd p + F_visc p := by
    ext p; dsimp [F_core, F_bdd, F_visc]; simp only [sub_mul, Finset.sum_sub_distrib]; ring
  have hsupp_zero : ∀ p, p ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀ ×ˢ Set.Ioo a b →
      φ p = 0 ∧ fderiv ℝ φ p = 0 := fun p hp ↦
    ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hp (hsupp h),
      fderiv_of_notMem_tsupport ℝ fun h ↦ hp (hsupp h)⟩
  let U_core : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 0 < p.2 ∧ ‖p.1‖ < eps * p.2}
  let K_c : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * b) ×ˢ Set.Ioc a b
  have hU_meas : MeasurableSet U_core := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt (continuous_norm.measurable.comp measurable_fst)
      (measurable_const.mul measurable_snd))
  have hKc_meas : MeasurableSet K_c := measurableSet_ball.prod measurableSet_Ioc
  have hKc_sub : Set.MapsTo Prod.snd K_c (Set.Icc a b) := fun _ hp ↦ Ioc_subset_Icc_self hp.2
  have hKc_fin : volume K_c < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top measure_Ioc_lt_top
  have hρc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ρEps p.2) K_c :=
    (hα_cont.comp continuous_snd.continuousOn hKc_sub).mul continuousOn_const
  have huc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ uEps p.2) K_c :=
    (hβ_cont.comp continuous_snd.continuousOn hKc_sub).mul continuousOn_const
  have hωm : ∀ k : Fin 3, Measurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (CompressibleEuler.radialUnitDir p.1).ofLp k) := fun k ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) k).measurable.comp
      (measurable_radialUnitDir.comp measurable_fst)
  have hdφ_c : ∀ v, ContinuousOn (fun p ↦ fderiv ℝ φ p v) K_c := fun _ ↦
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have hFb_asm : AEStronglyMeasurable F_bdd (volume.restrict K_c) := by
    have hρm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ρEps p.2)
        (volume.restrict K_c) := hρc.aestronglyMeasurable hKc_meas
    have hum : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ uEps p.2)
        (volume.restrict K_c) := huc.aestronglyMeasurable hKc_meas
    have ht1 := ((hρm.mul (hum.mul (hωm i).aestronglyMeasurable)).mul
      ((hdφ_c (0, 1)).aestronglyMeasurable hKc_meas))
    have ht2_eq : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
          fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0)) =
        fun p ↦ ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
          ∑ j : Fin 3, (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp j) *
            fderiv ℝ φ p (EuclideanSpace.single j 1, 0) :=
      funext fun p ↦ by rw [fderiv_testFunction_smul_radialUnitDir]
    have ht2 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
          fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0))
        (volume.restrict K_c) := by
      rw [ht2_eq]
      refine (hρm.mul (hum.mul (hωm i).aestronglyMeasurable)).mul
        (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_)
      exact (hum.mul (hωm j).aestronglyMeasurable).mul
        ((hdφ_c _).aestronglyMeasurable hKc_meas)
    have ht3 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        ∑ j : Fin 3, (if i = j then coreHydrostaticPressure ρEps eps ‖p.1‖ p.2 else 0) *
          fderiv ℝ φ p (EuclideanSpace.single j 1, 0)) (volume.restrict K_c) := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        have hp_c : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
            coreHydrostaticPressure ρEps eps ‖p.1‖ p.2) K_c := by
          simp_rw [coreHydrostaticPressure_def]
          exact ((continuousOn_const.mul (hρc.pow 2)).mul
            (((continuousOn_const.mul continuous_snd.continuousOn).pow 2).sub
              ((continuous_norm.comp continuous_fst).continuousOn.pow 2)))
        exact (hp_c.mul (hdφ_c _)).aestronglyMeasurable hKc_meas
      · simp [hij, aestronglyMeasurable_const]
    have ht4 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        ρEps p.2 * (coreGravity ρEps p.1 p.2).ofLp i * φ p) (volume.restrict K_c) := by
      have hg_c : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          (coreGravity ρEps p.1 p.2).ofLp i) K_c := by
        have heq : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
            (coreGravity ρEps p.1 p.2).ofLp i) = fun p ↦ (-(1 / 3 : ℝ) * ρEps p.2) * p.1.ofLp i :=
          funext fun p ↦ by rw [coreGravity_def]; simp
        rw [heq]
        exact (continuousOn_const.mul hρc).mul
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp continuous_fst).continuousOn
      exact ((hρc.mul hg_c).mul φ.continuous.continuousOn).aestronglyMeasurable hKc_meas
    exact ((ht1.add ht2).add ht3).add ht4
  have hFv_asm : AEStronglyMeasurable F_visc (volume.restrict K_c) := by
    refine (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_).neg
    have hnorm_m : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ‖p.1‖⁻¹) :=
      (continuous_norm.comp continuous_fst).measurable.inv
    have h1 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        viscousCoreStress cVisc p.2 (ρEps p.2) (uEps p.2) p.1 i j) (volume.restrict K_c) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          viscousCoreStress cVisc p.2 (ρEps p.2) (uEps p.2) p.1 i j) =
          fun p ↦ cVisc * p.2 * ρEps p.2 * (uEps p.2 * ‖p.1‖⁻¹) *
            ((if i = j then 1 else 0) -
              (CompressibleEuler.radialUnitDir p.1).ofLp i *
                (CompressibleEuler.radialUnitDir p.1).ofLp j) := by
        ext p; rw [viscousCoreStress_def]; ring
      rw [heq]
      have hpre : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          cVisc * p.2 * ρEps p.2 * (uEps p.2 * ‖p.1‖⁻¹)) (volume.restrict K_c) :=
        (((continuousOn_const (c := cVisc) |>.mul continuous_snd.continuousOn).mul
          hρc).aestronglyMeasurable hKc_meas).mul
          ((huc.aestronglyMeasurable hKc_meas).mul hnorm_m.aestronglyMeasurable)
      exact hpre.mul (aestronglyMeasurable_const.sub ((hωm i).mul (hωm j)).aestronglyMeasurable)
    exact h1.mul ((hdφ_c _).aestronglyMeasurable hKc_meas)
  have hρ_le_K : ∀ p ∈ K_c, |ρEps p.2| ≤ Cα * eps ^ (-3 : ℝ) := fun p hp ↦ by
    dsimp [ρEps]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos heps (-3))]
    exact mul_le_mul_of_nonneg_right (hα_bd p.2 (Ioc_subset_Icc_self hp.2))
      (Real.rpow_pos_of_pos heps (-3)).le
  have hu_le_K : ∀ p ∈ K_c, |uEps p.2| ≤ Cβ * eps ^ ν := fun p hp ↦ by
    dsimp [uEps]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos heps ν)]
    exact mul_le_mul_of_nonneg_right (hβ_bd p.2 (Ioc_subset_Icc_self hp.2))
      (Real.rpow_pos_of_pos heps ν).le
  have hd_single : ∀ p v, ‖v‖ ≤ 1 → |fderiv ℝ φ p (v, 0)| ≤ M₁ := fun p v hv ↦ by
    calc |fderiv ℝ φ p (v, 0)| ≤ ‖fderiv ℝ φ p‖ * ‖(v, (0 : ℝ))‖ :=
          Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₁ * 1 := by
          rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
          exact mul_le_mul (hdφ_bd p) hv (norm_nonneg _) hM₁
      _ = M₁ := mul_one _
  have hb_pos : 0 < b := lt_trans ha hab
  have hint_bdd_prod : Integrable (U_core.indicator F_bdd) volume := by
    let Rα := Cα * eps ^ (-3 : ℝ)
    let Ru := Cβ * eps ^ ν
    have hRα0 : 0 ≤ Rα := mul_nonneg hCα0 (Real.rpow_pos_of_pos heps (-3)).le
    have hRu0 : 0 ≤ Ru := mul_nonneg hCβ0 (Real.rpow_pos_of_pos heps ν).le
    let B_b : ℝ := Rα * Ru * M₁ + Rα * Ru ^ 2 * M₁ +
      Rα ^ 2 * (eps * b) ^ 2 * M₁ + Rα ^ 2 * (eps * b) * M₀
    have hB_nn : 0 ≤ B_b := by dsimp [B_b]; positivity
    have hKc_int : IntegrableOn (fun p ↦ U_core.indicator F_bdd p) K_c volume := by
      refine IntegrableOn.of_bound hKc_fin (hFb_asm.indicator hU_meas) B_b
        (ae_restrict_of_forall_mem hKc_meas fun p hp ↦ ?_)
      by_cases hpU : p ∈ U_core
      · rw [indicator_of_mem hpU, Real.norm_eq_abs]
        have hρ := hρ_le_K p hp; have hu := hu_le_K p hp
        have hx_le : ‖p.1‖ ≤ eps * b := (mem_ball_zero_iff.mp hp.1).le
        have ht_le : p.2 ≤ b := hp.2.2
        have huω : |uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i| ≤ Ru := by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _)
            (abs_radialUnitDir_coord_le_one p.1 i)).trans hu
        have h_b1 : |ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
            fderiv ℝ φ p (0, 1)| ≤ Rα * Ru * M₁ := by
          rw [abs_mul]
          have hd1 : |fderiv ℝ φ p (0, 1)| ≤ M₁ := by
            calc |fderiv ℝ φ p (0, 1)|
                ≤ ‖fderiv ℝ φ p‖ * ‖((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))‖ :=
                  Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
              _ ≤ M₁ * 1 := by simp [Prod.norm_mk, hdφ_bd p]
              _ = M₁ := mul_one _
          have h12 : |ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i)| ≤
              Rα * Ru := by
            rw [abs_mul]; exact mul_le_mul hρ huω (abs_nonneg _) hRα0
          exact mul_le_mul h12 hd1 (abs_nonneg _) (mul_nonneg hRα0 hRu0)
        have h_b2 : |ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
            fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0)| ≤
            Rα * Ru ^ 2 * M₁ := by
          rw [abs_mul]
          have hd2 : |fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0)| ≤
              Ru * M₁ := by
            calc |fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0)|
                ≤ ‖fderiv ℝ φ p‖ * ‖(uEps p.2 • CompressibleEuler.radialUnitDir p.1, (0 : ℝ))‖ :=
                  Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
              _ ≤ M₁ * Ru := by
                  have hn : ‖(uEps p.2 • CompressibleEuler.radialUnitDir p.1, (0 : ℝ))‖ ≤ Ru := by
                    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
                      Real.norm_eq_abs]
                    exact (mul_le_of_le_one_right (abs_nonneg _)
                      (norm_radialUnitDir_le_one p.1)).trans hu
                  exact mul_le_mul (hdφ_bd p) hn (norm_nonneg _) hM₁
              _ = Ru * M₁ := mul_comm _ _
          have h12 : |ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i)| ≤
              Rα * Ru := by
            rw [abs_mul]; exact mul_le_mul hρ huω (abs_nonneg _) hRα0
          calc _ ≤ (Rα * Ru) * (Ru * M₁) :=
                mul_le_mul h12 hd2 (abs_nonneg _) (mul_nonneg hRα0 hRu0)
            _ = Rα * Ru ^ 2 * M₁ := by ring
        have h_b3 : |∑ j : Fin 3,
            (if i = j then coreHydrostaticPressure ρEps eps ‖p.1‖ p.2 else 0) *
              fderiv ℝ φ p (EuclideanSpace.single j 1, 0)| ≤
            Rα ^ 2 * (eps * b) ^ 2 * M₁ := by
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]
          simp only [↓reduceIte, abs_mul]
          have hp_bd : |coreHydrostaticPressure ρEps eps ‖p.1‖ p.2| ≤ Rα ^ 2 * (eps * b) ^ 2 := by
            rw [coreHydrostaticPressure_def, abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6),
              abs_pow]
            have hdiff : |(eps * p.2) ^ 2 - ‖p.1‖ ^ 2| ≤ (eps * b) ^ 2 := by
              have hep : eps * p.2 ≤ eps * b := mul_le_mul_of_nonneg_left ht_le heps.le
              rw [abs_le]; constructor
              · nlinarith [norm_nonneg p.1, mul_nonneg heps.le hpU.1.le, hx_le]
              · nlinarith [sq_nonneg ‖p.1‖, mul_nonneg heps.le hpU.1.le, hep]
            calc (1 / 6 : ℝ) * |ρEps p.2| ^ 2 * |(eps * p.2) ^ 2 - ‖p.1‖ ^ 2|
                ≤ 1 * Rα ^ 2 * (eps * b) ^ 2 :=
                  mul_le_mul (mul_le_mul (by norm_num) (pow_le_pow_left₀ (abs_nonneg _) hρ 2)
                    (sq_nonneg _) zero_le_one) hdiff (abs_nonneg _) (by positivity)
              _ = Rα ^ 2 * (eps * b) ^ 2 := by ring
          have hs1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
            simp [PiLp.norm_single]
          exact mul_le_mul hp_bd (hd_single p _ hs1) (abs_nonneg _) (by positivity)
        have h_b4 : |ρEps p.2 * (coreGravity ρEps p.1 p.2).ofLp i * φ p| ≤
            Rα ^ 2 * (eps * b) * M₀ := by
          rw [abs_mul, abs_mul]
          have hg_bd : |(coreGravity ρEps p.1 p.2).ofLp i| ≤ Rα * (eps * b) := by
            rw [coreGravity_def]; simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_neg,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
            have hx_i : |p.1.ofLp i| ≤ eps * b :=
              (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1 i).trans hx_le
            calc (1 / 3 : ℝ) * |ρEps p.2| * |p.1.ofLp i| ≤ 1 * Rα * (eps * b) :=
                  mul_le_mul (mul_le_mul (by norm_num) hρ (abs_nonneg _) zero_le_one) hx_i
                    (abs_nonneg _) (by positivity)
              _ = Rα * (eps * b) := by ring
          calc _ ≤ (Rα * (Rα * (eps * b))) * M₀ :=
                mul_le_mul (mul_le_mul hρ hg_bd (abs_nonneg _) hRα0)
                  (hφ_bd p) (abs_nonneg _) (by positivity)
            _ = Rα ^ 2 * (eps * b) * M₀ := by ring
        dsimp [F_bdd]
        linarith [abs_add_le (ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
            fderiv ℝ φ p (0, 1) +
            ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
              fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0) +
            ∑ j : Fin 3, (if i = j then coreHydrostaticPressure ρEps eps ‖p.1‖ p.2 else 0) *
              fderiv ℝ φ p (EuclideanSpace.single j 1, 0))
            (ρEps p.2 * (coreGravity ρEps p.1 p.2).ofLp i * φ p),
          abs_add_le (ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
            fderiv ℝ φ p (0, 1) +
            ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
              fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0))
            (∑ j : Fin 3, (if i = j then coreHydrostaticPressure ρEps eps ‖p.1‖ p.2 else 0) *
              fderiv ℝ φ p (EuclideanSpace.single j 1, 0)),
          abs_add_le (ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
            fderiv ℝ φ p (0, 1))
            (ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
              fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0))]
      · rw [indicator_of_notMem hpU, norm_zero]; exact hB_nn
    refine (integrableOn_iff_integrable_of_support_subset (s := K_c) ?_).mp hKc_int
    intro p hp; rw [Function.mem_support] at hp
    by_cases hpU : p ∈ U_core
    · rw [indicator_of_mem hpU] at hp
      have hmem : p ∈ closedBall 0 R₀ ×ˢ Set.Ioo a b :=
        by_contra fun hn ↦ hp (by simp [F_bdd, (hsupp_zero p hn).1, (hsupp_zero p hn).2])
      exact ⟨mem_ball_zero_iff.mpr (hpU.2.trans (mul_lt_mul_of_pos_left hmem.2.2 heps)),
        Ioo_subset_Ioc_self hmem.2⟩
    · exact absurd (indicator_of_notMem hpU _) hp
  have hint_visc_prod : Integrable (U_core.indicator F_visc) volume := by
    let C_v : ℝ := 6 * |cVisc| * b * (Cα * eps ^ (-3 : ℝ)) * (Cβ * eps ^ ν) * M₁
    have hKc_visc : IntegrableOn (U_core.indicator F_visc) K_c volume := by
      have hdom :=
        ((integrable_ball_prod_inv_norm (eps * b) a b).const_mul C_v).integrableOn (s := K_c)
      refine hdom.mono' (hFv_asm.indicator hU_meas)
        (ae_restrict_of_forall_mem hKc_meas fun p hp ↦ ?_)
      by_cases hpU : p ∈ U_core
      · rw [indicator_of_mem hpU, Real.norm_eq_abs, indicator_of_mem hp]
        dsimp [F_visc]
        rw [abs_neg]
        have hterm : ∀ j : Fin 3, |viscousCoreStress cVisc p.2 (ρEps p.2) (uEps p.2) p.1 i j *
            fderiv ℝ φ p (EuclideanSpace.single j 1, 0)| ≤ (C_v / 3) * ‖p.1‖⁻¹ := fun j ↦ by
          rw [abs_mul, viscousCoreStress_def, abs_mul, abs_mul, abs_mul, abs_mul, abs_div,
            abs_of_pos hpU.1, abs_of_nonneg (norm_nonneg p.1)]
          have hsub : |(if i = j then (1 : ℝ) else 0) -
              (CompressibleEuler.radialUnitDir p.1).ofLp i *
                (CompressibleEuler.radialUnitDir p.1).ofLp j| ≤ 2 := by
            have h1 : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
            have h2 : |(CompressibleEuler.radialUnitDir p.1).ofLp i *
                (CompressibleEuler.radialUnitDir p.1).ofLp j| ≤ 1 := by
              rw [abs_mul]
              exact (mul_le_mul (abs_radialUnitDir_coord_le_one p.1 i)
                (abs_radialUnitDir_coord_le_one p.1 j) (abs_nonneg _) zero_le_one).trans_eq
                (one_mul 1)
            linarith [abs_sub (if i = j then (1 : ℝ) else 0)
              ((CompressibleEuler.radialUnitDir p.1).ofLp i *
                (CompressibleEuler.radialUnitDir p.1).ofLp j)]
          have hd_j : |fderiv ℝ φ p (EuclideanSpace.single j 1, 0)| ≤ M₁ :=
            hd_single p _ (by simp [PiLp.norm_single])
          have hρ := hρ_le_K p hp; have hu := hu_le_K p hp
          have hv_bd : |cVisc| * p.2 * |ρEps p.2| * (|uEps p.2| / ‖p.1‖) *
              |(if i = j then (1 : ℝ) else 0) - (CompressibleEuler.radialUnitDir p.1).ofLp i *
                (CompressibleEuler.radialUnitDir p.1).ofLp j| ≤
              |cVisc| * b * (Cα * eps ^ (-3 : ℝ)) * (Cβ * eps ^ ν) * 2 * ‖p.1‖⁻¹ := by
            rw [div_eq_mul_inv]
            have hp2 : 0 ≤ p.2 := hpU.1.le
            have h12 : |cVisc| * p.2 * |ρEps p.2| * (|uEps p.2| * ‖p.1‖⁻¹) ≤
                |cVisc| * b * (Cα * eps ^ (-3 : ℝ)) * (Cβ * eps ^ ν * ‖p.1‖⁻¹) := by
              refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp.2.2 (abs_nonneg _))
                hρ (abs_nonneg _) (mul_nonneg (abs_nonneg _) hb_pos.le))
                (mul_le_mul_of_nonneg_right hu (inv_nonneg.mpr (norm_nonneg _)))
                (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))
                (by positivity)
            exact (mul_le_mul h12 hsub (abs_nonneg _) (by positivity)).trans_eq (by ring)
          calc _ ≤ (|cVisc| * b * (Cα * eps ^ (-3 : ℝ)) * (Cβ * eps ^ ν) * 2 * ‖p.1‖⁻¹) * M₁ :=
                mul_le_mul hv_bd hd_j (abs_nonneg _) (by positivity)
            _ = (C_v / 3) * ‖p.1‖⁻¹ := by dsimp [C_v]; ring
        calc |∑ j : Fin 3, viscousCoreStress cVisc p.2 (ρEps p.2) (uEps p.2) p.1 i j *
              fderiv ℝ φ p (EuclideanSpace.single j 1, 0)|
            ≤ ∑ j : Fin 3, |viscousCoreStress cVisc p.2 (ρEps p.2) (uEps p.2) p.1 i j *
              fderiv ℝ φ p (EuclideanSpace.single j 1, 0)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin 3, (C_v / 3) * ‖p.1‖⁻¹ := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = C_v * ‖p.1‖⁻¹ := by simp; ring
      · rw [indicator_of_notMem hpU, norm_zero, indicator_of_mem hp]
        exact mul_nonneg (by dsimp [C_v]; positivity) (inv_nonneg.mpr (norm_nonneg _))
    refine (integrableOn_iff_integrable_of_support_subset (s := K_c) ?_).mp hKc_visc
    intro p hp; rw [Function.mem_support] at hp
    by_cases hpU : p ∈ U_core
    · rw [indicator_of_mem hpU] at hp
      have hmem : p ∈ closedBall 0 R₀ ×ˢ Set.Ioo a b :=
        by_contra fun hn ↦ hp (by simp [F_visc, (hsupp_zero p hn).2])
      exact ⟨mem_ball_zero_iff.mpr (hpU.2.trans (mul_lt_mul_of_pos_left hmem.2.2 heps)),
        Ioo_subset_Ioc_self hmem.2⟩
    · exact absurd (indicator_of_notMem hpU _) hp
  have hint_prod : Integrable (U_core.indicator F_core) volume := by
    have heq : U_core.indicator F_core = U_core.indicator F_bdd + U_core.indicator F_visc := by
      ext p; rw [Pi.add_apply, hF_split]; by_cases hp : p ∈ U_core <;> simp [hp]
    rw [heq]
    exact hint_bdd_prod.add hint_visc_prod
  refine ⟨hint_prod, fun t ht ↦ ?_⟩
  have hslice_bdd : IntegrableOn (fun x ↦ F_bdd (x, t)) (ball 0 (eps * t)) volume := by
    have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i) *
          fderiv ℝ φ (x, t) (0, 1)) :=
      (measurable_const.mul (measurable_const.mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable.comp
          measurable_radialUnitDir))).mul (((φ.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const).comp (continuous_id.prodMk continuous_const)).measurable
    have hm2 : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i) *
          fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0)) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i) *
            fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0)) =
          fun x ↦ ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i) *
            ∑ j : Fin 3, (uEps t * (CompressibleEuler.radialUnitDir x).ofLp j) *
              fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0) :=
        funext fun x ↦ by rw [fderiv_testFunction_smul_radialUnitDir]
      rw [heq]
      refine (measurable_const.mul (measurable_const.mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable.comp measurable_radialUnitDir))).mul
        (Finset.measurable_sum _ fun j _ ↦ ?_)
      exact (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp
        measurable_radialUnitDir)).mul (((φ.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const).comp (continuous_id.prodMk continuous_const)).measurable
    have hm3 : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ∑ j : Fin 3, (if i = j then coreHydrostaticPressure ρEps eps ‖x‖ t else 0) *
          fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0)) := by
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        have hp_c : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
            coreHydrostaticPressure ρEps eps ‖x‖ t) := by
          simp_rw [coreHydrostaticPressure_def]
          exact continuous_const.mul (continuous_const.sub (continuous_norm.pow 2))
        exact (hp_c.mul (((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).comp
          (continuous_id.prodMk continuous_const))).measurable
      · simp [hij]
    have hm4 : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ρEps t * (coreGravity ρEps x t).ofLp i * φ (x, t)) := by
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ (coreGravity ρEps x t).ofLp i) := by
        have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ (coreGravity ρEps x t).ofLp i) =
            fun x ↦ (-(1 / 3 : ℝ) * ρEps t) * x.ofLp i := funext fun x ↦ by
          rw [coreGravity_def]; simp
        rw [heq]; exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)
      exact ((continuous_const.mul hc).mul (φ.continuous.comp
        (continuous_id.prodMk continuous_const))).measurable
    let Bs : ℝ := |ρEps t| * |uEps t| * M₁ + |ρEps t| * |uEps t| ^ 2 * M₁ +
      |ρEps t| ^ 2 * (eps * t) ^ 2 * M₁ + |ρEps t| ^ 2 * (eps * t) * M₀
    refine IntegrableOn.of_bound measure_ball_lt_top
      (((hm1.add hm2).add hm3).add hm4).aestronglyMeasurable Bs (ae_restrict_of_forall_mem
        measurableSet_ball fun x hx ↦ ?_)
    rw [mem_ball_zero_iff] at hx
    rw [Real.norm_eq_abs]
    have huω : |uEps t * (CompressibleEuler.radialUnitDir x).ofLp i| ≤ |uEps t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_radialUnitDir_coord_le_one x i)
    have h12 : |ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i)| ≤
        |ρEps t| * |uEps t| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left huω (abs_nonneg _)
    have h1 : |ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i) *
        fderiv ℝ φ (x, t) (0, 1)| ≤ |ρEps t| * |uEps t| * M₁ := by
      rw [abs_mul]
      have hd1 : |fderiv ℝ φ (x, t) (0, 1)| ≤ M₁ := by
        calc |fderiv ℝ φ (x, t) (0, 1)| ≤ ‖fderiv ℝ φ (x, t)‖ *
              ‖((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))‖ :=
            Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
          _ ≤ M₁ * 1 := by simp [Prod.norm_mk, hdφ_bd (x, t)]
          _ = M₁ := mul_one _
      exact mul_le_mul h12 hd1 (abs_nonneg _) (by positivity)
    have h2 : |ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i) *
        fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0)| ≤
        |ρEps t| * |uEps t| ^ 2 * M₁ := by
      rw [abs_mul]
      have hd2 : |fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0)| ≤
          |uEps t| * M₁ := by
        calc |fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0)|
            ≤ ‖fderiv ℝ φ (x, t)‖ * ‖(uEps t • CompressibleEuler.radialUnitDir x, (0 : ℝ))‖ :=
              Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
          _ ≤ M₁ * |uEps t| := by
              have hn : ‖(uEps t • CompressibleEuler.radialUnitDir x, (0 : ℝ))‖ ≤ |uEps t| := by
                rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
                  Real.norm_eq_abs]
                exact mul_le_of_le_one_right (abs_nonneg _) (norm_radialUnitDir_le_one x)
              exact mul_le_mul (hdφ_bd (x, t)) hn (norm_nonneg _) hM₁
          _ = |uEps t| * M₁ := mul_comm _ _
      calc _ ≤ (|ρEps t| * |uEps t|) * (|uEps t| * M₁) :=
            mul_le_mul h12 hd2 (abs_nonneg _) (by positivity)
        _ = |ρEps t| * |uEps t| ^ 2 * M₁ := by ring
    have h3 : |∑ j : Fin 3, (if i = j then coreHydrostaticPressure ρEps eps ‖x‖ t else 0) *
        fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0)| ≤ |ρEps t| ^ 2 * (eps * t) ^ 2 * M₁ := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp only [↓reduceIte, abs_mul]
      have hp_bd : |coreHydrostaticPressure ρEps eps ‖x‖ t| ≤ |ρEps t| ^ 2 * (eps * t) ^ 2 := by
        rw [coreHydrostaticPressure_def, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), abs_pow]
        have hdiff : |(eps * t) ^ 2 - ‖x‖ ^ 2| ≤ (eps * t) ^ 2 := by
          rw [abs_le]; constructor
          · nlinarith [norm_nonneg x, mul_nonneg heps.le ht.le, hx.le]
          · nlinarith [sq_nonneg ‖x‖, mul_nonneg heps.le ht.le]
        calc (1 / 6 : ℝ) * |ρEps t| ^ 2 * |(eps * t) ^ 2 - ‖x‖ ^ 2|
            ≤ 1 * |ρEps t| ^ 2 * (eps * t) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hdiff
                (abs_nonneg _) (by positivity)
          _ = |ρEps t| ^ 2 * (eps * t) ^ 2 := by ring
      exact mul_le_mul hp_bd (hd_single (x, t) _ (by simp [PiLp.norm_single]))
        (abs_nonneg _) (by positivity)
    have h4 : |ρEps t * (coreGravity ρEps x t).ofLp i * φ (x, t)| ≤
        |ρEps t| ^ 2 * (eps * t) * M₀ := by
      rw [abs_mul, abs_mul]
      have hg_bd : |(coreGravity ρEps x t).ofLp i| ≤ |ρEps t| * (eps * t) := by
        rw [coreGravity_def]; simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
        have hx_i : |x.ofLp i| ≤ eps * t :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i).trans hx.le
        calc (1 / 3 : ℝ) * |ρEps t| * |x.ofLp i| ≤ 1 * |ρEps t| * (eps * t) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)) hx_i
                (abs_nonneg _) (by positivity)
          _ = |ρEps t| * (eps * t) := by ring
      calc _ ≤ (|ρEps t| * (|ρEps t| * (eps * t))) * M₀ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hg_bd (abs_nonneg _)) (hφ_bd (x, t))
              (abs_nonneg _) (by positivity)
        _ = |ρEps t| ^ 2 * (eps * t) * M₀ := by ring
    dsimp [F_bdd]
    linarith [abs_add_le (ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i) *
        fderiv ℝ φ (x, t) (0, 1) +
        ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i) *
          fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0) +
        ∑ j : Fin 3, (if i = j then coreHydrostaticPressure ρEps eps ‖x‖ t else 0) *
          fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0))
        (ρEps t * (coreGravity ρEps x t).ofLp i * φ (x, t)),
      abs_add_le (ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i) *
        fderiv ℝ φ (x, t) (0, 1) +
        ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i) *
          fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0))
        (∑ j : Fin 3, (if i = j then coreHydrostaticPressure ρEps eps ‖x‖ t else 0) *
          fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0)),
      abs_add_le (ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i) *
        fderiv ℝ φ (x, t) (0, 1))
        (ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i) *
          fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0))]
  have hslice_visc : IntegrableOn (fun x ↦ F_visc (x, t)) (ball 0 (eps * t)) volume := by
    have hm_visc : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ F_visc (x, t))
        (volume.restrict (ball 0 (eps * t))) := by
      refine (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_).neg
      have hv_m : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
          viscousCoreStress cVisc t (ρEps t) (uEps t) x i j) := by
        have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
            viscousCoreStress cVisc t (ρEps t) (uEps t) x i j) =
            fun x ↦ (cVisc * t * ρEps t * uEps t) * ‖x‖⁻¹ *
              ((if i = j then 1 else 0) -
                (CompressibleEuler.radialUnitDir x).ofLp i *
                  (CompressibleEuler.radialUnitDir x).ofLp j) := by
          ext x; rw [viscousCoreStress_def]; ring
        rw [heq]
        exact (measurable_const.mul continuous_norm.measurable.inv).mul (measurable_const.sub
          (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable.comp measurable_radialUnitDir).mul
            ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp measurable_radialUnitDir)))
      exact (hv_m.mul (((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
    let Cs : ℝ := 6 * |cVisc| * t * |ρEps t| * |uEps t| * M₁
    refine ((integrableOn_ball_inv_norm (eps * t)).const_mul Cs).mono' hm_visc
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [F_visc]; rw [abs_neg]
    have hterm : ∀ j : Fin 3, |viscousCoreStress cVisc t (ρEps t) (uEps t) x i j *
        fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0)| ≤ (Cs / 3) * ‖x‖⁻¹ := fun j ↦ by
      rw [abs_mul, viscousCoreStress_def, abs_mul, abs_mul, abs_mul, abs_mul, abs_div,
        abs_of_pos ht, abs_of_nonneg (norm_nonneg x)]
      have hsub : |(if i = j then (1 : ℝ) else 0) -
          (CompressibleEuler.radialUnitDir x).ofLp i *
            (CompressibleEuler.radialUnitDir x).ofLp j| ≤ 2 := by
        have h1 : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have h2 : |(CompressibleEuler.radialUnitDir x).ofLp i *
            (CompressibleEuler.radialUnitDir x).ofLp j| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_mul (abs_radialUnitDir_coord_le_one x i)
            (abs_radialUnitDir_coord_le_one x j) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul 1)
        linarith [abs_sub (if i = j then (1 : ℝ) else 0)
          ((CompressibleEuler.radialUnitDir x).ofLp i *
            (CompressibleEuler.radialUnitDir x).ofLp j)]
      have hd_j : |fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0)| ≤ M₁ :=
        hd_single (x, t) _ (by simp [PiLp.norm_single])
      have hv_bd : |cVisc| * t * |ρEps t| * (|uEps t| / ‖x‖) *
          |(if i = j then (1 : ℝ) else 0) - (CompressibleEuler.radialUnitDir x).ofLp i *
            (CompressibleEuler.radialUnitDir x).ofLp j| ≤
          |cVisc| * t * |ρEps t| * |uEps t| * 2 * ‖x‖⁻¹ := by
        rw [div_eq_mul_inv]
        calc _ ≤ |cVisc| * t * |ρEps t| * (|uEps t| * ‖x‖⁻¹) * 2 := by gcongr
          _ = _ := by ring
      calc _ ≤ (|cVisc| * t * |ρEps t| * |uEps t| * 2 * ‖x‖⁻¹) * M₁ :=
            mul_le_mul hv_bd hd_j (abs_nonneg _) (by positivity)
        _ = (Cs / 3) * ‖x‖⁻¹ := by dsimp [Cs]; ring
    calc |∑ j : Fin 3, viscousCoreStress cVisc t (ρEps t) (uEps t) x i j *
          fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0)|
        ≤ ∑ j : Fin 3, |viscousCoreStress cVisc t (ρEps t) (uEps t) x i j *
          fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, (Cs / 3) * ‖x‖⁻¹ := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = Cs * ‖x‖⁻¹ := by simp; ring
  exact (hslice_bdd.add hslice_visc).congr_fun (fun x _ ↦ by rw [hF_split]; rfl)
    measurableSet_ball

/-- Continuity of the exterior momentum residual integrand on compact intersections with
`{ (x, t) | 0 < t ∧ ε t ≤ ‖x‖ }`. -/
theorem sdwMom_ext_continuousOn {cVisc A eps R₀ a b : ℝ} (heps : 0 < eps)
    {ρ1 u1 u1r : ℝ → ℝ → ℝ}
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1_c2 : cVisc ≠ 0 → ContDiffOn ℝ 2 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1r : cVisc ≠ 0 → ∀ r > 0, ∀ t > 0, u1r r t = deriv (fun s ↦ u1 s t) r)
    (hf1 : ContinuousOn (Function.uncurry (radialGravityForce ρ1)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (φ : 𝓓(spacetimeDomain, ℝ)) (i : Fin 3) :
    let K_ext : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
      {p | 0 < p.2 ∧ eps * p.2 ≤ ‖p.1‖} ∩ (closedBall 0 R₀ ×ˢ Set.Icc a b)
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      ρ1 ‖p.1‖ p.2 * (u1 ‖p.1‖ p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
          fderiv ℝ φ p (0, 1) +
        ρ1 ‖p.1‖ p.2 * (u1 ‖p.1‖ p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
          fderiv ℝ φ p (u1 ‖p.1‖ p.2 • CompressibleEuler.radialUnitDir p.1, 0) -
        (∑ j : Fin 3,
          (viscousRadialStress cVisc p.2 (ρ1 ‖p.1‖ p.2) (u1 ‖p.1‖ p.2) (u1r ‖p.1‖ p.2) p.1 i j -
            (if i = j then A * ρ1 ‖p.1‖ p.2 else 0)) *
            fderiv ℝ φ p (EuclideanSpace.single j 1, 0)) +
        ρ1 ‖p.1‖ p.2 * (radialGravityForce ρ1 ‖p.1‖ p.2 *
          (CompressibleEuler.radialUnitDir p.1).ofLp i) * φ p) K_ext := by
  intro K_ext
  have hO : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hmemK : ∀ p ∈ K_ext, (‖p.1‖, p.2) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    fun p hp ↦ ⟨lt_of_lt_of_le (mul_pos heps hp.1.1) hp.1.2, hp.1.1⟩
  have hradK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      CompressibleEuler.radialUnitDir p.1) K_ext :=
    (((continuous_norm.comp continuous_fst).continuousOn.inv₀ (fun p hp ↦
      show ‖p.1‖ ≠ 0 by nlinarith [heps, hp.1.1, hp.1.2])).smul
      continuous_fst.continuousOn).congr (fun _ _ ↦ rfl)
  have hρK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ρ1 ‖p.1‖ p.2) K_ext :=
    hρ1.continuousOn.comp ((continuous_norm.comp continuous_fst).continuousOn.prodMk
      continuous_snd.continuousOn) hmemK
  have huK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ u1 ‖p.1‖ p.2) K_ext :=
    hu1.continuousOn.comp ((continuous_norm.comp continuous_fst).continuousOn.prodMk
      continuous_snd.continuousOn) hmemK
  have hωK : ∀ k : Fin 3, ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (CompressibleEuler.radialUnitDir p.1).ofLp k) K_ext := fun k ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) k).comp_continuousOn hradK
  have hdφK : ∀ v, ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ fderiv ℝ φ p v) K_ext :=
    fun _ ↦ ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have hviscK : ∀ j : Fin 3, ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      viscousRadialStress cVisc p.2 (ρ1 ‖p.1‖ p.2) (u1 ‖p.1‖ p.2) (u1r ‖p.1‖ p.2) p.1 i j)
      K_ext := fun j ↦ by
    by_cases hc0 : cVisc = 0
    · subst hc0; simp [viscousRadialStress_def, continuousOn_const]
    · let U₁ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (Function.uncurry u1) q (1, 0)
      have hU₁ : ContinuousOn U₁ (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
        (((hu1_c2 hc0).continuousOn_fderiv_of_isOpen hO (by norm_num)).clm_apply
          continuousOn_const)
      have hu1rK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ u1r ‖p.1‖ p.2) K_ext :=
        (hU₁.comp ((continuous_norm.comp continuous_fst).continuousOn.prodMk
          continuous_snd.continuousOn) hmemK).congr fun p hp ↦ by
          have hud := ((hu1_c2 hc0).differentiableOn (by norm_num) _
            (hmemK p hp)).differentiableAt (hO.mem_nhds (hmemK p hp))
          exact (hu1r hc0 ‖p.1‖ (hmemK p hp).1 p.2 hp.1.1).trans
            (hasDerivAt_uncurry_fst hud).deriv
      have hqK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          u1 ‖p.1‖ p.2 / ‖p.1‖) K_ext :=
        huK.div (continuous_norm.comp continuous_fst).continuousOn
          fun p hp ↦ show ‖p.1‖ ≠ 0 by nlinarith [heps, hp.1.1, hp.1.2]
      refine (((continuousOn_const (c := cVisc) |>.mul continuous_snd.continuousOn).mul hρK).mul
        (((hu1rK.mul (hωK i)).mul (hωK j)).add
          (hqK.mul (continuousOn_const (c := if i = j then (1 : ℝ) else 0) |>.sub
            ((hωK i).mul (hωK j)))))).congr fun p _ ↦ ?_
      dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
      rw [viscousRadialStress_def]
  have hf1K : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      radialGravityForce ρ1 ‖p.1‖ p.2) K_ext :=
    hf1.comp ((continuous_norm.comp continuous_fst).continuousOn.prodMk
      continuous_snd.continuousOn) hmemK
  have hvel_eq : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      fderiv ℝ φ p (u1 ‖p.1‖ p.2 • CompressibleEuler.radialUnitDir p.1, 0)) K_ext := by
    refine ContinuousOn.congr (continuousOn_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ ↦
      (huK.mul (hωK j)).mul (hdφK (EuclideanSpace.single j (1 : ℝ), (0 : ℝ)))) fun p _ ↦ ?_
    simpa [Pi.mul_apply] using fderiv_testFunction_smul_radialUnitDir φ p p.1 (u1 ‖p.1‖ p.2)
  refine ((((hρK.mul (huK.mul (hωK i))).mul (hdφK (0, 1))).add
    ((hρK.mul (huK.mul (hωK i))).mul hvel_eq)).sub
    (continuousOn_finsetSum _ fun j _ ↦ ((hviscK j).sub (by
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; exact continuousOn_const.mul hρK
      · simp only [hij, ↓reduceIte]; exact continuousOn_const)).mul (hdφK _))).add
    ((hρK.mul (hf1K.mul (hωK i))).mul φ.continuous.continuousOn)

end MomentumCore

end

end

end Papers.arxiv_2508_12492

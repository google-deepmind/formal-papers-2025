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

public import Papers.arxiv_2508_12492.ExteriorCutoff

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Exterior Cone Weak Divergence Theorem for 3D Radial Navier–Stokes–Poisson

Reduces the exterior mass and momentum weak-form volume integrals on
`{ (x, t) ∈ ℝ³ × (0, ∞) | ε t ≤ ‖x‖ }` for any radial Navier–Stokes–Poisson solution to exact
spherical flux integrals along the shadow wave cone `‖x‖ = ε t`, corresponding to Section 2 of
Nedeljkov and Ružičić (`arXiv:2508.12492v1`, `Gravitational_collapse_HE_v2.tex` lines 247–305 and
368–448).

## Main declarations

- `Papers.arxiv_2508_12492.integral_exterior_ball_divergence`
- `Papers.arxiv_2508_12492.integral_exterior_ball_divergence_of_radNSP`

## Source correspondence

Corresponds to `Gravitational_collapse_HE_v2.tex` Section 2:
- Exterior integration by parts for `I` (`I_2 + I_3`) and `J_i` (`J_i^2 + J_i^3 + J_i^4`):
  `integral_exterior_ball_divergence`, `integral_exterior_ball_divergence_of_radNSP`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2508_12492

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped Real ENNReal Distributions

section ExteriorDivergence

/-- Exterior divergence theorem on `{ (x, t) : ‖x‖ ≥ ε t }`: integrating by parts against a smooth
test function `φ ∈ 𝓓(ℝ³ × (0, ∞), ℝ)` using `extCutoff` and passing to the layer limit `η → 0⁺`
reduces the exterior mass and momentum weak-form volume integrals to spherical boundary fluxes
along the cone `‖x‖ = ε t`. -/
theorem integral_exterior_ball_divergence {cVisc A eps : ℝ} (heps : 0 < eps)
    {ρ1 u1 u1r f1 : ℝ → ℝ → ℝ}
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1_c2 : cVisc ≠ 0 → ContDiffOn ℝ 2 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1r : cVisc ≠ 0 → ∀ r > 0, ∀ t > 0, u1r r t = deriv (fun s ↦ u1 s t) r)
    (hf1 : ContinuousOn (Function.uncurry f1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hmass : IsRadialMassSol ρ1 u1) (hmom : IsRadialMomentumSol cVisc A ρ1 u1 f1)
    (φ : 𝓓(spacetimeDomain, ℝ)) {R₀ a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hsupp : (tsupport φ : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) ⊆ closedBall 0 R₀ ×ˢ Set.Ioo a b) :
    (-(∫ t in Set.Ioi (0 : ℝ), ∫ x in {x : EuclideanSpace ℝ (Fin 3) | eps * t ≤ ‖x‖},
        (ρ1 ‖x‖ t * fderiv ℝ φ (x, t) (0, 1) +
          ρ1 ‖x‖ t * fderiv ℝ φ (x, t) (u1 ‖x‖ t • CompressibleEuler.radialUnitDir x, 0))) =
      ∫ t in a..b, (eps * t) ^ 2 * (-(eps * ρ1 (eps * t) t) + ρ1 (eps * t) t * u1 (eps * t) t) *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere) ∧
    (∀ i : Fin 3,
      -(∫ t in Set.Ioi (0 : ℝ), ∫ x in {x : EuclideanSpace ℝ (Fin 3) | eps * t ≤ ‖x‖},
          (ρ1 ‖x‖ t * (u1 ‖x‖ t * (CompressibleEuler.radialUnitDir x).ofLp i) *
              fderiv ℝ φ (x, t) (0, 1) +
            ρ1 ‖x‖ t * (u1 ‖x‖ t * (CompressibleEuler.radialUnitDir x).ofLp i) *
              fderiv ℝ φ (x, t) (u1 ‖x‖ t • CompressibleEuler.radialUnitDir x, 0) -
            (∑ j : Fin 3,
              (viscousRadialStress cVisc t (ρ1 ‖x‖ t) (u1 ‖x‖ t) (u1r ‖x‖ t) x i j -
                (if i = j then A * ρ1 ‖x‖ t else 0)) *
                fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0)) +
            ρ1 ‖x‖ t * (f1 ‖x‖ t * (CompressibleEuler.radialUnitDir x).ofLp i) * φ (x, t))) =
        ∫ t in a..b, (eps * t) ^ 2 *
          (-eps * (ρ1 (eps * t) t * u1 (eps * t) t) + ρ1 (eps * t) t * u1 (eps * t) t ^ 2 -
            cVisc * t * ρ1 (eps * t) t * u1r (eps * t) t + A * ρ1 (eps * t) t) *
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            (θ : EuclideanSpace ℝ (Fin 3)).ofLp i *
              φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere) := by
  let U : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 0 < p.2 ∧ eps * p.2 < ‖p.1‖}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (continuous_const.mul continuous_snd) (continuous_norm.comp continuous_fst))
  have hO : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hmemU : ∀ p ∈ U, (‖p.1‖, p.2) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    fun p hp ↦ ⟨lt_trans (mul_pos heps hp.1) hp.2, hp.1⟩
  have hneU : ∀ p ∈ U, p.1 ≠ 0 := fun p hp ↦ norm_ne_zero_iff.mp (by nlinarith [heps, hp.1, hp.2])
  have hρ_cd := contDiffOn_radialTimeScalar hρ1 heps
  have hu_cd := contDiffOn_radialTimeScalar hu1 heps
  have hω_cd : ∀ k : Fin 3, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (CompressibleEuler.radialUnitDir p.1).ofLp k) U := contDiffOn_radialUnitDir_coord heps
  have hρ_da : ∀ p ∈ U, DifferentiableAt ℝ (Function.uncurry ρ1) (‖p.1‖, p.2) := fun p hp ↦
    (hρ1.differentiableOn one_ne_zero _ (hmemU p hp)).differentiableAt (hO.mem_nhds (hmemU p hp))
  have hu_da : ∀ p ∈ U, DifferentiableAt ℝ (Function.uncurry u1) (‖p.1‖, p.2) := fun p hp ↦
    (hu1.differentiableOn one_ne_zero _ (hmemU p hp)).differentiableAt (hO.mem_nhds (hmemU p hp))
  have hvel_lin : ∀ p : EuclideanSpace ℝ (Fin 3) × ℝ, ∀ c : ℝ,
      fderiv ℝ φ p (c • CompressibleEuler.radialUnitDir p.1, 0) =
        ∑ j : Fin 3, (c * (CompressibleEuler.radialUnitDir p.1).ofLp j) *
          fderiv ℝ φ p (EuclideanSpace.single j 1, 0) := fun p c ↦ by
    have hv : (c • CompressibleEuler.radialUnitDir p.1, (0 : ℝ)) =
        ∑ j : Fin 3, (c * (CompressibleEuler.radialUnitDir p.1).ofLp j) •
          (EuclideanSpace.single j (1 : ℝ), (0 : ℝ)) := by
      refine Prod.ext ?_ (by simp [Prod.snd_sum])
      ext k
      simp only [Prod.fst_sum, WithLp.ofLp_sum, Finset.sum_apply, Prod.smul_fst,
        PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · simp [EuclideanSpace.single]
      · intro j _ hjk; simp [EuclideanSpace.single, Ne.symm hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hv, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, smul_eq_mul]
  have hsupp_zero : ∀ p, p ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀ ×ˢ Set.Ioo a b →
      φ p = 0 ∧ fderiv ℝ φ p = 0 := fun p hp ↦ by
    have hnot : p ∉ tsupport φ := fun h ↦ hp (hsupp h)
    exact ⟨image_eq_zero_of_notMem_tsupport hnot, fderiv_of_notMem_tsupport ℝ hnot⟩
  let K : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    {p | 0 < p.2 ∧ eps * p.2 ≤ ‖p.1‖} ∩ (closedBall 0 R₀ ×ˢ Set.Icc a b)
  have hmemK : ∀ p ∈ K, (‖p.1‖, p.2) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    fun p hp ↦ ⟨lt_of_lt_of_le (mul_pos heps hp.1.1) hp.1.2, hp.1.1⟩
  have hradK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      CompressibleEuler.radialUnitDir p.1) K :=
    (((continuous_norm.comp continuous_fst).continuousOn.inv₀ (fun p hp ↦
      show ‖p.1‖ ≠ 0 by nlinarith [heps, hp.1.1, hp.1.2])).smul
      continuous_fst.continuousOn).congr (fun _ _ ↦ rfl)
  have hρK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ρ1 ‖p.1‖ p.2) K :=
    hρ1.continuousOn.comp ((continuous_norm.comp continuous_fst).continuousOn.prodMk
      continuous_snd.continuousOn) hmemK
  have huK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ u1 ‖p.1‖ p.2) K :=
    hu1.continuousOn.comp ((continuous_norm.comp continuous_fst).continuousOn.prodMk
      continuous_snd.continuousOn) hmemK
  have hdφK : ∀ v, ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ fderiv ℝ φ p v) K :=
    fun _ ↦ ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  constructor
  · let G₀ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦ ρ1 ‖p.1‖ p.2
    let Gj : Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun j p ↦
      ρ1 ‖p.1‖ p.2 * u1 ‖p.1‖ p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp j
    let F : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦
      -(ρ1 ‖p.1‖ p.2 * fderiv ℝ φ p (0, 1) +
        ρ1 ‖p.1‖ p.2 * fderiv ℝ φ p (u1 ‖p.1‖ p.2 • CompressibleEuler.radialUnitDir p.1, 0))
    have hF_c : ContinuousOn F K := ((hρK.mul (hdφK (0, 1))).add (hρK.mul (ContinuousOn.congr
      (continuousOn_finsetSum _ fun j _ ↦ (huK.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ)
        j).comp_continuousOn hradK)).mul (hdφK _)) fun p _ ↦ hvel_lin p _))).neg
    have hlim := extCutoff_ibp_limit heps ha hab φ hsupp (G₀ := G₀) (Gj := Gj) (S := 0) (F := F)
      (c := fun r t ↦ -eps * ρ1 r t + ρ1 r t * u1 r t) 0 0 hρ_cd
      (fun j ↦ (hρ_cd.mul hu_cd).mul (hω_cd j)) hF_c
      (fun p hp ↦ by simp [F, (hsupp_zero p hp).2])
      (fun p _ ↦ by
        simp only [F, G₀, Gj, Pi.zero_apply, zero_mul, add_zero, hvel_lin, Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring)
      ((continuousOn_const.mul hρ1.continuousOn).add (hρ1.continuousOn.mul hu1.continuousOn))
      (fun p hp ↦ by
        rcases p with ⟨x, t⟩
        have hx := hneU (x, t) hp; have hnr := norm_pos_iff.mpr hx
        have hρd := hρ_da (x, t) hp; have hud := hu_da (x, t) hp
        dsimp only at hx hnr hρd hud
        have h1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ρ1 ‖q.1‖ q.2)
            (x, t) :=
          ((hρ_cd.differentiableOn one_ne_zero (x, t) hp).differentiableAt (hU.mem_nhds hp))
        have h2 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ u1 ‖q.1‖ q.2)
            (x, t) :=
          ((hu_cd.differentiableOn one_ne_zero (x, t) hp).differentiableAt (hU.mem_nhds hp))
        have hGjd : ∀ j : Fin 3, fderiv ℝ (Gj j) (x, t) (EuclideanSpace.single j 1, 0) =
            (deriv (fun s ↦ ρ1 s t) ‖x‖ * u1 ‖x‖ t +
              ρ1 ‖x‖ t * deriv (fun s ↦ u1 s t) ‖x‖) *
              ((CompressibleEuler.radialUnitDir x).ofLp j) ^ 2 +
            ρ1 ‖x‖ t * u1 ‖x‖ t *
              ((1 - ((CompressibleEuler.radialUnitDir x).ofLp j) ^ 2) / ‖x‖) := fun j ↦ by
          change fderiv ℝ (((fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ρ1 ‖q.1‖ q.2) *
              (fun q ↦ u1 ‖q.1‖ q.2)) *
              fun q ↦ (CompressibleEuler.radialUnitDir q.1).ofLp j) (x, t) _ = _
          rw [fderiv_mul (h1.mul h2) (radialUnitDir_coord_partials hx t j).1, add_apply, smul_apply,
            smul_apply, fderiv_mul h1 h2, add_apply, smul_apply, smul_apply, smul_eq_mul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, (radialTimeScalar_partials hx hρd).2 j,
            (radialTimeScalar_partials hx hud).2 j, (radialUnitDir_coord_partials hx t j).2.2 j]
          simp only [↓reduceIte, Pi.mul_apply]; ring
        have hωsq := CompressibleEuler.sum_sq_radialUnitDir hx
        rw [(radialTimeScalar_partials hx hρd).1]
        simp_rw [hGjd, Finset.sum_add_distrib, ← Finset.mul_sum, hωsq, mul_one, ← Finset.sum_div,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_ofNat, hωsq]
        have hm := hmass ‖x‖ hnr t hp.1
        rw [CompressibleEuler.radialConservativeMassResidual_def] at hm
        change _ = (0 : ℝ); convert hm using 1; ring)
      (fun η hη p hp ↦ by
        rcases p with ⟨x, t⟩
        have hx := hneU (x, t) hp
        dsimp only at hx
        have hep := extCutoff_partials (eps := eps) hη hx t
        have hωsq := CompressibleEuler.sum_sq_radialUnitDir hx
        dsimp only
        simp only [G₀, Gj, hep.1, hep.2, pow_zero, mul_one]
        have hs : ∑ j : Fin 3, ρ1 ‖x‖ t * u1 ‖x‖ t * (CompressibleEuler.radialUnitDir x).ofLp j *
            (η⁻¹ * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η) *
              (CompressibleEuler.radialUnitDir x).ofLp j) =
            η⁻¹ * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η) *
              (ρ1 ‖x‖ t * u1 ‖x‖ t) := by
          calc _ = η⁻¹ * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η) *
              (ρ1 ‖x‖ t * u1 ‖x‖ t) *
              ∑ j : Fin 3, ((CompressibleEuler.radialUnitDir x).ofLp j) ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = _ := by rw [hωsq, mul_one]
        rw [hs]; ring)
    simp only [F, pow_zero, one_mul, neg_mul] at hlim ⊢
    simp_rw [integral_neg] at hlim
    exact hlim
  · intro i
    let M₀ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦
      ρ1 ‖p.1‖ p.2 * u1 ‖p.1‖ p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i
    let Mj : Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun j p ↦
      ρ1 ‖p.1‖ p.2 * u1 ‖p.1‖ p.2 ^ 2 * (CompressibleEuler.radialUnitDir p.1).ofLp i *
        (CompressibleEuler.radialUnitDir p.1).ofLp j -
      viscousRadialStress cVisc p.2 (ρ1 ‖p.1‖ p.2) (u1 ‖p.1‖ p.2) (u1r ‖p.1‖ p.2) p.1 i j +
      if i = j then A * ρ1 ‖p.1‖ p.2 else 0
    let S : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦
      ρ1 ‖p.1‖ p.2 * (f1 ‖p.1‖ p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i)
    let F : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦
      -(ρ1 ‖p.1‖ p.2 * (u1 ‖p.1‖ p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
          fderiv ℝ φ p (0, 1) +
        ρ1 ‖p.1‖ p.2 * (u1 ‖p.1‖ p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
          fderiv ℝ φ p (u1 ‖p.1‖ p.2 • CompressibleEuler.radialUnitDir p.1, 0) -
        (∑ j : Fin 3,
          (viscousRadialStress cVisc p.2 (ρ1 ‖p.1‖ p.2) (u1 ‖p.1‖ p.2) (u1r ‖p.1‖ p.2) p.1 i j -
            (if i = j then A * ρ1 ‖p.1‖ p.2 else 0)) *
            fderiv ℝ φ p (EuclideanSpace.single j 1, 0)) +
        ρ1 ‖p.1‖ p.2 * (f1 ‖p.1‖ p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) * φ p)
    have hM₀_cd : ContDiffOn ℝ 1 M₀ U := (hρ_cd.mul hu_cd).mul (hω_cd i)
    have hu1r_cd : cVisc ≠ 0 → ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        u1r ‖p.1‖ p.2) U := fun hc0 ↦ by
      let U₁ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (Function.uncurry u1) q (1, 0)
      have hU₁ : ContDiffOn ℝ 1 U₁ (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
        (((hu1_c2 hc0).fderiv_of_isOpen hO (by norm_num)).clm_apply contDiffOn_const)
      refine (contDiffOn_radialTimeScalar hU₁ heps).congr fun p hp ↦ ?_
      have hud : DifferentiableAt ℝ (Function.uncurry u1) (‖p.1‖, p.2) := hu_da p hp
      have hda := hasDerivAt_uncurry_fst hud
      exact hu1r hc0 ‖p.1‖ (hmemU p hp).1 p.2 hp.1 |>.trans hda.deriv
    have hvisc_cd : ∀ j : Fin 3, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        viscousRadialStress cVisc p.2 (ρ1 ‖p.1‖ p.2) (u1 ‖p.1‖ p.2) (u1r ‖p.1‖ p.2) p.1 i j)
        U := fun j ↦ by
      by_cases hc0 : cVisc = 0
      · subst hc0; simp [viscousRadialStress_def, contDiffOn_const]
      · have hnormU : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ‖p.1‖) U :=
          (contDiffOn_norm_prod_fst hneU).of_le (by simp)
        have hq : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
            u1 ‖p.1‖ p.2 / ‖p.1‖) U :=
          hu_cd.div hnormU fun p hp ↦ norm_ne_zero_iff.mpr (hneU p hp)
        have hpre := ((contDiffOn_const (c := cVisc)).mul contDiff_snd.contDiffOn).mul hρ_cd
        have hmid := ((hu1r_cd hc0).mul (hω_cd i)).mul (hω_cd j) |>.add
          (hq.mul ((contDiffOn_const (c := if i = j then (1 : ℝ) else 0)).sub
            ((hω_cd i).mul (hω_cd j))))
        exact (hpre.mul hmid).congr fun p _ ↦ by rw [viscousRadialStress_def]; rfl
    have hMj_cd : ∀ j : Fin 3, ContDiffOn ℝ 1 (Mj j) U := fun j ↦
      (((((hρ_cd.mul (hu_cd.pow 2)).mul (hω_cd i)).mul (hω_cd j)).sub (hvisc_cd j)).add
        (by
          by_cases hij : i = j
          · simpa [hij] using contDiffOn_const.mul hρ_cd
          · simpa [hij] using contDiffOn_const))
    have hviscK : ∀ j : Fin 3, ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        viscousRadialStress cVisc p.2 (ρ1 ‖p.1‖ p.2) (u1 ‖p.1‖ p.2) (u1r ‖p.1‖ p.2) p.1 i j)
        K := fun j ↦ by
      by_cases hc0 : cVisc = 0
      · subst hc0; simp [viscousRadialStress_def, continuousOn_const]
      · let U₁ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (Function.uncurry u1) q (1, 0)
        have hU₁ : ContinuousOn U₁ (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
          (((hu1_c2 hc0).continuousOn_fderiv_of_isOpen hO (by norm_num)).clm_apply
            continuousOn_const)
        have hu1rK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ u1r ‖p.1‖ p.2) K :=
          (hU₁.comp ((continuous_norm.comp continuous_fst).continuousOn.prodMk
            continuous_snd.continuousOn) hmemK).congr fun p hp ↦ by
            have hud := ((hu1_c2 hc0).differentiableOn (by norm_num) _
              (hmemK p hp)).differentiableAt (hO.mem_nhds (hmemK p hp))
            exact (hu1r hc0 ‖p.1‖ (hmemK p hp).1 p.2 hp.1.1).trans
              (hasDerivAt_uncurry_fst hud).deriv
        have hqK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ u1 ‖p.1‖ p.2 / ‖p.1‖) K :=
          huK.div (continuous_norm.comp continuous_fst).continuousOn
            fun p hp ↦ show ‖p.1‖ ≠ 0 by nlinarith [heps, hp.1.1, hp.1.2]
        refine (((continuousOn_const (c := cVisc) |>.mul continuous_snd.continuousOn).mul hρK).mul
          (((hu1rK.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hradK)).mul
            ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp_continuousOn hradK)).add
            (hqK.mul (continuousOn_const (c := if i = j then (1 : ℝ) else 0) |>.sub
              (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hradK).mul
                ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp_continuousOn hradK)))))).congr
          fun p _ ↦ ?_
        dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply]
        rw [viscousRadialStress_def]
    have hFcK : ContinuousOn F K := by
      have hf1K : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ f1 ‖p.1‖ p.2) K :=
        hf1.comp ((continuous_norm.comp continuous_fst).continuousOn.prodMk
          continuous_snd.continuousOn) hmemK
      have hωiK := (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hradK
      refine (((((hρK.mul (huK.mul hωiK)).mul (hdφK (0, 1))).add
        ((hρK.mul (huK.mul hωiK)).mul (ContinuousOn.congr (continuousOn_finsetSum _ fun j _ ↦
          (huK.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp_continuousOn hradK)).mul
            (hdφK _)) fun p _ ↦ hvel_lin p _))).sub
        (continuousOn_finsetSum _ fun j _ ↦ ((hviscK j).sub (by
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte]
            exact continuousOn_const.mul hρK
          · simp only [hij, ↓reduceIte]
            exact continuousOn_const)).mul
          (hdφK _))).add ((hρK.mul (hf1K.mul hωiK)).mul φ.continuous.continuousOn)).neg
    have hck_cont : ContinuousOn (fun q : ℝ × ℝ ↦ -eps * (ρ1 q.1 q.2 * u1 q.1 q.2) +
        ρ1 q.1 q.2 * u1 q.1 q.2 ^ 2 - cVisc * q.2 * ρ1 q.1 q.2 * u1r q.1 q.2 +
        A * ρ1 q.1 q.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
      have hc0_part : ContinuousOn (fun q : ℝ × ℝ ↦
          cVisc * q.2 * ρ1 q.1 q.2 * u1r q.1 q.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
        by_cases hc0 : cVisc = 0
        · subst hc0; simp [continuousOn_const]
        · let U₁ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (Function.uncurry u1) q (1, 0)
          have hU₁ : ContinuousOn U₁ (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
            (((hu1_c2 hc0).continuousOn_fderiv_of_isOpen hO (by norm_num)).clm_apply
              continuousOn_const)
          exact (((continuousOn_const.mul continuous_snd.continuousOn).mul hρ1.continuousOn).mul
            (hU₁.congr fun q hq ↦ by
              have hud := ((hu1_c2 hc0).differentiableOn (by norm_num) q hq).differentiableAt
                (hO.mem_nhds hq)
              exact (hu1r hc0 q.1 hq.1 q.2 hq.2).trans
                (hasDerivAt_uncurry_fst hud).deriv))
      exact ((((continuousOn_const.mul (hρ1.continuousOn.mul hu1.continuousOn)).add
        (hρ1.continuousOn.mul (hu1.continuousOn.pow 2))).sub hc0_part).add
        (continuousOn_const.mul hρ1.continuousOn))
    have hlim := extCutoff_ibp_limit heps ha hab φ hsupp (G₀ := M₀) (Gj := Mj) (S := S) (F := F)
      (c := fun r t ↦ -eps * (ρ1 r t * u1 r t) + ρ1 r t * u1 r t ^ 2 -
        cVisc * t * ρ1 r t * u1r r t + A * ρ1 r t) 1 i hM₀_cd hMj_cd hFcK
      (fun p hp ↦ by simp [F, (hsupp_zero p hp).1, (hsupp_zero p hp).2])
      (fun p _ ↦ by
        simp only [F, M₀, Mj, S, hvel_lin, Finset.mul_sum]
        simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have heq1 : ∑ x : Fin 3, ρ1 ‖p.1‖ p.2 * u1 ‖p.1‖ p.2 ^ 2 *
            (CompressibleEuler.radialUnitDir p.1).ofLp i *
            (CompressibleEuler.radialUnitDir p.1).ofLp x *
            (fderiv ℝ φ p) (EuclideanSpace.single x 1, 0) =
            ∑ x : Fin 3, ρ1 ‖p.1‖ p.2 * (u1 ‖p.1‖ p.2 *
              (CompressibleEuler.radialUnitDir p.1).ofLp i) *
              (u1 ‖p.1‖ p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp x *
                (fderiv ℝ φ p) (EuclideanSpace.single x 1, 0)) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        rw [heq1]; ring)
      hck_cont
      (fun p hp ↦ by
        rcases p with ⟨x, t⟩
        have hx := hneU (x, t) hp; have hnr := norm_pos_iff.mpr hx
        have hρd := hρ_da (x, t) hp; have hud := hu_da (x, t) hp
        dsimp only at hx hnr hρd hud
        have h1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ρ1 ‖q.1‖ q.2)
            (x, t) :=
          ((hρ_cd.differentiableOn one_ne_zero (x, t) hp).differentiableAt (hU.mem_nhds hp))
        have h2 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ u1 ‖q.1‖ q.2)
            (x, t) :=
          ((hu_cd.differentiableOn one_ne_zero (x, t) hp).differentiableAt (hU.mem_nhds hp))
        have hM0d : fderiv ℝ M₀ (x, t) (0, 1) =
            (deriv (fun τ ↦ ρ1 ‖x‖ τ) t * u1 ‖x‖ t +
              ρ1 ‖x‖ t * deriv (fun τ ↦ u1 ‖x‖ τ) t) *
              (CompressibleEuler.radialUnitDir x).ofLp i := by
          change fderiv ℝ (((fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ρ1 ‖q.1‖ q.2) *
              (fun q ↦ u1 ‖q.1‖ q.2)) *
              fun q ↦ (CompressibleEuler.radialUnitDir q.1).ofLp i) (x, t) (0, 1) = _
          rw [fderiv_mul (h1.mul h2) (radialUnitDir_coord_partials hx t i).1, add_apply, smul_apply,
            smul_apply, fderiv_mul h1 h2, add_apply, smul_apply, smul_apply, smul_eq_mul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, (radialTimeScalar_partials hx hρd).1,
            (radialTimeScalar_partials hx hud).1, (radialUnitDir_coord_partials hx t i).2.1]
          simp only [Pi.mul_apply]; ring
        have hvisc_sum : ∑ j : Fin 3, fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
              viscousRadialStress cVisc p.2 (ρ1 ‖p.1‖ p.2) (u1 ‖p.1‖ p.2)
                (u1r ‖p.1‖ p.2) p.1 i j) (x, t) (EuclideanSpace.single j 1, 0) =
            cVisc * t * (deriv (fun s ↦ ρ1 s t) ‖x‖ * deriv (fun s ↦ u1 s t) ‖x‖ +
              ρ1 ‖x‖ t * (deriv (fun s ↦ deriv (fun q ↦ u1 q t) s) ‖x‖ +
                2 / ‖x‖ * deriv (fun s ↦ u1 s t) ‖x‖ - 2 / ‖x‖ ^ 2 * u1 ‖x‖ t)) *
              (CompressibleEuler.radialUnitDir x).ofLp i := by
          by_cases hc0 : cVisc = 0
          · subst hc0; simp [viscousRadialStress_def]
          · have hμd0 := hasDerivAt_uncurry_fst hρd
            have hμd : HasDerivAt (fun s ↦ t * ρ1 s t) (t * deriv (fun s ↦ ρ1 s t) ‖x‖) ‖x‖ :=
              (hμd0.const_mul t).congr_deriv (by rw [hμd0.deriv])
            have hud0 := hasDerivAt_uncurry_fst hud
            have hud1 : HasDerivAt (fun s ↦ u1 s t) (u1r ‖x‖ t) ‖x‖ :=
              hud0.congr_deriv ((hu1r hc0 ‖x‖ hnr t hp.1).trans hud0.deriv).symm
            have hur_da : HasDerivAt (fun s ↦ u1r s t)
                (deriv (fun s ↦ deriv (fun q ↦ u1 q t) s) ‖x‖) ‖x‖ := by
              let U₁ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (Function.uncurry u1) q (1, 0)
              have hU₁ : ContDiffOn ℝ 1 U₁ (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
                (((hu1_c2 hc0).fderiv_of_isOpen hO (by norm_num)).clm_apply contDiffOn_const)
              have hU₁d := (hU₁.differentiableOn one_ne_zero (‖x‖, t)
                (hmemU (x, t) hp)).differentiableAt (hO.mem_nhds (hmemU (x, t) hp))
              have hds0 := (hU₁d.hasFDerivAt.comp ‖x‖ ((hasFDerivAt_id (𝕜 := ℝ) ‖x‖).prodMk
                (hasFDerivAt_const (𝕜 := ℝ) t ‖x‖))).hasDerivAt
              have hds : HasDerivAt (fun s ↦ U₁ (s, t))
                  (fderiv ℝ U₁ (‖x‖, t) (1, 0)) ‖x‖ :=
                (hds0.congr_of_eventuallyEq
                  (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
              have hev : (fun s ↦ u1r s t) =ᶠ[𝓝 ‖x‖] fun s ↦ U₁ (s, t) := by
                filter_upwards [isOpen_Ioi.mem_nhds hnr] with s hs
                have hsd := ((hu1_c2 hc0).differentiableOn (by norm_num) (s, t)
                  ⟨hs, hp.1⟩).differentiableAt (hO.mem_nhds ⟨hs, hp.1⟩)
                exact (hu1r hc0 s hs t hp.1).trans (hasDerivAt_uncurry_fst hsd).deriv
              have hev2 : (fun s ↦ deriv (fun q ↦ u1 q t) s) =ᶠ[𝓝 ‖x‖] fun s ↦ U₁ (s, t) := by
                filter_upwards [isOpen_Ioi.mem_nhds hnr] with s hs
                have hsd := ((hu1_c2 hc0).differentiableOn (by norm_num) (s, t)
                  ⟨hs, hp.1⟩).differentiableAt (hO.mem_nhds ⟨hs, hp.1⟩)
                exact (hasDerivAt_uncurry_fst hsd).deriv
              rw [hev2.deriv_eq]
              exact (hds.congr_of_eventuallyEq hev).congr_deriv hds.deriv.symm
            have hdiv := radialViscousStressDiv (cVisc := cVisc) (μ := fun s ↦ t * ρ1 s t)
              (u := fun s ↦ u1 s t) (ur := fun s ↦ u1r s t) hx hμd hud1 hur_da i
            have heq_f : ∀ j : Fin 3,
                fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
                  viscousRadialStress cVisc p.2 (ρ1 ‖p.1‖ p.2) (u1 ‖p.1‖ p.2)
                    (u1r ‖p.1‖ p.2) p.1 i j) (x, t) (EuclideanSpace.single j 1, 0) =
                fderiv ℝ (fun y ↦ viscousStressEntry cVisc (t * ρ1 ‖y‖ t) (fun s ↦ u1 s t) y
                  (u1r ‖y‖ t) i j) x (EuclideanSpace.single j 1) := fun j ↦ by
              have hcdj := ((hvisc_cd j).differentiableOn one_ne_zero (x, t) hp).differentiableAt
                (hU.mem_nhds hp)
              have hcomp := hcdj.hasFDerivAt.comp x
                ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))
              have hcongr : ((fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
                    viscousRadialStress cVisc p.2 (ρ1 ‖p.1‖ p.2) (u1 ‖p.1‖ p.2)
                      (u1r ‖p.1‖ p.2) p.1 i j) ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦ (id y, t)) =
                  fun y ↦ viscousStressEntry cVisc (t * ρ1 ‖y‖ t) (fun s ↦ u1 s t) y
                    (u1r ‖y‖ t) i j := by
                ext y; dsimp only [Function.comp_def, id_eq]
                rw [viscousRadialStress_def, viscousStressEntry_def]; ring
              rw [← hcongr, hcomp.fderiv]; simp
            simp_rw [heq_f, hdiv, hu1r hc0 ‖x‖ hnr t hp.1]
            ring
        have hMjd : ∀ j : Fin 3,
            fderiv ℝ (Mj j) (x, t) (EuclideanSpace.single j 1, 0) =
            fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ρ1 ‖p.1‖ p.2 * u1 ‖p.1‖ p.2 ^ 2 *
              (CompressibleEuler.radialUnitDir p.1).ofLp i *
              (CompressibleEuler.radialUnitDir p.1).ofLp j) (x, t) (EuclideanSpace.single j 1, 0) -
            fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
              viscousRadialStress cVisc p.2 (ρ1 ‖p.1‖ p.2) (u1 ‖p.1‖ p.2)
                (u1r ‖p.1‖ p.2) p.1 i j) (x, t) (EuclideanSpace.single j 1, 0) +
            (if i = j then A * deriv (fun s ↦ ρ1 s t) ‖x‖ *
              (CompressibleEuler.radialUnitDir x).ofLp j else 0) := fun j ↦ by
          let f₁ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦
            ρ1 ‖p.1‖ p.2 * u1 ‖p.1‖ p.2 ^ 2 * (CompressibleEuler.radialUnitDir p.1).ofLp i *
              (CompressibleEuler.radialUnitDir p.1).ofLp j
          let f₂ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦
            viscousRadialStress cVisc p.2 (ρ1 ‖p.1‖ p.2) (u1 ‖p.1‖ p.2)
              (u1r ‖p.1‖ p.2) p.1 i j
          let f₃ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦
            if i = j then A * ρ1 ‖p.1‖ p.2 else 0
          have ha1 : DifferentiableAt ℝ f₁ (x, t) :=
            ((((hρ_cd.mul (hu_cd.pow 2)).mul (hω_cd i)).mul (hω_cd j)).differentiableOn
              one_ne_zero (x, t) hp).differentiableAt (hU.mem_nhds hp)
          have ha2 : DifferentiableAt ℝ f₂ (x, t) :=
            ((hvisc_cd j).differentiableOn one_ne_zero (x, t) hp).differentiableAt (hU.mem_nhds hp)
          have ha3 : DifferentiableAt ℝ f₃ (x, t) := by
            by_cases hij : i = j
            · simpa [f₃, hij] using h1.const_mul A
            · simp [f₃, hij]
          have hMjeq : Mj j = f₁ - f₂ + f₃ := rfl
          rw [hMjeq, fderiv_add (ha1.sub ha2) ha3, fderiv_sub ha1 ha2, add_apply, sub_apply]
          congr 1
          by_cases hij : i = j
          · simp only [f₃, hij, ↓reduceIte]
            rw [fderiv_const_mul h1, smul_apply, smul_eq_mul,
              (radialTimeScalar_partials hx hρd).2 j]
            ring
          · simp [f₃, hij]
        have hconv_sum : ∑ j : Fin 3, fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
              ρ1 ‖p.1‖ p.2 * u1 ‖p.1‖ p.2 ^ 2 *
                (CompressibleEuler.radialUnitDir p.1).ofLp i *
                (CompressibleEuler.radialUnitDir p.1).ofLp j) (x, t)
                (EuclideanSpace.single j 1, 0) =
            (deriv (fun s ↦ ρ1 s t) ‖x‖ * u1 ‖x‖ t ^ 2 +
              2 * ρ1 ‖x‖ t * u1 ‖x‖ t * deriv (fun s ↦ u1 s t) ‖x‖ +
              2 / ‖x‖ * (ρ1 ‖x‖ t * u1 ‖x‖ t ^ 2)) *
              (CompressibleEuler.radialUnitDir x).ofLp i := by
          have hterm : ∀ j : Fin 3,
              fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
                ρ1 ‖p.1‖ p.2 * u1 ‖p.1‖ p.2 ^ 2 *
                  (CompressibleEuler.radialUnitDir p.1).ofLp i *
                  (CompressibleEuler.radialUnitDir p.1).ofLp j) (x, t)
                  (EuclideanSpace.single j 1, 0) =
              (deriv (fun s ↦ ρ1 s t) ‖x‖ * u1 ‖x‖ t ^ 2 +
                2 * ρ1 ‖x‖ t * u1 ‖x‖ t * deriv (fun s ↦ u1 s t) ‖x‖) *
                (CompressibleEuler.radialUnitDir x).ofLp i *
                ((CompressibleEuler.radialUnitDir x).ofLp j) ^ 2 +
              ρ1 ‖x‖ t * u1 ‖x‖ t ^ 2 *
                ((((if i = j then (1 : ℝ) else 0) -
                  (CompressibleEuler.radialUnitDir x).ofLp i *
                    (CompressibleEuler.radialUnitDir x).ofLp j) *
                    (CompressibleEuler.radialUnitDir x).ofLp j +
                  (CompressibleEuler.radialUnitDir x).ofLp i *
                    (1 - ((CompressibleEuler.radialUnitDir x).ofLp j) ^ 2)) / ‖x‖) := fun j ↦ by
            have hu2 := h2.pow 2
            have hωi := (radialUnitDir_coord_partials hx t i).1
            have hωj := (radialUnitDir_coord_partials hx t j).1
            change fderiv ℝ (((((fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ρ1 ‖q.1‖ q.2) *
                ((fun q ↦ u1 ‖q.1‖ q.2) ^ 2)) *
                (fun q ↦ (CompressibleEuler.radialUnitDir q.1).ofLp i)) *
                fun q ↦ (CompressibleEuler.radialUnitDir q.1).ofLp j)) (x, t) _ = _
            rw [fderiv_mul ((h1.mul hu2).mul hωi) hωj, add_apply, smul_apply, smul_apply,
              fderiv_mul (h1.mul hu2) hωi, add_apply, smul_apply, smul_apply,
              fderiv_mul h1 hu2, add_apply, smul_apply, smul_apply,
              fderiv_pow 2 h2, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
              smul_eq_mul, smul_eq_mul, smul_eq_mul,
              (radialTimeScalar_partials hx hρd).2 j, (radialTimeScalar_partials hx hud).2 j,
              (radialUnitDir_coord_partials hx t i).2.2 j,
              (radialUnitDir_coord_partials hx t j).2.2 j]
            simp only [↓reduceIte, Pi.mul_apply, Pi.pow_apply]; ring
          have hωsq := CompressibleEuler.sum_sq_radialUnitDir hx
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hωsq, mul_one,
            ← Finset.sum_div]
          have hs1 : (∑ j : Fin 3, ((if i = j then (1 : ℝ) else 0) -
              (CompressibleEuler.radialUnitDir x).ofLp i *
                (CompressibleEuler.radialUnitDir x).ofLp j) *
              (CompressibleEuler.radialUnitDir x).ofLp j) = 0 := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq]
            simp only [Finset.mem_univ, ↓reduceIte]
            simp_rw [mul_assoc, ← Finset.mul_sum]
            rw [show ∑ j : Fin 3, (CompressibleEuler.radialUnitDir x).ofLp j *
              (CompressibleEuler.radialUnitDir x).ofLp j = 1 by simpa [sq] using hωsq]
            ring
          have hs2 : (∑ j : Fin 3, (CompressibleEuler.radialUnitDir x).ofLp i *
              (1 - ((CompressibleEuler.radialUnitDir x).ofLp j) ^ 2)) =
              2 * (CompressibleEuler.radialUnitDir x).ofLp i := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hωsq]; ring
          have hs12 : (∑ j : Fin 3, (((if i = j then (1 : ℝ) else 0) -
              (CompressibleEuler.radialUnitDir x).ofLp i *
                (CompressibleEuler.radialUnitDir x).ofLp j) *
                (CompressibleEuler.radialUnitDir x).ofLp j +
              (CompressibleEuler.radialUnitDir x).ofLp i *
                (1 - ((CompressibleEuler.radialUnitDir x).ofLp j) ^ 2))) =
              2 * (CompressibleEuler.radialUnitDir x).ofLp i := by
            rw [Finset.sum_add_distrib, hs1, hs2, zero_add]
          rw [hs12]; ring
        have hP_sum : (∑ j : Fin 3, if i = j then A * deriv (fun s ↦ ρ1 s t) ‖x‖ *
            (CompressibleEuler.radialUnitDir x).ofLp j else 0) =
            A * deriv (fun s ↦ ρ1 s t) ‖x‖ * (CompressibleEuler.radialUnitDir x).ofLp i := by
          simp
        rw [hM0d]
        simp_rw [hMjd, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [hconv_sum, hvisc_sum, hP_sum]
        have hmom_pt := hmom ‖x‖ hnr t hp.1
        rw [CompressibleEuler.radialConservativeMomentumResidual_def] at hmom_pt
        have hdiff : (deriv (fun τ ↦ ρ1 ‖x‖ τ) t * u1 ‖x‖ t +
            ρ1 ‖x‖ t * deriv (fun τ ↦ u1 ‖x‖ τ) t) *
            (CompressibleEuler.radialUnitDir x).ofLp i +
            ((deriv (fun s ↦ ρ1 s t) ‖x‖ * u1 ‖x‖ t ^ 2 +
              2 * ρ1 ‖x‖ t * u1 ‖x‖ t * deriv (fun s ↦ u1 s t) ‖x‖ +
              2 / ‖x‖ * (ρ1 ‖x‖ t * u1 ‖x‖ t ^ 2)) *
              (CompressibleEuler.radialUnitDir x).ofLp i -
            cVisc * t * (deriv (fun s ↦ ρ1 s t) ‖x‖ * deriv (fun s ↦ u1 s t) ‖x‖ +
              ρ1 ‖x‖ t * (deriv (fun s ↦ deriv (fun q ↦ u1 q t) s) ‖x‖ +
                2 / ‖x‖ * deriv (fun s ↦ u1 s t) ‖x‖ - 2 / ‖x‖ ^ 2 * u1 ‖x‖ t)) *
              (CompressibleEuler.radialUnitDir x).ofLp i +
            A * deriv (fun s ↦ ρ1 s t) ‖x‖ * (CompressibleEuler.radialUnitDir x).ofLp i) =
            (CompressibleEuler.radialUnitDir x).ofLp i *
              ((deriv (fun τ ↦ ρ1 ‖x‖ τ) t * u1 ‖x‖ t +
                ρ1 ‖x‖ t * deriv (fun τ ↦ u1 ‖x‖ τ) t) +
                (deriv (fun s ↦ ρ1 s t) ‖x‖ * u1 ‖x‖ t ^ 2 +
                  2 * ρ1 ‖x‖ t * u1 ‖x‖ t * deriv (fun s ↦ u1 s t) ‖x‖) +
                2 / ‖x‖ * (ρ1 ‖x‖ t * u1 ‖x‖ t ^ 2) + A * deriv (fun s ↦ ρ1 s t) ‖x‖ -
                cVisc * t * (deriv (fun s ↦ ρ1 s t) ‖x‖ * deriv (fun s ↦ u1 s t) ‖x‖ +
                  ρ1 ‖x‖ t * (deriv (fun s ↦ deriv (fun q ↦ u1 q t) s) ‖x‖ +
                    2 / ‖x‖ * deriv (fun s ↦ u1 s t) ‖x‖ - 2 / ‖x‖ ^ 2 * u1 ‖x‖ t))) := by ring
        rw [hdiff, hmom_pt]; ring)
      (fun η hη p hp ↦ by
        rcases p with ⟨x, t⟩
        have hx := hneU (x, t) hp
        dsimp only at hx
        have hep := extCutoff_partials (eps := eps) hη hx t
        have hωsq := CompressibleEuler.sum_sq_radialUnitDir hx
        dsimp only
        have h_visc_flux : ∑ j : Fin 3, viscousRadialStress cVisc t (ρ1 ‖x‖ t) (u1 ‖x‖ t)
            (u1r ‖x‖ t) x i j * (CompressibleEuler.radialUnitDir x).ofLp j =
            cVisc * t * ρ1 ‖x‖ t * u1r ‖x‖ t * (CompressibleEuler.radialUnitDir x).ofLp i := by
          let ω : Fin 3 → ℝ := fun k ↦ (CompressibleEuler.radialUnitDir x).ofLp k
          have hterm : ∀ j : Fin 3,
              viscousRadialStress cVisc t (ρ1 ‖x‖ t) (u1 ‖x‖ t) (u1r ‖x‖ t) x i j * ω j =
                cVisc * t * ρ1 ‖x‖ t * (u1r ‖x‖ t * ω i * (ω j) ^ 2 +
                  (u1 ‖x‖ t / ‖x‖) * (if i = j then ω j else 0) -
                  (u1 ‖x‖ t / ‖x‖) * ω i * (ω j) ^ 2) := fun j ↦ by
            rw [viscousRadialStress_def]
            dsimp only [ω]
            split_ifs <;> ring
          change ∑ j : Fin 3,
              viscousRadialStress cVisc t (ρ1 ‖x‖ t) (u1 ‖x‖ t) (u1r ‖x‖ t) x i j * ω j =
            cVisc * t * ρ1 ‖x‖ t * u1r ‖x‖ t * ω i
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            mul_assoc, ← Finset.mul_sum]
          have hsq : ∑ j : Fin 3, (ω j) ^ 2 = 1 := hωsq
          have hite : ∑ j : Fin 3, (if i = j then ω j else 0) = ω i := by simp
          rw [hsq, hite]
          ring
        simp only [M₀, Mj, hep.1, hep.2, pow_one]
        simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have ht1 : ∑ j : Fin 3, ρ1 ‖x‖ t * u1 ‖x‖ t ^ 2 *
            (CompressibleEuler.radialUnitDir x).ofLp i *
            (CompressibleEuler.radialUnitDir x).ofLp j *
            (η⁻¹ * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η) *
              (CompressibleEuler.radialUnitDir x).ofLp j) =
            η⁻¹ * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η) *
              (ρ1 ‖x‖ t * u1 ‖x‖ t ^ 2) * (CompressibleEuler.radialUnitDir x).ofLp i := by
          have : ∑ j : Fin 3, ((CompressibleEuler.radialUnitDir x).ofLp j) ^ 2 = 1 := hωsq
          calc _ = η⁻¹ * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η) *
              (ρ1 ‖x‖ t * u1 ‖x‖ t ^ 2) * (CompressibleEuler.radialUnitDir x).ofLp i *
              ∑ j : Fin 3, ((CompressibleEuler.radialUnitDir x).ofLp j) ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = _ := by rw [this, mul_one]
        have ht2 : ∑ j : Fin 3, viscousRadialStress cVisc t (ρ1 ‖x‖ t) (u1 ‖x‖ t) (u1r ‖x‖ t)
            x i j * (η⁻¹ * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η) *
              (CompressibleEuler.radialUnitDir x).ofLp j) =
            η⁻¹ * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η) *
              (cVisc * t * ρ1 ‖x‖ t * u1r ‖x‖ t) * (CompressibleEuler.radialUnitDir x).ofLp i := by
          calc _ = η⁻¹ * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η) *
              ∑ j : Fin 3, viscousRadialStress cVisc t (ρ1 ‖x‖ t) (u1 ‖x‖ t) (u1r ‖x‖ t) x i j *
                (CompressibleEuler.radialUnitDir x).ofLp j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = _ := by rw [h_visc_flux]; ring
        have ht3 : ∑ j : Fin 3, (if i = j then A * ρ1 ‖x‖ t else 0) *
            (η⁻¹ * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η) *
              (CompressibleEuler.radialUnitDir x).ofLp j) =
            η⁻¹ * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η) *
              (A * ρ1 ‖x‖ t) * (CompressibleEuler.radialUnitDir x).ofLp i := by
          simp [mul_assoc, mul_comm, mul_left_comm]
        rw [ht1, ht2, ht3]
        ring)
    simp only [F, pow_one] at hlim ⊢
    simp_rw [integral_neg] at hlim
    exact hlim

/-- Specialization of `integral_exterior_ball_divergence` directly to any `IsRadialNSPSolOn`
solution on `{ (r, t) | 0 < r ∧ 0 < t }` with canonical Newtonian gravity `radialGravityForce ρ1`.
-/
theorem integral_exterior_ball_divergence_of_radNSP {cVisc A eps : ℝ} (heps : 0 < eps)
    {ρ1 u1 u1r : ℝ → ℝ → ℝ}
    (hsol : IsRadialNSPSolOn A cVisc ρ1 u1 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1_c2 : cVisc ≠ 0 → ContDiffOn ℝ 2 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1r : cVisc ≠ 0 → ∀ r > 0, ∀ t > 0, u1r r t = deriv (fun s ↦ u1 s t) r)
    (hf1 : ContinuousOn (Function.uncurry (radialGravityForce ρ1)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (φ : 𝓓(spacetimeDomain, ℝ)) {R₀ a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hsupp : (tsupport φ : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) ⊆ closedBall 0 R₀ ×ˢ Set.Ioo a b) :
    (-(∫ t in Set.Ioi (0 : ℝ), ∫ x in {x : EuclideanSpace ℝ (Fin 3) | eps * t ≤ ‖x‖},
        (ρ1 ‖x‖ t * fderiv ℝ φ (x, t) (0, 1) +
          ρ1 ‖x‖ t * fderiv ℝ φ (x, t) (u1 ‖x‖ t • CompressibleEuler.radialUnitDir x, 0))) =
      ∫ t in a..b, (eps * t) ^ 2 * (-(eps * ρ1 (eps * t) t) + ρ1 (eps * t) t * u1 (eps * t) t) *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere) ∧
    (∀ i : Fin 3,
      -(∫ t in Set.Ioi (0 : ℝ), ∫ x in {x : EuclideanSpace ℝ (Fin 3) | eps * t ≤ ‖x‖},
          (ρ1 ‖x‖ t * (u1 ‖x‖ t * (CompressibleEuler.radialUnitDir x).ofLp i) *
              fderiv ℝ φ (x, t) (0, 1) +
            ρ1 ‖x‖ t * (u1 ‖x‖ t * (CompressibleEuler.radialUnitDir x).ofLp i) *
              fderiv ℝ φ (x, t) (u1 ‖x‖ t • CompressibleEuler.radialUnitDir x, 0) -
            (∑ j : Fin 3,
              (viscousRadialStress cVisc t (ρ1 ‖x‖ t) (u1 ‖x‖ t) (u1r ‖x‖ t) x i j -
                (if i = j then A * ρ1 ‖x‖ t else 0)) *
                fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0)) +
            ρ1 ‖x‖ t * (radialGravityForce ρ1 ‖x‖ t *
              (CompressibleEuler.radialUnitDir x).ofLp i) * φ (x, t))) =
        ∫ t in a..b, (eps * t) ^ 2 *
          (-eps * (ρ1 (eps * t) t * u1 (eps * t) t) + ρ1 (eps * t) t * u1 (eps * t) t ^ 2 -
            cVisc * t * ρ1 (eps * t) t * u1r (eps * t) t + A * ρ1 (eps * t) t) *
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            (θ : EuclideanSpace ℝ (Fin 3)).ofLp i *
              φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere) := by
  obtain ⟨hmass, hmom⟩ := isRadialMassSol_and_momentumSol_of_isRadialNSPSolOn hsol
  exact integral_exterior_ball_divergence heps hρ1 hu1 hu1_c2 hu1r hf1 hmass hmom φ ha hab hsupp

end ExteriorDivergence

end

end

end Papers.arxiv_2508_12492

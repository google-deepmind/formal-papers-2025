module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Övgün, Mohsen Fathi, "Shedding Light on
   Gravity: Black Hole Shadows and Lensing Signatures in Lorentz Gauge Theory", arXiv:2504.04331
   (v2), https://arxiv.org/abs/2504.04331, DOI: https://doi.org/10.1016/j.nuclphysb.2025.117063.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04331.CurvatureAndHorizon
public import Papers.arxiv_2504_04331.Defs
public import Papers.arxiv_2504_04331.WeakLensing
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 5: Black Hole Shadow, Photon Sphere, and 4D Kretschmann Distinction

Formalization of Section 5 (`eq:Lag`–`eq:rshcomplete2`, `eq:rshcomplete1`) and the 4D
Kretschmann radial distinction (`main.tex:309`) of Övgün and Fathi (`arXiv:2504.04331`)
using standard Lean axioms:

- `equatorialLagrangian`, `shadowPotentialSq`: equatorial Lagrangian, null-condition link to
  `lgtMetric4D`, impact-parameter identity, and general/LGT radial photon equations.
- `lgtShadowH2`, `lgtEffectivePotential`: photon-sphere condition `r = r_ph = 3 A₀² M`, critical
  impact square `(lgtCriticalImpact)^2`, and instability (`h²''(r_ph) = 18 A₀² > 0`,
  `V_eff'(r_ph) = 0`, `V_eff''(r_ph) < 0`).
- `lgtShadowRadius`, `lgtShadowAngularDiameter`: shadow radius `r_sh = 3 √3 |A₀| A₀² M`,
  monotonicity and Schwarzschild comparison, static-observer relation and `r_O → ∞` discrepancy
  at `A₀ ≠ 1`, and EHT angular-diameter inversion.
- `lgtKretschmannRadial`: 4D Kretschmann invariant radial profile, coincidence with Schwarzschild
  for `A₀² = 1` (including `A₀ = -1`), and non-coincidence for all `A₀² ≠ 1` and all `M'`.
- `shadow_nonvacuity_witness`: explicit joint witness at `A₀ = 2, m_S = 8 π, m_P = 1`.
-/

public section

open Filter Manifold Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2504_04331

section EquatorialNullOrbits

/-- Equatorial geodesic Lagrangian `ℒ = (-A t'² + B r'² + C φ'²) / 2` from Eq. `(42)`. -/
def equatorialLagrangian (A B C t' r' φ' : ℝ) : ℝ :=
  (-(A * t' ^ 2) + B * r' ^ 2 + C * φ' ^ 2) / 2

theorem equatorialLagrangian_def (A B C t' r' φ' : ℝ) :
    equatorialLagrangian A B C t' r' φ' =
      (-(A * t' ^ 2) + B * r' ^ 2 + C * φ' ^ 2) / 2 := by rfl

@[simp]
theorem equatorialLagrangian_apply (A B C t' r' φ' : ℝ) :
    equatorialLagrangian A B C t' r' φ' =
      (-(A * t' ^ 2) + B * r' ^ 2 + C * φ' ^ 2) / 2 := by rfl

theorem two_mul_equatorialLagrangian (A B C t' r' φ' : ℝ) :
    2 * equatorialLagrangian A B C t' r' φ' = -(A * t' ^ 2) + B * r' ^ 2 + C * φ' ^ 2 := by
  rw [equatorialLagrangian_def]
  ring

/-- Potential ratio `h(r)² = C(r) / A(r)` from Eq. `(47)`. -/
def shadowPotentialSq (A C : ℝ → ℝ) (r : ℝ) : ℝ :=
  C r / A r

theorem shadowPotentialSq_def (A C : ℝ → ℝ) :
    shadowPotentialSq A C = fun r ↦ C r / A r := by rfl

@[simp]
theorem shadowPotentialSq_apply (A C : ℝ → ℝ) (r : ℝ) :
    shadowPotentialSq A C r = C r / A r := by rfl

private lemma coord_curveVelocity_eq_deriv_of_mdiff {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))} {γ : ℝ → U} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t) (i : Fin n) :
    openTangentEquiv (γ t) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t) i =
      deriv (fun τ : ℝ ↦ (γ τ).1 i) t := by
  have hcomp :
      curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Subtype.val ∘ γ) Set.univ t =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          Subtype.val (γ t)
          (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ Set.univ t) :=
    curveVelocityWithin_map (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
      uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt
  rw [curveVelocityWithin_univ, curveVelocityWithin_univ, curveVelocity_eq_deriv,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hcomp
  have hov : openTangentEquiv (γ t) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t) =
      deriv (fun τ : ℝ ↦ (γ τ).1) t := by
    rw [openTangentEquiv_apply, NormedSpace.fromTangentSpace_apply, ← hcomp]
    rfl
  rw [hov]
  have hd : DifferentiableAt ℝ (fun τ : ℝ ↦ (γ τ).1) t :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((contMDiff_subtype_val.mdifferentiableAt one_ne_zero).comp t hγ)
  have hproj : HasDerivAt (fun τ : ℝ ↦ coordProj n i (γ τ).1)
      (coordProj n i (deriv (fun τ ↦ (γ τ).1) t)) t :=
    (coordProj n i).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  simpa only [coordProj_apply] using hproj.deriv.symm

/-- Along an equatorial curve in `lgtDomain4D`, the metric norm-square of the velocity equals
twice `equatorialLagrangian` with `A = f(r), B = f(r)⁻¹, C = r²`. -/
theorem lgtMetric4D_curveVelocity_eq_equatorialLagrangian {A₀ mS mP : ℝ}
    {γ : ℝ → lgtDomain4D A₀ mS mP} {s : Set ℝ} (hs : IsOpen s)
    (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ s)
    (heq : ∀ τ ∈ s, (γ τ).1 2 = Real.pi / 2) {t : ℝ} (ht : t ∈ s) :
    lgtMetric4D A₀ mS mP (γ t)
        (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ t)
        (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ t) =
      2 * equatorialLagrangian (lgtLapse A₀ mS mP ((γ t).1 1))
        (lgtLapse A₀ mS mP ((γ t).1 1))⁻¹ (((γ t).1 1) ^ 2)
        (deriv (fun τ : ℝ ↦ (γ τ).1 0) t)
        (deriv (fun τ : ℝ ↦ (γ τ).1 1) t)
        (deriv (fun τ : ℝ ↦ (γ τ).1 3) t) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ t :=
    hγ.mdifferentiableAt (hs.mem_nhds ht)
  have hθ : deriv (fun τ : ℝ ↦ (γ τ).1 2) t = 0 := by
    have hev : (fun τ : ℝ ↦ (γ τ).1 2) =ᶠ[nhds t] fun _ ↦ Real.pi / 2 := by
      filter_upwards [hs.mem_nhds ht] with τ hτ
      exact heq τ hτ
    rw [hev.deriv_eq, deriv_const]
  rw [lgtMetric4D_def, diagMetric_apply, Fin.sum_univ_four]
  rw [coord_curveVelocity_eq_deriv_of_mdiff hmd 0,
    coord_curveVelocity_eq_deriv_of_mdiff hmd 1,
    coord_curveVelocity_eq_deriv_of_mdiff hmd 2,
    coord_curveVelocity_eq_deriv_of_mdiff hmd 3]
  simp only [Fin.isValue, lgtDiag4D_zero, lgtDiag4D_one, lgtDiag4D_two, lgtDiag4D_three,
    heq t ht, Real.sin_pi_div_two, one_pow, mul_one, hθ, mul_zero, add_zero,
    two_mul_equatorialLagrangian]
  ring

/-- Null condition `g(γ', γ') = 0` on an equatorial curve in `lgtDomain4D` is equivalent to
vanishing of `equatorialLagrangian`. -/
theorem lgtMetric4D_isNull_iff_equatorialLagrangian {A₀ mS mP : ℝ}
    {γ : ℝ → lgtDomain4D A₀ mS mP} {s : Set ℝ} (hs : IsOpen s)
    (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ s)
    (heq : ∀ τ ∈ s, (γ τ).1 2 = Real.pi / 2) {t : ℝ} (ht : t ∈ s) :
    lgtMetric4D A₀ mS mP (γ t)
        (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ t)
        (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ t) = 0 ↔
      equatorialLagrangian (lgtLapse A₀ mS mP ((γ t).1 1))
        (lgtLapse A₀ mS mP ((γ t).1 1))⁻¹ (((γ t).1 1) ^ 2)
        (deriv (fun τ : ℝ ↦ (γ τ).1 0) t)
        (deriv (fun τ : ℝ ↦ (γ τ).1 1) t)
        (deriv (fun τ : ℝ ↦ (γ τ).1 3) t) = 0 := by
  rw [lgtMetric4D_curveVelocity_eq_equatorialLagrangian hs hγ heq ht, mul_eq_zero,
    or_iff_right two_ne_zero]

/-- Impact parameter identity `b = L / E = (r² / f(r)) (φ' / t')` from Eq. `(45)` along a
curve in `lgtDomain4D`. -/
theorem equatorial_impactParameter_eq {A₀ mS mP : ℝ}
    (γ : ℝ → lgtDomain4D A₀ mS mP) (t : ℝ)
    (ht' : deriv (fun τ : ℝ ↦ (γ τ).1 0) t ≠ 0) :
    angMomAlong γ t / energyAlong A₀ mS mP γ t =
      (((γ t).1 1) ^ 2 / lgtLapse A₀ mS mP ((γ t).1 1)) *
        (deriv (fun τ : ℝ ↦ (γ τ).1 3) t / deriv (fun τ : ℝ ↦ (γ τ).1 0) t) := by
  have hf : lgtLapse A₀ mS mP ((γ t).1 1) ≠ 0 :=
    ((mem_lgtDomain4D_iff A₀ mS mP (γ t).1).mp (γ t).2).2.1
  rw [angMomAlong_def, energyAlong_def]
  field_simp [hf, ht']

/-- General equatorial null radial equation `(dr / dφ)² = (C / B) * ((C / A) / b² - 1)` from
Eqs. `(46)–(47)`. -/
theorem general_equatorial_radial_eq {A B C E L b t' r' φ' dr_dphi : ℝ}
    (hB : B ≠ 0) (hE_ne : E ≠ 0) (hL_ne : L ≠ 0)
    (hE : E = A * t') (hL : L = C * φ') (hb : b = L / E)
    (hnull : -(A * t' ^ 2) + B * r' ^ 2 + C * φ' ^ 2 = 0)
    (hr' : r' = dr_dphi * φ') :
    dr_dphi ^ 2 = (C / B) * ((C / A) / b ^ 2 - 1) := by
  have hA : A ≠ 0 := left_ne_zero_of_mul (hE.symm ▸ hE_ne)
  have hC : C ≠ 0 := left_ne_zero_of_mul (hL.symm ▸ hL_ne)
  have hφ' : φ' ≠ 0 := right_ne_zero_of_mul (hL.symm ▸ hL_ne)
  have hb_ne : b ≠ 0 := hb ▸ div_ne_zero hL_ne hE_ne
  subst hb hr' hE hL
  field_simp [hA, hB, hC, hφ', hb_ne] at hnull ⊢
  linear_combination hnull

/-- Specialization of Eq. `(46)` to an equatorial null geodesic of `lgtMetric4D`
reparametrized by `φ` via `Λ`. -/
theorem lgtMetric4D_equatorial_radial_eq {A₀ mS mP E L : ℝ}
    (hL : L ≠ 0) {γ : ℝ → lgtDomain4D A₀ mS mP} {s J : Set ℝ} {Λ : ℝ → ℝ}
    (hs : IsOpen s) (hJ : IsOpen J)
    (hγ : (lgtMetric4D A₀ mS mP).IsPseudoGeodesicCurveOn γ s)
    (heq : ∀ τ ∈ s, (γ τ).1 2 = Real.pi / 2)
    (hEL : ∀ τ ∈ s, energyAlong A₀ mS mP γ τ = E ∧ angMomAlong γ τ = L)
    (hnull : ∀ τ ∈ s, lgtMetric4D A₀ mS mP (γ τ)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ τ)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ τ) = 0)
    (hmaps : MapsTo Λ J s) (hinv : ∀ φ ∈ J, (γ (Λ φ)).1 3 = φ)
    (hΛ : ContDiffOn ℝ 1 Λ J) {φ : ℝ} (hφ : φ ∈ J) :
    let b : ℝ := L / E
    let r : ℝ := (γ (Λ φ)).1 1
    (deriv (fun ψ ↦ (γ (Λ ψ)).1 1) φ) ^ 2 =
      r ^ 2 * lgtLapse A₀ mS mP r * ((r ^ 2 / lgtLapse A₀ mS mP r) / b ^ 2 - 1) := by
  dsimp only
  set r : ℝ := (γ (Λ φ)).1 1
  have hΛ_mem : Λ φ ∈ s := hmaps hφ
  obtain ⟨hr_pos, hf_ne, _⟩ := (mem_lgtDomain4D_iff A₀ mS mP (γ (Λ φ)).1).mp (γ (Λ φ)).2
  have hΛ_diff : DifferentiableAt ℝ Λ φ :=
    (hΛ.contDiffAt (hJ.mem_nhds hφ)).differentiableAt one_ne_zero
  have hr_cd : ContDiffAt ℝ 2 (fun τ : ℝ ↦ (γ τ).1 1) (Λ φ) := by
    have hγc : ContDiffAt ℝ 2 (fun τ : ℝ ↦ (γ τ).1) (Λ φ) :=
      contMDiffAt_iff_contDiffAt.mp
        (contMDiff_subtype_val.contMDiffAt.comp (Λ φ)
          (hγ.contMDiffOn.contMDiffAt (hs.mem_nhds hΛ_mem)))
    simpa only [Function.comp_def, coordProj_apply] using
      (coordProj 4 1).contDiff.contDiffAt.comp (Λ φ) hγc
  have hφ_cd : ContDiffAt ℝ 2 (fun τ : ℝ ↦ (γ τ).1 3) (Λ φ) := by
    have hγc : ContDiffAt ℝ 2 (fun τ : ℝ ↦ (γ τ).1) (Λ φ) :=
      contMDiffAt_iff_contDiffAt.mp
        (contMDiff_subtype_val.contMDiffAt.comp (Λ φ)
          (hγ.contMDiffOn.contMDiffAt (hs.mem_nhds hΛ_mem)))
    simpa only [Function.comp_def, coordProj_apply] using
      (coordProj 4 3).contDiff.contDiffAt.comp (Λ φ) hγc
  have hφ_comp : HasDerivAt (fun ψ ↦ (γ (Λ ψ)).1 3) 1 φ := by
    refine (hasDerivAt_id φ).congr_of_eventuallyEq ?_
    filter_upwards [hJ.mem_nhds hφ] with ψ hψ
    exact hinv ψ hψ
  have hchain_φ : deriv (fun τ ↦ (γ τ).1 3) (Λ φ) * deriv Λ φ = 1 :=
    ((hφ_cd.differentiableAt (by norm_num)).hasDerivAt.comp φ hΛ_diff.hasDerivAt).unique
      hφ_comp
  have hL_val : angMomAlong γ (Λ φ) = L := (hEL (Λ φ) hΛ_mem).2
  rw [angMomAlong_def] at hL_val
  have hΛ' : deriv Λ φ = r ^ 2 / L := by
    have h1 : r ^ 2 * (deriv (fun τ ↦ (γ τ).1 3) (Λ φ) * deriv Λ φ) = L * deriv Λ φ := by
      linear_combination (deriv Λ φ) * hL_val
    rw [hchain_φ, mul_one] at h1
    exact eq_div_of_mul_eq hL (by linear_combination -h1)
  have hdr_dphi : deriv (fun ψ ↦ (γ (Λ ψ)).1 1) φ =
      deriv (fun τ ↦ (γ τ).1 1) (Λ φ) * (r ^ 2 / L) := by
    have hcomp := (hr_cd.differentiableAt (by norm_num)).hasDerivAt.comp φ hΛ_diff.hasDerivAt
    rw [show (fun ψ ↦ (γ (Λ ψ)).1 1) = (fun τ ↦ (γ τ).1 1) ∘ Λ from rfl, hcomp.deriv, hΛ']
  have hrad := radial_null_geodesic_eq hs hγ heq hΛ_mem (hnull (Λ φ) hΛ_mem)
  rw [(hEL (Λ φ) hΛ_mem).1, (hEL (Λ φ) hΛ_mem).2] at hrad
  rw [hdr_dphi]
  change (deriv (fun τ ↦ (γ τ).1 1) (Λ φ) * (r ^ 2 / L)) ^ 2 =
    r ^ 2 * lgtLapse A₀ mS mP r * ((r ^ 2 / lgtLapse A₀ mS mP r) / (L / E) ^ 2 - 1)
  have hf_ne' : lgtLapse A₀ mS mP r ≠ 0 := hf_ne
  have hr_ne : r ≠ 0 := hr_pos.ne'
  rw [mul_pow, hrad]
  field_simp [hL, hf_ne', hr_ne]
  ring

end EquatorialNullOrbits

section PhotonSphereAndInstability

/-- General quotient-rule derivative of `shadowPotentialSq A C r = C r / A r`. -/
theorem shadowPotentialSq_hasDerivAt {A C : ℝ → ℝ} {r A' C' : ℝ}
    (hA : HasDerivAt A A' r) (hC : HasDerivAt C C' r) (hAr : A r ≠ 0) :
    HasDerivAt (shadowPotentialSq A C) ((C' * A r - C r * A') / (A r) ^ 2) r := by
  have hfun : shadowPotentialSq A C = fun x ↦ C x / A x := shadowPotentialSq_def A C
  rw [hfun]
  exact hC.div hA hAr

/-- General photon-sphere condition from Eq. `(48)`:
`(C / A)'(r) = 0 ↔ C'(r) A(r) - C(r) A'(r) = 0`. -/
theorem deriv_shadowPotentialSq_eq_zero_iff {A C : ℝ → ℝ} {r : ℝ}
    (hA : DifferentiableAt ℝ A r) (hC : DifferentiableAt ℝ C r) (hAr : A r ≠ 0) :
    deriv (shadowPotentialSq A C) r = 0 ↔ deriv C r * A r - C r * deriv A r = 0 := by
  rw [(shadowPotentialSq_hasDerivAt hA.hasDerivAt hC.hasDerivAt hAr).deriv,
    div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hAr)]

/-- LGT photon-sphere potential function `h(r)² = r² / f(r)` from Eq. `(47)`. -/
def lgtShadowH2 (A₀ mS mP r : ℝ) : ℝ :=
  r ^ 2 / lgtLapse A₀ mS mP r

theorem lgtShadowH2_def (A₀ mS mP : ℝ) :
    lgtShadowH2 A₀ mS mP = fun r ↦ r ^ 2 / lgtLapse A₀ mS mP r := by rfl

@[simp]
theorem lgtShadowH2_apply (A₀ mS mP r : ℝ) :
    lgtShadowH2 A₀ mS mP r = r ^ 2 / lgtLapse A₀ mS mP r := by rfl

theorem lgtShadowH2_eq_shadowPotentialSq (A₀ mS mP : ℝ) :
    lgtShadowH2 A₀ mS mP = shadowPotentialSq (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) := by
  rfl

/-- First derivative of `lgtShadowH2 A₀ mS mP`:
`d/dr (r² / f(r)) = (2 / A₀²) (r - r_ph) / f(r)²`. -/
theorem lgtShadowH2_hasDerivAt {A₀ mS mP r : ℝ} (hA : A₀ ≠ 0) (hr : r ≠ 0)
    (hf : lgtLapse A₀ mS mP r ≠ 0) :
    HasDerivAt (lgtShadowH2 A₀ mS mP)
      ((2 / A₀ ^ 2 * (r - lgtPhotonRadius A₀ mS mP)) / (lgtLapse A₀ mS mP r) ^ 2) r := by
  have h1 : HasDerivAt (lgtShadowH2 A₀ mS mP)
      ((2 * r ^ (2 - 1) * lgtLapse A₀ mS mP r -
        r ^ 2 * (mS / (4 * Real.pi * mP ^ 2 * r ^ 2))) /
        (lgtLapse A₀ mS mP r) ^ 2) r := by
    rw [lgtShadowH2_eq_shadowPotentialSq]
    exact shadowPotentialSq_hasDerivAt (lgtLapse_hasDerivAt A₀ mS mP hr)
      (hasDerivAt_pow 2 r) hf
  refine h1.congr_deriv ?_
  rw [lgtLapse_def, lgtPhotonRadius_def]
  by_cases hmP : mP = 0
  · subst hmP
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      div_zero, sub_zero, Nat.add_one_sub_one, pow_one]
    field_simp [hA]
    ring
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hA, hmP, hr, hf]
    ring

/-- Photon-sphere characterization Eq. `(48)` specialized to LGT:
`(h(r)²)' = 0 ↔ r = r_ph = 3 A₀² m_S / (8 π m_P²)`. -/
theorem deriv_lgtShadowH2_eq_zero_iff {A₀ mS mP r : ℝ} (hA : A₀ ≠ 0)
    (hr : r ≠ 0) (hf : lgtLapse A₀ mS mP r ≠ 0) :
    deriv (lgtShadowH2 A₀ mS mP) r = 0 ↔ r = lgtPhotonRadius A₀ mS mP := by
  rw [(lgtShadowH2_hasDerivAt hA hr hf).deriv, div_eq_zero_iff,
    or_iff_left (pow_ne_zero 2 hf), mul_eq_zero,
    or_iff_right (div_ne_zero two_ne_zero (pow_ne_zero 2 hA)), sub_eq_zero]

/-- At `r = r_ph`, `h(r_ph)² = b_c²` holds for every `A₀ ≠ 0`, `m_S ≠ 0`, `m_P ≠ 0`. -/
theorem lgtShadowH2_lgtPhotonRadius {A₀ mS mP : ℝ} (hA : A₀ ≠ 0)
    (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    lgtShadowH2 A₀ mS mP (lgtPhotonRadius A₀ mS mP) =
      (lgtCriticalImpact A₀ mS mP) ^ 2 := by
  rw [lgtShadowH2_apply, lgtLapse_lgtPhotonRadius hA hmS hmP,
    lgtPhotonRadius_def, lgtCriticalImpact_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc (3 * A₀ ^ 2 * mS / (8 * Real.pi * mP ^ 2)) ^ 2 / (1 / (3 * A₀ ^ 2))
      = 3 * (3 * A₀ ^ 2 * mS / (8 * Real.pi * mP ^ 2)) ^ 2 * A₀ ^ 2 := by
          field_simp [hA, hmP, hpi]
    _ = 9 * 3 * A₀ ^ 6 * mS ^ 2 / (64 * Real.pi ^ 2 * mP ^ 4) := by ring
    _ = 9 * (Real.sqrt 3) ^ 2 * A₀ ^ 6 * mS ^ 2 / (64 * Real.pi ^ 2 * mP ^ 4) := by rw [h3]
    _ = (3 * Real.sqrt 3 * A₀ ^ 3 * mS / (8 * Real.pi * mP ^ 2)) ^ 2 := by ring

private lemma lgtPhotonRadius_ne_zero {A₀ mS mP : ℝ} (hA : A₀ ≠ 0)
    (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    lgtPhotonRadius A₀ mS mP ≠ 0 := by
  rw [lgtPhotonRadius_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  positivity

private lemma eventually_lgtLapse_ne_zero_nhds_rph {A₀ mS mP : ℝ}
    (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    ∀ᶠ x in nhds (lgtPhotonRadius A₀ mS mP),
      x ≠ 0 ∧ lgtLapse A₀ mS mP x ≠ 0 := by
  set r_ph := lgtPhotonRadius A₀ mS mP
  have hr_ne : r_ph ≠ 0 := lgtPhotonRadius_ne_zero hA hmS hmP
  have hf_ne : lgtLapse A₀ mS mP r_ph ≠ 0 := by
    rw [lgtLapse_lgtPhotonRadius hA hmS hmP]
    exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hA))
  have hf_cont : ContinuousAt (lgtLapse A₀ mS mP) r_ph :=
    (lgtLapse_hasDerivAt A₀ mS mP hr_ne).continuousAt
  exact (isOpen_ne.eventually_mem hr_ne).and (hf_cont.eventually_ne hf_ne)

private lemma lgtShadowH2_deriv_hasDerivAt {A₀ mS mP : ℝ} (hA : A₀ ≠ 0)
    (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    HasDerivAt (deriv (lgtShadowH2 A₀ mS mP)) (18 * A₀ ^ 2)
      (lgtPhotonRadius A₀ mS mP) := by
  set r_ph := lgtPhotonRadius A₀ mS mP
  have hr_ne : r_ph ≠ 0 := lgtPhotonRadius_ne_zero hA hmS hmP
  have hf_ph : lgtLapse A₀ mS mP r_ph = 1 / (3 * A₀ ^ 2) :=
    lgtLapse_lgtPhotonRadius hA hmS hmP
  have hf_ne : lgtLapse A₀ mS mP r_ph ≠ 0 := by
    rw [hf_ph]
    exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hA))
  have hev : deriv (lgtShadowH2 A₀ mS mP) =ᶠ[nhds r_ph]
      fun x : ℝ ↦ (2 / A₀ ^ 2 * (x - r_ph)) / (lgtLapse A₀ mS mP x) ^ 2 := by
    filter_upwards [eventually_lgtLapse_ne_zero_nhds_rph hA hmS hmP] with x hx
    exact (lgtShadowH2_hasDerivAt hA hx.1 hx.2).deriv
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 / A₀ ^ 2 * (x - r_ph)) (2 / A₀ ^ 2) r_ph := by
    simpa using ((hasDerivAt_id r_ph).sub_const r_ph).const_mul (2 / A₀ ^ 2)
  have hden : HasDerivAt (fun x : ℝ ↦ (lgtLapse A₀ mS mP x) ^ 2)
      (2 * lgtLapse A₀ mS mP r_ph * (mS / (4 * Real.pi * mP ^ 2 * r_ph ^ 2))) r_ph := by
    simpa [pow_one] using (lgtLapse_hasDerivAt A₀ mS mP hr_ne).fun_pow 2
  refine ((hnum.div hden (pow_ne_zero 2 hf_ne)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [sub_self, mul_zero, zero_mul, sub_zero, hf_ph]
  field_simp [hA]
  norm_num

/-- Second derivative of `h(r)²` at the photon sphere equals `18 A₀² > 0`, showing `r_ph` is a
strict local minimum of `h(r)²`. -/
theorem deriv2_lgtShadowH2_lgtPhotonRadius {A₀ mS mP : ℝ} (hA : A₀ ≠ 0)
    (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    deriv (deriv (lgtShadowH2 A₀ mS mP)) (lgtPhotonRadius A₀ mS mP) = 18 * A₀ ^ 2 ∧
      0 < deriv (deriv (lgtShadowH2 A₀ mS mP)) (lgtPhotonRadius A₀ mS mP) := by
  have hd2 := (lgtShadowH2_deriv_hasDerivAt hA hmS hmP).deriv
  exact ⟨hd2, hd2 ▸ mul_pos (by norm_num) (sq_pos_of_ne_zero hA)⟩

/-- Radial photon effective potential `V_eff(r) = (h(r)²)⁻¹ = f(r) / r²`. -/
def lgtEffectivePotential (A₀ mS mP r : ℝ) : ℝ :=
  (lgtShadowH2 A₀ mS mP r)⁻¹

theorem lgtEffectivePotential_def (A₀ mS mP : ℝ) :
    lgtEffectivePotential A₀ mS mP = fun r ↦ (lgtShadowH2 A₀ mS mP r)⁻¹ := by rfl

@[simp]
theorem lgtEffectivePotential_apply (A₀ mS mP r : ℝ) :
    lgtEffectivePotential A₀ mS mP r = (lgtShadowH2 A₀ mS mP r)⁻¹ := by rfl

/-- Unstable photon-orbit check on `V_eff`: at `r = r_ph`, `V_eff'(r_ph) = 0` and
`V_eff''(r_ph) = -(18 A₀²) / b_c⁴ < 0`. -/
theorem lgtEffectivePotential_instability {A₀ mS mP : ℝ} (hA : A₀ ≠ 0)
    (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    deriv (lgtEffectivePotential A₀ mS mP) (lgtPhotonRadius A₀ mS mP) = 0 ∧
      deriv (deriv (lgtEffectivePotential A₀ mS mP)) (lgtPhotonRadius A₀ mS mP) =
        -(18 * A₀ ^ 2) / (lgtCriticalImpact A₀ mS mP) ^ 4 ∧
      deriv (deriv (lgtEffectivePotential A₀ mS mP)) (lgtPhotonRadius A₀ mS mP) < 0 := by
  set r_ph := lgtPhotonRadius A₀ mS mP
  have hr_ne : r_ph ≠ 0 := lgtPhotonRadius_ne_zero hA hmS hmP
  have hf_ph_ne : lgtLapse A₀ mS mP r_ph ≠ 0 := by
    rw [lgtLapse_lgtPhotonRadius hA hmS hmP]
    exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hA))
  have hbc_ne : lgtCriticalImpact A₀ mS mP ≠ 0 := by
    rw [lgtCriticalImpact_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    positivity
  have hh_ph : lgtShadowH2 A₀ mS mP r_ph = (lgtCriticalImpact A₀ mS mP) ^ 2 :=
    lgtShadowH2_lgtPhotonRadius hA hmS hmP
  have hh_ne : lgtShadowH2 A₀ mS mP r_ph ≠ 0 := by
    rw [hh_ph]
    exact pow_ne_zero 2 hbc_ne
  have hh_deriv_at : HasDerivAt (lgtShadowH2 A₀ mS mP) 0 r_ph := by
    have hd := lgtShadowH2_hasDerivAt hA hr_ne hf_ph_ne
    refine hd.congr_deriv ?_
    rw [sub_self, mul_zero, zero_div]
  have hh_cont : ContinuousAt (lgtShadowH2 A₀ mS mP) r_ph := hh_deriv_at.continuousAt
  have hev_nz : ∀ᶠ x in nhds r_ph,
      (x ≠ 0 ∧ lgtLapse A₀ mS mP x ≠ 0) ∧ lgtShadowH2 A₀ mS mP x ≠ 0 :=
    (eventually_lgtLapse_ne_zero_nhds_rph hA hmS hmP).and (hh_cont.eventually_ne hh_ne)
  have hev_V : deriv (lgtEffectivePotential A₀ mS mP) =ᶠ[nhds r_ph]
      fun x : ℝ ↦ -(deriv (lgtShadowH2 A₀ mS mP) x) / (lgtShadowH2 A₀ mS mP x) ^ 2 := by
    filter_upwards [hev_nz] with x hx
    have hdx := lgtShadowH2_hasDerivAt (A₀ := A₀) (mS := mS) (mP := mP) hA hx.1.1 hx.1.2
    have hinv : HasDerivAt (lgtEffectivePotential A₀ mS mP)
        (-(deriv (lgtShadowH2 A₀ mS mP) x) / (lgtShadowH2 A₀ mS mP x) ^ 2) x := by
      rw [lgtEffectivePotential_def]
      exact (hdx.differentiableAt.hasDerivAt).fun_inv hx.2
    exact hinv.deriv
  have hd1_h : deriv (lgtShadowH2 A₀ mS mP) r_ph = 0 := hh_deriv_at.deriv
  have hd1_V : deriv (lgtEffectivePotential A₀ mS mP) r_ph = 0 := by
    rw [hev_V.self_of_nhds]
    dsimp only
    rw [hd1_h, neg_zero, zero_div]
  have hnum : HasDerivAt (fun x : ℝ ↦ -(deriv (lgtShadowH2 A₀ mS mP) x))
      (-(18 * A₀ ^ 2)) r_ph := (lgtShadowH2_deriv_hasDerivAt hA hmS hmP).neg
  have hden : HasDerivAt (fun x : ℝ ↦ (lgtShadowH2 A₀ mS mP x) ^ 2)
      (2 * lgtShadowH2 A₀ mS mP r_ph * 0) r_ph := by
    simpa [pow_one] using hh_deriv_at.fun_pow 2
  have hdiv := (hnum.div hden (pow_ne_zero 2 hh_ne)).congr_of_eventuallyEq hev_V
  have hd2_V : deriv (deriv (lgtEffectivePotential A₀ mS mP)) r_ph =
      -(18 * A₀ ^ 2) / (lgtCriticalImpact A₀ mS mP) ^ 4 := by
    rw [hdiv.deriv, hd1_h, neg_zero, zero_mul, sub_zero, hh_ph]
    field_simp [hbc_ne]
  have hbc4_pos : 0 < (lgtCriticalImpact A₀ mS mP) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero 2 hbc_ne)
  exact ⟨hd1_V, hd2_V, hd2_V ▸ div_neg_of_neg_of_pos
    (neg_lt_zero.mpr (mul_pos (by norm_num) (sq_pos_of_ne_zero hA))) hbc4_pos⟩

end PhotonSphereAndInstability

section ShadowRadiusAndEHT

/-- Shadow radius `r_sh = r_ph √(1 / f(r_ph))` from Eq. `(50)`. -/
def lgtShadowRadius (A₀ mS mP : ℝ) : ℝ :=
  lgtPhotonRadius A₀ mS mP *
    Real.sqrt (1 / lgtLapse A₀ mS mP (lgtPhotonRadius A₀ mS mP))

theorem lgtShadowRadius_def (A₀ mS mP : ℝ) :
    lgtShadowRadius A₀ mS mP =
      lgtPhotonRadius A₀ mS mP *
        Real.sqrt (1 / lgtLapse A₀ mS mP (lgtPhotonRadius A₀ mS mP)) := by rfl

@[simp]
theorem lgtShadowRadius_apply (A₀ mS mP : ℝ) :
    lgtShadowRadius A₀ mS mP =
      lgtPhotonRadius A₀ mS mP *
        Real.sqrt (1 / lgtLapse A₀ mS mP (lgtPhotonRadius A₀ mS mP)) := by rfl

/-- Explicit shadow radius formula `r_sh = 3 √3 |A₀| A₀² m_S / (8 π m_P²)` (Eq. `(51)`). -/
theorem lgtShadowRadius_eq {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    lgtShadowRadius A₀ mS mP =
      3 * Real.sqrt 3 * |A₀| * A₀ ^ 2 * mS / (8 * Real.pi * mP ^ 2) := by
  rw [lgtShadowRadius_def, lgtLapse_lgtPhotonRadius hA hmS hmP, lgtPhotonRadius_def,
    one_div_one_div, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
  ring

/-- Mass form `r_sh = 3 √3 |A₀| A₀² M`. -/
theorem lgtShadowRadius_eq_mass {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    lgtShadowRadius A₀ mS mP = 3 * Real.sqrt 3 * |A₀| * A₀ ^ 2 * lgtMass mS mP := by
  rw [lgtShadowRadius_eq hA hmS hmP, lgtMass_def]
  ring

/-- For `A₀ > 0`, `r_sh = b_c = A₀³ (3 √3 M)` (Eq. `(54)`). -/
theorem lgtShadowRadius_eq_criticalImpact {A₀ mS mP : ℝ} (hA : 0 < A₀) (hmS : mS ≠ 0)
    (hmP : mP ≠ 0) :
    lgtShadowRadius A₀ mS mP = lgtCriticalImpact A₀ mS mP ∧
      lgtShadowRadius A₀ mS mP = A₀ ^ 3 * (3 * Real.sqrt 3 * lgtMass mS mP) := by
  rw [lgtShadowRadius_eq hA.ne' hmS hmP, abs_of_pos hA, lgtCriticalImpact_def, lgtMass_def]
  refine ⟨by ring, by ring⟩

/-- At `A₀ = -1`, `r_sh = 3 √3 M` because `|-1| (-1)² = 1`. -/
theorem lgtShadowRadius_neg_one {mS mP : ℝ} (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    lgtShadowRadius (-1) mS mP = 3 * Real.sqrt 3 * lgtMass mS mP := by
  rw [lgtShadowRadius_eq_mass (by norm_num) hmS hmP]
  norm_num

/-- Positivity of `lgtShadowRadius` for `A₀ ≠ 0`, `0 < mS`, `mP ≠ 0`. -/
theorem lgtShadowRadius_pos {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : 0 < mS) (hmP : mP ≠ 0) :
    0 < lgtShadowRadius A₀ mS mP := by
  rw [lgtShadowRadius_eq_mass hA hmS.ne' hmP]
  have hM := lgtMass_pos hmS hmP
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hAabs : 0 < |A₀| := abs_pos.mpr hA
  have hA2 : 0 < A₀ ^ 2 := sq_pos_of_ne_zero hA
  positivity

/-- The LGT shadow radius is strictly increasing in `A₀ > 0` (`main.tex:649`). -/
theorem lgtShadowRadius_strictMonoOn_A0 {mS mP : ℝ} (hmS : 0 < mS) (hmP : mP ≠ 0) :
    StrictMonoOn (fun A₀ ↦ lgtShadowRadius A₀ mS mP) (Set.Ioi 0) := by
  intro A₁ hA₁ A₂ hA₂ hlt
  dsimp only
  rw [(lgtShadowRadius_eq_criticalImpact hA₁ hmS.ne' hmP).2,
    (lgtShadowRadius_eq_criticalImpact hA₂ hmS.ne' hmP).2]
  have hc : 0 < 3 * Real.sqrt 3 * lgtMass mS mP :=
    mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) (lgtMass_pos hmS hmP)
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt hA₁.out.le (by norm_num)) hc

/-- Schwarzschild limit `A₀ = 1`: `r_sh(1) = 3 √3 M`. -/
theorem lgtShadowRadius_one {mS mP : ℝ} (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    lgtShadowRadius 1 mS mP = 3 * Real.sqrt 3 * lgtMass mS mP := by
  rw [(lgtShadowRadius_eq_criticalImpact zero_lt_one hmS hmP).2, one_pow, one_mul]

/-- For `A₀ > 1`, the LGT shadow radius exceeds the Schwarzschild shadow radius `3 √3 M`. -/
theorem lgtShadowRadius_gt_schw_of_one_lt {A₀ mS mP : ℝ} (hA : 1 < A₀) (hmS : 0 < mS)
    (hmP : mP ≠ 0) :
    3 * Real.sqrt 3 * lgtMass mS mP < lgtShadowRadius A₀ mS mP := by
  rw [← lgtShadowRadius_one hmS.ne' hmP]
  exact lgtShadowRadius_strictMonoOn_A0 hmS hmP (mem_Ioi.mpr zero_lt_one)
    (mem_Ioi.mpr (zero_lt_one.trans hA)) hA

/-- For `0 < A₀ < 1`, the LGT shadow radius is smaller than the Schwarzschild shadow radius. -/
theorem lgtShadowRadius_lt_schw_of_lt_one {A₀ mS mP : ℝ} (hA0 : 0 < A₀) (hA1 : A₀ < 1)
    (hmS : 0 < mS) (hmP : mP ≠ 0) :
    lgtShadowRadius A₀ mS mP < 3 * Real.sqrt 3 * lgtMass mS mP := by
  rw [← lgtShadowRadius_one hmS.ne' hmP]
  exact lgtShadowRadius_strictMonoOn_A0 hmS hmP (mem_Ioi.mpr hA0)
    (mem_Ioi.mpr zero_lt_one) hA1

/-- Exact static-observer shadow relation at radial coordinate `r_O`:
`r_ph √(f(r_O) / f(r_ph)) = r_sh √(f(r_O))`. -/
theorem lgtShadowObserver_eq (A₀ mS mP r_O : ℝ) (hfO : 0 ≤ lgtLapse A₀ mS mP r_O) :
    lgtPhotonRadius A₀ mS mP *
        Real.sqrt (lgtLapse A₀ mS mP r_O /
          lgtLapse A₀ mS mP (lgtPhotonRadius A₀ mS mP)) =
      lgtShadowRadius A₀ mS mP * Real.sqrt (lgtLapse A₀ mS mP r_O) := by
  rw [lgtShadowRadius_def, div_eq_mul_inv, Real.sqrt_mul hfO, ← one_div, mul_assoc,
    mul_comm (Real.sqrt (lgtLapse A₀ mS mP r_O)), ← mul_assoc]

/-- Large-`r_O` limit of the static-observer observable `r_O sin β = r_ph √(f(r_O) / f(r_ph))`:
it tends to `r_sh / A₀` as `r_O → ∞` (`0 < A₀`). -/
theorem tendsto_lgtShadowObserver_atTop {A₀ mS mP : ℝ} (hA : 0 < A₀) (hmP : mP ≠ 0) :
    Tendsto (fun r_O ↦ lgtPhotonRadius A₀ mS mP *
        Real.sqrt (lgtLapse A₀ mS mP r_O /
          lgtLapse A₀ mS mP (lgtPhotonRadius A₀ mS mP)))
      atTop (nhds (lgtShadowRadius A₀ mS mP / A₀)) := by
  have hf_lim : Tendsto (lgtLapse A₀ mS mP) atTop (nhds (1 / A₀ ^ 2)) := by
    have h0 := (tendsto_const_nhds (x := mS / (4 * Real.pi * mP ^ 2))).mul tendsto_inv_atTop_zero
    rw [mul_zero] at h0
    have heq : lgtLapse A₀ mS mP =
        fun r_O : ℝ ↦ 1 / A₀ ^ 2 - (mS / (4 * Real.pi * mP ^ 2)) * r_O⁻¹ := by
      funext r_O
      rw [lgtLapse_def]
      ring
    rw [heq]
    simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / A₀ ^ 2)).sub h0
  have hsqrt : Tendsto (fun r_O ↦ Real.sqrt (lgtLapse A₀ mS mP r_O)) atTop (nhds (1 / A₀)) := by
    have h := (Real.continuous_sqrt.continuousAt).tendsto.comp hf_lim
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hA.le] at h
  have hmul := (tendsto_const_nhds (x := lgtShadowRadius A₀ mS mP)).mul hsqrt
  rw [show lgtShadowRadius A₀ mS mP * (1 / A₀) = lgtShadowRadius A₀ mS mP / A₀ by ring] at hmul
  refine hmul.congr' ?_
  obtain ⟨M₀, hM₀_pos, hM₀_hor⟩ : ∃ M₀ : ℝ, 0 < M₀ ∧ lgtHorizon A₀ mS mP < M₀ :=
    ⟨max 1 (lgtHorizon A₀ mS mP + 1), by positivity,
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)⟩
  filter_upwards [Ioi_mem_atTop M₀] with r_O hr_O
  have hr_pos : 0 < r_O := hM₀_pos.trans hr_O
  have hf_pos : 0 < lgtLapse A₀ mS mP r_O :=
    (lgtLapse_pos_iff hA.ne' hmP hr_pos).mpr (hM₀_hor.trans hr_O)
  exact (lgtShadowObserver_eq A₀ mS mP r_O hf_pos.le).symm

/-- Discrepancy in `eq:rshcomplete1` (`main.tex:631`): for `0 < A₀` with `A₀ ≠ 1`, the asymptotic
static-observer limit `r_sh / A₀` differs strictly from `r_sh`. -/
theorem erratum_shadowObserver_ne_of_A0_ne_one {A₀ mS mP : ℝ} (hA : 0 < A₀)
    (hA1 : A₀ ≠ 1) (hmS : 0 < mS) (hmP : mP ≠ 0) :
    lgtShadowRadius A₀ mS mP / A₀ ≠ lgtShadowRadius A₀ mS mP := by
  have hrsh : lgtShadowRadius A₀ mS mP ≠ 0 :=
    (lgtShadowRadius_pos hA.ne' hmS hmP).ne'
  intro h
  have h' : lgtShadowRadius A₀ mS mP * 1 = lgtShadowRadius A₀ mS mP * A₀ := by
    calc lgtShadowRadius A₀ mS mP * 1 = (lgtShadowRadius A₀ mS mP / A₀) * A₀ := by
          field_simp [hA.ne']
      _ = lgtShadowRadius A₀ mS mP * A₀ := by rw [h]
  exact hA1 (mul_left_cancel₀ hrsh h').symm

/-- Explicit **Erratum 3 counterexample (`main.tex:631`)**: at `A₀ = 2, m_S = 8 π, m_P = 1`, the
static-observer quantity `r_ph √(f(r_O) / f(r_ph))` tends to `12 √3`, not `r_sh = 24 √3`. -/
theorem erratum3_shadowObserver_counterexample :
    Tendsto (fun r_O ↦ lgtPhotonRadius 2 (8 * Real.pi) 1 *
        Real.sqrt (lgtLapse 2 (8 * Real.pi) 1 r_O /
          lgtLapse 2 (8 * Real.pi) 1 (lgtPhotonRadius 2 (8 * Real.pi) 1)))
      atTop (nhds (12 * Real.sqrt 3)) ∧
      ¬ Tendsto (fun r_O ↦ lgtPhotonRadius 2 (8 * Real.pi) 1 *
        Real.sqrt (lgtLapse 2 (8 * Real.pi) 1 r_O /
          lgtLapse 2 (8 * Real.pi) 1 (lgtPhotonRadius 2 (8 * Real.pi) 1)))
      atTop (nhds (lgtShadowRadius 2 (8 * Real.pi) 1)) := by
  have hmS : (8 * Real.pi : ℝ) ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  have hrsh : lgtShadowRadius 2 (8 * Real.pi) 1 = 24 * Real.sqrt 3 := by
    rw [(lgtShadowRadius_eq_criticalImpact (by norm_num) hmS one_ne_zero).2, lgtMass_def]
    field_simp [Real.pi_ne_zero]
    ring
  have hlim := tendsto_lgtShadowObserver_atTop (A₀ := 2) (mS := 8 * Real.pi) (mP := 1)
    (by norm_num) one_ne_zero
  have hdiv : lgtShadowRadius 2 (8 * Real.pi) 1 / 2 = 12 * Real.sqrt 3 := by
    rw [hrsh]
    ring
  rw [hdiv] at hlim
  refine ⟨hlim, fun hfalse ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim hfalse
  rw [hrsh] at heq
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Shadow angular diameter `θ_sh = 2 (3 √3 A₀³ M) / D` from `eq:rshcomplete2`. -/
def lgtShadowAngularDiameter (A₀ M D : ℝ) : ℝ :=
  2 * (3 * Real.sqrt 3 * A₀ ^ 3 * M) / D

theorem lgtShadowAngularDiameter_def (A₀ M D : ℝ) :
    lgtShadowAngularDiameter A₀ M D = 2 * (3 * Real.sqrt 3 * A₀ ^ 3 * M) / D := by rfl

@[simp]
theorem lgtShadowAngularDiameter_apply (A₀ M D : ℝ) :
    lgtShadowAngularDiameter A₀ M D = 2 * (3 * Real.sqrt 3 * A₀ ^ 3 * M) / D := by rfl

/-- Link between `lgtShadowAngularDiameter` and `lgtShadowRadius` (`eq:rshcomplete2`) for `0 <
A₀`. -/
theorem lgtShadowAngularDiameter_eq_lgtShadowRadius {A₀ mS mP D : ℝ}
    (hA : 0 < A₀) (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    lgtShadowAngularDiameter A₀ (lgtMass mS mP) D =
      2 * lgtShadowRadius A₀ mS mP / D := by
  rw [lgtShadowAngularDiameter_def, (lgtShadowRadius_eq_criticalImpact hA hmS hmP).2]
  ring

/-- Strict monotonicity of the shadow angular diameter in `A₀ > 0` (`main.tex:651–655`). -/
theorem lgtShadowAngularDiameter_strictMonoOn_A0 {M D : ℝ} (hM : 0 < M) (hD : 0 < D) :
    StrictMonoOn (fun A₀ ↦ lgtShadowAngularDiameter A₀ M D) (Set.Ioi 0) := by
  intro A₁ hA₁ A₂ hA₂ hlt
  dsimp only [lgtShadowAngularDiameter]
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc : 0 < 2 * (3 * Real.sqrt 3 * M) / D := by positivity
  have hpow : A₁ ^ 3 < A₂ ^ 3 := pow_lt_pow_left₀ hlt hA₁.out.le (by norm_num)
  rw [show 2 * (3 * Real.sqrt 3 * A₁ ^ 3 * M) / D =
      (2 * (3 * Real.sqrt 3 * M) / D) * A₁ ^ 3 by ring,
    show 2 * (3 * Real.sqrt 3 * A₂ ^ 3 * M) / D =
      (2 * (3 * Real.sqrt 3 * M) / D) * A₂ ^ 3 by ring]
  exact mul_lt_mul_of_pos_left hpow hc

/-- EHT inversion formula (`eq:rshcomplete2`):
`θ_sh = 6 √3 A₀³ M / D ↔ A₀ = (θ_sh D / (6 √3 M))^(1/3)` for positive parameters. -/
theorem lgtShadowAngularDiameter_eq_iff {A₀ M D θ_sh : ℝ}
    (hA : 0 < A₀) (hM : 0 < M) (hD : 0 < D) (hθ : 0 < θ_sh) :
    θ_sh = lgtShadowAngularDiameter A₀ M D ↔
      A₀ = (θ_sh * D / (6 * Real.sqrt 3 * M)) ^ ((1 : ℝ) / 3) := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc : 0 < 6 * Real.sqrt 3 * M := by positivity
  have hq : 0 < θ_sh * D / (6 * Real.sqrt 3 * M) := div_pos (mul_pos hθ hD) hc
  have hAlg : θ_sh = lgtShadowAngularDiameter A₀ M D ↔
      A₀ ^ 3 = θ_sh * D / (6 * Real.sqrt 3 * M) := by
    rw [lgtShadowAngularDiameter_def]
    constructor
    · intro h
      have hmul : θ_sh * D = 6 * Real.sqrt 3 * M * A₀ ^ 3 := by
        have := congrArg (fun z ↦ z * D) h
        field_simp [hD.ne'] at this
        linarith
      exact eq_div_of_mul_eq hc.ne' (by linarith)
    · intro h
      have hmul := congrArg (fun z ↦ z * (6 * Real.sqrt 3 * M)) h
      field_simp [hc.ne'] at hmul
      field_simp [hD.ne']
      linarith
  rw [hAlg]
  constructor
  · intro h
    rw [← h, ← Real.rpow_natCast A₀ 3, ← Real.rpow_mul hA.le]
    norm_num
  · intro h
    conv_lhs => rw [h]
    rw [← Real.rpow_natCast ((θ_sh * D / (6 * Real.sqrt 3 * M)) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul hq.le]
    norm_num

/-- Observational interval inversion for `eq:rshcomplete2` (`1σ` EHT band):
`θ_lo ≤ θ_sh(A₀) ≤ θ_hi` iff `(θ_lo D / (6 √3 M))^(1/3) ≤ A₀ ≤ (θ_hi D / (6 √3 M))^(1/3)`. -/
theorem lgtShadowAngularDiameter_mem_Icc_iff {A₀ M D θ_lo θ_hi : ℝ}
    (hA : 0 < A₀) (hM : 0 < M) (hD : 0 < D) (hθ_lo : 0 < θ_lo) (hle : θ_lo ≤ θ_hi) :
    (θ_lo ≤ lgtShadowAngularDiameter A₀ M D ∧ lgtShadowAngularDiameter A₀ M D ≤ θ_hi) ↔
      ((θ_lo * D / (6 * Real.sqrt 3 * M)) ^ ((1 : ℝ) / 3) ≤ A₀ ∧
        A₀ ≤ (θ_hi * D / (6 * Real.sqrt 3 * M)) ^ ((1 : ℝ) / 3)) := by
  have hθ_hi : 0 < θ_hi := hθ_lo.trans_le hle
  set A_lo := (θ_lo * D / (6 * Real.sqrt 3 * M)) ^ ((1 : ℝ) / 3)
  set A_hi := (θ_hi * D / (6 * Real.sqrt 3 * M)) ^ ((1 : ℝ) / 3)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc : 0 < 6 * Real.sqrt 3 * M := by positivity
  have hA_lo : 0 < A_lo := Real.rpow_pos_of_pos (div_pos (mul_pos hθ_lo hD) hc) _
  have hA_hi : 0 < A_hi := Real.rpow_pos_of_pos (div_pos (mul_pos hθ_hi hD) hc) _
  have hval_lo : θ_lo = lgtShadowAngularDiameter A_lo M D :=
    (lgtShadowAngularDiameter_eq_iff hA_lo hM hD hθ_lo).mpr rfl
  have hval_hi : θ_hi = lgtShadowAngularDiameter A_hi M D :=
    (lgtShadowAngularDiameter_eq_iff hA_hi hM hD hθ_hi).mpr rfl
  have hmono := lgtShadowAngularDiameter_strictMonoOn_A0 hM hD
  rw [hval_lo, hval_hi, hmono.le_iff_le hA_lo hA, hmono.le_iff_le hA hA_hi]

/-- **Erratum 3b (`main.tex:656–661`)**: exact `eq:rshcomplete2`
(`lgtShadowAngularDiameter_mem_Icc_iff`)
refutes the paper's quoted Sec. 5 EHT uncertainty intervals:
- **M87\*** (`θ_sh = 42 ± 3 μas`, `M = 6.5 × 10⁹ M_⊙`, `D = 16.8 Mpc`, `M/D ≈ 3.8190 μas`):
  `[39, 45]` forces `A₀ ∈ (0.994, 1.043)`, whereas `main.tex:658`'s `1.04 ± 0.08` endpoints
  `0.96` (`< 39`) and `1.12` (`> 45`) lie outside `[39, 45]` for all `M/D ∈ [3.81, 3.83]`.
- **Sgr A\*** (`θ_sh = 48.7 ± 7 μas`, `M = 4.3 × 10⁶ M_⊙`, `D = 8.2 kpc`, `M/D ≈ 5.1763 μas`):
  `[41.7, 55.7]` forces `A₀ ∈ (0.918, 1.012)`, whereas `main.tex:660`'s `0.98 ± 0.14` endpoints
  `0.84` (`< 41.7`) and `1.12` (`> 55.7`) lie outside `[41.7, 55.7]` for all
  `M/D ∈ [5.15, 5.20]`. -/
theorem erratum_sec5_eht_constraints_counterexample :
    (∀ mOverD ∈ Set.Icc (3.81 : ℝ) 3.83,
        lgtShadowAngularDiameter 0.96 mOverD 1 < 39 ∧
          (45 : ℝ) < lgtShadowAngularDiameter 1.12 mOverD 1) ∧
      (∀ A₀ : ℝ, 0 < A₀ →
        (39 : ℝ) ≤ lgtShadowAngularDiameter A₀ 3.8190 1 →
        lgtShadowAngularDiameter A₀ 3.8190 1 ≤ 45 →
        (0.994 : ℝ) < A₀ ∧ A₀ < 1.043) ∧
      (∀ mOverD ∈ Set.Icc (5.15 : ℝ) 5.20,
        lgtShadowAngularDiameter 0.84 mOverD 1 < 41.7 ∧
          (55.7 : ℝ) < lgtShadowAngularDiameter 1.12 mOverD 1) ∧
      (∀ A₀ : ℝ, 0 < A₀ →
        (41.7 : ℝ) ≤ lgtShadowAngularDiameter A₀ 5.1763 1 →
        lgtShadowAngularDiameter A₀ 5.1763 1 ≤ 55.7 →
        (0.918 : ℝ) < A₀ ∧ A₀ < 1.012) := by
  have hs3_lo : (1.7320508 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs3_hi : Real.sqrt 3 < 1.7320509 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨fun mOverD hm ↦ ?_, fun A₀ hA hlo hhi ↦ ?_,
    fun mOverD hm ↦ ?_, fun A₀ hA hlo hhi ↦ ?_⟩
  · obtain ⟨hm1, hm2⟩ := hm
    simp only [lgtShadowAngularDiameter_apply, div_one]
    constructor <;> nlinarith
  · have hm : StrictMonoOn (fun x ↦ lgtShadowAngularDiameter x 3.8190 1) (Set.Ioi 0) :=
      lgtShadowAngularDiameter_strictMonoOn_A0 (by norm_num) one_pos
    have hlt_lo : lgtShadowAngularDiameter 0.994 3.8190 1 < 39 := by
      simp only [lgtShadowAngularDiameter_apply, div_one]; nlinarith
    have hlt_hi : (45 : ℝ) < lgtShadowAngularDiameter 1.043 3.8190 1 := by
      simp only [lgtShadowAngularDiameter_apply, div_one]; nlinarith
    exact ⟨(hm.lt_iff_lt (by norm_num) hA).mp (hlt_lo.trans_le hlo),
      (hm.lt_iff_lt hA (by norm_num)).mp (hhi.trans_lt hlt_hi)⟩
  · obtain ⟨hm1, hm2⟩ := hm
    simp only [lgtShadowAngularDiameter_apply, div_one]
    constructor <;> nlinarith
  · have hm : StrictMonoOn (fun x ↦ lgtShadowAngularDiameter x 5.1763 1) (Set.Ioi 0) :=
      lgtShadowAngularDiameter_strictMonoOn_A0 (by norm_num) one_pos
    have hlt_lo : lgtShadowAngularDiameter 0.918 5.1763 1 < 41.7 := by
      simp only [lgtShadowAngularDiameter_apply, div_one]; nlinarith
    have hlt_hi : (55.7 : ℝ) < lgtShadowAngularDiameter 1.012 5.1763 1 := by
      simp only [lgtShadowAngularDiameter_apply, div_one]; nlinarith
    exact ⟨(hm.lt_iff_lt (by norm_num) hA).mp (hlt_lo.trans_le hlo),
      (hm.lt_iff_lt hA (by norm_num)).mp (hhi.trans_lt hlt_hi)⟩

end ShadowRadiusAndEHT

section KretschmannRadialDistinction

/-- Radial 4D LGT Kretschmann invariant expression from Eq. `(17)` (`main.tex:307–309`). -/
def lgtKretschmannRadial (A₀ mS mP r : ℝ) : ℝ :=
  mS ^ 2 / (2 * Real.pi ^ 2 * mP ^ 4 * r ^ 6) +
    (4 / r ^ 4) * (1 - 1 / A₀ ^ 2 + mS / (4 * Real.pi * mP ^ 2 * r)) ^ 2

theorem lgtKretschmannRadial_def (A₀ mS mP r : ℝ) :
    lgtKretschmannRadial A₀ mS mP r =
      mS ^ 2 / (2 * Real.pi ^ 2 * mP ^ 4 * r ^ 6) +
        (4 / r ^ 4) * (1 - 1 / A₀ ^ 2 + mS / (4 * Real.pi * mP ^ 2 * r)) ^ 2 := by rfl

@[simp]
theorem lgtKretschmannRadial_apply (A₀ mS mP r : ℝ) :
    lgtKretschmannRadial A₀ mS mP r =
      mS ^ 2 / (2 * Real.pi ^ 2 * mP ^ 4 * r ^ 6) +
        (4 / r ^ 4) * (1 - 1 / A₀ ^ 2 + mS / (4 * Real.pi * mP ^ 2 * r)) ^ 2 := by rfl

/-- Direct link to the 4D manifold Kretschmann invariant `lgtMetric4D_kretschmannScalar`. -/
theorem lgtMetric4D_kretschmannScalar_eq_radial (A₀ mS mP : ℝ)
    (x : lgtDomain4D A₀ mS mP) :
    kretschmannScalar (lgtMetric4D A₀ mS mP)
        (lgtMetric4D A₀ mS mP).leviCivitaConnection x =
      lgtKretschmannRadial A₀ mS mP (x.1 1) := by
  rw [lgtMetric4D_kretschmannScalar, lgtKretschmannRadial_def]

/-- When `A₀² = 1` (including `A₀ = -1`), `lgtKretschmannRadial` coincides with the Schwarzschild
Kretschmann scalar `48 M² / r⁶`. -/
theorem lgtKretschmannRadial_eq_schw_of_sq_eq_one {A₀ mS mP r : ℝ} (hA : A₀ ^ 2 = 1)
    (hmP : mP ≠ 0) (hr : r ≠ 0) :
    lgtKretschmannRadial A₀ mS mP r = 48 * (lgtMass mS mP) ^ 2 / r ^ 6 := by
  rw [lgtKretschmannRadial_def, lgtMass_def, hA, div_one, sub_self, zero_add]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hmP, hr, hpi]
  ring

/-- Explicit coincidence at `A₀ = -1` (where `A₀² = 1`). -/
theorem lgtKretschmannRadial_neg_one {mS mP r : ℝ} (hmP : mP ≠ 0) (hr : r ≠ 0) :
    lgtKretschmannRadial (-1) mS mP r = 48 * (lgtMass mS mP) ^ 2 / r ^ 6 :=
  lgtKretschmannRadial_eq_schw_of_sq_eq_one (by norm_num) hmP hr

/-- Whenever `A₀ ≠ 0` and `A₀² ≠ 1`, for every Schwarzschild mass `M'`, there exists an exterior
radius `r > r_h` where the 4D LGT Kretschmann scalar differs from `48 M'² / r⁶` (`main.tex:309`). -/
theorem lgtKretschmannRadial_ne_schw_of_sq_ne_one {A₀ mS mP : ℝ} (hA0 : A₀ ≠ 0)
    (hA1 : A₀ ^ 2 ≠ 1) (hmS : 0 < mS) (hmP : mP ≠ 0) (M' : ℝ) :
    ∃ r > lgtHorizon A₀ mS mP,
      lgtKretschmannRadial A₀ mS mP r ≠ 48 * M' ^ 2 / r ^ 6 := by
  set c : ℝ := 1 - 1 / A₀ ^ 2
  set M : ℝ := lgtMass mS mP
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hinv : 1 / A₀ ^ 2 = 1 := (sub_eq_zero.mp hc0).symm
    exact hA1 (inv_eq_one.mp (one_div (A₀ ^ 2) ▸ hinv))
  have hc_pos : 0 < |c| := abs_pos.mpr hc_ne
  have hM_pos : 0 < M := lgtMass_pos hmS hmP
  set r_h : ℝ := lgtHorizon A₀ mS mP
  set r : ℝ := r_h + (4 * |M| + 8 * |M'| + 1) / (2 * |c|)
  have hr_gt : r_h < r := by
    have hadd : 0 < (4 * |M| + 8 * |M'| + 1) / (2 * |c|) := by positivity
    linarith
  have hr_pos : 0 < r := (lgtHorizon_pos hA0 hmS hmP).trans hr_gt
  refine ⟨r, hr_gt, fun heq ↦ ?_⟩
  have hmul : r ^ 6 * lgtKretschmannRadial A₀ mS mP r = 48 * M' ^ 2 := by
    have := congrArg (fun z ↦ r ^ 6 * z) heq
    field_simp [hr_pos.ne'] at this ⊢
    exact this
  have hexp : r ^ 6 * lgtKretschmannRadial A₀ mS mP r - 48 * M' ^ 2 =
      (2 * c * r + 4 * M) ^ 2 + 32 * M ^ 2 - 48 * M' ^ 2 := by
    rw [lgtKretschmannRadial_def]
    have hM_def : M = mS / (8 * Real.pi * mP ^ 2) := lgtMass_def mS mP
    have hc_def : c = 1 - 1 / A₀ ^ 2 := rfl
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hM_def, ← hc_def]
    field_simp [hr_pos.ne', hmP, hpi]
    ring
  have h2cr : 4 * |M| + 8 * |M'| < |2 * c * r| := by
    rw [abs_mul, abs_mul, abs_two, abs_of_pos hr_pos]
    have h1 : 2 * |c| * r = 2 * |c| * r_h + (4 * |M| + 8 * |M'| + 1) := by
      dsimp only [r]
      field_simp [hc_pos.ne']
    have h2 : 0 < 2 * |c| * r_h := mul_pos (mul_pos two_pos hc_pos) (lgtHorizon_pos hA0 hmS hmP)
    linarith
  have htri : 8 * |M'| < |2 * c * r + 4 * M| := by
    have hsub := abs_sub_abs_le_abs_sub (2 * c * r) (-(4 * M))
    rw [sub_neg_eq_add, abs_neg] at hsub
    have h4M : |4 * M| = 4 * |M| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [h4M] at hsub
    linarith
  have hsq : 48 * M' ^ 2 < (2 * c * r + 4 * M) ^ 2 := by
    have h1 : (8 * |M'|) ^ 2 < |2 * c * r + 4 * M| ^ 2 :=
      pow_lt_pow_left₀ htri (by positivity) (by norm_num)
    rw [sq_abs] at h1
    nlinarith [sq_abs M', sq_nonneg M']
  have hpos : 0 < (2 * c * r + 4 * M) ^ 2 + 32 * M ^ 2 - 48 * M' ^ 2 := by
    nlinarith [sq_nonneg M]
  linarith [sub_eq_zero.mpr hmul]

/-- Check of Eq. `(18)` (`main.tex:312–326`): under `t = A₀ t̃, r = A₀ r̃, m_S = A₀ m̃_S`,
`r² = A₀² r̃² ≠ r̃²` when `A₀² ≠ 1`, `r̃ ≠ 0`, and no `M'` allows `(t, r) = (A₀ t̃, A₀ r̃)` to match
`schwDiag4D M'`. -/
theorem lgt_eq18_rescaling_obstruction {A₀ mS mP M' : ℝ}
    (hA0 : A₀ ≠ 0) (hA1 : A₀ ^ 2 ≠ 1) (hmS : 0 < mS) (hmP : mP ≠ 0) :
    (∀ rTilde : ℝ, rTilde ≠ 0 → (A₀ * rTilde) ^ 2 ≠ rTilde ^ 2) ∧
      ¬ (∀ rTilde : ℝ, lgtHorizon A₀ mS mP < rTilde →
        A₀ ^ 2 * schwLapse M' (A₀ * rTilde) = lgtLapse A₀ mS mP rTilde ∧
          A₀ ^ 2 * (schwLapse M' (A₀ * rTilde))⁻¹ = (lgtLapse A₀ mS mP rTilde)⁻¹ ∧
          (A₀ * rTilde) ^ 2 = rTilde ^ 2) := by
  refine ⟨fun rTilde hrTilde ↦ (lgtSphericalArea_rescaling_distortion hA1 hrTilde).1,
    fun hdiag ↦ ?_⟩
  exact hA1 (lgtDiag4D_diagonal_rescaling_obstruction hA0 hmS hmP hdiag).2.2

private def rescalingMap4D (A₀ : ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let e : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![A₀ * x 0, A₀ * x 1, x 2, x 3]
      map_add' := fun _ _ ↦ by
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by
        ext i; fin_cases i <;> simp <;> ring }
  { toLinearMap := e, cont := e.continuous_of_finiteDimensional }

private theorem rescalingMap4D_apply (A₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    rescalingMap4D A₀ x i = if i = 0 ∨ i = 1 then A₀ * x i else x i := by
  fin_cases i <;> rfl

/-- Exact 4D metric pullback under the Sec. 2 trial rescaling `t = A₀ t̃, r = A₀ r̃, m_S = A₀ m̃_S`
(`main.tex:311–319`): the pulled-back `(t̃, r̃, θ, φ)` diagonal components are
`(-(1 - A₀² m̃_S / (4π m_P² r̃)), A₀⁴ (1 - A₀² m̃_S / (4π m_P² r̃))⁻¹, A₀² r̃², A₀² r̃² sin² θ)`. -/
theorem lgt_trialRescaling_pullback {A₀ mSTilde mP : ℝ} (hA0 : 0 < A₀) (hmP : mP ≠ 0) :
    ∃ Φ : schwDomain4D (A₀ ^ 2 * lgtMass mSTilde mP) → lgtDomain4D A₀ (A₀ * mSTilde) mP,
      (∀ x : schwDomain4D (A₀ ^ 2 * lgtMass mSTilde mP),
        (Φ x).1 0 = A₀ * x.1 0 ∧ (Φ x).1 1 = A₀ * x.1 1 ∧
        (Φ x).1 2 = x.1 2 ∧ (Φ x).1 3 = x.1 3) ∧
      (∀ (x : schwDomain4D (A₀ ^ 2 * lgtMass mSTilde mP)) (i j : Fin 4),
        (lgtMetric4D A₀ (A₀ * mSTilde) mP) (Φ x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Φ x
            (coordVec _ i x))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Φ x
            (coordVec _ j x)) =
        if i = j then
          match i with
          | 0 => -(1 - A₀ ^ 2 * mSTilde / (4 * Real.pi * mP ^ 2 * x.1 1))
          | 1 => A₀ ^ 4 * (1 - A₀ ^ 2 * mSTilde / (4 * Real.pi * mP ^ 2 * x.1 1))⁻¹
          | 2 => A₀ ^ 2 * (x.1 1) ^ 2
          | 3 => A₀ ^ 2 * (x.1 1) ^ 2 * (Real.sin (x.1 2)) ^ 2
        else 0) := by
  let L := rescalingMap4D A₀
  have hlapse (rTilde : ℝ) :
      lgtLapse A₀ (A₀ * mSTilde) mP (A₀ * rTilde) =
        (1 / A₀ ^ 2) * schwLapse (A₀ ^ 2 * lgtMass mSTilde mP) rTilde := by
    rw [lgtLapse_def, schwLapse_def, lgtMass_def]
    field_simp [hA0.ne', hmP, Real.pi_ne_zero]
    ring
  have hlapse_val (rTilde : ℝ) :
      lgtLapse A₀ (A₀ * mSTilde) mP (A₀ * rTilde) =
        (1 / A₀ ^ 2) * (1 - A₀ ^ 2 * mSTilde / (4 * Real.pi * mP ^ 2 * rTilde)) := by
    rw [hlapse, schwLapse_def, lgtMass_def]
    field_simp [hmP, Real.pi_ne_zero]
    ring
  let Φ : schwDomain4D (A₀ ^ 2 * lgtMass mSTilde mP) → lgtDomain4D A₀ (A₀ * mSTilde) mP :=
    fun x ↦ ⟨L x.1, (mem_lgtDomain4D_iff _ _ _ _).mpr <| by
      obtain ⟨hr, hf, hsin⟩ := (mem_schwDomain4D_iff _ x.1).mp x.2
      refine ⟨?_, ?_, ?_⟩
      · change 0 < A₀ * x.1 1; exact mul_pos hA0 hr
      · change lgtLapse A₀ (A₀ * mSTilde) mP (A₀ * x.1 1) ≠ 0
        rw [hlapse]; exact mul_ne_zero (one_div_ne_zero (pow_ne_zero 2 hA0.ne')) hf
      · change Real.sin (x.1 2) ≠ 0; exact hsin⟩
  have hcmd : CMDiff ∞ Φ := fun x ↦
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff Φ Set.univ x).1
      ((L.contDiff.contMDiff.comp contMDiff_subtype_val) x)
  have hcomp : Subtype.val ∘ Φ = (⇑L) ∘ Subtype.val := rfl
  have hmf (x : schwDomain4D (A₀ ^ 2 * lgtMass mSTilde mP))
      (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
      openTangentEquiv (Φ x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Φ x u) =
        L (openTangentEquiv x u) := by
    have h1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val ∘ Φ) x u =
        tangentSpaceOpenEquiv (Φ x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Φ x u) := by
      rw [mfderiv_comp_apply x (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
        (hcmd.mdifferentiable (by simp) x), TauCeti.Manifold.mfderiv_subtype_val]
      rfl
    have h2 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((⇑L) ∘ Subtype.val) x u =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (⇑L) x.1
          (tangentSpaceOpenEquiv x u) := by
      rw [mfderiv_comp_apply x L.differentiableAt.mdifferentiableAt
        (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
        TauCeti.Manifold.mfderiv_subtype_val]
      rfl
    rw [openTangentEquiv_apply, openTangentEquiv_apply, ← h1, hcomp, h2,
      L.hasFDerivAt.hasMFDerivAt.mfderiv]
    rfl
  refine ⟨Φ, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun x i j ↦ ?_⟩
  rw [lgtMetric4D_def, diagMetric_apply, hmf x, hmf x, openTangentEquiv_coordVec,
    openTangentEquiv_coordVec]
  have hΦ1 : (Φ x).1 1 = A₀ * x.1 1 := rfl
  have hΦ2 : (Φ x).1 2 = x.1 2 := rfl
  have hf_eq := hlapse_val (x.1 1)
  have hL : ∀ k m : Fin 4, L (coordBasis 4 k) m =
      if m = k then (if k = 0 ∨ k = 1 then A₀ else 1) else 0 := fun k m ↦ by
    rw [rescalingMap4D_apply, coordBasis_apply]
    fin_cases k <;> fin_cases m <;> simp
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.sum_univ_four, hL, lgtDiag4D_zero, lgtDiag4D_one,
      lgtDiag4D_two, lgtDiag4D_three, hΦ1, hΦ2, hf_eq] <;>
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;>
    field_simp [hA0.ne']; ring

/-- **Erratum 1b counterexample (`main.tex:311–319`)**: at `A₀ = 2, m̃_S = 8π, m_P = 1, r̃ = 10`
(`x̃ = (0, 10, π/2, 0)`), the exact pulled-back `(t̃, r̃)` coefficients of `lgtMetric4D` under
`t = A₀ t̃, r = A₀ r̃, m_S = A₀ m̃_S` are `-1/5` (`dt̃²`) and `80` (`dr̃²`), whereas `main.tex:319`
prints `-dt̃² + (1 - m̃_S / (4π m_P² r̃))⁻¹ dr̃²` (`-1` and `5/4`), and `(dθ²)` scales as
`400 ≠ 100`. -/
theorem erratum_sec2_trialRescaling_counterexample :
    ∃ Φ : schwDomain4D ((2 : ℝ) ^ 2 * lgtMass (8 * Real.pi) 1) →
        lgtDomain4D 2 (2 * (8 * Real.pi)) 1,
      (∀ x : schwDomain4D ((2 : ℝ) ^ 2 * lgtMass (8 * Real.pi) 1),
        (Φ x).1 0 = 2 * x.1 0 ∧ (Φ x).1 1 = 2 * x.1 1 ∧
        (Φ x).1 2 = x.1 2 ∧ (Φ x).1 3 = x.1 3) ∧
      let xTildeVal : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 10, Real.pi / 2, 0]
      ∃ hx : xTildeVal ∈ schwDomain4D ((2 : ℝ) ^ 2 * lgtMass (8 * Real.pi) 1),
        let xTilde : schwDomain4D ((2 : ℝ) ^ 2 * lgtMass (8 * Real.pi) 1) := ⟨xTildeVal, hx⟩
        let g := lgtMetric4D 2 (2 * (8 * Real.pi)) 1
        let dΦ := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Φ xTilde
        g (Φ xTilde) (dΦ (coordVec _ 0 xTilde)) (dΦ (coordVec _ 0 xTilde)) = -(1 / 5) ∧
          (-(1 / 5 : ℝ) ≠ -1) ∧
          g (Φ xTilde) (dΦ (coordVec _ 1 xTilde)) (dΦ (coordVec _ 1 xTilde)) = 80 ∧
          (80 : ℝ) ≠ (1 - (8 * Real.pi) / (4 * Real.pi * (1 : ℝ) ^ 2 * 10))⁻¹ ∧
          g (Φ xTilde) (dΦ (coordVec _ 2 xTilde)) (dΦ (coordVec _ 2 xTilde)) = 400 ∧
          (400 : ℝ) ≠ 10 ^ 2 := by
  obtain ⟨Φ, hcoord, hpb⟩ :=
    lgt_trialRescaling_pullback (A₀ := 2) (mSTilde := 8 * Real.pi) (mP := 1) (by norm_num)
      one_ne_zero
  let xTildeVal : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 10, Real.pi / 2, 0]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlapse_ne : schwLapse ((2 : ℝ) ^ 2 * lgtMass (8 * Real.pi) 1) (xTildeVal 1) ≠ 0 := by
    rw [schwLapse_def, lgtMass_def]
    change 1 - 2 * (2 ^ 2 * (8 * Real.pi / (8 * Real.pi * 1 ^ 2))) / 10 ≠ 0
    field_simp [hpi]
    norm_num
  have hx : xTildeVal ∈ schwDomain4D ((2 : ℝ) ^ 2 * lgtMass (8 * Real.pi) 1) :=
    (mem_schwDomain4D_iff _ xTildeVal).mpr ⟨by change (0 : ℝ) < 10; norm_num, hlapse_ne,
      by change Real.sin (Real.pi / 2) ≠ 0; simp⟩
  let xTilde : schwDomain4D ((2 : ℝ) ^ 2 * lgtMass (8 * Real.pi) 1) := ⟨xTildeVal, hx⟩
  refine ⟨Φ, hcoord, hx, ?_⟩
  have h0 := hpb xTilde 0 0
  have h1 := hpb xTilde 1 1
  have h2 := hpb xTilde 2 2
  dsimp only at h0 h1 h2
  have h0' : (lgtMetric4D 2 (2 * (8 * Real.pi)) 1) (Φ xTilde)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Φ xTilde
        (coordVec _ 0 xTilde))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Φ xTilde
        (coordVec _ 0 xTilde)) = -(1 / 5) := by
    rw [h0]; simp only [↓reduceIte]
    change -(1 - 2 ^ 2 * (8 * Real.pi) / (4 * Real.pi * 1 ^ 2 * 10)) = -(1 / 5)
    field_simp [hpi]; norm_num
  have h1' : (lgtMetric4D 2 (2 * (8 * Real.pi)) 1) (Φ xTilde)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Φ xTilde
        (coordVec _ 1 xTilde))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Φ xTilde
        (coordVec _ 1 xTilde)) = 80 := by
    rw [h1]; simp only [↓reduceIte]
    change 2 ^ 4 * (1 - 2 ^ 2 * (8 * Real.pi) / (4 * Real.pi * 1 ^ 2 * 10))⁻¹ = 80
    field_simp [hpi]; norm_num
  have h2' : (lgtMetric4D 2 (2 * (8 * Real.pi)) 1) (Φ xTilde)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Φ xTilde
        (coordVec _ 2 xTilde))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Φ xTilde
        (coordVec _ 2 xTilde)) = 400 := by
    rw [h2]; simp only [↓reduceIte]
    change (2 : ℝ) ^ 2 * (10 : ℝ) ^ 2 = 400
    norm_num
  refine ⟨h0', by norm_num, h1', ?_, h2', by norm_num⟩
  have hpaper : (1 - (8 * Real.pi) / (4 * Real.pi * (1 : ℝ) ^ 2 * 10))⁻¹ = 5 / 4 := by
    field_simp [hpi]; norm_num
  rw [hpaper]
  norm_num

end KretschmannRadialDistinction

section ShadowNonVacuityWitness

/-- Joint non-vacuity witness at `A₀ = 2, m_S = 8 π, m_P = 1`:
`M = 1`, `r_h = 8`, `r_ph = 12`, `f(12) = 1 / 12 > 0`, `r_sh = 24 √3`, and
`(0, 12, π / 2, 0) ∈ lgtExterior4D 2 (8 π) 1`. -/
theorem shadow_nonvacuity_witness :
    let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 12, Real.pi / 2, 0]
    lgtMass (8 * Real.pi) 1 = 1 ∧
      lgtHorizon 2 (8 * Real.pi) 1 = 8 ∧
      lgtPhotonRadius 2 (8 * Real.pi) 1 = 12 ∧
      lgtLapse 2 (8 * Real.pi) 1 12 = 1 / 12 ∧
      0 < lgtLapse 2 (8 * Real.pi) 1 12 ∧
      lgtShadowRadius 2 (8 * Real.pi) 1 = 24 * Real.sqrt 3 ∧
      x ∈ lgtExterior4D 2 (8 * Real.pi) 1 := by
  intro x
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hM : lgtMass (8 * Real.pi) 1 = 1 := by
    rw [lgtMass_def]
    field_simp [hpi]
  have hr_h : lgtHorizon 2 (8 * Real.pi) 1 = 8 := by
    rw [lgtHorizon_eq_mass, hM]
    norm_num
  have hr_ph : lgtPhotonRadius 2 (8 * Real.pi) 1 = 12 := by
    rw [lgtPhotonRadius_eq_mass, hM]
    norm_num
  have hf12 : lgtLapse 2 (8 * Real.pi) 1 12 = 1 / 12 := by
    rw [lgtLapse_eq_mass, hM]
    norm_num
  have hf12_pos : 0 < lgtLapse 2 (8 * Real.pi) 1 12 := by
    rw [hf12]
    norm_num
  have hr_sh : lgtShadowRadius 2 (8 * Real.pi) 1 = 24 * Real.sqrt 3 := by
    rw [(lgtShadowRadius_eq_criticalImpact (by norm_num)
      (mul_pos (by norm_num) Real.pi_pos).ne' one_ne_zero).2, hM]
    ring
  have hx_mem : x ∈ lgtExterior4D 2 (8 * Real.pi) 1 := by
    rw [mem_lgtExterior4D_iff]
    refine ⟨?_, ?_, ?_⟩
    · change (0 : ℝ) < 12
      norm_num
    · change 0 < lgtLapse 2 (8 * Real.pi) 1 12
      exact hf12_pos
    · change Real.sin (Real.pi / 2) ≠ 0
      simp
  exact ⟨hM, hr_h, hr_ph, hf12, hf12_pos, hr_sh, hx_mem⟩

end ShadowNonVacuityWitness

end Papers.arxiv_2504_04331

end

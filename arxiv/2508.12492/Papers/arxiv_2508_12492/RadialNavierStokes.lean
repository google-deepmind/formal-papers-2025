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

public import PaperLib.Analysis.CompressibleEuler.RadialEquations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 3D Navier–Stokes–Poisson System, Spherical Reduction, and Exact Benchmarks

Formalization of Section 1 of Nedeljkov and Ružičić (`arXiv:2508.12492v1`,
`Gravitational_collapse_HE_v2.tex` lines 95–206), together with non-vacuity and benchmark PDE
solutions:

1. **3D Navier–Stokes–Poisson viscous stress and spherical reduction**:
   - Radial viscous stress tensor `viscousStressEntry` parameterized by `cVisc : ℝ` (`cVisc = 2` for
     `S = μ(∇u + ∇uᵀ)` matching the `2 t` factor in the radial Navier–Stokes–Poisson system,
     `cVisc = 1` for `(1/2) μ(∇u + ∇uᵀ)`, and `cVisc = 0` for the inviscid Euler–Poisson system),
     verified against the symmetric Fréchet Jacobian of `CompressibleEuler.radialVectorField`.
   - Exact multivariable Fréchet divergence `radialViscousStressDiv` at `x ≠ 0` in
     `EuclideanSpace ℝ (Fin 3)` and one-dimensional radial derivative identity
     `hasDerivAt_radial_visc_inner` matching `∂_r (∂_r u + (2 / r) u)`.
   - Cumulative gravitational mass `gravityMass`, radial gravitational force `radialGravityForce`,
     radial Navier–Stokes–Poisson residuals `radialNSPMassRes` and `radialNSPMomRes`, classical
     solution predicates `IsRadialNSPSolOn`, `IsRadialNSPSol`, `radSys_A`, `eulerPoisson_A`, and
     full 3D-to-1D radial PDE equivalence `isRadialNSPSolOn_iff_threeDNSP`.
2. **Exact PDE benchmarks**:
   - Negative non-tautology check `not_isRadialNSPSol_const_unit` showing static uniform density
     fails `IsRadialNSPSol`.
   - Homologous solution `(homologousRho, homologousU)` solving `IsRadialNSPSolOn A cVisc` on
     `r > 0, t > 0` for all `A, cVisc : ℝ`.
   - Singular isothermal sphere `(isothermalSphereRho, 0)` with `ρ(r, t) = 2 / r²` solving the
     inviscid isothermal Euler–Poisson system `eulerPoisson_A 1` on `r > 0, t > 0`.

## Main declarations

- `Papers.arxiv_2508_12492.viscousStressEntry`,
  `Papers.arxiv_2508_12492.viscousStressEntry_eq_symm_fderiv`,
  `Papers.arxiv_2508_12492.radialViscousStressDiv`,
  `Papers.arxiv_2508_12492.hasDerivAt_radial_visc_inner`
- `Papers.arxiv_2508_12492.gravityMass`, `Papers.arxiv_2508_12492.radialGravityForce`,
  `Papers.arxiv_2508_12492.radialNSPMassRes`, `Papers.arxiv_2508_12492.radialNSPMomRes`,
  `Papers.arxiv_2508_12492.IsRadialNSPSolOn`, `Papers.arxiv_2508_12492.IsRadialNSPSol`,
  `Papers.arxiv_2508_12492.radSys_A`, `Papers.arxiv_2508_12492.eulerPoisson_A`,
  `Papers.arxiv_2508_12492.isRadialNSPSolOn_iff_threeDNSP`
- `Papers.arxiv_2508_12492.homologousRho`, `Papers.arxiv_2508_12492.homologousU`,
  `Papers.arxiv_2508_12492.isRadialNSPSolOn_homologous`,
  `Papers.arxiv_2508_12492.isothermalSphereRho`,
  `Papers.arxiv_2508_12492.eulerPoisson_isothermalSphere`

## Source correspondence

Corresponds to `Gravitational_collapse_HE_v2.tex`:
- Section 1: `viscousStressEntry`,
  `radialViscousStressDiv`, `hasDerivAt_radial_visc_inner`, `gravityMass`, `radialGravityForce`,
  `radialNSPMassRes`, `radialNSPMomRes`, `IsRadialNSPSolOn`, `radSys_A`, `eulerPoisson_A`,
  `isRadialNSPSolOn_iff_threeDNSP`.
- Section 2 & Section 3.2 benchmarks: `homologousRho`, `homologousU`,
  `isRadialNSPSolOn_homologous`, `isothermalSphereRho`, `eulerPoisson_isothermalSphere`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_12492

open Filter MeasureTheory Topology

/-! ### 1. Viscous Stress Tensor and 3D Navier–Stokes–Poisson System -/

section ViscousStress

/-- The `(i, j)`-entry of the radial viscous stress tensor
`cVisc * (1/2) * μ * (∇u + (∇u)ᵀ)` for a radial velocity field `u(‖x‖) ω(x)` on `ℝ³` with
radial derivative `ur`. Setting `cVisc = 2` gives `μ(∇u + (∇u)ᵀ)` (matching the radial viscosity
coefficient `2t`), while `cVisc = 1` gives `(1/2)μ(∇u + (∇u)ᵀ)` and `cVisc = 0` is inviscid. -/
def viscousStressEntry (cVisc μ : ℝ) (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (ur : ℝ) (i j : Fin 3) : ℝ :=
  let ω := CompressibleEuler.radialUnitDir x
  cVisc * μ * (ur * ω.ofLp i * ω.ofLp j +
    (u ‖x‖ / ‖x‖) * ((if i = j then (1 : ℝ) else 0) - ω.ofLp i * ω.ofLp j))

theorem viscousStressEntry_def (cVisc μ : ℝ) (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (ur : ℝ) (i j : Fin 3) :
    viscousStressEntry cVisc μ u x ur i j =
      cVisc * μ *
        (ur * (CompressibleEuler.radialUnitDir x).ofLp i *
            (CompressibleEuler.radialUnitDir x).ofLp j +
          (u ‖x‖ / ‖x‖) *
            ((if i = j then (1 : ℝ) else 0) -
              (CompressibleEuler.radialUnitDir x).ofLp i *
                (CompressibleEuler.radialUnitDir x).ofLp j)) :=
  rfl

@[simp]
theorem viscousStressEntry_zero_cVisc (μ : ℝ) (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (ur : ℝ) (i j : Fin 3) :
    viscousStressEntry 0 μ u x ur i j = 0 := by
  simp [viscousStressEntry_def]

@[simp]
theorem viscousStressEntry_zero_mu (cVisc : ℝ) (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (ur : ℝ) (i j : Fin 3) :
    viscousStressEntry cVisc 0 u x ur i j = 0 := by
  simp [viscousStressEntry_def]

/-- Symmetry of the radial viscous stress tensor: `S_{ij} = S_{ji}`. -/
theorem viscousStressEntry_symm (cVisc μ : ℝ) (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (ur : ℝ) (i j : Fin 3) :
    viscousStressEntry cVisc μ u x ur i j = viscousStressEntry cVisc μ u x ur j i := by
  rw [viscousStressEntry_def, viscousStressEntry_def]
  simp only [eq_comm (a := j) (b := i)]
  ring

/-- For a radial vector field `u(x) = u(‖x‖) ω(x)` with `HasDerivAt u ur ‖x‖` at `x ≠ 0`,
`cVisc * (1/2) * μ * (∂_j u_i + ∂_i u_j)` equals `viscousStressEntry cVisc μ u x ur i j`. -/
theorem viscousStressEntry_eq_symm_fderiv {cVisc μ ur : ℝ} {u : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hu : HasDerivAt u ur ‖x‖) (i j : Fin 3) :
    cVisc * (1 / 2) * μ *
        ((fderiv ℝ (CompressibleEuler.radialVectorField u) x (EuclideanSpace.single j 1)).ofLp i +
         (fderiv ℝ (CompressibleEuler.radialVectorField u) x (EuclideanSpace.single i 1)).ofLp j) =
      viscousStressEntry cVisc μ u x ur i j := by
  rw [CompressibleEuler.radialVectorField_partial_entry hx hu i j,
    CompressibleEuler.radialVectorField_partial_entry hx hu j i,
    viscousStressEntry_def]
  simp only [eq_comm (a := j) (b := i)]
  ring

private lemma radialVectorField_one_eq_radialUnitDir :
    CompressibleEuler.radialVectorField (fun _ : ℝ ↦ (1 : ℝ)) =
      (CompressibleEuler.radialUnitDir :
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) := by
  ext y k
  rw [CompressibleEuler.radialVectorField_def, one_smul]

private lemma hasFDerivAt_radialUnitDir_coord {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (k : Fin 3) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (CompressibleEuler.radialUnitDir y).ofLp k)
      ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k).comp
        (fderiv ℝ (CompressibleEuler.radialVectorField (fun _ : ℝ ↦ (1 : ℝ))) x)) x := by
  have hrad : HasFDerivAt
      (CompressibleEuler.radialVectorField (fun _ : ℝ ↦ (1 : ℝ)))
      (fderiv ℝ (CompressibleEuler.radialVectorField (fun _ : ℝ ↦ (1 : ℝ))) x) x := by
    have h0 := CompressibleEuler.hasFDerivAt_radialVectorField hx (hasDerivAt_const ‖x‖ (1 : ℝ))
    rw [h0.fderiv]
    exact h0
  have hcomp := (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt.comp x hrad
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards with y
  rw [Function.comp_apply, PiLp.proj_apply, radialVectorField_one_eq_radialUnitDir]

private lemma fderiv_radialUnitDir_coord_single {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (k j : Fin 3) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (CompressibleEuler.radialUnitDir y).ofLp k) x
        (EuclideanSpace.single j 1) =
      (((if k = j then (1 : ℝ) else 0) -
        (CompressibleEuler.radialUnitDir x).ofLp k *
          (CompressibleEuler.radialUnitDir x).ofLp j) / ‖x‖) := by
  rw [(hasFDerivAt_radialUnitDir_coord hx k).fderiv]
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply]
  rw [CompressibleEuler.radialVectorField_partial_entry hx (hasDerivAt_const ‖x‖ (1 : ℝ)) k j]
  ring

private lemma hasFDerivAt_viscousStressEntry {cVisc μ' u'' : ℝ} {μ u ur : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hμ : HasDerivAt μ μ' ‖x‖)
    (hu : HasDerivAt u (ur ‖x‖) ‖x‖) (hur : HasDerivAt ur u'' ‖x‖) (i j : Fin 3) :
    let a : ℝ → ℝ := fun r ↦ μ r * (ur r - u r / r)
    let q' : ℝ := (ur ‖x‖ * ‖x‖ - u ‖x‖ * 1) / ‖x‖ ^ 2
    let a' : ℝ := μ' * (ur ‖x‖ - u ‖x‖ / ‖x‖) + μ ‖x‖ * (u'' - q')
    let b' : ℝ := μ' * (u ‖x‖ / ‖x‖) + μ ‖x‖ * q'
    let Dωi := fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (CompressibleEuler.radialUnitDir y).ofLp i) x
    let Dωj := fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (CompressibleEuler.radialUnitDir y).ofLp j) x
    let Dωij := (CompressibleEuler.radialUnitDir x).ofLp i • Dωj +
      (CompressibleEuler.radialUnitDir x).ofLp j • Dωi
    let Da := a' • innerSL ℝ (CompressibleEuler.radialUnitDir x)
    let Db := b' • innerSL ℝ (CompressibleEuler.radialUnitDir x)
    HasFDerivAt (fun y ↦ viscousStressEntry cVisc (μ ‖y‖) u y (ur ‖y‖) i j)
      (cVisc • ((a ‖x‖ • Dωij +
          ((CompressibleEuler.radialUnitDir x).ofLp i *
            (CompressibleEuler.radialUnitDir x).ofLp j) • Da) +
          (if i = j then (1 : ℝ) else 0) • Db)) x := by
  intro a q' a' b' Dωi Dωj Dωij Da Db
  let b : ℝ → ℝ := fun r ↦ μ r * (u r / r)
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hq : HasDerivAt (fun r ↦ u r / r) q' ‖x‖ := hu.div (hasDerivAt_id ‖x‖) hnx
  have ha : HasDerivAt a a' ‖x‖ := hμ.mul (hur.sub hq)
  have hb : HasDerivAt b b' ‖x‖ := hμ.mul hq
  have haF : HasFDerivAt (CompressibleEuler.radialScalarField a) Da x :=
    CompressibleEuler.hasFDerivAt_radialScalarField hx ha
  have hbF : HasFDerivAt (CompressibleEuler.radialScalarField b) Db x :=
    CompressibleEuler.hasFDerivAt_radialScalarField hx hb
  have hωi : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (CompressibleEuler.radialUnitDir y).ofLp i) Dωi x := by
    have h0 := hasFDerivAt_radialUnitDir_coord hx i
    dsimp only [Dωi]
    rw [h0.fderiv]
    exact h0
  have hωj : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (CompressibleEuler.radialUnitDir y).ofLp j) Dωj x := by
    have h0 := hasFDerivAt_radialUnitDir_coord hx j
    dsimp only [Dωj]
    rw [h0.fderiv]
    exact h0
  have hωij : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (CompressibleEuler.radialUnitDir y).ofLp i *
          (CompressibleEuler.radialUnitDir y).ofLp j) Dωij x :=
    hωi.mul hωj
  have hterm1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        a ‖y‖ * ((CompressibleEuler.radialUnitDir y).ofLp i *
          (CompressibleEuler.radialUnitDir y).ofLp j))
      (a ‖x‖ • Dωij +
        ((CompressibleEuler.radialUnitDir x).ofLp i *
          (CompressibleEuler.radialUnitDir x).ofLp j) • Da) x :=
    haF.mul hωij
  have hterm2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ b ‖y‖ * (if i = j then (1 : ℝ) else 0))
      ((if i = j then (1 : ℝ) else 0) • Db) x :=
    hbF.mul_const (if i = j then (1 : ℝ) else 0)
  have hsum := (hterm1.add hterm2).const_mul cVisc
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards with y
  rw [viscousStressEntry_def]
  dsimp only [a, b, Pi.add_apply]
  ring

/-- Exact radial divergence of the `i`-th row of the 3D viscous stress tensor at `x ≠ 0`:
`∑ j, ∂_{x_j} S_{ij}(x) = cVisc * (μ'(r) u'(r) + μ(r)(u''(r) + 2/r u'(r) - 2/r^2 u(r))) ω_i(x)`.
-/
theorem radialViscousStressDiv {cVisc μ' u'' : ℝ} {μ u ur : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hμ : HasDerivAt μ μ' ‖x‖)
    (hu : HasDerivAt u (ur ‖x‖) ‖x‖) (hur : HasDerivAt ur u'' ‖x‖) (i : Fin 3) :
    ∑ j : Fin 3,
        fderiv ℝ (fun y ↦ viscousStressEntry cVisc (μ ‖y‖) u y (ur ‖y‖) i j) x
          (EuclideanSpace.single j 1) =
      cVisc *
        (μ' * ur ‖x‖ +
          μ ‖x‖ * (u'' + 2 / ‖x‖ * ur ‖x‖ - 2 / ‖x‖ ^ 2 * u ‖x‖)) *
        (CompressibleEuler.radialUnitDir x).ofLp i := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let ω : Fin 3 → ℝ := fun k ↦ (CompressibleEuler.radialUnitDir x).ofLp k
  have hωsq : ∑ j : Fin 3, (ω j) ^ 2 = 1 := CompressibleEuler.sum_sq_radialUnitDir hx
  let q' : ℝ := (ur ‖x‖ * ‖x‖ - u ‖x‖ * 1) / ‖x‖ ^ 2
  let aVal : ℝ := μ ‖x‖ * (ur ‖x‖ - u ‖x‖ / ‖x‖)
  let a' : ℝ := μ' * (ur ‖x‖ - u ‖x‖ / ‖x‖) + μ ‖x‖ * (u'' - q')
  let b' : ℝ := μ' * (u ‖x‖ / ‖x‖) + μ ‖x‖ * q'
  have hterm : ∀ j : Fin 3,
      fderiv ℝ (fun y ↦ viscousStressEntry cVisc (μ ‖y‖) u y (ur ‖y‖) i j) x
          (EuclideanSpace.single j 1) =
        cVisc * (a' * ω i * (ω j) ^ 2 +
          aVal * ((if i = j then (1 : ℝ) else 0) * ω j / ‖x‖ - ω i * (ω j) ^ 2 / ‖x‖ +
            ω i * (1 - (ω j) ^ 2) / ‖x‖) +
          b' * (if i = j then (1 : ℝ) else 0) * ω j) := by
    intro j
    rw [(hasFDerivAt_viscousStressEntry hx hμ hu hur i j).fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
    rw [fderiv_radialUnitDir_coord_single hx i j, fderiv_radialUnitDir_coord_single hx j j]
    simp only [↓reduceIte]
    change cVisc * (aVal * (ω i * ((1 - ω j * ω j) / ‖x‖) +
        ω j * (((if i = j then (1 : ℝ) else 0) - ω i * ω j) / ‖x‖)) +
        ω i * ω j * (a' * ω j) + (if i = j then (1 : ℝ) else 0) * (b' * ω j)) = _
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum]
  have hs1 : (∑ j : Fin 3, a' * ω i * (ω j) ^ 2) = a' * ω i := by
    rw [← Finset.mul_sum, hωsq, mul_one]
  have hs2 : (∑ j : Fin 3, (if i = j then (1 : ℝ) else 0) * ω j / ‖x‖) = ω i / ‖x‖ := by
    rw [← Finset.sum_div]; simp
  have hs3 : (∑ j : Fin 3, ω i * (ω j) ^ 2 / ‖x‖) = ω i / ‖x‖ := by
    rw [← Finset.sum_div, ← Finset.mul_sum, hωsq, mul_one]
  have hs4 : (∑ j : Fin 3, ω i * (1 - (ω j) ^ 2) / ‖x‖) = 2 * ω i / ‖x‖ := by
    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hωsq]
    ring
  have hs5 : (∑ j : Fin 3, b' * (if i = j then (1 : ℝ) else 0) * ω j) = b' * ω i := by
    simp only [mul_assoc, ← Finset.mul_sum]; simp
  have hsum_split : (∑ j : Fin 3,
      (a' * ω i * (ω j) ^ 2 +
        aVal * ((if i = j then (1 : ℝ) else 0) * ω j / ‖x‖ - ω i * (ω j) ^ 2 / ‖x‖ +
          ω i * (1 - (ω j) ^ 2) / ‖x‖) +
        b' * (if i = j then (1 : ℝ) else 0) * ω j)) =
      a' * ω i + aVal * (2 * ω i / ‖x‖) + b' * ω i := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hs1, hs2, hs3, hs4, hs5]
    ring
  rw [hsum_split]
  dsimp only [aVal, a', b', q', ω]
  field_simp [hnx]
  ring

/-- Radial derivative identity `(u'(r) + (2 / r) u(r))' = u''(r) + (2 / r) u'(r) - (2 / r²) u(r)`
at `r ≠ 0`, matching `∂_r (∂_r u + (2 / r) u)` in the radial Navier–Stokes–Poisson equation. -/
theorem hasDerivAt_radial_visc_inner {u ur : ℝ → ℝ} {r urr : ℝ} (hr : r ≠ 0)
    (hu : HasDerivAt u (ur r) r) (hur : HasDerivAt ur urr r) :
    HasDerivAt (fun s ↦ ur s + 2 / s * u s) (urr + 2 / r * ur r - 2 / r ^ 2 * u r) r := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ 2 / s) (-2 / r ^ 2) r := by
    refine (((hasDerivAt_inv hr).const_mul (2 : ℝ)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ div_eq_mul_inv 2 s)
    field_simp [hr]
  refine (hur.add (hdiv.mul hu)).congr_deriv ?_
  ring

/-- Cumulative gravitational mass `g(r, t) = ∫ s in 0..r, s ^ 2 * ρ s t`. -/
def gravityMass (ρ : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s t

theorem gravityMass_def (ρ : ℝ → ℝ → ℝ) (r t : ℝ) :
    gravityMass ρ r t = ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s t := rfl

@[simp]
theorem gravityMass_zero_left (ρ : ℝ → ℝ → ℝ) (t : ℝ) : gravityMass ρ 0 t = 0 := by
  simp [gravityMass_def]

/-- Radial gravitational force `f(r, t) = -(1 / r ^ 2) * g(r, t)`. -/
def radialGravityForce (ρ : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  -(1 / r ^ 2) * gravityMass ρ r t

theorem radialGravityForce_def (ρ : ℝ → ℝ → ℝ) (r t : ℝ) :
    radialGravityForce ρ r t = -(1 / r ^ 2) * gravityMass ρ r t := rfl

@[simp]
theorem radialGravityForce_zero_left (ρ : ℝ → ℝ → ℝ) (t : ℝ) :
    radialGravityForce ρ 0 t = 0 := by
  simp [radialGravityForce_def]

/-- Radial Navier–Stokes–Poisson mass conservation residual `ρ_t + (ρ u)_r + (2 / r) ρ u`. -/
def radialNSPMassRes (r ρ u ρt ρr ur : ℝ) : ℝ :=
  CompressibleEuler.radialConservativeMassResidual 2 r ρ u ρt ρr ur

theorem radialNSPMassRes_def (r ρ u ρt ρr ur : ℝ) :
    radialNSPMassRes r ρ u ρt ρr ur = ρt + (ρr * u + ρ * ur) + 2 / r * (ρ * u) := by
  rw [radialNSPMassRes, CompressibleEuler.radialConservativeMassResidual_def]

theorem radialNSPMassRes_eq_radialMassResidual (r ρ u ρt ρr ur : ℝ) :
    radialNSPMassRes r ρ u ρt ρr ur = CompressibleEuler.radialMassResidual 2 r ρ u ρt ρr ur := by
  rw [radialNSPMassRes, CompressibleEuler.radialConservativeMassResidual_eq_radialMassResidual]

/-- Radial Navier–Stokes–Poisson momentum residual with pressure `p(ρ) = A * ρ`, viscosity
factor `cVisc * t`, and cumulative gravitational mass `g`. -/
def radialNSPMomRes (A cVisc t r ρ u ρt ρr ut ur urr g : ℝ) : ℝ :=
  (ρt * u + ρ * ut) + (ρr * u ^ 2 + 2 * ρ * u * ur) + 2 / r * (ρ * u ^ 2) + A * ρr -
    cVisc * t * (ρr * ur + ρ * (urr + 2 / r * ur - 2 / r ^ 2 * u)) + (1 / r ^ 2) * g * ρ

theorem radialNSPMomRes_def (A cVisc t r ρ u ρt ρr ut ur urr g : ℝ) :
    radialNSPMomRes A cVisc t r ρ u ρt ρr ut ur urr g =
      (ρt * u + ρ * ut) + (ρr * u ^ 2 + 2 * ρ * u * ur) + 2 / r * (ρ * u ^ 2) + A * ρr -
        cVisc * t * (ρr * ur + ρ * (urr + 2 / r * ur - 2 / r ^ 2 * u)) +
        (1 / r ^ 2) * g * ρ := rfl

theorem radialNSPMomRes_eq_conservative (A cVisc t r ρ u ρt ρr ut ur urr g : ℝ) :
    radialNSPMomRes A cVisc t r ρ u ρt ρr ut ur urr g =
      CompressibleEuler.radialConservativeMomentumResidual 2 r ρ u ρt ρr ut ur (A * ρr) -
        cVisc * t * (ρr * ur + ρ * (urr + 2 / r * ur - 2 / r ^ 2 * u)) +
        (1 / r ^ 2) * g * ρ := by
  rw [radialNSPMomRes_def, CompressibleEuler.radialConservativeMomentumResidual_def]

/-- Classical solution predicate for the radial Navier–Stokes–Poisson system with pressure
constant `A` and viscosity factor `cVisc` on `S ⊆ ℝ × ℝ`. -/
def IsRadialNSPSolOn (A cVisc : ℝ) (ρ u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, ∃ ρt ρr ut ur urr : ℝ,
    HasDerivAt (fun τ ↦ ρ p.1 τ) ρt p.2 ∧
      HasDerivAt (fun s ↦ ρ s p.2) ρr p.1 ∧
      HasDerivAt (fun τ ↦ u p.1 τ) ut p.2 ∧
      HasDerivAt (fun s ↦ u s p.2) ur p.1 ∧
      HasDerivAt (fun s ↦ deriv (fun ξ ↦ u ξ p.2) s) urr p.1 ∧
      IntervalIntegrable (fun s ↦ s ^ 2 * ρ s p.2) MeasureTheory.volume 0 p.1 ∧
      radialNSPMassRes p.1 (ρ p.1 p.2) (u p.1 p.2) ρt ρr ur = 0 ∧
      radialNSPMomRes A cVisc p.2 p.1 (ρ p.1 p.2) (u p.1 p.2) ρt ρr ut ur urr
        (gravityMass ρ p.1 p.2) = 0

theorem isRadialNSPSolOn_def (A cVisc : ℝ) (ρ u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    IsRadialNSPSolOn A cVisc ρ u S =
      (∀ p ∈ S, ∃ ρt ρr ut ur urr : ℝ,
        HasDerivAt (fun τ ↦ ρ p.1 τ) ρt p.2 ∧
          HasDerivAt (fun s ↦ ρ s p.2) ρr p.1 ∧
          HasDerivAt (fun τ ↦ u p.1 τ) ut p.2 ∧
          HasDerivAt (fun s ↦ u s p.2) ur p.1 ∧
          HasDerivAt (fun s ↦ deriv (fun ξ ↦ u ξ p.2) s) urr p.1 ∧
          IntervalIntegrable (fun s ↦ s ^ 2 * ρ s p.2) MeasureTheory.volume 0 p.1 ∧
          radialNSPMassRes p.1 (ρ p.1 p.2) (u p.1 p.2) ρt ρr ur = 0 ∧
          radialNSPMomRes A cVisc p.2 p.1 (ρ p.1 p.2) (u p.1 p.2) ρt ρr ut ur urr
            (gravityMass ρ p.1 p.2) = 0) :=
  rfl

@[simp, grind =]
theorem isRadialNSPSolOn_iff {A cVisc : ℝ} {ρ u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} :
    IsRadialNSPSolOn A cVisc ρ u S ↔
      ∀ p ∈ S, ∃ ρt ρr ut ur urr : ℝ,
        HasDerivAt (fun τ ↦ ρ p.1 τ) ρt p.2 ∧
          HasDerivAt (fun s ↦ ρ s p.2) ρr p.1 ∧
          HasDerivAt (fun τ ↦ u p.1 τ) ut p.2 ∧
          HasDerivAt (fun s ↦ u s p.2) ur p.1 ∧
          HasDerivAt (fun s ↦ deriv (fun ξ ↦ u ξ p.2) s) urr p.1 ∧
          IntervalIntegrable (fun s ↦ s ^ 2 * ρ s p.2) MeasureTheory.volume 0 p.1 ∧
          radialNSPMassRes p.1 (ρ p.1 p.2) (u p.1 p.2) ρt ρr ur = 0 ∧
          radialNSPMomRes A cVisc p.2 p.1 (ρ p.1 p.2) (u p.1 p.2) ρt ρr ut ur urr
            (gravityMass ρ p.1 p.2) = 0 :=
  Iff.rfl

/-- Classical solution predicate on the full radial half-plane `{ (r, t) | 0 < r ∧ 0 < t }`. -/
def IsRadialNSPSol (A cVisc : ℝ) (ρ u : ℝ → ℝ → ℝ) : Prop :=
  IsRadialNSPSolOn A cVisc ρ u {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}

theorem isRadialNSPSol_def (A cVisc : ℝ) (ρ u : ℝ → ℝ → ℝ) :
    IsRadialNSPSol A cVisc ρ u =
      IsRadialNSPSolOn A cVisc ρ u {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  rfl

@[simp, grind =]
theorem isRadialNSPSol_iff {A cVisc : ℝ} {ρ u : ℝ → ℝ → ℝ} :
    IsRadialNSPSol A cVisc ρ u ↔
      IsRadialNSPSolOn A cVisc ρ u {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  Iff.rfl

/-- Specialization of the radial Navier–Stokes–Poisson system to `cVisc = 2` (`μ(ρ) = t ρ`,
`S = μ(∇u + ∇uᵀ)`) and pressure coefficient `A ∈ {0, 1}`. -/
def radSys_A (A : ℝ) (ρ u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  (A = 0 ∨ A = 1) ∧ IsRadialNSPSolOn A 2 ρ u S

theorem radSys_A_def (A : ℝ) (ρ u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    radSys_A A ρ u S = ((A = 0 ∨ A = 1) ∧ IsRadialNSPSolOn A 2 ρ u S) :=
  rfl

@[simp, grind =]
theorem radSys_A_iff {A : ℝ} {ρ u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} :
    radSys_A A ρ u S ↔ (A = 0 ∨ A = 1) ∧ IsRadialNSPSolOn A 2 ρ u S :=
  Iff.rfl

/-- Specialization to the inviscid Euler–Poisson system (`cVisc = 0`) with `A ∈ {0, 1}`. -/
def eulerPoisson_A (A : ℝ) (ρ u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  (A = 0 ∨ A = 1) ∧ IsRadialNSPSolOn A 0 ρ u S

theorem eulerPoisson_A_def (A : ℝ) (ρ u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    eulerPoisson_A A ρ u S = ((A = 0 ∨ A = 1) ∧ IsRadialNSPSolOn A 0 ρ u S) :=
  rfl

@[simp, grind =]
theorem eulerPoisson_A_iff {A : ℝ} {ρ u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} :
    eulerPoisson_A A ρ u S ↔ (A = 0 ∨ A = 1) ∧ IsRadialNSPSolOn A 0 ρ u S :=
  Iff.rfl

/-- 3D mass conservation residual evaluated on the radial lift `(ρ(‖x‖, t), u(‖x‖, t) ω(x))`. -/
def threeDNSPMassRes (ρ u : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  CompressibleEuler.multiDMassResidual (ρ ‖x‖ t)
    (deriv (fun τ ↦ CompressibleEuler.radialScalarField (fun s ↦ ρ s τ) x) t)
    (fun i ↦ (CompressibleEuler.radialVectorField (fun s ↦ u s t) x).ofLp i)
    (fun i ↦ fderiv ℝ (CompressibleEuler.radialScalarField (fun s ↦ ρ s t)) x
      (EuclideanSpace.single i 1))
    (fun i j ↦ (fderiv ℝ (CompressibleEuler.radialVectorField (fun s ↦ u s t)) x
      (EuclideanSpace.single j 1)).ofLp i)

theorem threeDNSPMassRes_def (ρ u : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    threeDNSPMassRes ρ u x t =
      CompressibleEuler.multiDMassResidual (ρ ‖x‖ t)
        (deriv (fun τ ↦ CompressibleEuler.radialScalarField (fun s ↦ ρ s τ) x) t)
        (fun i ↦ (CompressibleEuler.radialVectorField (fun s ↦ u s t) x).ofLp i)
        (fun i ↦ fderiv ℝ (CompressibleEuler.radialScalarField (fun s ↦ ρ s t)) x
          (EuclideanSpace.single i 1))
        (fun i j ↦ (fderiv ℝ (CompressibleEuler.radialVectorField (fun s ↦ u s t)) x
          (EuclideanSpace.single j 1)).ofLp i) :=
  rfl

/-- `i`-th component of the 3D Navier–Stokes–Poisson momentum residual evaluated on the radial lift
`(ρ(‖x‖, t), u(‖x‖, t) ω(x))` with viscosity `μ = t ρ` and pressure `p = A ρ`. -/
def threeDNSPMomRes (A cVisc : ℝ) (ρ u : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (i : Fin 3) : ℝ :=
  CompressibleEuler.multiDMomentumResidual (ρ ‖x‖ t)
    (deriv (fun τ ↦ CompressibleEuler.radialScalarField (fun s ↦ ρ s τ) x) t)
    (fun j ↦ (CompressibleEuler.radialVectorField (fun s ↦ u s t) x).ofLp j)
    (fun j ↦ deriv (fun τ ↦ (CompressibleEuler.radialVectorField (fun s ↦ u s τ) x).ofLp j) t)
    (fun j ↦ fderiv ℝ (CompressibleEuler.radialScalarField (fun s ↦ ρ s t)) x
      (EuclideanSpace.single j 1))
    (fun j ↦ fderiv ℝ (CompressibleEuler.radialScalarField (fun s ↦ A * ρ s t)) x
      (EuclideanSpace.single j 1))
    (fun k j ↦ (fderiv ℝ (CompressibleEuler.radialVectorField (fun s ↦ u s t)) x
      (EuclideanSpace.single j 1)).ofLp k) i -
    ∑ j : Fin 3,
      fderiv ℝ (fun y ↦ viscousStressEntry cVisc (t * ρ ‖y‖ t) (fun s ↦ u s t) y
        (deriv (fun ξ ↦ u ξ t) ‖y‖) i j) x (EuclideanSpace.single j 1) -
    ρ ‖x‖ t * (radialGravityForce ρ ‖x‖ t * (CompressibleEuler.radialUnitDir x).ofLp i)

theorem threeDNSPMomRes_def (A cVisc : ℝ) (ρ u : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (i : Fin 3) :
    threeDNSPMomRes A cVisc ρ u x t i =
      CompressibleEuler.multiDMomentumResidual (ρ ‖x‖ t)
        (deriv (fun τ ↦ CompressibleEuler.radialScalarField (fun s ↦ ρ s τ) x) t)
        (fun j ↦ (CompressibleEuler.radialVectorField (fun s ↦ u s t) x).ofLp j)
        (fun j ↦
          deriv (fun τ ↦ (CompressibleEuler.radialVectorField (fun s ↦ u s τ) x).ofLp j) t)
        (fun j ↦ fderiv ℝ (CompressibleEuler.radialScalarField (fun s ↦ ρ s t)) x
          (EuclideanSpace.single j 1))
        (fun j ↦ fderiv ℝ (CompressibleEuler.radialScalarField (fun s ↦ A * ρ s t)) x
          (EuclideanSpace.single j 1))
        (fun k j ↦ (fderiv ℝ (CompressibleEuler.radialVectorField (fun s ↦ u s t)) x
          (EuclideanSpace.single j 1)).ofLp k) i -
        ∑ j : Fin 3,
          fderiv ℝ (fun y ↦ viscousStressEntry cVisc (t * ρ ‖y‖ t) (fun s ↦ u s t) y
            (deriv (fun ξ ↦ u ξ t) ‖y‖) i j) x (EuclideanSpace.single j 1) -
        ρ ‖x‖ t * (radialGravityForce ρ ‖x‖ t * (CompressibleEuler.radialUnitDir x).ofLp i) :=
  rfl

private lemma deriv_radialScalarField_time {ρ : ℝ → ℝ → ℝ} {ρt : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hρt : HasDerivAt (fun τ ↦ ρ ‖x‖ τ) ρt t) :
    deriv (fun τ ↦ CompressibleEuler.radialScalarField (fun s ↦ ρ s τ) x) t = ρt := by
  have heq : (fun τ ↦ CompressibleEuler.radialScalarField (fun s ↦ ρ s τ) x) =
      fun τ ↦ ρ ‖x‖ τ := by
    ext τ; rw [CompressibleEuler.radialScalarField_def]
  rw [heq]
  exact hρt.deriv

private lemma deriv_radialVectorField_time {u : ℝ → ℝ → ℝ} {ut : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hut : HasDerivAt (fun τ ↦ u ‖x‖ τ) ut t)
    (j : Fin 3) :
    deriv (fun τ ↦ (CompressibleEuler.radialVectorField (fun s ↦ u s τ) x).ofLp j) t =
      ut * (CompressibleEuler.radialUnitDir x).ofLp j := by
  have heq : (fun τ ↦ (CompressibleEuler.radialVectorField (fun s ↦ u s τ) x).ofLp j) =
      fun τ ↦ u ‖x‖ τ * (CompressibleEuler.radialUnitDir x).ofLp j := by
    ext τ
    rw [CompressibleEuler.radialVectorField_def, PiLp.smul_apply, smul_eq_mul]
  rw [heq]
  exact (hut.mul_const _).deriv

/-- Reduction of the 3D mass residual on radial fields at `x ≠ 0` to `radialNSPMassRes`. -/
theorem threeDNSPMassRes_radial_eq {ρ u : ℝ → ℝ → ℝ} {ρt ρr ur t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (hρt : HasDerivAt (fun τ ↦ ρ ‖x‖ τ) ρt t)
    (hρr : HasDerivAt (fun s ↦ ρ s t) ρr ‖x‖)
    (hur : HasDerivAt (fun s ↦ u s t) ur ‖x‖) :
    threeDNSPMassRes ρ u x t = radialNSPMassRes ‖x‖ (ρ ‖x‖ t) (u ‖x‖ t) ρt ρr ur := by
  rw [threeDNSPMassRes_def, deriv_radialScalarField_time hρt,
    CompressibleEuler.multiDMassResidual_fderiv_radial_eq hx hρr hur,
    radialNSPMassRes_eq_radialMassResidual]
  norm_num

/-- Reduction of the `i`-th component of the 3D Navier–Stokes–Poisson momentum residual on radial
fields at `x ≠ 0` to `(ω_i(x)) * radialNSPMomRes`. -/
theorem threeDNSPMomRes_radial_eq {A cVisc ρt ρr ut ur urr t : ℝ} {ρ u : ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (hρt : HasDerivAt (fun τ ↦ ρ ‖x‖ τ) ρt t)
    (hρr : HasDerivAt (fun s ↦ ρ s t) ρr ‖x‖)
    (hut : HasDerivAt (fun τ ↦ u ‖x‖ τ) ut t)
    (hur : HasDerivAt (fun s ↦ u s t) ur ‖x‖)
    (hurr : HasDerivAt (fun s ↦ deriv (fun ξ ↦ u ξ t) s) urr ‖x‖) (i : Fin 3) :
    threeDNSPMomRes A cVisc ρ u x t i =
      (CompressibleEuler.radialUnitDir x).ofLp i *
        radialNSPMomRes A cVisc t ‖x‖ (ρ ‖x‖ t) (u ‖x‖ t) ρt ρr ut ur urr
          (gravityMass ρ ‖x‖ t) := by
  have hur_deriv : HasDerivAt (fun s ↦ u s t) (deriv (fun ξ ↦ u ξ t) ‖x‖) ‖x‖ := by
    rwa [hur.deriv]
  have hp : HasDerivAt (fun s ↦ A * ρ s t) (A * ρr) ‖x‖ := hρr.const_mul A
  have hμ : HasDerivAt (fun s ↦ t * ρ s t) (t * ρr) ‖x‖ := hρr.const_mul t
  have hut_congr :
      (fun j ↦ deriv (fun τ ↦ (CompressibleEuler.radialVectorField (fun s ↦ u s τ) x).ofLp j) t) =
        fun j ↦ ut * (CompressibleEuler.radialUnitDir x).ofLp j :=
    funext fun j ↦ deriv_radialVectorField_time hut j
  rw [threeDNSPMomRes_def, deriv_radialScalarField_time hρt, hut_congr,
    CompressibleEuler.multiDMomentumResidual_fderiv_radial_eq hx hρr hur hp i,
    radialViscousStressDiv hx hμ hur_deriv hurr i, hur.deriv, radialGravityForce_def,
    radialNSPMomRes_eq_conservative]
  norm_num
  ring

/-- Forward direction: any radial Navier–Stokes–Poisson solution on `S` satisfies the 3D mass and
momentum equations at every `(x, t)` with `x ≠ 0` and `(‖x‖, t) ∈ S`. -/
theorem isRadialNSPSolOn_imp_threeDNSP {A cVisc : ℝ} {ρ u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hsol : IsRadialNSPSolOn A cVisc ρ u S) {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : x ≠ 0) (hxt : (‖x‖, t) ∈ S) :
    threeDNSPMassRes ρ u x t = 0 ∧ ∀ i : Fin 3, threeDNSPMomRes A cVisc ρ u x t i = 0 := by
  obtain ⟨ρt, ρr, ut, ur, urr, hρt, hρr, hut, hur, hurr, _, hmass, hmom⟩ := hsol (‖x‖, t) hxt
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [threeDNSPMassRes_radial_eq hx hρt hρr hur, hmass]
  · rw [threeDNSPMomRes_radial_eq hx hρt hρr hut hur hurr i, hmom, mul_zero]

/-- Full 3D-to-1D spherical equivalence: under radial `C¹_t C^{1,2}_r` regularity and integrability
on `S ⊆ { (r, t) | 0 < r }`, `(ρ, u)` solves the radial Navier–Stokes–Poisson system on `S` if and
only if its 3D spherical lift satisfies the 3D mass and momentum PDE residuals at every `x ≠ 0` with
`(‖x‖, t) ∈ S`. -/
theorem isRadialNSPSolOn_iff_threeDNSP {A cVisc : ℝ} {ρ u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ S, 0 < p.1)
    (hReg : ∀ r t, (r, t) ∈ S →
      DifferentiableAt ℝ (fun τ ↦ ρ r τ) t ∧
      DifferentiableAt ℝ (fun s ↦ ρ s t) r ∧
      DifferentiableAt ℝ (fun τ ↦ u r τ) t ∧
      DifferentiableAt ℝ (fun s ↦ u s t) r ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun ξ ↦ u ξ t) s) r ∧
      IntervalIntegrable (fun s ↦ s ^ 2 * ρ s t) MeasureTheory.volume 0 r) :
    IsRadialNSPSolOn A cVisc ρ u S ↔
      ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
        x ≠ 0 → (‖x‖, t) ∈ S →
        threeDNSPMassRes ρ u x t = 0 ∧ ∀ i : Fin 3, threeDNSPMomRes A cVisc ρ u x t i = 0 := by
  constructor
  · intro hsol x t hx hxt
    exact isRadialNSPSolOn_imp_threeDNSP hsol hx hxt
  · intro h3D p hp
    rcases p with ⟨r, t⟩
    have hr : 0 < r := hS (r, t) hp
    obtain ⟨dρt, dρr, dut, dur, durr, hint⟩ := hReg r t hp
    let x : EuclideanSpace ℝ (Fin 3) := r • EuclideanSpace.single 0 (1 : ℝ)
    have hsingle : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simp [PiLp.norm_single]
    have hnx : ‖x‖ = r := by
      dsimp only [x]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hsingle, mul_one]
    have hx : x ≠ 0 := by
      rw [← norm_ne_zero_iff, hnx]
      exact hr.ne'
    have hxt : (‖x‖, t) ∈ S := by rwa [hnx]
    obtain ⟨hmass3D, hmom3D⟩ := h3D x t hx hxt
    have hρt : HasDerivAt (fun τ ↦ ρ ‖x‖ τ) (deriv (fun τ ↦ ρ r τ) t) t := hnx ▸ dρt.hasDerivAt
    have hρr : HasDerivAt (fun s ↦ ρ s t) (deriv (fun s ↦ ρ s t) r) ‖x‖ := hnx ▸ dρr.hasDerivAt
    have hut : HasDerivAt (fun τ ↦ u ‖x‖ τ) (deriv (fun τ ↦ u r τ) t) t := hnx ▸ dut.hasDerivAt
    have hur : HasDerivAt (fun s ↦ u s t) (deriv (fun s ↦ u s t) r) ‖x‖ := hnx ▸ dur.hasDerivAt
    have hurr : HasDerivAt (fun s ↦ deriv (fun ξ ↦ u ξ t) s)
        (deriv (fun s ↦ deriv (fun ξ ↦ u ξ t) s) r) ‖x‖ := hnx ▸ durr.hasDerivAt
    have hmass : radialNSPMassRes r (ρ r t) (u r t) (deriv (fun τ ↦ ρ r τ) t)
        (deriv (fun s ↦ ρ s t) r) (deriv (fun s ↦ u s t) r) = 0 := by
      have h1 := threeDNSPMassRes_radial_eq hx hρt hρr hur
      rw [hmass3D, hnx] at h1
      exact h1.symm
    have hω0 : (CompressibleEuler.radialUnitDir x).ofLp 0 = 1 := by
      rw [CompressibleEuler.radialUnitDir_def, hnx]
      simp only [x, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte]
      field_simp [hr.ne']
    have hmom : radialNSPMomRes A cVisc t r (ρ r t) (u r t) (deriv (fun τ ↦ ρ r τ) t)
        (deriv (fun s ↦ ρ s t) r) (deriv (fun τ ↦ u r τ) t) (deriv (fun s ↦ u s t) r)
        (deriv (fun s ↦ deriv (fun ξ ↦ u ξ t) s) r) (gravityMass ρ r t) = 0 := by
      have h2 := threeDNSPMomRes_radial_eq (A := A) (cVisc := cVisc) hx hρt hρr hut hur hurr 0
      rw [hmom3D 0, hω0, one_mul, hnx] at h2
      exact h2.symm
    exact ⟨_, _, _, _, _, dρt.hasDerivAt, dρr.hasDerivAt, dut.hasDerivAt, dur.hasDerivAt,
      durr.hasDerivAt, hint, hmass, hmom⟩

/-- Specialization of `isRadialNSPSolOn_iff_threeDNSP` to `{ (r, t) | 0 < r ∧ 0 < t }`. -/
theorem isRadialNSPSol_iff_threeDNSP {A cVisc : ℝ} {ρ u : ℝ → ℝ → ℝ}
    (hReg : ∀ r t, 0 < r → 0 < t →
      DifferentiableAt ℝ (fun τ ↦ ρ r τ) t ∧
      DifferentiableAt ℝ (fun s ↦ ρ s t) r ∧
      DifferentiableAt ℝ (fun τ ↦ u r τ) t ∧
      DifferentiableAt ℝ (fun s ↦ u s t) r ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun ξ ↦ u ξ t) s) r ∧
      IntervalIntegrable (fun s ↦ s ^ 2 * ρ s t) MeasureTheory.volume 0 r) :
    IsRadialNSPSol A cVisc ρ u ↔
      ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
        x ≠ 0 → 0 < t →
        threeDNSPMassRes ρ u x t = 0 ∧ ∀ i : Fin 3, threeDNSPMomRes A cVisc ρ u x t i = 0 := by
  rw [isRadialNSPSol_iff,
    isRadialNSPSolOn_iff_threeDNSP (S := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
      (fun ⟨_, _⟩ hp ↦ hp.1) (fun r t hp ↦ hReg r t hp.1 hp.2)]
  exact ⟨fun h x t hx ht ↦ h x t hx ⟨norm_pos_iff.mpr hx, ht⟩,
    fun h x t hx hxt ↦ h x t hx hxt.2⟩

/-- Negative non-tautology witness: constant positive density `ρ = 1` with zero velocity fails
`IsRadialNSPSol A cVisc` because gravitational attraction `g = r^3 / 3` is unbalanced. -/
theorem not_isRadialNSPSol_const_unit (A cVisc : ℝ) :
    ¬ IsRadialNSPSol A cVisc (fun _ _ ↦ 1) (fun _ _ ↦ 0) := by
  intro h
  obtain ⟨ρt, ρr, ut, ur, urr, hρt, hρr, hut, hur, hurr, _, _, hmom⟩ :=
    h (1, 1) ⟨zero_lt_one, zero_lt_one⟩
  have h1 : ρt = 0 := ((hasDerivAt_const 1 1).unique hρt).symm
  have h2 : ρr = 0 := ((hasDerivAt_const 1 1).unique hρr).symm
  have h3 : ut = 0 := ((hasDerivAt_const 1 0).unique hut).symm
  have h4 : ur = 0 := ((hasDerivAt_const 1 0).unique hur).symm
  have h5 : urr = 0 := by
    have hzero : (fun s : ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) s) = fun _ ↦ 0 := by ext s; simp
    rw [hzero] at hurr
    exact ((hasDerivAt_const 1 0).unique hurr).symm
  have hg : gravityMass (fun _ _ ↦ 1) 1 1 = 1 / 3 := by
    rw [gravityMass_def]; simp [integral_pow]; norm_num
  rw [h1, h2, h3, h4, h5, hg, radialNSPMomRes_def] at hmom
  norm_num at hmom

end ViscousStress

/-! ### 2. Exact Homologous and Singular Isothermal Sphere Benchmarks -/

section HomologousBenchmark

/-- Homologous density `ρ(r, t) = 2 / (3 t²)`. -/
def homologousRho (_r t : ℝ) : ℝ := 2 / (3 * t ^ 2)

theorem homologousRho_def (r t : ℝ) : homologousRho r t = 2 / (3 * t ^ 2) := rfl

/-- Homologous velocity `u(r, t) = 2 r / (3 t)`. -/
def homologousU (r t : ℝ) : ℝ := 2 * r / (3 * t)

theorem homologousU_def (r t : ℝ) : homologousU r t = 2 * r / (3 * t) := rfl

/-- Exact cumulative gravitational mass for the homologous density: `g(r, t) = 2 r³ / (9 t²)`. -/
theorem gravityMass_homologous (r t : ℝ) :
    gravityMass homologousRho r t = 2 * r ^ 3 / (9 * t ^ 2) := by
  rw [gravityMass_def]
  have heq : (fun s : ℝ ↦ s ^ 2 * homologousRho s t) = fun s ↦ (2 / (3 * t ^ 2)) * s ^ 2 := by
    ext s; rw [homologousRho_def]; ring
  rw [heq, intervalIntegral.integral_const_mul, integral_pow]
  ring

/-- The homologous profile `(2 / (3 t²), 2 r / (3 t))` is an exact solution of the radial
Navier–Stokes–Poisson system on `r > 0, t > 0` for all `A ∈ ℝ` and all `cVisc ∈ ℝ`. -/
theorem isRadialNSPSolOn_homologous (A cVisc : ℝ) :
    IsRadialNSPSolOn A cVisc homologousRho homologousU {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  rintro ⟨r, t⟩ ⟨hr, ht⟩
  have hρt : HasDerivAt (fun τ ↦ homologousRho r τ) (-4 / (3 * t ^ 3)) t := by
    refine (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht.ne')).const_mul (2 / 3 : ℝ) |>.congr_deriv
      ?_).congr_of_eventuallyEq (by filter_upwards with τ; simp [homologousRho_def]; ring)
    field_simp [ht.ne']; ring
  have hρr : HasDerivAt (fun s ↦ homologousRho s t) 0 r := by
    simpa [homologousRho_def] using hasDerivAt_const r (2 / (3 * t ^ 2))
  have hut : HasDerivAt (fun τ ↦ homologousU r τ) (-2 * r / (3 * t ^ 2)) t := by
    refine (((hasDerivAt_inv ht.ne').const_mul (2 * r / 3)).congr_deriv ?_).congr_of_eventuallyEq
      (by filter_upwards with τ; simp [homologousU_def]; ring)
    field_simp [ht.ne']
  have hur_at : ∀ s : ℝ, HasDerivAt (fun ξ ↦ homologousU ξ t) (2 / (3 * t)) s := fun s ↦ by
    refine (((hasDerivAt_id s).const_mul (2 / (3 * t))).congr_deriv ?_).congr_of_eventuallyEq
      (by filter_upwards with ξ; simp [homologousU_def]; ring)
    ring
  have hurr : HasDerivAt (fun s ↦ deriv (fun ξ ↦ homologousU ξ t) s) 0 r := by
    have hdc : (fun s ↦ deriv (fun ξ ↦ homologousU ξ t) s) = fun _ ↦ 2 / (3 * t) :=
      funext fun s ↦ (hur_at s).deriv
    rw [hdc]
    exact hasDerivAt_const r (2 / (3 * t))
  have hint : IntervalIntegrable (fun s ↦ s ^ 2 * homologousRho s t) MeasureTheory.volume 0 r :=
    Continuous.intervalIntegrable (by simp only [homologousRho_def]; fun_prop) 0 r
  refine ⟨-4 / (3 * t ^ 3), 0, -2 * r / (3 * t ^ 2), 2 / (3 * t), 0,
    hρt, hρr, hut, hur_at r, hurr, hint, ?_, ?_⟩
  · rw [radialNSPMassRes_def, homologousRho_def, homologousU_def]
    field_simp [hr.ne', ht.ne']; ring
  · rw [radialNSPMomRes_def, homologousRho_def, homologousU_def, gravityMass_homologous]
    field_simp [hr.ne', ht.ne']; ring

/-- The homologous profile `(2 / (3 t²), 2 r / (3 t))` satisfies `IsRadialNSPSol A cVisc`
for all `A, cVisc : ℝ`. -/
theorem isRadialNSPSol_homologous (A cVisc : ℝ) :
    IsRadialNSPSol A cVisc homologousRho homologousU :=
  isRadialNSPSolOn_homologous A cVisc

/-- Static singular isothermal sphere density `ρ(r, t) = 2 / r²`. -/
def isothermalSphereRho (r _t : ℝ) : ℝ := 2 / r ^ 2

theorem isothermalSphereRho_def (r t : ℝ) : isothermalSphereRho r t = 2 / r ^ 2 := rfl

private lemma ae_sq_mul_isothermalSphereRho (t : ℝ) :
    (fun s : ℝ ↦ s ^ 2 * isothermalSphereRho s t) =ᵐ[MeasureTheory.volume] fun _ ↦ (2 : ℝ) := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s (hs : s ≠ 0)
  rw [isothermalSphereRho_def]
  field_simp [hs]

/-- Cumulative gravitational mass for the singular isothermal sphere `2 / r²` is `g(r, t) = 2 r`. -/
theorem gravityMass_isothermalSphere (r t : ℝ) :
    gravityMass isothermalSphereRho r t = 2 * r := by
  rw [gravityMass_def,
    intervalIntegral.integral_congr_ae
      ((ae_sq_mul_isothermalSphereRho t).mp (Eventually.of_forall fun _ h _ ↦ h))]
  simp [mul_comm]

/-- The static singular isothermal sphere `(2 / r², 0)` solves the inviscid isothermal
Euler–Poisson system `eulerPoisson_A 1` on `{ (r, t) | 0 < r ∧ 0 < t }`. -/
theorem eulerPoisson_isothermalSphere :
    eulerPoisson_A 1 isothermalSphereRho (fun _ _ ↦ 0) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  refine ⟨Or.inr rfl, ?_⟩
  rintro ⟨r, t⟩ ⟨hr, _⟩
  have hρr : HasDerivAt (fun s : ℝ ↦ isothermalSphereRho s t) (-4 / r ^ 3) r := by
    refine (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).const_mul (2 : ℝ) |>.congr_deriv
      ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [isothermalSphereRho_def, div_eq_mul_inv])
    field_simp [hr.ne']; ring
  have hurr : HasDerivAt (fun s : ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) s) 0 r := by
    have hzero : (fun s : ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) s) = fun _ ↦ 0 := funext fun _ ↦ by simp
    rw [hzero]
    exact hasDerivAt_const r 0
  have hint : IntervalIntegrable (fun s ↦ s ^ 2 * isothermalSphereRho s t)
      MeasureTheory.volume 0 r :=
    (intervalIntegrable_const (c := (2 : ℝ))).congr_ae
      (ae_restrict_of_ae (ae_sq_mul_isothermalSphereRho t).symm)
  refine ⟨0, -4 / r ^ 3, 0, 0, 0, hasDerivAt_const t (isothermalSphereRho r t), hρr,
    hasDerivAt_const t 0, hasDerivAt_const r 0, hurr, hint, ?_, ?_⟩
  · rw [radialNSPMassRes_def]; ring
  · rw [radialNSPMomRes_def, isothermalSphereRho_def, gravityMass_isothermalSphere]
    field_simp [hr.ne']; ring

end HomologousBenchmark

end Papers.arxiv_2508_12492

end

end

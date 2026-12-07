module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, "Two-dimensional
   nonlinear Schrödinger equations with potential and dispersion given by arbitrary functions:
   Reductions and exact solutions", arXiv:2512.07382 (v2), https://arxiv.org/abs/2512.07382v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07382.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polar Coordinate Transformations and Reductions of Two-Dimensional NLSEs

Formalization of Sections 4.1, 4.2, and 4.7 of Andrei D. Polyanin, "Two-dimensional nonlinear
Schrödinger equations with potential and dispersion given by arbitrary functions: Reductions and
exact solutions". Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Section 4.1 (`(eq04ab)`): `pdx_polar`, `pdy_polar`, `pdt_polar`, `polar_grad_inner`,
  `polar_grad_normSq`, `laplacian2D_polar_general`, `laplacian2D_polar`,
  `solvesCartesianPolarSystem_polar_at_iff`, `solvesCartesianPolarSystemOn_polar_iff`,
  `solvesCartesianPolarSystem_polar_iff`.
- Section 4.2 (`(eq01b)`, `(eq01c)`, `(eq04b)`): `solvesPolarCoordSystemOn_of_theta_indep`,
  `solvesRadialNLSE2DOn_polarWave_iff`, `solvesRadialNLSE2DStandardOn_polarWave_iff`,
  `solvesNLSE2DOn_radialLift_iff`, `solvesNLSE2DStandardOn_radialLift_iff`.
- Section 4.7 (`(new07)`, `(new08)`, `(new09)`): `SolvesStationaryPolarSystemOn`,
  `SolvesAngularPeriodicPolarSystemOn`, `SolvesTravelingPolarSystemOn`, and specializations.
-/

public section

namespace Papers.arxiv_2512_07382

open scoped Topology ContDiff

private theorem contDiffAt_ev_diffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  obtain ⟨s, hs_nhds, hs⟩ := (hf.of_le le_rfl).contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.1 hs_nhds with ⟨v, hv_sub, hv_open, hv_mem⟩
  filter_upwards [hv_open.mem_nhds hv_mem] with y hy
  exact ((hs.mono hv_sub y hy).contDiffAt (hv_open.mem_nhds hy)).differentiableAt two_ne_zero

private theorem contDiffAt_two_deriv_diffAt {q : ℝ → ℝ} {x : ℝ} (hq : ContDiffAt ℝ 2 q x) :
    DifferentiableAt ℝ (deriv q) x :=
  ((hq.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

section PolarChainRule

variable {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]

private theorem hasDerivAt_polarCurve_rho (ρ θ : ℝ) :
    HasDerivAt (fun ρ' : ℝ ↦ (ρ' * Real.cos θ, ρ' * Real.sin θ)) (Real.cos θ, Real.sin θ) ρ := by
  simpa using ((hasDerivAt_id ρ).mul_const (Real.cos θ)).prodMk
    ((hasDerivAt_id ρ).mul_const (Real.sin θ))
private theorem hasDerivAt_polarCurve_theta (ρ θ : ℝ) :
    HasDerivAt (fun θ' : ℝ ↦ (ρ * Real.cos θ', ρ * Real.sin θ'))
      (-ρ * Real.sin θ, ρ * Real.cos θ) θ := by
  simpa [mul_neg, neg_mul] using
    ((Real.hasDerivAt_cos θ).const_mul ρ).prodMk ((Real.hasDerivAt_sin θ).const_mul ρ)
private theorem pdx_eq_fderiv {U : ℝ → ℝ → ℝ → α} {x y t : ℝ}
    (hU : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ U p.1 p.2 t) (x, y)) :
    pdx U x y t = fderiv ℝ (fun p : ℝ × ℝ ↦ U p.1 p.2 t) (x, y) (1, 0) :=
  pdx_eq_of_hasDerivAt (by simpa [Function.comp_def] using
    hU.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)))
private theorem pdy_eq_fderiv {U : ℝ → ℝ → ℝ → α} {x y t : ℝ}
    (hU : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ U p.1 p.2 t) (x, y)) :
    pdy U x y t = fderiv ℝ (fun p : ℝ × ℝ ↦ U p.1 p.2 t) (x, y) (0, 1) :=
  pdy_eq_of_hasDerivAt (by simpa [Function.comp_def] using
    hU.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)))
private theorem fderiv_apply_line_deriv {F : ℝ × ℝ → α} {e : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {s₀ : ℝ}
    (hγd : HasDerivAt γ e s₀) (hDF : DifferentiableAt ℝ (fderiv ℝ F) (γ s₀)) :
    HasDerivAt (fun s ↦ fderiv ℝ F (γ s) e) (fderiv ℝ (fderiv ℝ F) (γ s₀) e e) s₀ :=
  ((hDF.hasFDerivAt.comp_hasDerivAt s₀ hγd).clm_apply (hasDerivAt_const s₀ e)).congr_deriv
    (by simp)

/-- First-order radial derivative `∂_ρ u` of `u(ρ, θ, t) = U(ρ cos θ, ρ sin θ, t)`. -/
theorem pdx_polar (U : ℝ → ℝ → ℝ → α) (ρ θ t : ℝ)
    (hU : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ U p.1 p.2 t) (ρ * Real.cos θ, ρ * Real.sin θ)) :
    pdx (fun ρ' θ' t' ↦ U (ρ' * Real.cos θ') (ρ' * Real.sin θ') t') ρ θ t =
      Real.cos θ • pdx U (ρ * Real.cos θ) (ρ * Real.sin θ) t +
        Real.sin θ • pdy U (ρ * Real.cos θ) (ρ * Real.sin θ) t := by
  rw [pdx_eq_of_hasDerivAt (by simpa [Function.comp_def] using
      hU.hasFDerivAt.comp_hasDerivAt ρ (hasDerivAt_polarCurve_rho ρ θ)),
    show (Real.cos θ, Real.sin θ) = Real.cos θ • ((1 : ℝ), (0 : ℝ)) +
      Real.sin θ • ((0 : ℝ), (1 : ℝ)) from by ext <;> simp,
    map_add, map_smul, map_smul, pdx_eq_fderiv hU, pdy_eq_fderiv hU]

/-- First-order angular derivative `∂_θ u` of `u(ρ, θ, t) = U(ρ cos θ, ρ sin θ, t)`. -/
theorem pdy_polar (U : ℝ → ℝ → ℝ → α) (ρ θ t : ℝ)
    (hU : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ U p.1 p.2 t) (ρ * Real.cos θ, ρ * Real.sin θ)) :
    pdy (fun ρ' θ' t' ↦ U (ρ' * Real.cos θ') (ρ' * Real.sin θ') t') ρ θ t =
      (-ρ * Real.sin θ) • pdx U (ρ * Real.cos θ) (ρ * Real.sin θ) t +
        (ρ * Real.cos θ) • pdy U (ρ * Real.cos θ) (ρ * Real.sin θ) t := by
  rw [pdy_eq_of_hasDerivAt (by simpa [Function.comp_def] using
      hU.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polarCurve_theta ρ θ)),
    show (-(ρ * Real.sin θ), ρ * Real.cos θ) = (-ρ * Real.sin θ) • ((1 : ℝ), (0 : ℝ)) +
      (ρ * Real.cos θ) • ((0 : ℝ), (1 : ℝ)) from by ext <;> simp,
    map_add, map_smul, map_smul, pdx_eq_fderiv hU, pdy_eq_fderiv hU]

/-- Time derivative `∂_t` commutes with the spatial polar coordinate substitution. -/
theorem pdt_polar (U : ℝ → ℝ → ℝ → α) (ρ θ t : ℝ) :
    pdt (fun ρ' θ' t' ↦ U (ρ' * Real.cos θ') (ρ' * Real.sin θ') t') ρ θ t =
      pdt U (ρ * Real.cos θ) (ρ * Real.sin θ) t := by simp [pdt_apply]

/-- Polar expression of the spatial gradient inner product `∇U · ∇V` for `ρ ≠ 0`. -/
theorem polar_grad_inner (U V : ℝ → ℝ → ℝ → ℝ) {ρ θ t : ℝ} (hρ : ρ ≠ 0)
    (hU : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ U p.1 p.2 t) (ρ * Real.cos θ, ρ * Real.sin θ))
    (hV : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ V p.1 p.2 t) (ρ * Real.cos θ, ρ * Real.sin θ)) :
    pdx (fun ρ' θ' t' ↦ U (ρ' * Real.cos θ') (ρ' * Real.sin θ') t') ρ θ t *
        pdx (fun ρ' θ' t' ↦ V (ρ' * Real.cos θ') (ρ' * Real.sin θ') t') ρ θ t +
      ρ⁻¹ ^ 2 * pdy (fun ρ' θ' t' ↦ U (ρ' * Real.cos θ') (ρ' * Real.sin θ') t') ρ θ t *
        pdy (fun ρ' θ' t' ↦ V (ρ' * Real.cos θ') (ρ' * Real.sin θ') t') ρ θ t =
      pdx U (ρ * Real.cos θ) (ρ * Real.sin θ) t * pdx V (ρ * Real.cos θ) (ρ * Real.sin θ) t +
        pdy U (ρ * Real.cos θ) (ρ * Real.sin θ) t *
          pdy V (ρ * Real.cos θ) (ρ * Real.sin θ) t := by
  rw [pdx_polar U ρ θ t hU, pdx_polar V ρ θ t hV, pdy_polar U ρ θ t hU, pdy_polar V ρ θ t hV]
  simp only [smul_eq_mul]
  set dxU := pdx U (ρ * Real.cos θ) (ρ * Real.sin θ) t
  set dyU := pdy U (ρ * Real.cos θ) (ρ * Real.sin θ) t
  set dxV := pdx V (ρ * Real.cos θ) (ρ * Real.sin θ) t
  set dyV := pdy V (ρ * Real.cos θ) (ρ * Real.sin θ) t
  have hcs := Real.cos_sq_add_sin_sq θ; field_simp
  linear_combination (dxU * dxV + dyU * dyV) * hcs

/-- Polar expression of the spatial gradient norm squared `|∇U|²` for `ρ ≠ 0`. -/
theorem polar_grad_normSq (U : ℝ → ℝ → ℝ → ℝ) {ρ θ t : ℝ} (hρ : ρ ≠ 0)
    (hU : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ U p.1 p.2 t) (ρ * Real.cos θ, ρ * Real.sin θ)) :
    pdx (fun ρ' θ' t' ↦ U (ρ' * Real.cos θ') (ρ' * Real.sin θ') t') ρ θ t ^ 2 +
      ρ⁻¹ ^ 2 * pdy (fun ρ' θ' t' ↦ U (ρ' * Real.cos θ') (ρ' * Real.sin θ') t') ρ θ t ^ 2 =
      pdx U (ρ * Real.cos θ) (ρ * Real.sin θ) t ^ 2 +
        pdy U (ρ * Real.cos θ) (ρ * Real.sin θ) t ^ 2 := by
  linear_combination polar_grad_inner U U hρ hU hU

private theorem bilinear_rot_trace {H : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] α} (θ : ℝ)
    (hsymm : H (0, 1) (1, 0) = H (1, 0) (0, 1)) :
    H (Real.cos θ, Real.sin θ) (Real.cos θ, Real.sin θ) +
        H (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ) =
      H (1, 0) (1, 0) + H (0, 1) (0, 1) := by
  have hA : H (Real.cos θ, Real.sin θ) (Real.cos θ, Real.sin θ) =
      (Real.cos θ ^ 2) • H (1, 0) (1, 0) + (2 * Real.cos θ * Real.sin θ) • H (1, 0) (0, 1) +
        (Real.sin θ ^ 2) • H (0, 1) (0, 1) := by
    rw [show (Real.cos θ, Real.sin θ) = Real.cos θ • ((1 : ℝ), (0 : ℝ)) +
      Real.sin θ • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    simp only [map_add, map_smul, add_apply, smul_apply, hsymm, smul_add, smul_smul, ← sq]; module
  have hB : H (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ) =
      (Real.sin θ ^ 2) • H (1, 0) (1, 0) - (2 * Real.cos θ * Real.sin θ) • H (1, 0) (0, 1) +
        (Real.cos θ ^ 2) • H (0, 1) (0, 1) := by
    rw [show (-Real.sin θ, Real.cos θ) = (-Real.sin θ) • ((1 : ℝ), (0 : ℝ)) +
      Real.cos θ • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    simp only [map_add, map_smul, add_apply, smul_apply, hsymm, smul_add, smul_smul]
    rw [show (-Real.sin θ) * (-Real.sin θ) = Real.sin θ ^ 2 by ring]; module
  rw [hA, hB]; have hcs := Real.cos_sq_add_sin_sq θ
  trans (Real.cos θ ^ 2 + Real.sin θ ^ 2) • H (1, 0) (1, 0) +
      (Real.sin θ ^ 2 + Real.cos θ ^ 2) • H (0, 1) (0, 1)
  · simp only [add_smul]; abel
  · rw [hcs, add_comm (Real.sin θ ^ 2), hcs, one_smul, one_smul]

/-- Polar Laplacian identity for general normed spaces at a `C^2` spatial point with `ρ ≠ 0`. -/
theorem laplacian2D_polar_general (U : ℝ → ℝ → ℝ → α) {ρ θ t : ℝ} (hρ : ρ ≠ 0)
    (hU : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 t) (ρ * Real.cos θ, ρ * Real.sin θ)) :
    ρ⁻¹ • deriv (fun r ↦ r •
        pdx (fun ρ' θ' t' ↦ U (ρ' * Real.cos θ') (ρ' * Real.sin θ') t') r θ t) ρ +
      ρ⁻¹ ^ 2 •
        pdy (pdy (fun ρ' θ' t' ↦ U (ρ' * Real.cos θ') (ρ' * Real.sin θ') t')) ρ θ t =
      laplacian2D U (ρ * Real.cos θ) (ρ * Real.sin θ) t := by
  let F : ℝ × ℝ → α := fun p ↦ U p.1 p.2 t; let x₀ := ρ * Real.cos θ; let y₀ := ρ * Real.sin θ
  let u : ℝ → ℝ → ℝ → α := fun ρ' θ' t' ↦ U (ρ' * Real.cos θ') (ρ' * Real.sin θ') t'
  let ur : ℝ × ℝ := (Real.cos θ, Real.sin θ); let uθ : ℝ × ℝ := (-Real.sin θ, Real.cos θ)
  have hF_nhds := contDiffAt_ev_diffAt hU; let H := fderiv ℝ (fderiv ℝ F) (x₀, y₀)
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) (x₀, y₀) :=
    (hU.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have h_rad_ev : ∀ᶠ r in 𝓝 ρ,
      r • pdx u r θ t = r • fderiv ℝ F (r * Real.cos θ, r * Real.sin θ) ur := by
    filter_upwards [((continuous_id.mul continuous_const).prodMk
      (continuous_id.mul continuous_const)).continuousAt.preimage_mem_nhds hF_nhds] with r hr
    rw [pdx_eq_of_hasDerivAt (by simpa [Function.comp_def, u, F] using
      hr.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_polarCurve_rho r θ))]
  have h_rad_eq : deriv (fun r ↦ r • pdx u r θ t) ρ = fderiv ℝ F (x₀, y₀) ur + ρ • H ur ur :=
    (Filter.EventuallyEq.deriv_eq h_rad_ev).trans (((hasDerivAt_id' ρ).smul
      (fderiv_apply_line_deriv (hasDerivAt_polarCurve_rho ρ θ) hDF)).congr_deriv
        (by dsimp [x₀, y₀]; rw [one_smul, add_comm])).deriv
  have h_ang_ev : ∀ᶠ ψ in 𝓝 θ, pdy u ρ ψ t =
      fderiv ℝ F (ρ * Real.cos ψ, ρ * Real.sin ψ) (ρ • (-Real.sin ψ, Real.cos ψ)) := by
    filter_upwards [((continuous_const.mul Real.continuous_cos).prodMk
      (continuous_const.mul Real.continuous_sin)).continuousAt.preimage_mem_nhds hF_nhds]
      with ψ hψ
    exact pdy_eq_of_hasDerivAt (by
      rw [show ρ • (-Real.sin ψ, Real.cos ψ) = (-ρ * Real.sin ψ, ρ * Real.cos ψ) by ext <;> simp]
      simpa [Function.comp_def, u, F] using
        hψ.hasFDerivAt.comp_hasDerivAt ψ (hasDerivAt_polarCurve_theta ρ ψ))
  have h_ang_eq : pdy (pdy u) ρ θ t = (ρ ^ 2) • H uθ uθ - ρ • fderiv ℝ F (x₀, y₀) ur := by
    have hL : HasDerivAt (fun ψ ↦ fderiv ℝ F (ρ * Real.cos ψ, ρ * Real.sin ψ)) (ρ • H uθ) θ :=
      (hDF.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polarCurve_theta ρ θ)).congr_deriv (by
        dsimp [x₀, y₀, H]
        rw [show (-ρ * Real.sin θ, ρ * Real.cos θ) = ρ • uθ by ext <;> simp [uθ], map_smul])
    have hv : HasDerivAt (fun ψ ↦ ρ • (-Real.sin ψ, Real.cos ψ)) (ρ • (-ur)) θ :=
      ((hasDerivAt_const θ ρ).smul (by simpa [ur] using
        (Real.hasDerivAt_sin θ).neg.prodMk (Real.hasDerivAt_cos θ))).congr_deriv
        (by ext <;> simp [ur])
    rw [pdy_apply]
    refine (Filter.EventuallyEq.deriv_eq h_ang_ev).trans ((hL.clm_apply hv).congr_deriv ?_).deriv
    dsimp [x₀, y₀]; simp only [map_neg, map_smul, smul_apply, smul_neg]
    rw [show (ρ * -Real.sin θ, ρ * Real.cos θ) = ρ • uθ by ext <;> simp [uθ],
      map_smul, smul_smul, ← sq]; abel
  have h_xx_eq : pdx (pdx U) x₀ y₀ t = H (1, 0) (1, 0) := by
    rw [pdx_apply, Filter.EventuallyEq.deriv_eq (by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        hF_nhds] with x' hx'
      exact pdx_eq_fderiv hx'),
      (fderiv_apply_line_deriv ((hasDerivAt_id' x₀).prodMk (hasDerivAt_const x₀ y₀)) hDF).deriv]
  have h_yy_eq : pdy (pdy U) x₀ y₀ t = H (0, 1) (0, 1) := by
    rw [pdy_apply, Filter.EventuallyEq.deriv_eq (by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        hF_nhds] with y' hy'
      exact pdy_eq_fderiv hy'),
      (fderiv_apply_line_deriv ((hasDerivAt_const y₀ x₀).prodMk (hasDerivAt_id' y₀)) hDF).deriv]
  rw [laplacian2D_apply, h_xx_eq, h_yy_eq,
    ← bilinear_rot_trace θ ((hU.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0))]
  change ρ⁻¹ • deriv (fun r ↦ r • pdx u r θ t) ρ + ρ⁻¹ ^ 2 • pdy (pdy u) ρ θ t = H ur ur + H uθ uθ
  rw [h_rad_eq, h_ang_eq]; simp only [smul_add, smul_sub, smul_smul]
  rw [inv_mul_cancel₀ hρ, one_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hρ), one_smul,
    show (ρ ^ 2)⁻¹ * ρ = ρ⁻¹ by field_simp]; abel

/-- Polar Laplacian identity `ΔU = radialOp u + ρ⁻² u_{θθ}` for real-valued `C^2` functions
with `ρ ≠ 0`. -/
theorem laplacian2D_polar (U : ℝ → ℝ → ℝ → ℝ) {ρ θ t : ℝ} (hρ : ρ ≠ 0)
    (hU : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 t) (ρ * Real.cos θ, ρ * Real.sin θ)) :
    radialOp (fun ρ' ↦ U (ρ' * Real.cos θ) (ρ' * Real.sin θ) t) ρ +
      ρ⁻¹ ^ 2 * pdy (pdy (fun ρ' θ' t' ↦ U (ρ' * Real.cos θ') (ρ' * Real.sin θ') t')) ρ θ t =
      laplacian2D U (ρ * Real.cos θ) (ρ * Real.sin θ) t := by
  simpa [radialOp_apply, pdx_apply, smul_eq_mul] using laplacian2D_polar_general U hρ hU

/-- Expansion `ρ⁻¹ (ρ u_ρ)_ρ = u_{ρρ} + ρ⁻¹ u_ρ` for `ρ ≠ 0` when `u'` is differentiable. -/
theorem radialOp_eq_add {u : ℝ → ℝ} {ρ : ℝ} (hρ : ρ ≠ 0) (hu : DifferentiableAt ℝ (deriv u) ρ) :
    radialOp u ρ = deriv (deriv u) ρ + ρ⁻¹ * deriv u ρ := by
  rw [radialOp_eq_of_hasDerivAt ((hasDerivAt_id' ρ).mul hu.hasDerivAt)]; field_simp; ring

end PolarChainRule

section CartesianPolarEquiv

private theorem exists_polar_of_ne_zero {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    ∃ ρ θ : ℝ, 0 < ρ ∧ ρ * Real.cos θ = x ∧ ρ * Real.sin θ = y := by
  let z : ℂ := ⟨x, y⟩
  have hz : z ≠ 0 := fun h ↦ hxy (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  exact ⟨‖z‖, z.arg, norm_pos_iff.mpr hz, Complex.norm_mul_cos_arg z, Complex.norm_mul_sin_arg z⟩

private theorem polar_ne_zero {ρ θ : ℝ} (hρ : 0 < ρ) :
    (ρ * Real.cos θ, ρ * Real.sin θ) ≠ (0, 0) := fun h ↦ by
  have h1 := Real.cos_sq_add_sin_sq θ
  rw [(mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left hρ.ne',
    (mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left hρ.ne'] at h1; norm_num at h1

/-- Pointwise equivalence between `(eq04)` at `(ρ cos θ, ρ sin θ, t)` and `(eq04ab)` at
`(ρ, θ, t)` for `0 < ρ`. -/
theorem solvesCartesianPolarSystem_polar_at_iff (f g : ℝ → ℝ) (R Φ : ℝ → ℝ → ℝ → ℝ)
    {ρ θ t : ℝ} (hρ : 0 < ρ)
    (hH : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ R p.1 p.2 t * f (R p.1 p.2 t))
      (ρ * Real.cos θ, ρ * Real.sin θ))
    (hΦ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Φ p.1 p.2 t) (ρ * Real.cos θ, ρ * Real.sin θ)) :
    (let H := fun x y t' ↦ R x y t' * f (R x y t');
     let x := ρ * Real.cos θ; let y := ρ * Real.sin θ;
     -R x y t * pdt Φ x y t + laplacian2D H x y t -
         H x y t * (pdx Φ x y t ^ 2 + pdy Φ x y t ^ 2) + R x y t * g (R x y t) = 0 ∧
       pdt R x y t + 2 * (pdx H x y t * pdx Φ x y t + pdy H x y t * pdy Φ x y t) +
         H x y t * laplacian2D Φ x y t = 0) ↔
      (let r := fun ρ' θ' t' ↦ R (ρ' * Real.cos θ') (ρ' * Real.sin θ') t';
       let φ := fun ρ' θ' t' ↦ Φ (ρ' * Real.cos θ') (ρ' * Real.sin θ') t';
       let h := fun ρ' θ' t' ↦ r ρ' θ' t' * f (r ρ' θ' t');
       -r ρ θ t * pdt φ ρ θ t + radialOp (fun ρ' ↦ h ρ' θ t) ρ + ρ⁻¹ ^ 2 * pdy (pdy h) ρ θ t -
           h ρ θ t * (pdx φ ρ θ t ^ 2 + ρ⁻¹ ^ 2 * pdy φ ρ θ t ^ 2) + r ρ θ t * g (r ρ θ t) = 0 ∧
         pdt r ρ θ t + 2 * (pdx h ρ θ t * pdx φ ρ θ t + ρ⁻¹ ^ 2 * pdy h ρ θ t * pdy φ ρ θ t) +
           h ρ θ t * (radialOp (fun ρ' ↦ φ ρ' θ t) ρ + ρ⁻¹ ^ 2 * pdy (pdy φ) ρ θ t) = 0) := by
  dsimp only
  have hH_d := hH.differentiableAt two_ne_zero; have hΦ_d := hΦ.differentiableAt two_ne_zero
  rw [← laplacian2D_polar (fun x y t' ↦ R x y t' * f (R x y t')) hρ.ne' hH,
    ← laplacian2D_polar Φ hρ.ne' hΦ, ← polar_grad_normSq Φ hρ.ne' hΦ_d,
    ← polar_grad_inner (fun x y t' ↦ R x y t' * f (R x y t')) Φ hρ.ne' hH_d hΦ_d,
    ← pdt_polar Φ ρ θ t, ← pdt_polar R ρ θ t]; simp only [add_assoc, sub_eq_add_neg]

/-- Domain-restricted equivalence of `(eq04)` and `(eq04ab)` on any punctured Cartesian domain
`Ω ⊆ {(x, y, t) | (x, y) ≠ (0, 0)}`. -/
theorem solvesCartesianPolarSystemOn_polar_iff (f g : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ))
    (R Φ : ℝ → ℝ → ℝ → ℝ) (hΩ : ∀ x y t : ℝ, (x, y, t) ∈ Ω → (x, y) ≠ (0, 0))
    (hH : ∀ x y t : ℝ, (x, y, t) ∈ Ω →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ R p.1 p.2 t * f (R p.1 p.2 t)) (x, y))
    (hΦ : ∀ x y t : ℝ, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Φ p.1 p.2 t) (x, y)) :
    SolvesCartesianPolarSystemOn f g Ω R Φ ↔
      SolvesPolarCoordSystemOn f g {(ρ, θ, t) | (ρ * Real.cos θ, ρ * Real.sin θ, t) ∈ Ω}
        (fun ρ θ t ↦ R (ρ * Real.cos θ) (ρ * Real.sin θ) t)
        (fun ρ θ t ↦ Φ (ρ * Real.cos θ) (ρ * Real.sin θ) t) := by
  rw [solvesCartesianPolarSystemOn_iff, solvesPolarCoordSystemOn_iff]; dsimp only
  refine ⟨fun hCart ρ θ t hρ hmem ↦ ?_, fun hPol x y t hmem ↦ ?_⟩
  · have hc := hCart _ _ _ hmem
    have hH_pt := hH _ _ _ hmem
    have hΦ_pt := hΦ _ _ _ hmem
    have hρ_curve : ContDiffAt ℝ 2 (fun ρ' : ℝ ↦ (ρ' * Real.cos θ, ρ' * Real.sin θ)) ρ :=
      (contDiffAt_id.mul contDiffAt_const).prodMk (contDiffAt_id.mul contDiffAt_const)
    have hθ_curve : ContDiffAt ℝ 2 (fun θ' : ℝ ↦ (ρ * Real.cos θ', ρ * Real.sin θ')) θ :=
      (contDiffAt_const.mul Real.contDiff_cos.contDiffAt).prodMk
        (contDiffAt_const.mul Real.contDiff_sin.contDiffAt)
    have hh_ρ : ContDiffAt ℝ 2
        (fun ρ' ↦ R (ρ' * Real.cos θ) (ρ' * Real.sin θ) t *
          f (R (ρ' * Real.cos θ) (ρ' * Real.sin θ) t)) ρ := by
      simpa [Function.comp_def] using hH_pt.comp ρ hρ_curve
    have hh_θ : ContDiffAt ℝ 2
        (fun θ' ↦ R (ρ * Real.cos θ') (ρ * Real.sin θ') t *
          f (R (ρ * Real.cos θ') (ρ * Real.sin θ') t)) θ := by
      simpa [Function.comp_def] using hH_pt.comp θ hθ_curve
    have hφ_ρ : ContDiffAt ℝ 2 (fun ρ' ↦ Φ (ρ' * Real.cos θ) (ρ' * Real.sin θ) t) ρ := by
      simpa [Function.comp_def] using hΦ_pt.comp ρ hρ_curve
    have hφ_θ : ContDiffAt ℝ 2 (fun θ' ↦ Φ (ρ * Real.cos θ') (ρ * Real.sin θ') t) θ := by
      simpa [Function.comp_def] using hΦ_pt.comp θ hθ_curve
    exact ⟨hc.1, hc.2.1, hh_ρ, hh_θ, hφ_ρ, hφ_θ,
      (solvesCartesianPolarSystem_polar_at_iff f g R Φ hρ hH_pt hΦ_pt).mp hc.2.2.2.2.2.2⟩
  · obtain ⟨ρ, θ, hρ, hx, hy⟩ := exists_polar_of_ne_zero (hΩ x y t hmem)
    have hmem' : (ρ * Real.cos θ, ρ * Real.sin θ, t) ∈ Ω := by simpa [hx, hy] using hmem
    have hp := hPol ρ θ t hρ hmem'
    have hH_pt := hH x y t hmem
    have hΦ_pt := hΦ x y t hmem
    have hH_x : ContDiffAt ℝ 2 (fun x' ↦ R x' y t * f (R x' y t)) x := by
      simpa [Function.comp_def] using hH_pt.comp x (contDiffAt_id.prodMk contDiffAt_const)
    have hH_y : ContDiffAt ℝ 2 (fun y' ↦ R x y' t * f (R x y' t)) y := by
      simpa [Function.comp_def] using hH_pt.comp y (contDiffAt_const.prodMk contDiffAt_id)
    have hΦ_x : ContDiffAt ℝ 2 (fun x' ↦ Φ x' y t) x := by
      simpa [Function.comp_def] using hΦ_pt.comp x (contDiffAt_id.prodMk contDiffAt_const)
    have hΦ_y : ContDiffAt ℝ 2 (fun y' ↦ Φ x y' t) y := by
      simpa [Function.comp_def] using hΦ_pt.comp y (contDiffAt_const.prodMk contDiffAt_id)
    refine ⟨by simpa [hx, hy] using hp.1, by simpa [hx, hy] using hp.2.1,
      hH_x, hH_y, hΦ_x, hΦ_y, ?_⟩
    rw [← hx, ← hy]
    exact (solvesCartesianPolarSystem_polar_at_iff f g R Φ hρ
      (hH _ _ _ hmem') (hΦ _ _ _ hmem')).mpr hp.2.2.2.2.2.2

/-- Equivalence between `(eq04)` on `(x, y) ≠ (0, 0)` and `(eq04ab)` on `ρ > 0`. -/
theorem solvesCartesianPolarSystem_polar_iff (f g : ℝ → ℝ) (R Φ : ℝ → ℝ → ℝ → ℝ)
    (hH : ∀ x y t : ℝ, (x, y) ≠ (0, 0) →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ R p.1 p.2 t * f (R p.1 p.2 t)) (x, y))
    (hΦ : ∀ x y t : ℝ, (x, y) ≠ (0, 0) → ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Φ p.1 p.2 t) (x, y)) :
    SolvesCartesianPolarSystemOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)} R Φ ↔
      SolvesPolarCoordSystem f g (fun ρ θ t ↦ R (ρ * Real.cos θ) (ρ * Real.sin θ) t)
        (fun ρ θ t ↦ Φ (ρ * Real.cos θ) (ρ * Real.sin θ) t) := by
  rw [solvesCartesianPolarSystemOn_polar_iff f g
      {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)} R Φ (fun _ _ _ hxy ↦ hxy) hH hΦ,
    solvesPolarCoordSystemOn_iff, solvesPolarCoordSystem_iff]; dsimp only
  exact ⟨fun hPol ρ θ t hρ ↦ hPol ρ θ t hρ (polar_ne_zero hρ),
    fun hPol ρ θ t hρ _ ↦ hPol ρ θ t hρ⟩

/-- Global Cartesian solutions of `(eq04)` pull back to solutions of `(eq04ab)` on `ρ > 0`. -/
theorem solvesPolarCoordSystem_of_cartesian (f g : ℝ → ℝ) (R Φ : ℝ → ℝ → ℝ → ℝ)
    (hH : ∀ x y t : ℝ, (x, y) ≠ (0, 0) →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ R p.1 p.2 t * f (R p.1 p.2 t)) (x, y))
    (hΦ : ∀ x y t : ℝ, (x, y) ≠ (0, 0) → ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Φ p.1 p.2 t) (x, y))
    (hCart : SolvesCartesianPolarSystem f g R Φ) :
    SolvesPolarCoordSystem f g (fun ρ θ t ↦ R (ρ * Real.cos θ) (ρ * Real.sin θ) t)
      (fun ρ θ t ↦ Φ (ρ * Real.cos θ) (ρ * Real.sin θ) t) :=
  (solvesCartesianPolarSystem_polar_iff f g R Φ hH hΦ).mp (by
    rw [solvesCartesianPolarSystemOn_iff]; exact fun x y t _ ↦
      (solvesCartesianPolarSystem_iff f g R Φ).mp hCart x y t)

end CartesianPolarEquiv

section RadialReductions

/-- Reduction from `(eq04ab)` to `(eq04b)` when `r` and `φ` are independent of `θ`. -/
theorem solvesPolarCoordSystemOn_of_theta_indep (f g : ℝ → ℝ) (Ω₀ : Set (ℝ × ℝ))
    (r₀ φ₀ : ℝ → ℝ → ℝ) :
    SolvesPolarCoordSystemOn f g {(ρ, _θ, t) | (ρ, t) ∈ Ω₀}
        (fun ρ _ t ↦ r₀ ρ t) (fun ρ _ t ↦ φ₀ ρ t) ↔ SolvesRadialPolarSystemOn f g Ω₀ r₀ φ₀ := by
  rw [solvesPolarCoordSystemOn_iff, solvesRadialPolarSystemOn_iff]; dsimp only
  refine ⟨fun h ρ t hρ hmem ↦ ?_, fun h ρ _ t hρ hmem ↦ ?_⟩
  · simpa [pdx_apply, pdy_apply, pdt_apply, mul_assoc, contDiffAt_const] using h ρ 0 t hρ hmem
  · simpa [pdx_apply, pdy_apply, pdt_apply, mul_assoc, contDiffAt_const] using h ρ t hρ hmem

/-- Global reduction from `(eq04ab)` to `(eq04b)` when `r` and `φ` are independent of `θ`. -/
theorem solvesPolarCoordSystem_of_theta_indep (f g : ℝ → ℝ) (r₀ φ₀ : ℝ → ℝ → ℝ) :
    SolvesPolarCoordSystem f g (fun ρ _ t ↦ r₀ ρ t) (fun ρ _ t ↦ φ₀ ρ t) ↔
      SolvesRadialPolarSystem f g r₀ φ₀ := by
  rw [solvesPolarCoordSystem_iff_on_univ, solvesRadialPolarSystem_iff_on_univ]
  simpa [Set.ofPred_true] using solvesPolarCoordSystemOn_of_theta_indep f g Set.univ r₀ φ₀

private theorem hasDerivAt_polarWave1d {a φ : ℝ → ℝ} {x : ℝ}
    (ha : DifferentiableAt ℝ a x) (hφ : DifferentiableAt ℝ φ x) :
    HasDerivAt (fun s ↦ (a s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I))
      ((Complex.ofReal (deriv a x) + Complex.I * (a x : ℂ) * Complex.ofReal (deriv φ x)) *
        Complex.exp ((φ x : ℂ) * Complex.I)) x := by
  refine (ha.hasDerivAt.ofReal_comp.mul
    ((hφ.hasDerivAt.ofReal_comp).mul_const Complex.I).cexp).congr_deriv ?_; ring

/-- Pointwise equivalence between radial NLSE `(eq01c)` and `(eq04b)` at `(ρ, t)` for
`w(ρ, t) = r₀(ρ, t) exp(i φ₀(ρ, t))`. -/
theorem solvesRadialNLSE2D_polarWave_at_iff (f g : ℝ → ℝ) (r₀ φ₀ : ℝ → ℝ → ℝ)
    {ρ t : ℝ} (hρ : 0 < ρ) (hr_nonneg : ∀ᶠ ρ' in 𝓝 ρ, 0 ≤ r₀ ρ' t)
    (hr_t : DifferentiableAt ℝ (fun t' ↦ r₀ ρ t') t)
    (hφ_t : DifferentiableAt ℝ (fun t' ↦ φ₀ ρ t') t)
    (hh_ρ : ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' t * f (r₀ ρ' t)) ρ)
    (hφ_ρ : ContDiffAt ℝ 2 (fun ρ' ↦ φ₀ ρ' t) ρ) :
    (let w := fun ρ' t' ↦ (r₀ ρ' t' : ℂ) * Complex.exp ((φ₀ ρ' t' : ℂ) * Complex.I);
     Complex.I * deriv (fun t' ↦ w ρ t') t + ((ρ⁻¹ : ℝ) : ℂ) * deriv (fun ρ' : ℝ ↦ (ρ' : ℂ) *
         deriv (fun ρ'' ↦ (f ‖w ρ'' t‖ : ℂ) * w ρ'' t) ρ') ρ + (g ‖w ρ t‖ : ℂ) * w ρ t = 0) ↔
      (let h := fun ρ' t' ↦ r₀ ρ' t' * f (r₀ ρ' t');
       -r₀ ρ t * deriv (fun t' ↦ φ₀ ρ t') t + radialOp (fun ρ' ↦ h ρ' t) ρ -
           h ρ t * deriv (fun ρ' ↦ φ₀ ρ' t) ρ ^ 2 + r₀ ρ t * g (r₀ ρ t) = 0 ∧
         deriv (fun t' ↦ r₀ ρ t') t + 2 * deriv (fun ρ' ↦ h ρ' t) ρ * deriv (fun ρ' ↦ φ₀ ρ' t) ρ +
           h ρ t * radialOp (fun ρ' ↦ φ₀ ρ' t) ρ = 0) := by
  dsimp only; let h : ℝ → ℝ → ℝ := fun ρ' t' ↦ r₀ ρ' t' * f (r₀ ρ' t')
  let E : ℝ → ℂ := fun ρ' ↦ Complex.exp ((φ₀ ρ' t : ℂ) * Complex.I)
  have hnorm_w : ∀ ρ'' : ℝ, 0 ≤ r₀ ρ'' t → ‖(r₀ ρ'' t : ℂ) * E ρ''‖ = r₀ ρ'' t := fun ρ'' hn ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one,
      abs_of_nonneg hn]
  have h_fw_ev : ∀ᶠ ρ'' in 𝓝 ρ,
      (f ‖(r₀ ρ'' t : ℂ) * E ρ''‖ : ℂ) * ((r₀ ρ'' t : ℂ) * E ρ'') = (h ρ'' t : ℂ) * E ρ'' := by
    filter_upwards [hr_nonneg] with ρ'' hn; rw [hnorm_w ρ'' hn]
    dsimp only [h]; simp only [Complex.ofReal_mul]; ring
  have h_inner_ev : ∀ᶠ ρ' : ℝ in 𝓝 ρ, (ρ' : ℂ) * deriv (fun ρ'' ↦
        (f ‖(r₀ ρ'' t : ℂ) * E ρ''‖ : ℂ) * ((r₀ ρ'' t : ℂ) * E ρ'')) ρ' =
      (((ρ' * deriv (fun ρ'' ↦ h ρ'' t) ρ' : ℝ) : ℂ) +
        Complex.I * ((ρ' * h ρ' t * deriv (fun ρ'' ↦ φ₀ ρ'' t) ρ' : ℝ) : ℂ)) * E ρ' := by
    filter_upwards [h_fw_ev.eventually_nhds, contDiffAt_ev_diffAt hh_ρ, contDiffAt_ev_diffAt hφ_ρ]
      with ρ' hfw hdh hdφ
    rw [Filter.EventuallyEq.deriv_eq hfw, (hasDerivAt_polarWave1d hdh hdφ).deriv]
    dsimp only [h, E]; simp only [Complex.ofReal_mul]; ring
  have hd_rad : ∀ {q : ℝ → ℝ}, DifferentiableAt ℝ (deriv q) ρ →
      HasDerivAt (fun r ↦ r * deriv q r) (ρ * radialOp q ρ) ρ := fun hq ↦ by
    rw [radialOp_apply, mul_inv_cancel_left₀ hρ.ne']
    exact ((hasDerivAt_id' ρ).mul hq.hasDerivAt).differentiableAt.hasDerivAt
  have hd_φ : HasDerivAt (fun ρ' ↦ ρ' * h ρ' t * deriv (fun ρ'' ↦ φ₀ ρ'' t) ρ')
      (ρ * deriv (fun ρ'' ↦ h ρ'' t) ρ * deriv (fun ρ'' ↦ φ₀ ρ'' t) ρ +
        h ρ t * (ρ * radialOp (fun ρ'' ↦ φ₀ ρ'' t) ρ)) ρ :=
    (((hh_ρ.differentiableAt two_ne_zero).hasDerivAt.mul
      (hd_rad (contDiffAt_two_deriv_diffAt hφ_ρ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_def, h]; ring)).congr_deriv
      (by dsimp only [h]; ring)
  have h_outer : HasDerivAt (fun ρ' ↦ (((ρ' * deriv (fun ρ'' ↦ h ρ'' t) ρ' : ℝ) : ℂ) +
        Complex.I * ((ρ' * h ρ' t * deriv (fun ρ'' ↦ φ₀ ρ'' t) ρ' : ℝ) : ℂ)) * E ρ')
      ((ρ : ℂ) * (((radialOp (fun ρ'' ↦ h ρ'' t) ρ -
            h ρ t * deriv (fun ρ'' ↦ φ₀ ρ'' t) ρ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * deriv (fun ρ'' ↦ h ρ'' t) ρ * deriv (fun ρ'' ↦ φ₀ ρ'' t) ρ +
            h ρ t * radialOp (fun ρ'' ↦ φ₀ ρ'' t) ρ : ℝ) : ℂ)) * E ρ) ρ := by
    refine (((hd_rad (contDiffAt_two_deriv_diffAt hh_ρ)).ofReal_comp.add
      (hd_φ.ofReal_comp.const_mul Complex.I)).mul (((hφ_ρ.differentiableAt
        two_ne_zero).hasDerivAt.ofReal_comp).mul_const Complex.I).cexp).congr_deriv ?_
    dsimp only [E, h, Pi.add_apply]; simp only [Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    linear_combination (r₀ ρ t : ℂ) * (f (r₀ ρ t) : ℂ) * (ρ : ℂ) *
      Complex.ofReal (deriv (fun ρ'' ↦ φ₀ ρ'' t) ρ) ^ 2 *
      Complex.exp ((φ₀ ρ t : ℂ) * Complex.I) * Complex.I_sq
  have htot : Complex.I * deriv (fun t' ↦ (r₀ ρ t' : ℂ) * Complex.exp ((φ₀ ρ t' : ℂ) *
        Complex.I)) t + ((ρ⁻¹ : ℝ) : ℂ) * deriv (fun ρ' : ℝ ↦ (ρ' : ℂ) * deriv (fun ρ'' ↦
          (f ‖(r₀ ρ'' t : ℂ) * E ρ''‖ : ℂ) * ((r₀ ρ'' t : ℂ) * E ρ'')) ρ') ρ +
        (g ‖(r₀ ρ t : ℂ) * E ρ‖ : ℂ) * ((r₀ ρ t : ℂ) * E ρ) =
      (((-r₀ ρ t * deriv (fun t' ↦ φ₀ ρ t') t + radialOp (fun ρ' ↦ h ρ' t) ρ -
          h ρ t * deriv (fun ρ' ↦ φ₀ ρ' t) ρ ^ 2 + r₀ ρ t * g (r₀ ρ t) : ℝ) : ℂ) +
        ((deriv (fun t' ↦ r₀ ρ t') t + 2 * deriv (fun ρ' ↦ h ρ' t) ρ *
          deriv (fun ρ' ↦ φ₀ ρ' t) ρ + h ρ t * radialOp (fun ρ' ↦ φ₀ ρ' t) ρ : ℝ) : ℂ) *
          Complex.I) * E ρ := by
    rw [(hasDerivAt_polarWave1d hr_t hφ_t).deriv, (Filter.EventuallyEq.deriv_eq h_inner_ev).trans
      h_outer.deriv, hnorm_w ρ hr_nonneg.self_of_nhds, Complex.ofReal_inv,
      mul_assoc (ρ : ℂ), inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hρ.ne')]
    dsimp only [E, h]; simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
    linear_combination (r₀ ρ t : ℂ) * Complex.ofReal (deriv (fun t' ↦ φ₀ ρ t') t) *
      Complex.exp ((φ₀ ρ t : ℂ) * Complex.I) * Complex.I_sq
  rw [htot, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]
  refine ⟨fun h0 ↦ ⟨by simpa [-Complex.ofReal_pow] using congrArg Complex.re h0,
    by simpa [-Complex.ofReal_pow] using congrArg Complex.im h0⟩,
    fun ⟨h1, h2⟩ ↦ by dsimp only [h]; rw [h1, h2]; simp⟩

/-- Domain equivalence between radial NLSE `(eq01c)` and `(eq04b)` on an open domain `Ω₀`. -/
theorem solvesRadialNLSE2DOn_polarWave_iff (f g : ℝ → ℝ) (Ω₀ : Set (ℝ × ℝ)) (r₀ φ₀ : ℝ → ℝ → ℝ)
    (hΩ : IsOpen Ω₀) (hr_nonneg : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω₀ → 0 ≤ r₀ ρ t)
    (hr_t : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω₀ → DifferentiableAt ℝ (fun t' ↦ r₀ ρ t') t)
    (hφ_t : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω₀ → DifferentiableAt ℝ (fun t' ↦ φ₀ ρ t') t)
    (hh_ρ : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω₀ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' t * f (r₀ ρ' t)) ρ)
    (hφ_ρ : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω₀ → ContDiffAt ℝ 2 (fun ρ' ↦ φ₀ ρ' t) ρ) :
    SolvesRadialNLSE2DOn f g Ω₀
        (fun ρ t ↦ (r₀ ρ t : ℂ) * Complex.exp ((φ₀ ρ t : ℂ) * Complex.I)) ↔
      SolvesRadialPolarSystemOn f g Ω₀ r₀ φ₀ := by
  rw [solvesRadialNLSE2DOn_iff, solvesRadialPolarSystemOn_iff]; dsimp only
  refine forall₄_congr fun ρ t hρ hmem ↦ ?_
  have hr_nn : ∀ᶠ ρ' in 𝓝 ρ, 0 ≤ r₀ ρ' t := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hΩ.mem_nhds hmem), eventually_gt_nhds hρ] with ρ' h1 h2
    exact hr_nonneg ρ' t h2 h1
  have hrt := hr_t ρ t hρ hmem
  have hφt := hφ_t ρ t hρ hmem
  have hhρ := hh_ρ ρ t hρ hmem
  have hφρ := hφ_ρ ρ t hρ hmem
  have hat := solvesRadialNLSE2D_polarWave_at_iff f g r₀ φ₀ hρ hr_nn hrt hφt hhρ hφρ
  have hev : (fun ρ' ↦ (f ‖(r₀ ρ' t : ℂ) * Complex.exp ((φ₀ ρ' t : ℂ) * Complex.I)‖ : ℂ) *
        ((r₀ ρ' t : ℂ) * Complex.exp ((φ₀ ρ' t : ℂ) * Complex.I))) =ᶠ[𝓝 ρ]
      fun ρ' ↦ ((r₀ ρ' t * f (r₀ ρ' t) : ℝ) : ℂ) *
        Complex.exp ((φ₀ ρ' t : ℂ) * Complex.I) := by
    filter_upwards [hr_nn] with ρ' hn
    have hnorm : ‖(r₀ ρ' t : ℂ) * Complex.exp ((φ₀ ρ' t : ℂ) * Complex.I)‖ = r₀ ρ' t := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnorm, Complex.ofReal_mul]; ring
  have hw_t : DifferentiableAt ℝ
      (fun t' ↦ (r₀ ρ t' : ℂ) * Complex.exp ((φ₀ ρ t' : ℂ) * Complex.I)) t :=
    (hasDerivAt_polarWave1d hrt hφt).differentiableAt
  have hw_ρ : ContDiffAt ℝ 2 (fun ρ' ↦ (f ‖(r₀ ρ' t : ℂ) *
        Complex.exp ((φ₀ ρ' t : ℂ) * Complex.I)‖ : ℂ) *
      ((r₀ ρ' t : ℂ) * Complex.exp ((φ₀ ρ' t : ℂ) * Complex.I))) ρ :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp ρ hhρ).mul
      (Complex.contDiff_exp.contDiffAt.comp _
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp ρ hφρ).mul
          contDiffAt_const))).congr_of_eventuallyEq hev
  exact ⟨fun ⟨_, _, hEq⟩ ↦ ⟨hrt, hφt, hhρ, hφρ, hat.mp hEq⟩,
    fun ⟨_, _, _, _, hEq⟩ ↦ ⟨hw_t, hw_ρ, hat.mpr hEq⟩⟩

/-- Global equivalence between `(eq01c)` and `(eq04b)` on `ρ > 0`. -/
theorem solvesRadialNLSE2D_polarWave_iff (f g : ℝ → ℝ) (r₀ φ₀ : ℝ → ℝ → ℝ)
    (hr_nonneg : ∀ ρ t : ℝ, 0 < ρ → 0 ≤ r₀ ρ t)
    (hr_t : ∀ ρ t : ℝ, 0 < ρ → DifferentiableAt ℝ (fun t' ↦ r₀ ρ t') t)
    (hφ_t : ∀ ρ t : ℝ, 0 < ρ → DifferentiableAt ℝ (fun t' ↦ φ₀ ρ t') t)
    (hh_ρ : ∀ ρ t : ℝ, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' t * f (r₀ ρ' t)) ρ)
    (hφ_ρ : ∀ ρ t : ℝ, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ φ₀ ρ' t) ρ) :
    SolvesRadialNLSE2D f g (fun ρ t ↦ (r₀ ρ t : ℂ) * Complex.exp ((φ₀ ρ t : ℂ) * Complex.I)) ↔
      SolvesRadialPolarSystem f g r₀ φ₀ := by
  rw [solvesRadialNLSE2D_iff_on_univ, solvesRadialPolarSystem_iff_on_univ]
  exact solvesRadialNLSE2DOn_polarWave_iff f g Set.univ r₀ φ₀ isOpen_univ (fun ρ t hρ _ ↦
    hr_nonneg ρ t hρ) (fun ρ t hρ _ ↦ hr_t ρ t hρ) (fun ρ t hρ _ ↦ hφ_t ρ t hρ)
    (fun ρ t hρ _ ↦ hh_ρ ρ t hρ) (fun ρ t hρ _ ↦ hφ_ρ ρ t hρ)

/-- Specialization of `solvesRadialNLSE2DOn_polarWave_iff` to `(eq01b)` (`f ≡ 1`). -/
theorem solvesRadialNLSE2DStandardOn_polarWave_iff (g : ℝ → ℝ) (Ω₀ : Set (ℝ × ℝ))
    (r₀ φ₀ : ℝ → ℝ → ℝ) (hΩ : IsOpen Ω₀)
    (hr_nonneg : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω₀ → 0 ≤ r₀ ρ t)
    (hr_t : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω₀ → DifferentiableAt ℝ (fun t' ↦ r₀ ρ t') t)
    (hφ_t : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω₀ → DifferentiableAt ℝ (fun t' ↦ φ₀ ρ t') t)
    (hr_ρ : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω₀ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' t) ρ)
    (hφ_ρ : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω₀ → ContDiffAt ℝ 2 (fun ρ' ↦ φ₀ ρ' t) ρ) :
    SolvesRadialNLSE2DStandardOn g Ω₀
        (fun ρ t ↦ (r₀ ρ t : ℂ) * Complex.exp ((φ₀ ρ t : ℂ) * Complex.I)) ↔
      SolvesRadialPolarSystemOn (fun _ ↦ 1) g Ω₀ r₀ φ₀ := by
  rw [← solvesRadialNLSE2DOn_one_iff]
  exact solvesRadialNLSE2DOn_polarWave_iff (fun _ ↦ 1) g Ω₀ r₀ φ₀ hΩ hr_nonneg hr_t hφ_t
    (fun ρ t hρ hmem ↦ by simpa using hr_ρ ρ t hρ hmem) hφ_ρ

/-- Global specialization of `solvesRadialNLSE2D_polarWave_iff` to `(eq01b)` (`f ≡ 1`). -/
theorem solvesRadialNLSE2DStandard_polarWave_iff (g : ℝ → ℝ) (r₀ φ₀ : ℝ → ℝ → ℝ)
    (hr_nonneg : ∀ ρ t : ℝ, 0 < ρ → 0 ≤ r₀ ρ t)
    (hr_t : ∀ ρ t : ℝ, 0 < ρ → DifferentiableAt ℝ (fun t' ↦ r₀ ρ t') t)
    (hφ_t : ∀ ρ t : ℝ, 0 < ρ → DifferentiableAt ℝ (fun t' ↦ φ₀ ρ t') t)
    (hr_ρ : ∀ ρ t : ℝ, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' t) ρ)
    (hφ_ρ : ∀ ρ t : ℝ, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ φ₀ ρ' t) ρ) :
    SolvesRadialNLSE2DStandard g
        (fun ρ t ↦ (r₀ ρ t : ℂ) * Complex.exp ((φ₀ ρ t : ℂ) * Complex.I)) ↔
      SolvesRadialPolarSystem (fun _ ↦ 1) g r₀ φ₀ := by
  rw [← solvesRadialNLSE2D_one_iff]
  exact solvesRadialNLSE2D_polarWave_iff (fun _ ↦ 1) g r₀ φ₀ hr_nonneg hr_t hφ_t
    (fun ρ t hρ ↦ by simpa using hr_ρ ρ t hρ) hφ_ρ

private theorem sqrt_polar_sq_add_sq {r θ : ℝ} (hr : 0 < r) :
    Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
  rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 from by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ, Real.sqrt_sq hr.le]

/-- Pointwise lifting identity for `w(x, y, t) = w_rad(√(x² + y²), t)` at `(ρ cos θ, ρ sin θ, t)`
with `0 < ρ`. -/
theorem solvesNLSE2D_radialLift_at_iff (f g : ℝ → ℝ) (w_rad : ℝ → ℝ → ℂ)
    {ρ θ t : ℝ} (hρ : 0 < ρ)
    (hreg : ContDiffAt ℝ 2 (fun ρ' ↦ (f ‖w_rad ρ' t‖ : ℂ) * w_rad ρ' t) ρ) :
    (let w := fun x y t' ↦ w_rad (Real.sqrt (x ^ 2 + y ^ 2)) t';
     Complex.I * pdt w (ρ * Real.cos θ) (ρ * Real.sin θ) t +
       laplacian2D (fun x' y' t' ↦ (f ‖w x' y' t'‖ : ℂ) * w x' y' t')
         (ρ * Real.cos θ) (ρ * Real.sin θ) t +
       (g ‖w (ρ * Real.cos θ) (ρ * Real.sin θ) t‖ : ℂ) *
         w (ρ * Real.cos θ) (ρ * Real.sin θ) t = 0) ↔
      (Complex.I * deriv (fun t' ↦ w_rad ρ t') t +
        ((ρ⁻¹ : ℝ) : ℂ) * deriv (fun ρ' : ℝ ↦ (ρ' : ℂ) *
          deriv (fun ρ'' ↦ (f ‖w_rad ρ'' t‖ : ℂ) * w_rad ρ'' t) ρ') ρ +
        (g ‖w_rad ρ t‖ : ℂ) * w_rad ρ t = 0) := by
  dsimp only
  let w : ℝ → ℝ → ℝ → ℂ := fun x y t' ↦ w_rad (Real.sqrt (x ^ 2 + y ^ 2)) t'
  let U : ℝ → ℝ → ℝ → ℂ := fun x y t' ↦ (f ‖w x y t'‖ : ℂ) * w x y t'
  let F_rad : ℝ → ℂ := fun ρ' ↦ (f ‖w_rad ρ' t‖ : ℂ) * w_rad ρ' t
  let x := ρ * Real.cos θ; let y := ρ * Real.sin θ
  have hsq_pos : x ^ 2 + y ^ 2 ≠ 0 :=
    (show x ^ 2 + y ^ 2 = ρ ^ 2 by linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ) ▸
      pow_ne_zero 2 hρ.ne'
  have hU_smooth : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 t) (x, y) :=
    (sqrt_polar_sq_add_sq hρ ▸ hreg).comp (x, y)
      (((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt hsq_pos)
  let u : ℝ → ℝ → ℝ → ℂ := fun ρ' θ' t' ↦ U (ρ' * Real.cos θ') (ρ' * Real.sin θ') t'
  have hu_eq : ∀ {r θ' : ℝ}, 0 < r → u r θ' t = F_rad r := fun hr ↦ by
    dsimp only [u, U, w, F_rad]; rw [sqrt_polar_sq_add_sq hr]
  have hpdy2 : pdy (pdy u) ρ θ t = 0 := by simp [pdy_apply, hu_eq hρ]
  have hrad_ev : ∀ᶠ r in 𝓝 ρ, r • pdx u r θ t = (r : ℂ) * deriv F_rad r := by
    filter_upwards [eventually_gt_nhds hρ] with r hr
    rw [pdx_apply, Filter.EventuallyEq.deriv_eq (by
      filter_upwards [eventually_gt_nhds hr] with r' hr'; exact hu_eq hr'), Complex.real_smul]
  rw [← laplacian2D_polar_general U hρ.ne' hU_smooth, hpdy2, smul_zero, add_zero,
    Filter.EventuallyEq.deriv_eq hrad_ev, Complex.real_smul, Complex.ofReal_inv]
  simp [pdt_apply, sqrt_polar_sq_add_sq hρ, F_rad]

/-- Domain-restricted radial lifting equivalence on `Ω₀ ⊆ (0, ∞) × ℝ`:
`w(x, y, t) = w_rad(√(x² + y²), t)` solves `(eq00b)` on the lifted domain iff `w_rad` solves
`(eq01c)` on `Ω₀`. -/
theorem solvesNLSE2DOn_radialLift_on_iff (f g : ℝ → ℝ) (Ω₀ : Set (ℝ × ℝ)) (w_rad : ℝ → ℝ → ℂ)
    (hreg : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω₀ →
      ContDiffAt ℝ 2 (fun ρ' ↦ (f ‖w_rad ρ' t‖ : ℂ) * w_rad ρ' t) ρ) :
    SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧
          (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2), p.2.2) ∈ Ω₀}
        (fun x y t ↦ w_rad (Real.sqrt (x ^ 2 + y ^ 2)) t) ↔
      SolvesRadialNLSE2DOn f g Ω₀ w_rad := by
  rw [solvesNLSE2DOn_iff, solvesRadialNLSE2DOn_iff]; dsimp only
  refine ⟨fun hCart ρ t hρ hmem ↦ ?_, fun hRad x y t ⟨hxy, hmem⟩ ↦ ?_⟩
  · have hc := hCart _ _ _ ⟨polar_ne_zero (θ := 0) hρ, by
      dsimp only; rw [sqrt_polar_sq_add_sq (θ := 0) hρ]; exact hmem⟩
    exact ⟨by simpa [Real.sqrt_sq hρ.le] using hc.1, hreg ρ t hρ hmem,
      (solvesNLSE2D_radialLift_at_iff f g w_rad hρ (hreg ρ t hρ hmem)).mp hc.2.2.2⟩
  · dsimp only at hxy hmem
    obtain ⟨ρ, θ, hρ, hx, hy⟩ := exists_polar_of_ne_zero hxy
    have hmem' : (ρ, t) ∈ Ω₀ := by rwa [← hx, ← hy, sqrt_polar_sq_add_sq hρ] at hmem
    have hr := hRad ρ t hρ hmem'
    have hsqrt_eq : Real.sqrt (x ^ 2 + y ^ 2) = ρ := by
      rw [← hx, ← hy, sqrt_polar_sq_add_sq hρ]
    have hsq_pos : x ^ 2 + y ^ 2 ≠ 0 :=
      (show x ^ 2 + y ^ 2 = ρ ^ 2 by
        rw [← hx, ← hy]; linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ) ▸
        pow_ne_zero 2 hρ.ne'
    have hreg_x : ContDiffAt ℝ 2 (fun x' ↦
        (f ‖w_rad (Real.sqrt (x' ^ 2 + y ^ 2)) t‖ : ℂ) *
          w_rad (Real.sqrt (x' ^ 2 + y ^ 2)) t) x :=
      (hsqrt_eq ▸ hreg ρ t hρ hmem').comp x
        (((contDiffAt_id.pow 2).add contDiffAt_const).sqrt hsq_pos)
    have hreg_y : ContDiffAt ℝ 2 (fun y' ↦
        (f ‖w_rad (Real.sqrt (x ^ 2 + y' ^ 2)) t‖ : ℂ) *
          w_rad (Real.sqrt (x ^ 2 + y' ^ 2)) t) y :=
      (hsqrt_eq ▸ hreg ρ t hρ hmem').comp y
        ((contDiffAt_const.add (contDiffAt_id.pow 2)).sqrt hsq_pos)
    refine ⟨by simpa [hsqrt_eq] using hr.1, hreg_x, hreg_y, ?_⟩
    rw [← hx, ← hy]
    exact (solvesNLSE2D_radialLift_at_iff f g w_rad hρ (hreg ρ t hρ hmem')).mpr hr.2.2

/-- Global radial lifting equivalence: `w(x, y, t) = w_rad(√(x² + y²), t)` satisfies
`SolvesNLSE2DOn` on `{(x, y, t) | (x, y) ≠ (0, 0)}` iff `w_rad` satisfies `SolvesRadialNLSE2D`. -/
theorem solvesNLSE2DOn_radialLift_iff (f g : ℝ → ℝ) (w_rad : ℝ → ℝ → ℂ)
    (hreg : ∀ ρ t : ℝ, 0 < ρ →
      ContDiffAt ℝ 2 (fun ρ' ↦ (f ‖w_rad ρ' t‖ : ℂ) * w_rad ρ' t) ρ) :
    SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)}
        (fun x y t ↦ w_rad (Real.sqrt (x ^ 2 + y ^ 2)) t) ↔ SolvesRadialNLSE2D f g w_rad := by
  rw [solvesRadialNLSE2D_iff_on_univ]
  simpa [Set.mem_univ, and_true] using
    solvesNLSE2DOn_radialLift_on_iff f g Set.univ w_rad (fun ρ t hρ _ ↦ hreg ρ t hρ)

/-- Specialization of `solvesNLSE2DOn_radialLift_iff` to `(eq00a)` and `(eq01b)` (`f ≡ 1`). -/
theorem solvesNLSE2DStandardOn_radialLift_iff (g : ℝ → ℝ) (w_rad : ℝ → ℝ → ℂ)
    (hreg : ∀ ρ t : ℝ, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ w_rad ρ' t) ρ) :
    SolvesNLSE2DStandardOn g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)}
        (fun x y t ↦ w_rad (Real.sqrt (x ^ 2 + y ^ 2)) t) ↔
      SolvesRadialNLSE2DStandard g w_rad := by
  rw [← solvesNLSE2DOn_one_iff, ← solvesRadialNLSE2D_one_iff]
  exact solvesNLSE2DOn_radialLift_iff (fun _ ↦ 1) g w_rad
    (fun ρ t hρ ↦ by simpa using hreg ρ t hρ)

end RadialReductions

section PolarReductions2D

private theorem differentiableAt_const_add_iff (c : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ c + q s) x ↔ DifferentiableAt ℝ q x := by
  refine ⟨fun h ↦ ?_, fun h ↦ (differentiableAt_const c).add h⟩
  have hsub : DifferentiableAt ℝ (fun s ↦ c + q s - c) x := h.sub (differentiableAt_const c)
  rwa [show (fun s ↦ c + q s - c) = q from funext fun s ↦ add_sub_cancel_left c (q s)] at hsub

private theorem contDiffAt_const_add_iff (c : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    ContDiffAt ℝ 2 (fun s ↦ c + q s) x ↔ ContDiffAt ℝ 2 q x := by
  refine ⟨fun h ↦ ?_, fun h ↦ contDiffAt_const.add h⟩
  have hsub : ContDiffAt ℝ 2 (fun s ↦ c + q s - c) x := h.sub contDiffAt_const
  rwa [show (fun s ↦ c + q s - c) = q from funext fun s ↦ add_sub_cancel_left c (q s)] at hsub

/-- Stationary 2D polar PDE system in `(ρ, θ)` arising from `(new07)`:
`r(ρ, θ, t) = r₀(ρ, θ)`, `φ(ρ, θ, t) = A * t + ξ(ρ, θ)`. -/
def SolvesStationaryPolarSystemOn (f g : ℝ → ℝ) (A : ℝ) (Ω : Set (ℝ × ℝ))
    (r ξ : ℝ → ℝ → ℝ) : Prop :=
  let h := fun ρ θ ↦ r ρ θ * f (r ρ θ)
  ∀ ρ θ : ℝ, 0 < ρ → (ρ, θ) ∈ Ω →
    ContDiffAt ℝ 2 (fun ρ' ↦ h ρ' θ) ρ ∧
    ContDiffAt ℝ 2 (fun θ' ↦ h ρ θ') θ ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ ξ ρ' θ) ρ ∧
    ContDiffAt ℝ 2 (fun θ' ↦ ξ ρ θ') θ ∧
    -r ρ θ * A + radialOp (fun ρ' ↦ h ρ' θ) ρ + ρ⁻¹ ^ 2 *
        deriv (fun θ' ↦ deriv (fun θ'' ↦ h ρ θ'') θ') θ - h ρ θ * (deriv (fun ρ' ↦ ξ ρ' θ) ρ ^ 2 +
          ρ⁻¹ ^ 2 * deriv (fun θ' ↦ ξ ρ θ') θ ^ 2) + r ρ θ * g (r ρ θ) = 0 ∧
      2 * (deriv (fun ρ' ↦ h ρ' θ) ρ * deriv (fun ρ' ↦ ξ ρ' θ) ρ + ρ⁻¹ ^ 2 *
          deriv (fun θ' ↦ h ρ θ') θ * deriv (fun θ' ↦ ξ ρ θ') θ) + h ρ θ *
        (radialOp (fun ρ' ↦ ξ ρ' θ) ρ +
          ρ⁻¹ ^ 2 * deriv (fun θ' ↦ deriv (fun θ'' ↦ ξ ρ θ'') θ') θ) = 0

theorem solvesStationaryPolarSystemOn_iff (f g : ℝ → ℝ) (A : ℝ) (Ω : Set (ℝ × ℝ))
    (r ξ : ℝ → ℝ → ℝ) :
    SolvesStationaryPolarSystemOn f g A Ω r ξ ↔
      let h := fun ρ θ ↦ r ρ θ * f (r ρ θ)
      ∀ ρ θ : ℝ, 0 < ρ → (ρ, θ) ∈ Ω →
        ContDiffAt ℝ 2 (fun ρ' ↦ h ρ' θ) ρ ∧
        ContDiffAt ℝ 2 (fun θ' ↦ h ρ θ') θ ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ ξ ρ' θ) ρ ∧
        ContDiffAt ℝ 2 (fun θ' ↦ ξ ρ θ') θ ∧
        -r ρ θ * A + radialOp (fun ρ' ↦ h ρ' θ) ρ + ρ⁻¹ ^ 2 *
            deriv (fun θ' ↦ deriv (fun θ'' ↦ h ρ θ'') θ') θ - h ρ θ *
            (deriv (fun ρ' ↦ ξ ρ' θ) ρ ^ 2 + ρ⁻¹ ^ 2 * deriv (fun θ' ↦ ξ ρ θ') θ ^ 2) +
            r ρ θ * g (r ρ θ) = 0 ∧
          2 * (deriv (fun ρ' ↦ h ρ' θ) ρ * deriv (fun ρ' ↦ ξ ρ' θ) ρ + ρ⁻¹ ^ 2 *
              deriv (fun θ' ↦ h ρ θ') θ * deriv (fun θ' ↦ ξ ρ θ') θ) + h ρ θ *
            (radialOp (fun ρ' ↦ ξ ρ' θ) ρ +
              ρ⁻¹ ^ 2 * deriv (fun θ' ↦ deriv (fun θ'' ↦ ξ ρ θ'') θ') θ) = 0 := Iff.rfl

/-- Reduction `1°` `(new07)`: time-periodic solutions `r = r₀(ρ, θ)`, `φ = A t + ξ(ρ, θ)` of
`(eq04ab)` correspond equivalently to `SolvesStationaryPolarSystemOn`. -/
theorem solvesPolarCoordSystemOn_stationary_iff (f g : ℝ → ℝ) (A : ℝ) (Ω : Set (ℝ × ℝ))
    (r₀ ξ : ℝ → ℝ → ℝ) :
    SolvesPolarCoordSystemOn f g {(ρ, θ, _t) | (ρ, θ) ∈ Ω}
        (fun ρ θ _ ↦ r₀ ρ θ) (fun ρ θ t ↦ A * t + ξ ρ θ) ↔
      SolvesStationaryPolarSystemOn f g A Ω r₀ ξ := by
  rw [solvesPolarCoordSystemOn_iff, solvesStationaryPolarSystemOn_iff]; dsimp only
  have hpdt_φ : ∀ ρ θ t : ℝ, pdt (fun ρ' θ' t' ↦ A * t' + ξ ρ' θ') ρ θ t = A := fun ρ θ t ↦
    pdt_eq_of_hasDerivAt (by simpa using ((hasDerivAt_id t).const_mul A).add_const (ξ ρ θ))
  refine ⟨fun h ρ θ hρ hmem ↦ ?_, fun h ρ θ t hρ hmem ↦ ?_⟩
  · have h0 := h ρ θ 0 hρ hmem
    simp only [hpdt_φ, pdt_only_x_y, pdx_apply, pdy_apply, deriv_const_add,
      contDiffAt_const_add_iff] at h0
    refine ⟨h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, ?_⟩
    simpa [radialOp_apply] using h0.2.2.2.2.2.2
  · have h0 := h ρ θ hρ hmem
    refine ⟨differentiableAt_const _,
      ((hasDerivAt_id t).const_mul A |>.add_const (ξ ρ θ)).differentiableAt, h0.1, h0.2.1,
      (contDiffAt_const_add_iff _ _ _).mpr h0.2.2.1,
      (contDiffAt_const_add_iff _ _ _).mpr h0.2.2.2.1, ?_⟩
    simpa [hpdt_φ, pdt_only_x_y, pdx_apply, pdy_apply, deriv_const_add] using h0.2.2.2.2

/-- 2D PDE system in `(ρ, t)` arising from `(new08)`:
`r(ρ, θ, t) = r₀(ρ, t)`, `φ(ρ, θ, t) = A * θ + η(ρ, t)`. -/
def SolvesAngularPeriodicPolarSystemOn (f g : ℝ → ℝ) (A : ℝ) (Ω : Set (ℝ × ℝ))
    (r η : ℝ → ℝ → ℝ) : Prop :=
  let h := fun ρ t ↦ r ρ t * f (r ρ t)
  ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω →
    DifferentiableAt ℝ (fun t' ↦ r ρ t') t ∧
    DifferentiableAt ℝ (fun t' ↦ η ρ t') t ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ h ρ' t) ρ ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ η ρ' t) ρ ∧
    -r ρ t * deriv (fun t' ↦ η ρ t') t + radialOp (fun ρ' ↦ h ρ' t) ρ -
        h ρ t * (deriv (fun ρ' ↦ η ρ' t) ρ ^ 2 + A ^ 2 * ρ⁻¹ ^ 2) + r ρ t * g (r ρ t) = 0 ∧
      deriv (fun t' ↦ r ρ t') t + 2 * deriv (fun ρ' ↦ h ρ' t) ρ * deriv (fun ρ' ↦ η ρ' t) ρ +
        h ρ t * radialOp (fun ρ' ↦ η ρ' t) ρ = 0

theorem solvesAngularPeriodicPolarSystemOn_iff (f g : ℝ → ℝ) (A : ℝ) (Ω : Set (ℝ × ℝ))
    (r η : ℝ → ℝ → ℝ) :
    SolvesAngularPeriodicPolarSystemOn f g A Ω r η ↔
      let h := fun ρ t ↦ r ρ t * f (r ρ t)
      ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω →
        DifferentiableAt ℝ (fun t' ↦ r ρ t') t ∧
        DifferentiableAt ℝ (fun t' ↦ η ρ t') t ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ h ρ' t) ρ ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ η ρ' t) ρ ∧
        -r ρ t * deriv (fun t' ↦ η ρ t') t + radialOp (fun ρ' ↦ h ρ' t) ρ -
            h ρ t * (deriv (fun ρ' ↦ η ρ' t) ρ ^ 2 + A ^ 2 * ρ⁻¹ ^ 2) + r ρ t * g (r ρ t) = 0 ∧
          deriv (fun t' ↦ r ρ t') t + 2 * deriv (fun ρ' ↦ h ρ' t) ρ * deriv (fun ρ' ↦ η ρ' t) ρ +
            h ρ t * radialOp (fun ρ' ↦ η ρ' t) ρ = 0 := Iff.rfl

/-- Reduction `2°` `(new08)`: angular-periodic solutions `r = r₀(ρ, t)`, `φ = A θ + η(ρ, t)` of
`(eq04ab)` correspond equivalently to `SolvesAngularPeriodicPolarSystemOn`. -/
theorem solvesPolarCoordSystemOn_angularPeriodic_iff (f g : ℝ → ℝ) (A : ℝ) (Ω : Set (ℝ × ℝ))
    (r₀ η : ℝ → ℝ → ℝ) :
    SolvesPolarCoordSystemOn f g {(ρ, _θ, t) | (ρ, t) ∈ Ω}
        (fun ρ _ t ↦ r₀ ρ t) (fun ρ θ t ↦ A * θ + η ρ t) ↔
      SolvesAngularPeriodicPolarSystemOn f g A Ω r₀ η := by
  rw [solvesPolarCoordSystemOn_iff, solvesAngularPeriodicPolarSystemOn_iff]; dsimp only
  have hpdy_φ : ∀ ρ θ t : ℝ, pdy (fun ρ' θ' t' ↦ A * θ' + η ρ' t') ρ θ t = A := fun ρ θ t ↦
    pdy_eq_of_hasDerivAt (by simpa using ((hasDerivAt_id θ).const_mul A).add_const (η ρ t))
  have hpdy2_φ : ∀ ρ θ t : ℝ, pdy (pdy (fun ρ' θ' t' ↦ A * θ' + η ρ' t')) ρ θ t = 0 :=
    fun ρ θ t ↦ by rw [pdy_apply]; simp only [hpdy_φ, deriv_const]
  have hrad_φ : ∀ ρ θ t : ℝ,
      radialOp (fun ρ' ↦ A * θ + η ρ' t) ρ = radialOp (fun ρ' ↦ η ρ' t) ρ :=
    fun _ _ _ ↦ by simp [radialOp_apply, deriv_const_add]
  refine ⟨fun h ρ t hρ hmem ↦ ?_, fun h ρ θ t hρ hmem ↦ ?_⟩
  · have h0 := h ρ 0 t hρ hmem
    simp only [hpdy2_φ, hpdy_φ, differentiableAt_const_add_iff, contDiffAt_const_add_iff] at h0
    simp only [pdy_apply, pdx_apply, pdt_apply, deriv_const, mul_zero, zero_mul, add_zero,
      zero_add] at h0
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.2.1,
      by linear_combination h0.2.2.2.2.2.2.1, by linear_combination h0.2.2.2.2.2.2.2⟩
  · have h0 := h ρ t hρ hmem
    refine ⟨h0.1, (differentiableAt_const_add_iff _ _ _).mpr h0.2.1, h0.2.2.1, contDiffAt_const,
      (contDiffAt_const_add_iff _ _ _).mpr h0.2.2.2.1,
      (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const, ?_⟩
    simp only [hpdy2_φ, hpdy_φ, hrad_φ]
    simp only [pdy_apply, pdx_apply, pdt_apply, deriv_const_add, deriv_const, mul_zero, zero_mul,
      add_zero]
    exact ⟨by linear_combination h0.2.2.2.2.1, by linear_combination h0.2.2.2.2.2⟩

/-- Specialization of `(new08)` to `(nn20)`: `r = r₀(ρ)`, `η(ρ, t) = C₁ t + C₃` reduces `(new08)`
to the single radial ODE `(nn21)`. -/
theorem solvesAngularPeriodicPolarSystemOn_nn20_iff (f g : ℝ → ℝ) (C₁ C₂ C₃ : ℝ)
    (Ω : Set (ℝ × ℝ)) (r₀ : ℝ → ℝ)
    (hh_reg : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ) :
    SolvesAngularPeriodicPolarSystemOn f g C₂ Ω (fun ρ _ ↦ r₀ ρ) (fun _ t ↦ C₁ * t + C₃) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω →
        radialOp h ρ - C₂ ^ 2 * ρ⁻¹ ^ 2 * h ρ - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 := by
  rw [solvesAngularPeriodicPolarSystemOn_iff]; dsimp only
  have hdη : ∀ t : ℝ, deriv (fun t' ↦ C₁ * t' + C₃) t = C₁ := fun t ↦ by
    rw [deriv_add_const]; simp
  refine forall₄_congr fun ρ t hρ hmem ↦ ?_
  have hη_t : DifferentiableAt ℝ (fun t' ↦ C₁ * t' + C₃) t :=
    ((differentiableAt_const C₁).mul differentiableAt_id).add (differentiableAt_const C₃)
  simp only [hdη, deriv_const, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, radialOp_apply, mul_zero, add_zero, and_true, differentiableAt_const, true_and,
    hη_t, contDiffAt_const, hh_reg ρ t hρ hmem]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Specialization of `(new08)` to `(nn23)`: `r = r₀(ρ)`, `η(ρ, t) = C₁ t + ξ(ρ)` reduces
`(new08)` to the coupled radial ODE system for `(r₀, ξ)`. -/
theorem solvesAngularPeriodicPolarSystemOn_nn23_iff (f g : ℝ → ℝ) (C₁ C₂ : ℝ)
    (Ω : Set (ℝ × ℝ)) (r₀ ξ : ℝ → ℝ)
    (hh_reg : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ)
    (hξ_reg : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω → ContDiffAt ℝ 2 ξ ρ) :
    SolvesAngularPeriodicPolarSystemOn f g C₂ Ω (fun ρ _ ↦ r₀ ρ) (fun ρ t ↦ C₁ * t + ξ ρ) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω →
        -C₁ * r₀ ρ + radialOp h ρ - h ρ * (deriv ξ ρ ^ 2 + C₂ ^ 2 * ρ⁻¹ ^ 2) +
            r₀ ρ * g (r₀ ρ) = 0 ∧
          2 * deriv h ρ * deriv ξ ρ + h ρ * radialOp ξ ρ = 0 := by
  rw [solvesAngularPeriodicPolarSystemOn_iff]; dsimp only
  have hdη_t : ∀ ρ t : ℝ, deriv (fun t' ↦ C₁ * t' + ξ ρ) t = C₁ := fun ρ t ↦ by
    rw [deriv_add_const]; simp
  refine forall₄_congr fun ρ t hρ hmem ↦ ?_
  have hη_t : DifferentiableAt ℝ (fun t' ↦ C₁ * t' + ξ ρ) t :=
    ((differentiableAt_const C₁).mul differentiableAt_id).add (differentiableAt_const _)
  have hη_ρ : ContDiffAt ℝ 2 (fun ρ' ↦ C₁ * t + ξ ρ') ρ :=
    contDiffAt_const.add (hξ_reg ρ t hρ hmem)
  simp only [hdη_t, deriv_const_add, radialOp_apply, deriv_const, zero_add,
    differentiableAt_const, true_and, hη_t, hh_reg ρ t hρ hmem, hη_ρ]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, h2⟩⟩

/-- 2D PDE system in `(ρ, z)` arising from `(new09)`:
`r(ρ, θ, t) = r₀(ρ, z)`, `φ(ρ, θ, t) = C₃ t + C₄ θ + ζ(ρ, z)` with `z = C₁ t + C₂ θ`. -/
def SolvesTravelingPolarSystemOn (f g : ℝ → ℝ) (C₁ C₂ C₃ C₄ : ℝ) (Ω : Set (ℝ × ℝ))
    (r ζ : ℝ → ℝ → ℝ) : Prop :=
  let h := fun ρ z ↦ r ρ z * f (r ρ z)
  ∀ ρ z : ℝ, 0 < ρ → (ρ, z) ∈ Ω →
    (C₁ ≠ 0 → DifferentiableAt ℝ (fun z' ↦ r ρ z') z) ∧
    (C₁ ≠ 0 → DifferentiableAt ℝ (fun z' ↦ ζ ρ z') z) ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ h ρ' z) ρ ∧
    (C₂ ≠ 0 → ContDiffAt ℝ 2 (fun z' ↦ h ρ z') z) ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ ζ ρ' z) ρ ∧
    (C₂ ≠ 0 → ContDiffAt ℝ 2 (fun z' ↦ ζ ρ z') z) ∧
    -r ρ z * (C₃ + C₁ * deriv (fun z' ↦ ζ ρ z') z) + radialOp (fun ρ' ↦ h ρ' z) ρ +
        C₂ ^ 2 * ρ⁻¹ ^ 2 * deriv (fun z' ↦ deriv (fun z'' ↦ h ρ z'') z') z -
        h ρ z * (deriv (fun ρ' ↦ ζ ρ' z) ρ ^ 2 + ρ⁻¹ ^ 2 *
          (C₄ + C₂ * deriv (fun z' ↦ ζ ρ z') z) ^ 2) + r ρ z * g (r ρ z) = 0 ∧
      C₁ * deriv (fun z' ↦ r ρ z') z + 2 * (deriv (fun ρ' ↦ h ρ' z) ρ *
          deriv (fun ρ' ↦ ζ ρ' z) ρ + C₂ * ρ⁻¹ ^ 2 * deriv (fun z' ↦ h ρ z') z *
          (C₄ + C₂ * deriv (fun z' ↦ ζ ρ z') z)) + h ρ z * (radialOp (fun ρ' ↦ ζ ρ' z) ρ +
          C₂ ^ 2 * ρ⁻¹ ^ 2 * deriv (fun z' ↦ deriv (fun z'' ↦ ζ ρ z'') z') z) = 0

theorem solvesTravelingPolarSystemOn_iff (f g : ℝ → ℝ) (C₁ C₂ C₃ C₄ : ℝ) (Ω : Set (ℝ × ℝ))
    (r ζ : ℝ → ℝ → ℝ) :
    SolvesTravelingPolarSystemOn f g C₁ C₂ C₃ C₄ Ω r ζ ↔
      let h := fun ρ z ↦ r ρ z * f (r ρ z)
      ∀ ρ z : ℝ, 0 < ρ → (ρ, z) ∈ Ω →
        (C₁ ≠ 0 → DifferentiableAt ℝ (fun z' ↦ r ρ z') z) ∧
        (C₁ ≠ 0 → DifferentiableAt ℝ (fun z' ↦ ζ ρ z') z) ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ h ρ' z) ρ ∧
        (C₂ ≠ 0 → ContDiffAt ℝ 2 (fun z' ↦ h ρ z') z) ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ ζ ρ' z) ρ ∧
        (C₂ ≠ 0 → ContDiffAt ℝ 2 (fun z' ↦ ζ ρ z') z) ∧
        -r ρ z * (C₃ + C₁ * deriv (fun z' ↦ ζ ρ z') z) + radialOp (fun ρ' ↦ h ρ' z) ρ +
            C₂ ^ 2 * ρ⁻¹ ^ 2 * deriv (fun z' ↦ deriv (fun z'' ↦ h ρ z'') z') z -
            h ρ z * (deriv (fun ρ' ↦ ζ ρ' z) ρ ^ 2 + ρ⁻¹ ^ 2 *
              (C₄ + C₂ * deriv (fun z' ↦ ζ ρ z') z) ^ 2) + r ρ z * g (r ρ z) = 0 ∧
          C₁ * deriv (fun z' ↦ r ρ z') z + 2 * (deriv (fun ρ' ↦ h ρ' z) ρ *
              deriv (fun ρ' ↦ ζ ρ' z) ρ + C₂ * ρ⁻¹ ^ 2 * deriv (fun z' ↦ h ρ z') z *
              (C₄ + C₂ * deriv (fun z' ↦ ζ ρ z') z)) + h ρ z * (radialOp (fun ρ' ↦ ζ ρ' z) ρ +
              C₂ ^ 2 * ρ⁻¹ ^ 2 * deriv (fun z' ↦ deriv (fun z'' ↦ ζ ρ z'') z') z) = 0 := Iff.rfl

private theorem deriv_linear_comp_add {q : ℝ → ℝ} {c a b x : ℝ}
    (hc : c ≠ 0 → DifferentiableAt ℝ q (b + c * x)) :
    deriv (fun s ↦ a * s + q (b + c * s)) x = a + c * deriv q (b + c * x) := by
  by_cases h0 : c = 0
  · subst h0; simp only [zero_mul, add_zero, deriv_add_const]; simp
  · exact (((hasDerivAt_id' x).const_mul a).congr_deriv (by ring) |>.add (by
      simpa [Function.comp_def] using (hc h0).hasDerivAt.comp x
        (by simpa using ((hasDerivAt_id x).const_mul c).const_add b))).deriv.trans (by ring)
private theorem deriv_deriv_linear_comp_add {q : ℝ → ℝ} {c a b x : ℝ}
    (hc : c ≠ 0 → ContDiffAt ℝ 2 q (b + c * x)) :
    deriv (fun s ↦ deriv (fun s' ↦ a * s' + q (b + c * s')) s) x =
      c ^ 2 * deriv (deriv q) (b + c * x) := by
  by_cases h0 : c = 0
  · subst h0
    rw [show (fun s ↦ deriv (fun s' ↦ a * s' + q (b + 0 * s')) s) = fun _ ↦ a from
        funext fun s ↦ by simp only [zero_mul, add_zero, deriv_add_const]; simp,
      deriv_const, zero_pow two_ne_zero, zero_mul]
  · have hcd := hc h0
    have hcomp : HasDerivAt (fun s ↦ deriv q (b + c * s))
        (deriv (deriv q) (b + c * x) * c) x := by
      simpa [Function.comp_def] using (contDiffAt_two_deriv_diffAt hcd).hasDerivAt.comp x
        (by simpa using ((hasDerivAt_id x).const_mul c).const_add b)
    refine (Filter.EventuallyEq.deriv_eq ?_).trans
      (((hasDerivAt_const x a).add (hcomp.const_mul c)).congr_deriv (by ring)).deriv
    filter_upwards [(continuous_const.add (continuous_const.mul
      continuous_id)).continuousAt.preimage_mem_nhds (contDiffAt_ev_diffAt hcd)] with s hs
    exact deriv_linear_comp_add (fun _ ↦ hs)

/-- Pointwise equivalence between `(eq04ab)` and `(new09)` at `(ρ, θ, t)` with
`z = C₁ t + C₂ θ`. -/
theorem solvesPolarCoordSystemOn_traveling_at_iff (f g : ℝ → ℝ) (C₁ C₂ C₃ C₄ : ℝ)
    (r₀ ζ : ℝ → ℝ → ℝ) {ρ θ t : ℝ}
    (hr_z : C₁ ≠ 0 → DifferentiableAt ℝ (fun z' ↦ r₀ ρ z') (C₁ * t + C₂ * θ))
    (hh_z : C₂ ≠ 0 → ContDiffAt ℝ 2 (fun z' ↦ r₀ ρ z' * f (r₀ ρ z')) (C₁ * t + C₂ * θ))
    (hζ_z1 : C₁ ≠ 0 → DifferentiableAt ℝ (fun z' ↦ ζ ρ z') (C₁ * t + C₂ * θ))
    (hζ_z2 : C₂ ≠ 0 → ContDiffAt ℝ 2 (fun z' ↦ ζ ρ z') (C₁ * t + C₂ * θ)) :
    (let r := fun ρ' θ' t' ↦ r₀ ρ' (C₁ * t' + C₂ * θ');
     let φ := fun ρ' θ' t' ↦ C₃ * t' + C₄ * θ' + ζ ρ' (C₁ * t' + C₂ * θ');
     let h := fun ρ' θ' t' ↦ r ρ' θ' t' * f (r ρ' θ' t');
     -r ρ θ t * pdt φ ρ θ t + radialOp (fun ρ' ↦ h ρ' θ t) ρ + ρ⁻¹ ^ 2 * pdy (pdy h) ρ θ t -
         h ρ θ t * (pdx φ ρ θ t ^ 2 + ρ⁻¹ ^ 2 * pdy φ ρ θ t ^ 2) + r ρ θ t * g (r ρ θ t) = 0 ∧
       pdt r ρ θ t + 2 * (pdx h ρ θ t * pdx φ ρ θ t + ρ⁻¹ ^ 2 * pdy h ρ θ t * pdy φ ρ θ t) +
         h ρ θ t * (radialOp (fun ρ' ↦ φ ρ' θ t) ρ + ρ⁻¹ ^ 2 * pdy (pdy φ) ρ θ t) = 0) ↔
      (let z := C₁ * t + C₂ * θ; let h₀ := fun ρ' z' ↦ r₀ ρ' z' * f (r₀ ρ' z');
       -r₀ ρ z * (C₃ + C₁ * deriv (fun z' ↦ ζ ρ z') z) + radialOp (fun ρ' ↦ h₀ ρ' z) ρ +
           C₂ ^ 2 * ρ⁻¹ ^ 2 * deriv (fun z' ↦ deriv (fun z'' ↦ h₀ ρ z'') z') z -
           h₀ ρ z * (deriv (fun ρ' ↦ ζ ρ' z) ρ ^ 2 +
             ρ⁻¹ ^ 2 * (C₄ + C₂ * deriv (fun z' ↦ ζ ρ z') z) ^ 2) + r₀ ρ z * g (r₀ ρ z) = 0 ∧
         C₁ * deriv (fun z' ↦ r₀ ρ z') z +
           2 * (deriv (fun ρ' ↦ h₀ ρ' z) ρ * deriv (fun ρ' ↦ ζ ρ' z) ρ +
             C₂ * ρ⁻¹ ^ 2 * deriv (fun z' ↦ h₀ ρ z') z *
               (C₄ + C₂ * deriv (fun z' ↦ ζ ρ z') z)) +
           h₀ ρ z * (radialOp (fun ρ' ↦ ζ ρ' z) ρ +
             C₂ ^ 2 * ρ⁻¹ ^ 2 * deriv (fun z' ↦ deriv (fun z'' ↦ ζ ρ z'') z') z) = 0) := by
  dsimp only; let z := C₁ * t + C₂ * θ; let h₀ : ℝ → ℝ → ℝ := fun ρ' z' ↦ r₀ ρ' z' * f (r₀ ρ' z')
  let r := fun ρ' θ' t' ↦ r₀ ρ' (C₁ * t' + C₂ * θ')
  let φ := fun ρ' θ' t' ↦ C₃ * t' + C₄ * θ' + ζ ρ' (C₁ * t' + C₂ * θ')
  let h := fun ρ' θ' t' ↦ r ρ' θ' t' * f (r ρ' θ' t')
  have hpdt_r : pdt r ρ θ t = C₁ * deriv (fun z' ↦ r₀ ρ z') z := by
    rw [pdt_apply]; simpa [r, add_comm] using deriv_linear_comp_add (q := fun z' ↦ r₀ ρ z')
      (a := 0) (b := C₂ * θ) (c := C₁) (x := t) (fun h1 ↦ by simpa [add_comm] using hr_z h1)
  have hpdt_φ : pdt φ ρ θ t = C₃ + C₁ * deriv (fun z' ↦ ζ ρ z') z := by
    rw [pdt_apply]; simp only [φ, add_right_comm _ (C₄ * θ), deriv_add_const]
    simpa [z, add_comm] using deriv_linear_comp_add (q := fun z' ↦ ζ ρ z') (a := C₃)
      (b := C₂ * θ) (c := C₁) (x := t) (fun h1 ↦ by simpa [add_comm] using hζ_z1 h1)
  have hpdy_φ : pdy φ ρ θ t = C₄ + C₂ * deriv (fun z' ↦ ζ ρ z') z := by
    rw [pdy_apply]; simp only [φ, add_assoc, deriv_const_add]
    exact deriv_linear_comp_add (fun h2 ↦ (hζ_z2 h2).differentiableAt two_ne_zero)
  have hpdy2_φ : pdy (pdy φ) ρ θ t = C₂ ^ 2 * deriv (deriv (ζ ρ)) z := by
    simp only [pdy_apply, φ, add_assoc, deriv_const_add]
    exact deriv_deriv_linear_comp_add hζ_z2
  have hpdy_h : pdy h ρ θ t = C₂ * deriv (fun z' ↦ h₀ ρ z') z := by
    rw [pdy_apply]; simpa [h, r, h₀] using deriv_linear_comp_add (q := fun z' ↦ h₀ ρ z')
      (a := 0) (fun h2 ↦ (hh_z h2).differentiableAt two_ne_zero)
  have hpdy2_h : pdy (pdy h) ρ θ t = C₂ ^ 2 * deriv (deriv (h₀ ρ)) z := by
    simpa [pdy_apply, h, r, h₀] using deriv_deriv_linear_comp_add (q := h₀ ρ) (a := 0) hh_z
  rw [hpdt_r, hpdt_φ, hpdy_φ, hpdy2_φ, hpdy_h, hpdy2_h]
  simp only [h₀, z, pdx_apply, radialOp_apply, deriv_const_add, mul_assoc,
    mul_left_comm (ρ⁻¹ ^ 2) (C₂ ^ 2), mul_left_comm (ρ⁻¹ ^ 2) C₂]

/-- Reduction `3°` `(new09)` (forward direction): every solution of `SolvesTravelingPolarSystemOn`
gives a traveling-wave solution of `(eq04ab)`. -/
theorem solvesPolarCoordSystemOn_of_traveling (f g : ℝ → ℝ) (C₁ C₂ C₃ C₄ : ℝ)
    (Ω : Set (ℝ × ℝ)) (r₀ ζ : ℝ → ℝ → ℝ)
    (hr_z : C₁ ≠ 0 → ∀ ρ z : ℝ, 0 < ρ → (ρ, z) ∈ Ω → DifferentiableAt ℝ (fun z' ↦ r₀ ρ z') z)
    (hh_z : C₂ ≠ 0 → ∀ ρ z : ℝ, 0 < ρ → (ρ, z) ∈ Ω →
      ContDiffAt ℝ 2 (fun z' ↦ r₀ ρ z' * f (r₀ ρ z')) z)
    (hζ_z1 : C₁ ≠ 0 → ∀ ρ z : ℝ, 0 < ρ → (ρ, z) ∈ Ω → DifferentiableAt ℝ (fun z' ↦ ζ ρ z') z)
    (hζ_z2 : C₂ ≠ 0 → ∀ ρ z : ℝ, 0 < ρ → (ρ, z) ∈ Ω → ContDiffAt ℝ 2 (fun z' ↦ ζ ρ z') z)
    (hTrav : SolvesTravelingPolarSystemOn f g C₁ C₂ C₃ C₄ Ω r₀ ζ) :
    SolvesPolarCoordSystemOn f g {(ρ, θ, t) | (ρ, C₁ * t + C₂ * θ) ∈ Ω}
      (fun ρ θ t ↦ r₀ ρ (C₁ * t + C₂ * θ))
      (fun ρ θ t ↦ C₃ * t + C₄ * θ + ζ ρ (C₁ * t + C₂ * θ)) := by
  rw [solvesPolarCoordSystemOn_iff]; rw [solvesTravelingPolarSystemOn_iff] at hTrav
  dsimp only at *
  intro ρ θ t hρ hmem
  have ht := hTrav ρ (C₁ * t + C₂ * θ) hρ hmem
  have hr_t : DifferentiableAt ℝ (fun t' ↦ r₀ ρ (C₁ * t' + C₂ * θ)) t := by
    by_cases h1 : C₁ = 0
    · simp only [h1, zero_mul, zero_add]; exact differentiableAt_const _
    · exact (hr_z h1 ρ _ hρ hmem).comp t
        (((differentiableAt_const C₁).mul differentiableAt_id).add (differentiableAt_const _))
  have hφ_t : DifferentiableAt ℝ (fun t' ↦ C₃ * t' + C₄ * θ + ζ ρ (C₁ * t' + C₂ * θ)) t := by
    have hlin : DifferentiableAt ℝ (fun t' ↦ C₃ * t' + C₄ * θ) t :=
      ((differentiableAt_const C₃).mul differentiableAt_id).add (differentiableAt_const _)
    by_cases h1 : C₁ = 0
    · simp only [h1, zero_mul, zero_add]; exact hlin.add (differentiableAt_const _)
    · exact hlin.add ((hζ_z1 h1 ρ _ hρ hmem).comp t
        (((differentiableAt_const C₁).mul differentiableAt_id).add (differentiableAt_const _)))
  have hh_θ : ContDiffAt ℝ 2
      (fun θ' ↦ r₀ ρ (C₁ * t + C₂ * θ') * f (r₀ ρ (C₁ * t + C₂ * θ'))) θ := by
    by_cases h2 : C₂ = 0
    · simp only [h2, zero_mul, add_zero]; exact contDiffAt_const
    · exact (hh_z h2 ρ _ hρ hmem).comp θ
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
  have hφ_ρ : ContDiffAt ℝ 2 (fun ρ' ↦ C₃ * t + C₄ * θ + ζ ρ' (C₁ * t + C₂ * θ)) ρ :=
    (contDiffAt_const_add_iff _ _ _).mpr ht.2.2.2.2.1
  have hφ_θ : ContDiffAt ℝ 2 (fun θ' ↦ C₃ * t + C₄ * θ' + ζ ρ (C₁ * t + C₂ * θ')) θ := by
    have hlin : ContDiffAt ℝ 2 (fun θ' ↦ C₃ * t + C₄ * θ') θ :=
      contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
    by_cases h2 : C₂ = 0
    · simp only [h2, zero_mul, add_zero]; exact hlin.add contDiffAt_const
    · exact hlin.add ((hζ_z2 h2 ρ _ hρ hmem).comp θ
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)))
  exact ⟨hr_t, hφ_t, ht.2.2.1, hh_θ, hφ_ρ, hφ_θ,
    (solvesPolarCoordSystemOn_traveling_at_iff f g C₁ C₂ C₃ C₄ r₀ ζ
      (fun h1 ↦ hr_z h1 ρ _ hρ hmem) (fun h2 ↦ hh_z h2 ρ _ hρ hmem)
      (fun h1 ↦ hζ_z1 h1 ρ _ hρ hmem) (fun h2 ↦ hζ_z2 h2 ρ _ hρ hmem)).mpr
      ht.2.2.2.2.2.2⟩

/-- Full equivalence for reduction `3°` `(new09)` whenever `(C₁, C₂) ≠ (0, 0)`. -/
theorem solvesPolarCoordSystemOn_traveling_iff (f g : ℝ → ℝ) (C₁ C₂ C₃ C₄ : ℝ)
    (hC : C₁ ≠ 0 ∨ C₂ ≠ 0) (Ω : Set (ℝ × ℝ)) (r₀ ζ : ℝ → ℝ → ℝ)
    (hr_z : C₁ ≠ 0 → ∀ ρ z : ℝ, 0 < ρ → (ρ, z) ∈ Ω → DifferentiableAt ℝ (fun z' ↦ r₀ ρ z') z)
    (hh_z : C₂ ≠ 0 → ∀ ρ z : ℝ, 0 < ρ → (ρ, z) ∈ Ω →
      ContDiffAt ℝ 2 (fun z' ↦ r₀ ρ z' * f (r₀ ρ z')) z)
    (hζ_z1 : C₁ ≠ 0 → ∀ ρ z : ℝ, 0 < ρ → (ρ, z) ∈ Ω → DifferentiableAt ℝ (fun z' ↦ ζ ρ z') z)
    (hζ_z2 : C₂ ≠ 0 → ∀ ρ z : ℝ, 0 < ρ → (ρ, z) ∈ Ω → ContDiffAt ℝ 2 (fun z' ↦ ζ ρ z') z) :
    SolvesPolarCoordSystemOn f g {(ρ, θ, t) | (ρ, C₁ * t + C₂ * θ) ∈ Ω}
        (fun ρ θ t ↦ r₀ ρ (C₁ * t + C₂ * θ))
        (fun ρ θ t ↦ C₃ * t + C₄ * θ + ζ ρ (C₁ * t + C₂ * θ)) ↔
      SolvesTravelingPolarSystemOn f g C₁ C₂ C₃ C₄ Ω r₀ ζ := by
  refine ⟨fun hPol ↦ ?_,
    solvesPolarCoordSystemOn_of_traveling f g C₁ C₂ C₃ C₄ Ω r₀ ζ hr_z hh_z hζ_z1 hζ_z2⟩
  rw [solvesPolarCoordSystemOn_iff] at hPol; rw [solvesTravelingPolarSystemOn_iff]
  dsimp only at *; intro ρ z hρ hmem
  obtain ⟨θ₀, t₀, hz⟩ : ∃ θ₀ t₀ : ℝ, C₁ * t₀ + C₂ * θ₀ = z := hC.elim
    (fun h1 ↦ ⟨0, z / C₁, by rw [mul_div_cancel₀ _ h1, mul_zero, add_zero]⟩)
    (fun h2 ↦ ⟨z / C₂, 0, by rw [mul_zero, zero_add, mul_div_cancel₀ _ h2]⟩)
  have hmem' : (ρ, C₁ * t₀ + C₂ * θ₀) ∈ Ω := by simpa [hz] using hmem
  have hp := hPol ρ θ₀ t₀ hρ hmem'
  refine ⟨fun hc ↦ hr_z hc ρ z hρ hmem, fun hc ↦ hζ_z1 hc ρ z hρ hmem,
    by simpa [hz] using hp.2.2.1, fun hc ↦ hh_z hc ρ z hρ hmem,
    by simpa [hz] using (contDiffAt_const_add_iff _ _ _).mp hp.2.2.2.2.1,
    fun hc ↦ hζ_z2 hc ρ z hρ hmem, ?_⟩
  simpa [hz] using (solvesPolarCoordSystemOn_traveling_at_iff f g C₁ C₂ C₃ C₄ r₀ ζ
    (fun hc ↦ hr_z hc ρ _ hρ hmem') (fun hc ↦ hh_z hc ρ _ hρ hmem')
    (fun hc ↦ hζ_z1 hc ρ _ hρ hmem') (fun hc ↦ hζ_z2 hc ρ _ hρ hmem')).mp
      hp.2.2.2.2.2.2

/-- Reduction `1°` `(new07)`: `C₁ = 0, C₂ = 1, C₃ = A, C₄ = 0` case of `(new09)`. -/
theorem solvesStationaryPolarSystemOn_iff_traveling (f g : ℝ → ℝ) (A : ℝ) (Ω : Set (ℝ × ℝ))
    (r₀ ξ : ℝ → ℝ → ℝ) :
    SolvesStationaryPolarSystemOn f g A Ω r₀ ξ ↔
      SolvesTravelingPolarSystemOn f g 0 1 A 0 Ω r₀ ξ := by
  rw [solvesStationaryPolarSystemOn_iff, solvesTravelingPolarSystemOn_iff]; dsimp only
  refine forall₄_congr fun ρ θ hρ hmem ↦ ?_
  simp only [zero_mul, one_mul, one_pow, zero_add, add_zero, ne_eq, not_true_eq_false,
    IsEmpty.forall_iff, one_ne_zero, not_false_eq_true, forall_true_left, true_and]

/-- Reduction `2°` `(new08)`: `C₁ = 1, C₂ = 0, C₃ = 0, C₄ = A` case of `(new09)`. -/
theorem solvesAngularPeriodicPolarSystemOn_iff_traveling (f g : ℝ → ℝ) (A : ℝ)
    (Ω : Set (ℝ × ℝ)) (r₀ η : ℝ → ℝ → ℝ) :
    SolvesAngularPeriodicPolarSystemOn f g A Ω r₀ η ↔
      SolvesTravelingPolarSystemOn f g 1 0 0 A Ω r₀ η := by
  rw [solvesAngularPeriodicPolarSystemOn_iff, solvesTravelingPolarSystemOn_iff]; dsimp only
  refine forall₄_congr fun ρ t hρ hmem ↦ ?_
  simp only [one_mul, zero_mul, zero_pow two_ne_zero, zero_add, add_zero, ne_eq, one_ne_zero,
    not_false_eq_true, forall_true_left, not_true_eq_false, IsEmpty.forall_iff, true_and]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦
      ⟨h1, h2, h3, h4, by linear_combination h5, by linear_combination h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦
      ⟨h1, h2, h3, h4, by linear_combination h5, by linear_combination h6⟩⟩

end PolarReductions2D

end Papers.arxiv_2512_07382

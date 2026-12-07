module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Carballo, Christiana Pantelidou,
   Benjamin Withers, "Non-modal effects in black hole perturbation theory: Transient
   Superradiance", arXiv:2503.05871 (v2), https://arxiv.org/abs/2503.05871v2, DOI:
   https://doi.org/10.1007/JHEP08(2025)179. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05871.OrrSommerfeld

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perturbed Plane-Poiseuille Flow and Viscous Energy Dissipation

This module formalizes the evolution and viscous energy dissipation theorem for perturbed
plane-Poiseuille flow from Section 2 and Appendix A of `arXiv:2503.05871v2`, proved under standard
Lean axioms on top of `Papers.arxiv_2503_05871.OrrSommerfeld`:
- the `PerturbedPoiseuilleSolution` structure bundling the linearized $O(\epsilon)$ Orr–Sommerfeld
  PDE, the $O(\epsilon^2)$ zero-momentum diffusion equation,
  and no-slip boundary conditions at $y = \pm 1$;
- differentiation under the integral sign for the modal perturbation energy $E_\phi(t)$ and the
  mean-flow energy shift $\delta E_U(t)$;
- derivation of the linearized modal energy balance identity from the Orr–Sommerfeld PDE;
- the exact viscous dissipation law
  $\partial_t (E_\phi + \delta E_U) = -\frac{2}{\mathrm{Re}} \int_{-1}^1 (|\partial_y^2 \phi|^2 +
  2\alpha^2 |\partial_y \phi|^2 + \alpha^4 |\phi|^2)\, dy \le 0$;
- a non-degenerate polynomial solution at $\alpha = 1$, $\mathrm{Re} = 1$ satisfying all PDEs and
  no-slip boundary conditions with $E_\phi(0) > 0$ and $\partial_t(E_\phi + \delta E_U)|_{t=0} < 0$.

## Main declarations

- `Papers.arxiv_2503_05871.PerturbedPoiseuilleSolution`: classical perturbation solution
  satisfying the Orr–Sommerfeld PDE, zero-momentum diffusion PDE, and no-slip boundary conditions.
- `Papers.arxiv_2503_05871.hasDerivAt_poiseuilleModalEnergy`,
  `Papers.arxiv_2503_05871.hasDerivAt_poiseuilleMeanFlowEnergyShift`: differentiation under the
  integral sign for $E_\phi(t)$ and $\delta E_U(t)$.
- `Papers.arxiv_2503_05871.modal_energy_balance_of_orrSommerfeld`: modal energy balance derived
  directly from the time-dependent Orr–Sommerfeld PDE.
- `Papers.arxiv_2503_05871.poiseuille_total_energy_dissipation`,
  `Papers.arxiv_2503_05871.poiseuille_total_energy_nonincreasing`: exact viscous dissipation law
  `\label{dEviscous}` and non-positivity $\partial_t (E_\phi + \delta E_U) \le 0$ for $\mathrm{Re}
  > 0$.
- `Papers.arxiv_2503_05871.poiseuillePolynomialSolution`,
  `Papers.arxiv_2503_05871.poiseuillePolynomialSolution_nondegenerate`: concrete polynomial
  instantiation of `PerturbedPoiseuilleSolution 1 1` with $\phi \ne 0$, $\partial_y \delta\phi_0
  \ne 0$, $E_\phi(0) > 0$, and strictly negative total energy dissipation rate.

## Source correspondence

- `paper.tex` (`arXiv:2503.05871v2`), Section 2 & Appendix A:
  - `\label{OSeq}`, `\label{deltaphieq}`: `PerturbedPoiseuilleSolution`,
    `modal_energy_balance_of_orrSommerfeld`.
  - `\label{dEviscous}`: `hasDerivAt_poiseuilleModalEnergy`,
    `hasDerivAt_poiseuilleMeanFlowEnergyShift`, `poiseuille_total_energy_dissipation`,
    `poiseuille_total_energy_nonincreasing`, `poiseuillePolynomialSolution`,
    `poiseuillePolynomialSolution_nondegenerate`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_05871

open MeasureTheory intervalIntegral
open scoped Topology

/-! ### Perturbed Plane-Poiseuille Solution Structure and Viscous Dissipation -/

/-- Structure packaging the linearized $O(\epsilon)$ Orr–Sommerfeld evolution and the
$O(\epsilon^2)$ zero-momentum diffusion equation for perturbed plane-Poiseuille flow on $[-1, 1]$
with no-slip boundary conditions, around an evaluation time `t₀`. -/
structure PerturbedPoiseuilleSolution (α Re : ℝ) where
  /-- Evaluation time $t_0$. -/
  t₀ : ℝ
  /-- Time neighborhood $u \in \mathcal{N}(t_0)$ for differentiating the energy integrals. -/
  u : Set ℝ
  hu : u ∈ 𝓝 t₀
  /-- Non-zero streamwise wavenumber $\alpha \ne 0$ and Reynolds number $\mathrm{Re} \ne 0$. -/
  α_ne_zero : α ≠ 0
  Re_ne_zero : Re ≠ 0
  /-- Time-dependent modal stream function $\phi(t, y)$. -/
  φ : ℝ → ℝ → ℂ
  /-- First spatial derivative $\partial_y \phi(t, y)$. -/
  φ_y : ℝ → ℝ → ℂ
  /-- Second spatial derivative $\partial_y^2 \phi(t, y)$. -/
  φ_yy : ℝ → ℝ → ℂ
  /-- Third spatial derivative $\partial_y^3 \phi(t, y)$. -/
  φ_yyy : ℝ → ℝ → ℂ
  /-- Fourth spatial derivative $\partial_y^4 \phi(t, y)$. -/
  φ_yyyy : ℝ → ℝ → ℂ
  /-- Time derivative $\partial_t \phi(t, y)$. -/
  φ_t : ℝ → ℝ → ℂ
  /-- Mixed derivative $\partial_t \partial_y \phi(t, y)$. -/
  φ_ty : ℝ → ℝ → ℂ
  /-- Mixed third-order derivative $\partial_y^2 \partial_t \phi(t, y)$. -/
  φ_tyy : ℝ → ℝ → ℂ
  /-- Zero-momentum stream function perturbation $\delta\phi_0(t, y)$. -/
  dφ0 : ℝ → ℝ → ℝ
  /-- First spatial derivative $\partial_y \delta\phi_0(t, y)$. -/
  dφ0_y : ℝ → ℝ → ℝ
  /-- Second spatial derivative $\partial_y^2 \delta\phi_0(t, y)$. -/
  dφ0_yy : ℝ → ℝ → ℝ
  /-- Third spatial derivative $\partial_y^3 \delta\phi_0(t, y)$. -/
  dφ0_yyy : ℝ → ℝ → ℝ
  /-- Time derivative $\partial_t \partial_y \delta\phi_0(t, y)$. -/
  dφ0_ty : ℝ → ℝ → ℝ
  /-- Time derivatives on $u \times [-1, 1]$. -/
  hasDeriv_t_φ : ∀ t ∈ u, ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun s ↦ φ s y) (φ_t t y) t
  hasDeriv_t_φy : ∀ t ∈ u, ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun s ↦ φ_y s y) (φ_ty t y) t
  hasDeriv_t_dφ0y :
    ∀ t ∈ u, ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun s ↦ dφ0_y s y) (dφ0_ty t y) t
  /-- Joint continuity on $u \times [-1, 1]$ for parametric differentiation under the integral. -/
  continuousOn_φ : ContinuousOn (Function.uncurry φ) (u ×ˢ Set.Icc (-1 : ℝ) 1)
  continuousOn_φy : ContinuousOn (Function.uncurry φ_y) (u ×ˢ Set.Icc (-1 : ℝ) 1)
  continuousOn_φt : ContinuousOn (Function.uncurry φ_t) (u ×ˢ Set.Icc (-1 : ℝ) 1)
  continuousOn_φty : ContinuousOn (Function.uncurry φ_ty) (u ×ˢ Set.Icc (-1 : ℝ) 1)
  continuousOn_dφ0y : ContinuousOn (Function.uncurry dφ0_y) (u ×ˢ Set.Icc (-1 : ℝ) 1)
  continuousOn_dφ0ty : ContinuousOn (Function.uncurry dφ0_ty) (u ×ˢ Set.Icc (-1 : ℝ) 1)
  /-- Spatial derivatives of $\phi(t_0, \cdot)$ up to fourth order and of $\phi_t(t_0, \cdot)$ up
  to second order on $[-1, 1]$. -/
  hasDeriv_φ : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (φ t₀) (φ_y t₀ y) y
  hasDeriv_φy : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (φ_y t₀) (φ_yy t₀ y) y
  hasDeriv_φyy : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (φ_yy t₀) (φ_yyy t₀ y) y
  hasDeriv_φyyy : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (φ_yyy t₀) (φ_yyyy t₀ y) y
  hasDeriv_φt : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (φ_t t₀) (φ_ty t₀ y) y
  hasDeriv_φty : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (φ_ty t₀) (φ_tyy t₀ y) y
  /-- Spatial derivatives of $\delta\phi_0(t_0, \cdot)$ up to third order on $[-1, 1]$. -/
  hasDeriv_dφ0 : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (dφ0 t₀) (dφ0_y t₀ y) y
  hasDeriv_dφ0y : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (dφ0_y t₀) (dφ0_yy t₀ y) y
  hasDeriv_dφ0yy : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (dφ0_yy t₀) (dφ0_yyy t₀ y) y
  /-- No-slip boundary conditions at $y = \pm 1$. -/
  noslip_φ : φ t₀ (-1) = 0 ∧ φ t₀ 1 = 0
  noslip_φy : φ_y t₀ (-1) = 0 ∧ φ_y t₀ 1 = 0
  noslip_φt : φ_t t₀ (-1) = 0 ∧ φ_t t₀ 1 = 0
  noslip_dφ0 : dφ0 t₀ (-1) = 0 ∧ dφ0 t₀ 1 = 0
  noslip_dφ0y : dφ0_y t₀ (-1) = 0 ∧ dφ0_y t₀ 1 = 0
  /-- Time-dependent Orr–Sommerfeld PDE:
  $(\partial_y^2 - \alpha^2)\partial_t \phi = i \alpha \, \mathrm{orrSommerfeldNumerator}$. -/
  orr_sommerfeld_pde : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    φ_tyy t₀ y - (α ^ 2 : ℝ) • φ_t t₀ y =
      Complex.I * (α : ℂ) * orrSommerfeldNumerator α Re y (φ t₀ y) (φ_yy t₀ y) (φ_yyyy t₀ y)
  /-- The $O(\epsilon^2)$ zero-momentum diffusion equation:
  $(\partial_t - \mathrm{Re}^{-1} \partial_y^2) \partial_y \delta\phi_0 = i \alpha \partial_y (\phi
  \partial_y \overline{\phi} - \overline{\phi} \partial_y \phi)$. -/
  zero_momentum_diffusion : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    dφ0_ty t₀ y - Re⁻¹ * dφ0_yyy t₀ y =
      (Complex.I * (α : ℂ) *
        (φ t₀ y * starRingEnd ℂ (φ_yy t₀ y) - starRingEnd ℂ (φ t₀ y) * φ_yy t₀ y)).re

private lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ (f s).re) f'.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_intervalIntegral_of_continuousOn
    {F F' : ℝ → ℝ → ℝ} {t₀ : ℝ} {u : Set ℝ} (hu : u ∈ 𝓝 t₀)
    (hF_cont : ContinuousOn (Function.uncurry F) (u ×ˢ Set.Icc (-1 : ℝ) 1))
    (hF_deriv : ∀ t ∈ u, ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun s ↦ F s y) (F' t y) t)
    (hF'_cont : ContinuousOn (Function.uncurry F') (u ×ˢ Set.Icc (-1 : ℝ) 1)) :
    HasDerivAt (fun t ↦ ∫ y in (-1 : ℝ)..1, F t y) (∫ y in (-1 : ℝ)..1, F' t₀ y) t₀ := by
  have hIcc : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := Set.uIcc_of_le (by norm_num)
  have hF₁ : ContinuousOn F.uncurry (u ×ˢ Set.uIcc (-1 : ℝ) 1) := hIcc ▸ hF_cont
  have hF₂ : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, DifferentiableOn ℝ (fun t ↦ F t y) u := fun y hy t ht ↦
    (hF_deriv t ht y (hIcc ▸ hy)).differentiableAt.differentiableWithinAt
  have h_toSpan : Continuous (fun r : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ r) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
  have hF₃_aux : ContinuousOn (fun p : ℝ × ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (F' p.1 p.2))
      (u ×ˢ Set.uIcc (-1 : ℝ) 1) :=
    h_toSpan.comp_continuousOn (hIcc ▸ hF'_cont)
  have hF₃ : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun t ↦ F t p.2) p.1)
      (u ×ˢ Set.uIcc (-1 : ℝ) 1) := by
    refine hF₃_aux.congr fun p hp ↦ ?_
    rw [hIcc] at hp
    exact (hF_deriv p.1 hp.1 p.2 hp.2).hasFDerivAt.fderiv
  have hf := (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    hu hF₁ hF₂ hF₃).hasDerivAt
  have ht₀ : t₀ ∈ u := mem_of_mem_nhds hu
  have hcongr : (∫ y in (-1 : ℝ)..1, fderiv ℝ (fun t ↦ F t y) t₀) =
      ∫ y in (-1 : ℝ)..1, ContinuousLinearMap.toSpanSingleton ℝ (F' t₀ y) := by
    refine integral_congr fun y hy ↦ ?_
    rw [hIcc] at hy
    exact (hF_deriv t₀ ht₀ y hy).hasFDerivAt.fderiv
  have hint : IntervalIntegrable (fun y ↦ ContinuousLinearMap.toSpanSingleton ℝ (F' t₀ y))
      volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hmap : ContinuousOn (fun y : ℝ ↦ (t₀, y)) (Set.uIcc (-1 : ℝ) 1) :=
      (continuous_const.prodMk continuous_id).continuousOn
    refine hF₃_aux.comp hmap fun y hy ↦ ?_
    exact ⟨ht₀, hy⟩
  have happly := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint).symm
  have hval : (∫ y in (-1 : ℝ)..1, fderiv ℝ (fun t ↦ F t y) t₀) 1 =
      ∫ y in (-1 : ℝ)..1, F' t₀ y := by
    rw [hcongr]
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (∫ y in (-1 : ℝ)..1, ContinuousLinearMap.toSpanSingleton ℝ (F' t₀ y)) =
      ∫ y in (-1 : ℝ)..1, F' t₀ y
    rw [happly]
    refine integral_congr fun y _ ↦ ?_
    simp
  simpa [hval] using hf

private lemma hasDerivAt_complexNormSq {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ Complex.normSq (z s)) (2 * (starRingEnd ℂ (z t) * z').re) t := by
  have hd : HasDerivAt (fun s ↦ (star (z s) * z s).re) (star z' * z t + star (z t) * z').re t :=
    hasDerivAt_re (hz.star.mul hz)
  have hfun : (fun s ↦ (star (z s) * z s).re) = fun s ↦ Complex.normSq (z s) := by
    ext s
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    ring
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Time derivative of the modal perturbation energy $E_\phi(t)$ by differentiating under the
integral sign on $[-1, 1]$. -/
theorem hasDerivAt_poiseuilleModalEnergy {α Re : ℝ} (sys : PerturbedPoiseuilleSolution α Re) :
    HasDerivAt (fun t ↦ poiseuilleModalEnergy α (sys.φ t) (sys.φ_y t))
      (∫ y in (-1 : ℝ)..1,
        2 * ((starRingEnd ℂ (sys.φ_y sys.t₀ y) * sys.φ_ty sys.t₀ y).re +
          α ^ 2 * (starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_t sys.t₀ y).re))
      sys.t₀ := by
  let F : ℝ → ℝ → ℝ := fun t y ↦
    Complex.normSq (sys.φ_y t y) + α ^ 2 * Complex.normSq (sys.φ t y)
  let F' : ℝ → ℝ → ℝ := fun t y ↦
    2 * ((starRingEnd ℂ (sys.φ_y t y) * sys.φ_ty t y).re +
      α ^ 2 * (starRingEnd ℂ (sys.φ t y) * sys.φ_t t y).re)
  have hF_cont : ContinuousOn (Function.uncurry F) (sys.u ×ˢ Set.Icc (-1 : ℝ) 1) := by
    have hnorm1 : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.normSq (sys.φ_y p.1 p.2))
        (sys.u ×ˢ Set.Icc (-1 : ℝ) 1) :=
      Complex.continuous_normSq.comp_continuousOn sys.continuousOn_φy
    have hnorm2 : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.normSq (sys.φ p.1 p.2))
        (sys.u ×ˢ Set.Icc (-1 : ℝ) 1) :=
      Complex.continuous_normSq.comp_continuousOn sys.continuousOn_φ
    exact hnorm1.add (continuousOn_const.mul hnorm2)
  have hF'_cont : ContinuousOn (Function.uncurry F') (sys.u ×ˢ Set.Icc (-1 : ℝ) 1) := by
    have hconj_y : ContinuousOn (fun p : ℝ × ℝ ↦ starRingEnd ℂ (sys.φ_y p.1 p.2))
        (sys.u ×ˢ Set.Icc (-1 : ℝ) 1) :=
      continuous_star.comp_continuousOn sys.continuousOn_φy
    have hconj : ContinuousOn (fun p : ℝ × ℝ ↦ starRingEnd ℂ (sys.φ p.1 p.2))
        (sys.u ×ˢ Set.Icc (-1 : ℝ) 1) :=
      continuous_star.comp_continuousOn sys.continuousOn_φ
    have hr1 : ContinuousOn (fun p : ℝ × ℝ ↦ (starRingEnd ℂ (sys.φ_y p.1 p.2) *
        sys.φ_ty p.1 p.2).re) (sys.u ×ˢ Set.Icc (-1 : ℝ) 1) :=
      Complex.continuous_re.comp_continuousOn (hconj_y.mul sys.continuousOn_φty)
    have hr2 : ContinuousOn (fun p : ℝ × ℝ ↦ (starRingEnd ℂ (sys.φ p.1 p.2) *
        sys.φ_t p.1 p.2).re) (sys.u ×ˢ Set.Icc (-1 : ℝ) 1) :=
      Complex.continuous_re.comp_continuousOn (hconj.mul sys.continuousOn_φt)
    exact continuousOn_const.mul (hr1.add (continuousOn_const.mul hr2))
  have hF_deriv : ∀ t ∈ sys.u, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun s ↦ F s y) (F' t y) t := by
    intro t ht y hy
    have h1 := hasDerivAt_complexNormSq (sys.hasDeriv_t_φy t ht y hy)
    have h2 := (hasDerivAt_complexNormSq (sys.hasDeriv_t_φ t ht y hy)).const_mul (α ^ 2)
    convert h1.add h2 using 1
    simp only [F']
    ring
  have hfun : (fun t ↦ poiseuilleModalEnergy α (sys.φ t) (sys.φ_y t)) =
      fun t ↦ ∫ y in (-1 : ℝ)..1, F t y := by
    ext t; exact poiseuilleModalEnergy_def α (sys.φ t) (sys.φ_y t)
  rw [hfun]
  exact hasDerivAt_intervalIntegral_of_continuousOn sys.hu hF_cont hF_deriv hF'_cont

/-- Time derivative of the mean-flow energy modification $\delta E_U(t)$ by differentiating under
the integral sign on $[-1, 1]$. -/
theorem hasDerivAt_poiseuilleMeanFlowEnergyShift {α Re : ℝ}
    (sys : PerturbedPoiseuilleSolution α Re) :
    HasDerivAt (fun t ↦ poiseuilleMeanFlowEnergyShift (sys.dφ0_y t))
      (∫ y in (-1 : ℝ)..1, poiseuilleProfile y * sys.dφ0_ty sys.t₀ y) sys.t₀ := by
  let F : ℝ → ℝ → ℝ := fun t y ↦ poiseuilleProfile y * sys.dφ0_y t y
  let F' : ℝ → ℝ → ℝ := fun t y ↦ poiseuilleProfile y * sys.dφ0_ty t y
  have hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦ poiseuilleProfile p.2)
      (sys.u ×ˢ Set.Icc (-1 : ℝ) 1) := by
    have h : (fun p : ℝ × ℝ ↦ poiseuilleProfile p.2) = fun p : ℝ × ℝ ↦ 1 - p.2 ^ 2 := by
      ext p; exact poiseuilleProfile_def p.2
    rw [h]; exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 1 - p.2 ^ 2).continuousOn
  have hF_cont : ContinuousOn (Function.uncurry F) (sys.u ×ˢ Set.Icc (-1 : ℝ) 1) :=
    hU_cont.mul sys.continuousOn_dφ0y
  have hF'_cont : ContinuousOn (Function.uncurry F') (sys.u ×ˢ Set.Icc (-1 : ℝ) 1) :=
    hU_cont.mul sys.continuousOn_dφ0ty
  have hF_deriv : ∀ t ∈ sys.u, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun s ↦ F s y) (F' t y) t := by
    intro t ht y hy
    exact (sys.hasDeriv_t_dφ0y t ht y hy).const_mul (poiseuilleProfile y)
  have hfun : (fun t ↦ poiseuilleMeanFlowEnergyShift (sys.dφ0_y t)) =
      fun t ↦ ∫ y in (-1 : ℝ)..1, F t y := by
    ext t; exact poiseuilleMeanFlowEnergyShift_def (sys.dφ0_y t)
  rw [hfun]
  exact hasDerivAt_intervalIntegral_of_continuousOn sys.hu hF_cont hF_deriv hF'_cont

/-- Derivation of the linearized modal energy balance from the time-dependent Orr–Sommerfeld PDE:
$\frac{d}{dt} E_\phi(t_0) = 2 i \alpha \int_{-1}^1 y (\overline{\phi} \partial_y \phi - \phi
\partial_y \overline{\phi})\, dy - \frac{2}{\mathrm{Re}} \int_{-1}^1 |\Delta_2 \phi|^2\, dy$. -/
theorem modal_energy_balance_of_orrSommerfeld {α Re : ℝ}
    (sys : PerturbedPoiseuilleSolution α Re) :
    HasDerivAt (fun t ↦ poiseuilleModalEnergy α (sys.φ t) (sys.φ_y t))
      ((∫ y in (-1 : ℝ)..1,
        (2 * Complex.I * (α : ℂ) * (y : ℂ) *
          (starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_y sys.t₀ y -
            sys.φ sys.t₀ y * starRingEnd ℂ (sys.φ_y sys.t₀ y))).re) -
        (2 / Re) * ∫ y in (-1 : ℝ)..1,
          Complex.normSq (sys.φ_yy sys.t₀ y - (α ^ 2 : ℝ) • sys.φ sys.t₀ y))
      sys.t₀ := by
  have hdt := hasDerivAt_poiseuilleModalEnergy sys
  have hIcc : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := Set.uIcc_of_le (by norm_num)
  let I_lhs : ℝ → ℝ := fun y ↦
    2 * ((starRingEnd ℂ (sys.φ_y sys.t₀ y) * sys.φ_ty sys.t₀ y).re +
      α ^ 2 * (starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_t sys.t₀ y).re)
  let I_rey : ℝ → ℝ := fun y ↦
    (2 * Complex.I * (α : ℂ) * (y : ℂ) *
      (starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_y sys.t₀ y -
        sys.φ sys.t₀ y * starRingEnd ℂ (sys.φ_y sys.t₀ y))).re
  let I_vis : ℝ → ℝ := fun y ↦
    (2 / Re) * Complex.normSq (sys.φ_yy sys.t₀ y - (α ^ 2 : ℝ) • sys.φ sys.t₀ y)
  let F_OS : ℝ → ℝ := fun y ↦
    2 * (starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_ty sys.t₀ y).re +
      2 * (Complex.I * (α : ℂ) * (poiseuilleProfile y : ℂ) *
        starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_y sys.t₀ y).re -
      (2 / Re) * (starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_yyy sys.t₀ y -
        starRingEnd ℂ (sys.φ_y sys.t₀ y) * sys.φ_yy sys.t₀ y).re
  have hF_deriv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F_OS (I_lhs y - I_rey y + I_vis y) y := by
    intro y hy
    rw [hIcc] at hy
    have hφ := sys.hasDeriv_φ y hy
    have hφy := sys.hasDeriv_φy y hy
    have hφyy := sys.hasDeriv_φyy y hy
    have hφyyy := sys.hasDeriv_φyyy y hy
    have hφty := sys.hasDeriv_φty y hy
    have hU : HasDerivAt poiseuilleProfile (-2 * y) y := hasDerivAt_poiseuilleProfile y
    have hd1 : HasDerivAt (fun s ↦ 2 * (starRingEnd ℂ (sys.φ sys.t₀ s) * sys.φ_ty sys.t₀ s).re)
        (2 * (starRingEnd ℂ (sys.φ_y sys.t₀ y) * sys.φ_ty sys.t₀ y +
          starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_tyy sys.t₀ y).re) y :=
      (hasDerivAt_re (hφ.star.mul hφty)).const_mul 2
    have hUc : HasDerivAt (fun s : ℝ ↦ (poiseuilleProfile s : ℂ)) ((-2 * y : ℝ) : ℂ) y :=
      hU.ofReal_comp
    have hd2_core : HasDerivAt (fun s ↦ (poiseuilleProfile s : ℂ) *
        (starRingEnd ℂ (sys.φ sys.t₀ s) * sys.φ_y sys.t₀ s))
        (((-2 * y : ℝ) : ℂ) * (starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_y sys.t₀ y) +
          (poiseuilleProfile y : ℂ) * (starRingEnd ℂ (sys.φ_y sys.t₀ y) * sys.φ_y sys.t₀ y +
            starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_yy sys.t₀ y)) y :=
      hUc.mul (hφ.star.mul hφy)
    have hd2 : HasDerivAt (fun s ↦ 2 * (Complex.I * (α : ℂ) * (poiseuilleProfile s : ℂ) *
        starRingEnd ℂ (sys.φ sys.t₀ s) * sys.φ_y sys.t₀ s).re)
        (2 * (Complex.I * (α : ℂ) *
          (((-2 * y : ℝ) : ℂ) * (starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_y sys.t₀ y) +
            (poiseuilleProfile y : ℂ) * (starRingEnd ℂ (sys.φ_y sys.t₀ y) * sys.φ_y sys.t₀ y +
              starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_yy sys.t₀ y))).re) y := by
      have hd2' := (hasDerivAt_re (hd2_core.const_mul (Complex.I * (α : ℂ)))).const_mul 2
      refine hd2'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
      simp [mul_assoc]
    have hd3 : HasDerivAt (fun s ↦ (2 / Re) *
        (starRingEnd ℂ (sys.φ sys.t₀ s) * sys.φ_yyy sys.t₀ s -
          starRingEnd ℂ (sys.φ_y sys.t₀ s) * sys.φ_yy sys.t₀ s).re)
        ((2 / Re) * ((starRingEnd ℂ (sys.φ_y sys.t₀ y) * sys.φ_yyy sys.t₀ y +
            starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_yyyy sys.t₀ y) -
          (starRingEnd ℂ (sys.φ_yy sys.t₀ y) * sys.φ_yy sys.t₀ y +
            starRingEnd ℂ (sys.φ_y sys.t₀ y) * sys.φ_yyy sys.t₀ y)).re) y :=
      (hasDerivAt_re ((hφ.star.mul hφyyy).sub (hφy.star.mul hφyy))).const_mul (2 / Re)
    have hpde := sys.orr_sommerfeld_pde y hy
    have hpde' : sys.φ_tyy sys.t₀ y = (α ^ 2 : ℝ) • sys.φ_t sys.t₀ y +
        (Re⁻¹ : ℂ) * (sys.φ_yyyy sys.t₀ y - (2 * α ^ 2 : ℝ) • sys.φ_yy sys.t₀ y +
          (α ^ 4 : ℝ) • sys.φ sys.t₀ y) -
        Complex.I * (α : ℂ) * (poiseuilleProfile y : ℂ) *
          (sys.φ_yy sys.t₀ y - (α ^ 2 : ℝ) • sys.φ sys.t₀ y) -
        2 * Complex.I * (α : ℂ) * sys.φ sys.t₀ y := by
      have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sys.α_ne_zero
      have hIc : Complex.I ≠ 0 := Complex.I_ne_zero
      have hmul : Complex.I * (α : ℂ) * (Complex.I * (α : ℂ) * (Re : ℂ))⁻¹ = (Re : ℂ)⁻¹ := by
        rw [mul_inv, mul_inv]
        field_simp [hIc, hαc]
      have hlin := eq_add_of_sub_eq hpde
      rw [hlin, orrSommerfeldNumerator_def]
      calc
        Complex.I * ↑α * ((Complex.I * ↑α * ↑Re)⁻¹ *
            (sys.φ_yyyy sys.t₀ y - (2 * α ^ 2) • sys.φ_yy sys.t₀ y +
              α ^ 4 • sys.φ sys.t₀ y) -
            ↑(poiseuilleProfile y) * (sys.φ_yy sys.t₀ y - α ^ 2 • sys.φ sys.t₀ y) +
            (-2) * sys.φ sys.t₀ y) +
          α ^ 2 • sys.φ_t sys.t₀ y
          = α ^ 2 • sys.φ_t sys.t₀ y +
              (Complex.I * ↑α * (Complex.I * ↑α * ↑Re)⁻¹) *
                (sys.φ_yyyy sys.t₀ y - (2 * α ^ 2) • sys.φ_yy sys.t₀ y +
                  α ^ 4 • sys.φ sys.t₀ y) -
              Complex.I * ↑α * ↑(poiseuilleProfile y) *
                (sys.φ_yy sys.t₀ y - α ^ 2 • sys.φ sys.t₀ y) -
              2 * Complex.I * ↑α * sys.φ sys.t₀ y := by ring
        _ = _ := by rw [hmul]
    have hdsum := (hd1.add hd2).sub hd3
    refine hdsum.congr_deriv ?_
    rw [hpde']
    simp only [I_lhs, I_rey, I_vis, poiseuilleProfile_def, Complex.normSq_apply,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.add_im, Complex.sub_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.inv_re, Complex.inv_im,
      Complex.re_ofNat, Complex.im_ofNat]
    have hRe0 : Re ≠ 0 := sys.Re_ne_zero
    field_simp [hRe0]
    ring
  have hφ_c : ContinuousOn (sys.φ sys.t₀) (Set.uIcc (-1 : ℝ) 1) := fun y hy ↦
    (sys.hasDeriv_φ y (hIcc ▸ hy)).continuousAt.continuousWithinAt
  have hφy_c : ContinuousOn (sys.φ_y sys.t₀) (Set.uIcc (-1 : ℝ) 1) := fun y hy ↦
    (sys.hasDeriv_φy y (hIcc ▸ hy)).continuousAt.continuousWithinAt
  have hφyy_c : ContinuousOn (sys.φ_yy sys.t₀) (Set.uIcc (-1 : ℝ) 1) := fun y hy ↦
    (sys.hasDeriv_φyy y (hIcc ▸ hy)).continuousAt.continuousWithinAt
  have hφt_c : ContinuousOn (sys.φ_t sys.t₀) (Set.uIcc (-1 : ℝ) 1) := fun y hy ↦
    (sys.hasDeriv_φt y (hIcc ▸ hy)).continuousAt.continuousWithinAt
  have hφty_c : ContinuousOn (sys.φ_ty sys.t₀) (Set.uIcc (-1 : ℝ) 1) := fun y hy ↦
    (sys.hasDeriv_φty y (hIcc ▸ hy)).continuousAt.continuousWithinAt
  have hint_lhs : IntervalIntegrable I_lhs volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hc1 := Complex.continuous_re.comp_continuousOn
      ((continuous_star.comp_continuousOn hφy_c).mul hφty_c)
    have hc2 := Complex.continuous_re.comp_continuousOn
      ((continuous_star.comp_continuousOn hφ_c).mul hφt_c)
    exact continuousOn_const.mul (hc1.add (continuousOn_const.mul hc2))
  have hint_rey : IntervalIntegrable I_rey volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hpre : ContinuousOn (fun y : ℝ ↦ 2 * Complex.I * (α : ℂ) * (y : ℂ))
        (Set.uIcc (-1 : ℝ) 1) := by fun_prop
    have hc := hpre.mul ((continuous_star.comp_continuousOn hφ_c).mul hφy_c |>.sub
      (hφ_c.mul (continuous_star.comp_continuousOn hφy_c)))
    exact Complex.continuous_re.comp_continuousOn hc
  have hint_vis : IntervalIntegrable I_vis volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hlap : ContinuousOn (fun y ↦ sys.φ_yy sys.t₀ y - (α ^ 2 : ℝ) • sys.φ sys.t₀ y)
        (Set.uIcc (-1 : ℝ) 1) :=
      hφyy_c.sub (ContinuousOn.smul (continuousOn_const (c := (α ^ 2 : ℝ))) hφ_c)
    exact continuousOn_const.mul (Complex.continuous_normSq.comp_continuousOn hlap)
  have hF_int : IntervalIntegrable (fun y ↦ I_lhs y - I_rey y + I_vis y) volume (-1) 1 :=
    (hint_lhs.sub hint_rey).add hint_vis
  have hftc := integral_eq_sub_of_hasDerivAt hF_deriv hF_int
  have hF_bdry : F_OS 1 - F_OS (-1) = 0 := by
    simp [F_OS, sys.noslip_φ.1, sys.noslip_φ.2, sys.noslip_φy.1, sys.noslip_φy.2]
  rw [hF_bdry, integral_add (hint_lhs.sub hint_rey) hint_vis,
    integral_sub hint_lhs hint_rey] at hftc
  have hvis_eq : ∫ y in (-1 : ℝ)..1, I_vis y =
      (2 / Re) * ∫ y in (-1 : ℝ)..1,
        Complex.normSq (sys.φ_yy sys.t₀ y - (α ^ 2 : ℝ) • sys.φ sys.t₀ y) := by
    simp [I_vis, intervalIntegral.integral_const_mul]
  have hlhs_eq : ∫ y in (-1 : ℝ)..1, I_lhs y =
      (∫ y in (-1 : ℝ)..1, I_rey y) -
        (2 / Re) * ∫ y in (-1 : ℝ)..1,
          Complex.normSq (sys.φ_yy sys.t₀ y - (α ^ 2 : ℝ) • sys.φ sys.t₀ y) := by
    linarith [hftc, hvis_eq]
  convert hdt using 1
  exact hlhs_eq.symm

/-- Exact viscous energy dissipation theorem for perturbed plane-Poiseuille flow:
$\partial_t (E_\phi + \delta E_U) = -\frac{2}{\mathrm{Re}} \int_{-1}^1 (|\partial_y^2 \phi|^2 + 2
\alpha^2 |\partial_y \phi|^2 + \alpha^4 |\phi|^2)\, dy$. -/
theorem poiseuille_total_energy_dissipation {α Re : ℝ} (sys : PerturbedPoiseuilleSolution α Re) :
    HasDerivAt
      (fun t ↦ poiseuilleModalEnergy α (sys.φ t) (sys.φ_y t) +
        poiseuilleMeanFlowEnergyShift (sys.dφ0_y t))
      (-∫ y in (-1 : ℝ)..1,
        poiseuilleViscousIntegrand α Re (sys.φ sys.t₀) (sys.φ_y sys.t₀) (sys.φ_yy sys.t₀) y)
      sys.t₀ := by
  have hEφ := modal_energy_balance_of_orrSommerfeld sys
  have hdEU := hasDerivAt_poiseuilleMeanFlowEnergyShift sys
  have hIcc : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := Set.uIcc_of_le (by norm_num)
  let I_rey : ℝ → ℝ := fun y ↦
    (2 * Complex.I * (α : ℂ) * (y : ℂ) *
      (starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_y sys.t₀ y -
        sys.φ sys.t₀ y * starRingEnd ℂ (sys.φ_y sys.t₀ y))).re
  let F_δ : ℝ → ℝ := fun y ↦
    Re⁻¹ * (poiseuilleProfile y * sys.dφ0_yy sys.t₀ y +
        2 * y * sys.dφ0_y sys.t₀ y - 2 * sys.dφ0 sys.t₀ y) +
      poiseuilleProfile y * (Complex.I * (α : ℂ) *
        (sys.φ sys.t₀ y * starRingEnd ℂ (sys.φ_y sys.t₀ y) -
          starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_y sys.t₀ y)).re
  have hFδ_deriv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F_δ (poiseuilleProfile y * sys.dφ0_ty sys.t₀ y + I_rey y) y := by
    intro y hy
    rw [hIcc] at hy
    have hU : HasDerivAt poiseuilleProfile (-2 * y) y := hasDerivAt_poiseuilleProfile y
    have hG1 : HasDerivAt (fun s ↦ poiseuilleProfile s * sys.dφ0_yy sys.t₀ s)
        ((-2 * y) * sys.dφ0_yy sys.t₀ y + poiseuilleProfile y * sys.dφ0_yyy sys.t₀ y) y :=
      hU.mul (sys.hasDeriv_dφ0yy y hy)
    have hid2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    have hG2 : HasDerivAt (fun s ↦ 2 * s * sys.dφ0_y sys.t₀ s)
        (2 * sys.dφ0_y sys.t₀ y + 2 * y * sys.dφ0_yy sys.t₀ y) y :=
      hid2.mul (sys.hasDeriv_dφ0y y hy)
    have hG3 : HasDerivAt (fun s ↦ 2 * sys.dφ0 sys.t₀ s) (2 * sys.dφ0_y sys.t₀ y) y :=
      (sys.hasDeriv_dφ0 y hy).const_mul (2 : ℝ)
    have hG : HasDerivAt (fun s ↦ Re⁻¹ * (poiseuilleProfile s * sys.dφ0_yy sys.t₀ s +
        2 * s * sys.dφ0_y sys.t₀ s - 2 * sys.dφ0 sys.t₀ s))
        (Re⁻¹ * (poiseuilleProfile y * sys.dφ0_yyy sys.t₀ y)) y := by
      refine (((hG1.add hG2).sub hG3).const_mul Re⁻¹).congr_deriv ?_
      ring
    have hφ := sys.hasDeriv_φ y hy
    have hφy := sys.hasDeriv_φy y hy
    have hJ : HasDerivAt (fun s ↦ (Complex.I * (α : ℂ) *
        (sys.φ sys.t₀ s * starRingEnd ℂ (sys.φ_y sys.t₀ s) -
          starRingEnd ℂ (sys.φ sys.t₀ s) * sys.φ_y sys.t₀ s)).re)
        ((Complex.I * (α : ℂ) *
          (sys.φ sys.t₀ y * starRingEnd ℂ (sys.φ_yy sys.t₀ y) -
            starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_yy sys.t₀ y)).re) y := by
      exact hasDerivAt_re (zero_momentum_diffusion_rhs_deriv α y (sys.φ sys.t₀)
        (sys.φ_y sys.t₀) (sys.φ_yy sys.t₀) hφ hφy).1
    have hH := hU.mul hJ
    refine (hG.add hH).congr_deriv ?_
    have hdiff := sys.zero_momentum_diffusion y hy
    have hJ_sym : (Complex.I * (α : ℂ) *
        (sys.φ sys.t₀ y * starRingEnd ℂ (sys.φ_yy sys.t₀ y) -
          starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_yy sys.t₀ y)).re =
        sys.dφ0_ty sys.t₀ y - Re⁻¹ * sys.dφ0_yyy sys.t₀ y := hdiff.symm
    have hIrey_eq : I_rey y = -2 * y * (Complex.I * (α : ℂ) *
        (sys.φ sys.t₀ y * starRingEnd ℂ (sys.φ_y sys.t₀ y) -
          starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_y sys.t₀ y)).re := by
      have h1 : (2 * Complex.I * (α : ℂ) * (y : ℂ) *
          (starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_y sys.t₀ y -
            sys.φ sys.t₀ y * starRingEnd ℂ (sys.φ_y sys.t₀ y))) =
          (((-2 * y : ℝ) : ℂ) * (Complex.I * (α : ℂ) *
            (sys.φ sys.t₀ y * starRingEnd ℂ (sys.φ_y sys.t₀ y) -
              starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_y sys.t₀ y))) := by
        push_cast; ring
      rw [show I_rey y = (2 * Complex.I * (α : ℂ) * (y : ℂ) *
          (starRingEnd ℂ (sys.φ sys.t₀ y) * sys.φ_y sys.t₀ y -
            sys.φ sys.t₀ y * starRingEnd ℂ (sys.φ_y sys.t₀ y))).re from rfl, h1]
      simp only [Complex.re_ofReal_mul]
    rw [hJ_sym, hIrey_eq]
    ring
  have hφ_c : ContinuousOn (sys.φ sys.t₀) (Set.uIcc (-1 : ℝ) 1) := fun y hy ↦
    (sys.hasDeriv_φ y (hIcc ▸ hy)).continuousAt.continuousWithinAt
  have hφy_c : ContinuousOn (sys.φ_y sys.t₀) (Set.uIcc (-1 : ℝ) 1) := fun y hy ↦
    (sys.hasDeriv_φy y (hIcc ▸ hy)).continuousAt.continuousWithinAt
  have hφyy_c : ContinuousOn (sys.φ_yy sys.t₀) (Set.uIcc (-1 : ℝ) 1) := fun y hy ↦
    (sys.hasDeriv_φyy y (hIcc ▸ hy)).continuousAt.continuousWithinAt
  have hdφ0ty_c : ContinuousOn (sys.dφ0_ty sys.t₀) (Set.uIcc (-1 : ℝ) 1) := by
    have hmap : ContinuousOn (fun y : ℝ ↦ (sys.t₀, y)) (Set.uIcc (-1 : ℝ) 1) :=
      (continuous_const.prodMk continuous_id).continuousOn
    refine sys.continuousOn_dφ0ty.comp hmap fun y hy ↦ ?_
    exact ⟨mem_of_mem_nhds sys.hu, hIcc ▸ hy⟩
  have hint_Uty : IntervalIntegrable (fun y ↦ poiseuilleProfile y * sys.dφ0_ty sys.t₀ y)
      volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hUc : ContinuousOn poiseuilleProfile (Set.uIcc (-1 : ℝ) 1) := by
      have h : poiseuilleProfile = fun y : ℝ ↦ 1 - y ^ 2 := funext poiseuilleProfile_def
      rw [h]; exact (by fun_prop : Continuous fun y : ℝ ↦ 1 - y ^ 2).continuousOn
    exact hUc.mul hdφ0ty_c
  have hint_rey : IntervalIntegrable I_rey volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hpre : ContinuousOn (fun y : ℝ ↦ 2 * Complex.I * (α : ℂ) * (y : ℂ))
        (Set.uIcc (-1 : ℝ) 1) := by fun_prop
    have hc := hpre.mul ((continuous_star.comp_continuousOn hφ_c).mul hφy_c |>.sub
      (hφ_c.mul (continuous_star.comp_continuousOn hφy_c)))
    exact Complex.continuous_re.comp_continuousOn hc
  have hftc := integral_eq_sub_of_hasDerivAt hFδ_deriv (hint_Uty.add hint_rey)
  have hFδ_bdry : F_δ 1 - F_δ (-1) = 0 := by
    simp [F_δ, sys.noslip_dφ0.1, sys.noslip_dφ0.2, sys.noslip_dφ0y.1, sys.noslip_dφ0y.2]
  rw [hFδ_bdry, integral_add hint_Uty hint_rey] at hftc
  have hint_lap : IntervalIntegrable
      (fun y ↦ Complex.normSq (sys.φ_yy sys.t₀ y - (α ^ 2 : ℝ) • sys.φ sys.t₀ y))
      volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact Complex.continuous_normSq.comp_continuousOn
      (hφyy_c.sub (ContinuousOn.smul (continuousOn_const (c := (α ^ 2 : ℝ))) hφ_c))
  have hint_exp : IntervalIntegrable (fun y ↦ Complex.normSq (sys.φ_yy sys.t₀ y) +
      2 * α ^ 2 * Complex.normSq (sys.φ_y sys.t₀ y) + α ^ 4 * Complex.normSq (sys.φ sys.t₀ y))
      volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hc2 := Complex.continuous_normSq.comp_continuousOn hφyy_c
    have hc1 := Complex.continuous_normSq.comp_continuousOn hφy_c
    have hc0 := Complex.continuous_normSq.comp_continuousOn hφ_c
    exact (hc2.add (continuousOn_const.mul hc1)).add (continuousOn_const.mul hc0)
  have hlap := laplacian_normSq_integral_eq α (sys.φ sys.t₀) (sys.φ_y sys.t₀) (sys.φ_yy sys.t₀)
    sys.hasDeriv_φ sys.hasDeriv_φy sys.noslip_φ sys.noslip_φy hint_lap hint_exp
  have hsum := hEφ.add hdEU
  convert hsum using 1
  rw [hlap]
  have hvis_fun : (fun y ↦ poiseuilleViscousIntegrand α Re (sys.φ sys.t₀) (sys.φ_y sys.t₀)
      (sys.φ_yy sys.t₀) y) = fun y ↦ (2 / Re) * (Complex.normSq (sys.φ_yy sys.t₀ y) +
        2 * α ^ 2 * Complex.normSq (sys.φ_y sys.t₀ y) + α ^ 4 * Complex.normSq (sys.φ sys.t₀ y)) :=
    funext fun y ↦ poiseuilleViscousIntegrand_def α Re (sys.φ sys.t₀) (sys.φ_y sys.t₀)
      (sys.φ_yy sys.t₀) y
  rw [hvis_fun, intervalIntegral.integral_const_mul]
  linarith [hftc]

/-- Non-positivity of the total second-order energy rate $\partial_t (E_\phi + \delta E_U) \le 0$
for positive Reynolds number $\mathrm{Re} > 0$. -/
theorem poiseuille_total_energy_nonincreasing {α Re : ℝ} (hRe : 0 < Re)
    (sys : PerturbedPoiseuilleSolution α Re) :
    deriv
      (fun t ↦ poiseuilleModalEnergy α (sys.φ t) (sys.φ_y t) +
        poiseuilleMeanFlowEnergyShift (sys.dφ0_y t))
      sys.t₀ ≤ 0 := by
  rw [(poiseuille_total_energy_dissipation sys).deriv, neg_nonpos]
  exact integral_nonneg_of_forall (by norm_num) fun y ↦
    poiseuilleViscousIntegrand_nonneg hRe (sys.φ sys.t₀) (sys.φ_y sys.t₀) (sys.φ_yy sys.t₀) y

/-! ### Non-Degenerate Polynomial Solution at α = 1, Re = 1 -/

private def polyPhi0Re (y : ℝ) : ℝ :=
  (1 - y ^ 2) ^ 2 * (365076 - 101384 * y ^ 2 + 1268 * y ^ 4)

private def polyPhi0Im (y : ℝ) : ℝ :=
  (1 - y ^ 2) ^ 2 * (401 - 1186 * y ^ 2 + 17 * y ^ 4)

private def polyPhi0Re_y (y : ℝ) : ℝ :=
  10144 * y ^ 7 - 623520 * y ^ 5 + 2276448 * y ^ 3 - 1663072 * y

private def polyPhi0Im_y (y : ℝ) : ℝ :=
  136 * y ^ 7 - 7320 * y ^ 5 + 11160 * y ^ 3 - 3976 * y

private def polyPhi0Re_yy (y : ℝ) : ℝ :=
  71008 * y ^ 6 - 3117600 * y ^ 4 + 6829344 * y ^ 2 - 1663072

private def polyPhi0Im_yy (y : ℝ) : ℝ :=
  952 * y ^ 6 - 36600 * y ^ 4 + 33480 * y ^ 2 - 3976

private def polyPhi0Re_yyy (y : ℝ) : ℝ :=
  426048 * y ^ 5 - 12470400 * y ^ 3 + 13658688 * y

private def polyPhi0Im_yyy (y : ℝ) : ℝ :=
  5712 * y ^ 5 - 146400 * y ^ 3 + 66960 * y

private def polyPhi0Re_yyyy (y : ℝ) : ℝ :=
  2130240 * y ^ 4 - 37411200 * y ^ 2 + 13658688

private def polyPhi0Im_yyyy (y : ℝ) : ℝ :=
  28560 * y ^ 4 - 439200 * y ^ 2 + 66960

private def polyPRe (y : ℝ) : ℝ :=
  (1 - y ^ 2) ^ 2 * (-3401479 + 169469 * y ^ 2 - 677 * y ^ 4 - 17 * y ^ 6)

private def polyPIm (y : ℝ) : ℝ :=
  (1 - y ^ 2) ^ 2 * (-192093 + 206422 * y ^ 2 - 57021 * y ^ 4 + 1268 * y ^ 6)

private def polyPRe_y (y : ℝ) : ℝ :=
  -170 * y ^ 9 - 5144 * y ^ 7 + 1024836 * y ^ 5 - 14964376 * y ^ 3 + 13944854 * y

private def polyPIm_y (y : ℝ) : ℝ :=
  12680 * y ^ 9 - 476456 * y ^ 7 + 1930392 * y ^ 5 - 2647832 * y ^ 3 + 1181216 * y

private def polyPRe_yy (y : ℝ) : ℝ :=
  -1530 * y ^ 8 - 36008 * y ^ 6 + 5124180 * y ^ 4 - 44893128 * y ^ 2 + 13944854

private def polyPIm_yy (y : ℝ) : ℝ :=
  114120 * y ^ 8 - 3335192 * y ^ 6 + 9651960 * y ^ 4 - 7943496 * y ^ 2 + 1181216

private def polyG1 (y : ℝ) : ℝ :=
  -128 * y * (y ^ 2 - 1) ^ 4 * (6865 * y ^ 4 - 356114 * y ^ 2 + 12260161)

private def polyG1_y (y : ℝ) : ℝ :=
  -11423360 * y ^ 12 + 540072192 * y ^ 10 - 15812129664 * y ^ 8 +
    45879490048 * y ^ 6 - 47995063680 * y ^ 4 + 18968355072 * y ^ 2 - 1569300608

private def polyG1_yy (y : ℝ) : ℝ :=
  -137080320 * y ^ 11 + 5400721920 * y ^ 9 - 126497037312 * y ^ 7 +
    275276940288 * y ^ 5 - 191980254720 * y ^ 3 + 37936710144 * y

private def polyG1_yyy (y : ℝ) : ℝ :=
  -1507883520 * y ^ 10 + 48606497280 * y ^ 8 - 885479261184 * y ^ 6 +
    1376384701440 * y ^ 4 - 575940764160 * y ^ 2 + 37936710144

private def evenPoly7 (c0 c2 c4 c6 c8 c10 c12 y : ℝ) : ℝ :=
  c0 + c2 * y ^ 2 + c4 * y ^ 4 + c6 * y ^ 6 + c8 * y ^ 8 + c10 * y ^ 10 + c12 * y ^ 12

private def oddPoly7 (c1 c3 c5 c7 c9 c11 c13 y : ℝ) : ℝ :=
  c1 * y + c3 * y ^ 3 + c5 * y ^ 5 + c7 * y ^ 7 + c9 * y ^ 9 + c11 * y ^ 11 + c13 * y ^ 13

private def mkC (f g : ℝ → ℝ) (y : ℝ) : ℂ :=
  (f y : ℂ) + Complex.I * (g y : ℂ)

private lemma hasDerivAt_mkC {f f' g g' : ℝ → ℝ} {y : ℝ}
    (hf : HasDerivAt f (f' y) y) (hg : HasDerivAt g (g' y) y) :
    HasDerivAt (mkC f g) (mkC f' g' y) y :=
  hf.ofReal_comp.add (hg.ofReal_comp.const_mul Complex.I)

private lemma hasDerivAt_const_mul_pow (a : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * s ^ n) (a * ((n : ℝ) * y ^ (n - 1))) y :=
  (hasDerivAt_pow n y).const_mul a

private lemma hasDerivAt_evenPoly7 (c0 c2 c4 c6 c8 c10 c12 y : ℝ) :
    HasDerivAt (evenPoly7 c0 c2 c4 c6 c8 c10 c12)
      (oddPoly7 (2 * c2) (4 * c4) (6 * c6) (8 * c8) (10 * c10) (12 * c12) 0 y) y := by
  refine (((((((hasDerivAt_const y c0).add (hasDerivAt_const_mul_pow c2 2 y)).add
    (hasDerivAt_const_mul_pow c4 4 y)).add (hasDerivAt_const_mul_pow c6 6 y)).add
    (hasDerivAt_const_mul_pow c8 8 y)).add (hasDerivAt_const_mul_pow c10 10 y)).add
    (hasDerivAt_const_mul_pow c12 12 y)).congr_deriv ?_
  unfold oddPoly7; ring

private lemma hasDerivAt_oddPoly7 (c1 c3 c5 c7 c9 c11 c13 y : ℝ) :
    HasDerivAt (oddPoly7 c1 c3 c5 c7 c9 c11 c13)
      (evenPoly7 c1 (3 * c3) (5 * c5) (7 * c7) (9 * c9) (11 * c11) (13 * c13) y) y := by
  refine ((((((((hasDerivAt_id y).const_mul c1).add
    (hasDerivAt_const_mul_pow c3 3 y)).add (hasDerivAt_const_mul_pow c5 5 y)).add
    (hasDerivAt_const_mul_pow c7 7 y)).add (hasDerivAt_const_mul_pow c9 9 y)).add
    (hasDerivAt_const_mul_pow c11 11 y)).add
    (hasDerivAt_const_mul_pow c13 13 y)).congr_deriv ?_
  unfold evenPoly7; ring

private lemma hasDerivAt_polyPhi0Re (y : ℝ) :
    HasDerivAt polyPhi0Re (polyPhi0Re_y y) y :=
  ((hasDerivAt_evenPoly7 365076 (-831536) 569112 (-103920) 1268 0 0 y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by unfold polyPhi0Re evenPoly7; ring)).congr_deriv
    (by unfold polyPhi0Re_y oddPoly7; ring)

private lemma hasDerivAt_polyPhi0Im (y : ℝ) :
    HasDerivAt polyPhi0Im (polyPhi0Im_y y) y :=
  ((hasDerivAt_evenPoly7 401 (-1988) 2790 (-1220) 17 0 0 y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by unfold polyPhi0Im evenPoly7; ring)).congr_deriv
    (by unfold polyPhi0Im_y oddPoly7; ring)

private lemma hasDerivAt_polyPhi0Re_y (y : ℝ) :
    HasDerivAt polyPhi0Re_y (polyPhi0Re_yy y) y :=
  ((hasDerivAt_oddPoly7 (-1663072) 2276448 (-623520) 10144 0 0 0 y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by unfold polyPhi0Re_y oddPoly7; ring)).congr_deriv
    (by unfold polyPhi0Re_yy evenPoly7; ring)

private lemma hasDerivAt_polyPhi0Im_y (y : ℝ) :
    HasDerivAt polyPhi0Im_y (polyPhi0Im_yy y) y :=
  ((hasDerivAt_oddPoly7 (-3976) 11160 (-7320) 136 0 0 0 y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by unfold polyPhi0Im_y oddPoly7; ring)).congr_deriv
    (by unfold polyPhi0Im_yy evenPoly7; ring)

private lemma hasDerivAt_polyPhi0Re_yy (y : ℝ) :
    HasDerivAt polyPhi0Re_yy (polyPhi0Re_yyy y) y :=
  ((hasDerivAt_evenPoly7 (-1663072) 6829344 (-3117600) 71008 0 0 0 y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by unfold polyPhi0Re_yy evenPoly7; ring)).congr_deriv
    (by unfold polyPhi0Re_yyy oddPoly7; ring)

private lemma hasDerivAt_polyPhi0Im_yy (y : ℝ) :
    HasDerivAt polyPhi0Im_yy (polyPhi0Im_yyy y) y :=
  ((hasDerivAt_evenPoly7 (-3976) 33480 (-36600) 952 0 0 0 y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by unfold polyPhi0Im_yy evenPoly7; ring)).congr_deriv
    (by unfold polyPhi0Im_yyy oddPoly7; ring)

private lemma hasDerivAt_polyPhi0Re_yyy (y : ℝ) :
    HasDerivAt polyPhi0Re_yyy (polyPhi0Re_yyyy y) y :=
  ((hasDerivAt_oddPoly7 13658688 (-12470400) 426048 0 0 0 0 y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by unfold polyPhi0Re_yyy oddPoly7; ring)).congr_deriv
    (by unfold polyPhi0Re_yyyy evenPoly7; ring)

private lemma hasDerivAt_polyPhi0Im_yyy (y : ℝ) :
    HasDerivAt polyPhi0Im_yyy (polyPhi0Im_yyyy y) y :=
  ((hasDerivAt_oddPoly7 66960 (-146400) 5712 0 0 0 0 y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by unfold polyPhi0Im_yyy oddPoly7; ring)).congr_deriv
    (by unfold polyPhi0Im_yyyy evenPoly7; ring)

private lemma hasDerivAt_polyPRe (y : ℝ) :
    HasDerivAt polyPRe (polyPRe_y y) y :=
  ((hasDerivAt_evenPoly7 (-3401479) 6972427 (-3741094) 170806
    (-643) (-17) 0 y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by unfold polyPRe evenPoly7; ring)).congr_deriv
    (by unfold polyPRe_y oddPoly7; ring)

private lemma hasDerivAt_polyPIm (y : ℝ) :
    HasDerivAt polyPIm (polyPIm_y y) y :=
  ((hasDerivAt_evenPoly7 (-192093) 590608 (-661958) 321732 (-59557) 1268 0 y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by unfold polyPIm evenPoly7; ring)).congr_deriv
    (by unfold polyPIm_y oddPoly7; ring)

private lemma hasDerivAt_polyPRe_y (y : ℝ) :
    HasDerivAt polyPRe_y (polyPRe_yy y) y :=
  ((hasDerivAt_oddPoly7 13944854 (-14964376) 1024836 (-5144) (-170) 0 0 y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by unfold polyPRe_y oddPoly7; ring)).congr_deriv
    (by unfold polyPRe_yy evenPoly7; ring)

private lemma hasDerivAt_polyPIm_y (y : ℝ) :
    HasDerivAt polyPIm_y (polyPIm_yy y) y :=
  ((hasDerivAt_oddPoly7 1181216 (-2647832) 1930392 (-476456) 12680 0 0 y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by unfold polyPIm_y oddPoly7; ring)).congr_deriv
    (by unfold polyPIm_yy evenPoly7; ring)

private lemma hasDerivAt_polyG1 (y : ℝ) :
    HasDerivAt polyG1 (polyG1_y y) y :=
  ((hasDerivAt_oddPoly7 (-1569300608) 6322785024 (-9599012736) 6554212864
    (-1756903296) 49097472 (-878720) y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by unfold polyG1 oddPoly7; ring)).congr_deriv
    (by unfold polyG1_y evenPoly7; ring)

private lemma hasDerivAt_polyG1_y (y : ℝ) :
    HasDerivAt polyG1_y (polyG1_yy y) y :=
  ((hasDerivAt_evenPoly7 (-1569300608) 18968355072 (-47995063680) 45879490048
    (-15812129664) 540072192 (-11423360) y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by unfold polyG1_y evenPoly7; ring)).congr_deriv
    (by unfold polyG1_yy oddPoly7; ring)

private lemma hasDerivAt_polyG1_yy (y : ℝ) :
    HasDerivAt polyG1_yy (polyG1_yyy y) y :=
  ((hasDerivAt_oddPoly7 37936710144 (-191980254720) 275276940288 (-126497037312)
    5400721920 (-137080320) 0 y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by unfold polyG1_yy oddPoly7; ring)).congr_deriv
    (by unfold polyG1_yyy evenPoly7; ring)

/-- Concrete non-degenerate polynomial solution to `PerturbedPoiseuilleSolution 1 1` at $t_0 = 0$
on $u = \mathbb{R}$, with $\phi(t, y) = \phi_0(y) + t P(y)$ and $\delta\phi_0(t, y) = t g_1(y)$
satisfying the time-dependent Orr–Sommerfeld PDE, the zero-momentum diffusion PDE, and all
no-slip boundary conditions at $y = \pm 1$. -/
def poiseuillePolynomialSolution : PerturbedPoiseuilleSolution 1 1 where
  t₀ := 0
  u := Set.univ
  hu := Filter.univ_mem
  α_ne_zero := one_ne_zero
  Re_ne_zero := one_ne_zero
  φ := fun t y ↦ mkC polyPhi0Re polyPhi0Im y + (t : ℂ) * mkC polyPRe polyPIm y
  φ_y := fun t y ↦
    mkC polyPhi0Re_y polyPhi0Im_y y + (t : ℂ) * mkC polyPRe_y polyPIm_y y
  φ_yy := fun t y ↦
    mkC polyPhi0Re_yy polyPhi0Im_yy y + (t : ℂ) * mkC polyPRe_yy polyPIm_yy y
  φ_yyy := fun _ y ↦ mkC polyPhi0Re_yyy polyPhi0Im_yyy y
  φ_yyyy := fun _ y ↦ mkC polyPhi0Re_yyyy polyPhi0Im_yyyy y
  φ_t := fun _ y ↦ mkC polyPRe polyPIm y
  φ_ty := fun _ y ↦ mkC polyPRe_y polyPIm_y y
  φ_tyy := fun _ y ↦ mkC polyPRe_yy polyPIm_yy y
  dφ0 := fun t y ↦ t * polyG1 y
  dφ0_y := fun t y ↦ t * polyG1_y y
  dφ0_yy := fun t y ↦ t * polyG1_yy y
  dφ0_yyy := fun t y ↦ t * polyG1_yyy y
  dφ0_ty := fun _ y ↦ polyG1_y y
  hasDeriv_t_φ := fun t _ y _ ↦
    ((hasDerivAt_const t (mkC polyPhi0Re polyPhi0Im y)).add
      ((hasDerivAt_id t).ofReal_comp.mul_const (mkC polyPRe polyPIm y))).congr_deriv
      (by simp)
  hasDeriv_t_φy := fun t _ y _ ↦
    ((hasDerivAt_const t (mkC polyPhi0Re_y polyPhi0Im_y y)).add
      ((hasDerivAt_id t).ofReal_comp.mul_const
        (mkC polyPRe_y polyPIm_y y))).congr_deriv (by simp)
  hasDeriv_t_dφ0y := fun t _ y _ ↦ by
    simpa using (hasDerivAt_id t).mul_const (polyG1_y y)
  continuousOn_φ := Continuous.continuousOn <| by
    unfold mkC polyPhi0Re polyPhi0Im polyPRe polyPIm; fun_prop
  continuousOn_φy := Continuous.continuousOn <| by
    unfold mkC polyPhi0Re_y polyPhi0Im_y polyPRe_y polyPIm_y; fun_prop
  continuousOn_φt := Continuous.continuousOn <| by unfold mkC polyPRe polyPIm; fun_prop
  continuousOn_φty := Continuous.continuousOn <| by
    unfold mkC polyPRe_y polyPIm_y; fun_prop
  continuousOn_dφ0y := Continuous.continuousOn <| by unfold polyG1_y; fun_prop
  continuousOn_dφ0ty := Continuous.continuousOn <| by unfold polyG1_y; fun_prop
  hasDeriv_φ := fun y _ ↦ by
    simpa using ((hasDerivAt_mkC (hasDerivAt_polyPhi0Re y)
      (hasDerivAt_polyPhi0Im y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp))
  hasDeriv_φy := fun y _ ↦ by
    simpa using ((hasDerivAt_mkC (hasDerivAt_polyPhi0Re_y y)
      (hasDerivAt_polyPhi0Im_y y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp))
  hasDeriv_φyy := fun y _ ↦ by
    simpa using ((hasDerivAt_mkC (hasDerivAt_polyPhi0Re_yy y)
      (hasDerivAt_polyPhi0Im_yy y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp))
  hasDeriv_φyyy := fun y _ ↦
    hasDerivAt_mkC (hasDerivAt_polyPhi0Re_yyy y) (hasDerivAt_polyPhi0Im_yyy y)
  hasDeriv_φt := fun y _ ↦
    hasDerivAt_mkC (hasDerivAt_polyPRe y) (hasDerivAt_polyPIm y)
  hasDeriv_φty := fun y _ ↦
    hasDerivAt_mkC (hasDerivAt_polyPRe_y y) (hasDerivAt_polyPIm_y y)
  hasDeriv_dφ0 := fun y _ ↦ by simpa using (hasDerivAt_polyG1 y).const_mul (0 : ℝ)
  hasDeriv_dφ0y := fun y _ ↦ by simpa using (hasDerivAt_polyG1_y y).const_mul (0 : ℝ)
  hasDeriv_dφ0yy := fun y _ ↦ by simpa using (hasDerivAt_polyG1_yy y).const_mul (0 : ℝ)
  noslip_φ := by constructor <;> simp [mkC, polyPhi0Re, polyPhi0Im]
  noslip_φy := by
    constructor <;>
    · simp only [mkC, Complex.ofReal_zero, zero_mul, add_zero]
      unfold polyPhi0Re_y polyPhi0Im_y; norm_num
  noslip_φt := by constructor <;> simp [mkC, polyPRe, polyPIm]
  noslip_dφ0 := by constructor <;> simp
  noslip_dφ0y := by constructor <;> simp
  orr_sommerfeld_pde := fun y _ ↦ by
    rw [orrSommerfeldNumerator_def, poiseuilleProfile_def]
    unfold mkC polyPhi0Re polyPhi0Im polyPhi0Re_yy polyPhi0Im_yy
      polyPhi0Re_yyyy polyPhi0Im_yyyy polyPRe polyPIm polyPRe_yy polyPIm_yy
    apply Complex.ext <;>
    · simp only [Complex.ofReal_zero, zero_mul, add_zero, one_pow, one_smul, Complex.ofReal_one,
        mul_one, Complex.inv_I, Complex.real_smul, Complex.ofReal_ofNat, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
  zero_momentum_diffusion := fun y _ ↦ by
    unfold mkC polyG1_y polyPhi0Re polyPhi0Im polyPhi0Re_yy polyPhi0Im_yy
    simp only [Complex.ofReal_zero, zero_mul, add_zero, inv_one, mul_zero, sub_zero,
      Complex.ofReal_one, mul_one, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- Non-degeneracy of `poiseuillePolynomialSolution`: the modal stream function $\phi(0, 0) \ne 0$,
the mean-flow shear $\partial_y \delta\phi_0(1, 0) \ne 0$, the modal kinetic energy is strictly
positive $E_\phi(0) > 0$, and the total energy dissipation rate at $t_0 = 0$ is strictly negative.
-/
theorem poiseuillePolynomialSolution_nondegenerate :
    let sys := poiseuillePolynomialSolution
    sys.φ sys.t₀ 0 ≠ 0 ∧ sys.dφ0_y 1 0 ≠ 0 ∧
      0 < poiseuilleModalEnergy 1 (sys.φ sys.t₀) (sys.φ_y sys.t₀) ∧
      deriv (fun t ↦ poiseuilleModalEnergy 1 (sys.φ t) (sys.φ_y t) +
        poiseuilleMeanFlowEnergyShift (sys.dφ0_y t)) sys.t₀ < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [poiseuillePolynomialSolution]; intro h
    have hre := congrArg Complex.re h
    simp [mkC, polyPhi0Re] at hre
  · dsimp only [poiseuillePolynomialSolution, polyG1_y]; norm_num
  · dsimp only [poiseuillePolynomialSolution]; rw [poiseuilleModalEnergy_def]
    refine intervalIntegral.integral_pos (by norm_num) (Continuous.continuousOn <| by
      unfold mkC polyPhi0Re polyPhi0Im polyPhi0Re_y polyPhi0Im_y
        polyPRe polyPIm polyPRe_y polyPIm_y; fun_prop)
      (fun y _ ↦ by
        simp only [Complex.ofReal_zero, zero_mul, add_zero, one_pow, one_mul]
        exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      ⟨0, by norm_num, by
        simp only [Complex.ofReal_zero, zero_mul, add_zero, one_pow, one_mul, mkC,
          polyPhi0Re, polyPhi0Im, polyPhi0Re_y, polyPhi0Im_y, Complex.normSq_apply,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        norm_num⟩
  · rw [(poiseuille_total_energy_dissipation poiseuillePolynomialSolution).deriv, neg_lt_zero]
    refine intervalIntegral.integral_pos (by norm_num) (Continuous.continuousOn <| by
      rw [funext (poiseuilleViscousIntegrand_def 1 1 _ _ _)]
      unfold poiseuillePolynomialSolution mkC
        polyPhi0Re polyPhi0Im polyPhi0Re_y polyPhi0Im_y
        polyPhi0Re_yy polyPhi0Im_yy polyPRe polyPIm
        polyPRe_y polyPIm_y polyPRe_yy polyPIm_yy; fun_prop)
      (fun y _ ↦ poiseuilleViscousIntegrand_nonneg one_pos _ _ _ y) ⟨0, by norm_num, by
        rw [poiseuilleViscousIntegrand_def]
        unfold poiseuillePolynomialSolution mkC
          polyPhi0Re polyPhi0Im polyPhi0Re_y polyPhi0Im_y
          polyPhi0Re_yy polyPhi0Im_yy
        simp only [Complex.ofReal_zero, zero_mul, add_zero, one_pow, one_mul, Complex.normSq_apply,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        norm_num⟩

end Papers.arxiv_2503_05871

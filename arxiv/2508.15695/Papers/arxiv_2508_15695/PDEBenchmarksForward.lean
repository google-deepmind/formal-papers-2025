module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Hu, Shamsulhaq Basir, Inanc Senocak,
   "Conditionally adaptive augmented Lagrangian method for physics-informed learning of forward
   and inverse problems", arXiv:2508.15695 (v2), https://arxiv.org/abs/2508.15695v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2508_15695.Formulation
import PaperLib.Probability.BrownianMotion.BesselProcess
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytical Forward PDE Benchmark Formulations and Exact Solutions

Formalization of the analytical forward PDE benchmarks from Sections 4.1–4.4 and Appendix B of
`arXiv:2508.15695v2`:
1. Unsteady composite heat conduction with interface temperature/flux continuity and direct
   second-order PDE verification (§4.1);
2. Inviscid Burgers transonic rarefaction wave with sonic point, spatial continuity, and explicit
   sector PDE identities (§4.2);
3. Multi-scale 1D Poisson equation with arbitrary wavenumber (§4.3);
4. High-frequency 2D Helmholtz exact problem (§4.4, Appendix B) and multi-scale Gaussian-source
   problem (§4.4), evaluated on canonical `EuclideanSpace ℝ (Fin 2)` via
   `InnerProductSpace.laplacian`.

## Main declarations

- **§4.1 Composite heat**: `compositeHeatKappa`, `compositeHeatTemp`, `compositeHeatFlux`,
  `compositeHeatSource`, `compositeHeatFResidual`, `compositeHeatQResidual`,
  `compositeHeatBResidual`, `compositeHeatIResidual`, `compositeHeat_residuals_zero_left`,
  `compositeHeat_residuals_zero_right`, `compositeHeat_second_order_pde`, `compositeHeat_ic_bc`,
  `compositeHeat_interface_continuity`.
- **§4.2 Burgers transonic rarefaction**: `burgersRarefaction`, `burgersRarefaction_ic`,
  `burgersRarefaction_bc`, `burgersRarefaction_sonic_point`, `burgersRarefaction_continuous_space`,
  `burgersRarefaction_pde_left`, `burgersRarefaction_pde_fan`, `burgersRarefaction_pde_right`.
- **§4.3 1D Poisson**: `poisson1DSol`, `poisson1DSource`, `poisson1DSol_bc`, `poisson1DSol_pde`.
- **§4.4 & Appendix B 2D Helmholtz**: `helmholtzExact`, `helmholtzExactSource`,
  `helmholtzExact_contDiff`, `helmholtzExact_laplacian_add`, `helmholtzExact_bc`,
  `helmholtzExact_benchmark_cases`, `helmholtzMultiK`, `helmholtzMultiSigma`,
  `helmholtzMultiCenter`, `helmholtzMultiSource`, `helmholtzMultiK_mul_sigma`,
  `helmholtzMultiSource_contDiff`, `helmholtzMultiSource_max`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2508.15695v2`):
- Section 4.1 (`main.tex:585-615`), Eqs. (27a)–(27d): `compositeHeatKappa`, `compositeHeatTemp`,
  `compositeHeatFlux`, `compositeHeatSource`, `compositeHeatFResidual`, `compositeHeatQResidual`,
  `compositeHeatBResidual`, `compositeHeatIResidual`, `compositeHeat_residuals_zero_left`,
  `compositeHeat_residuals_zero_right`, `compositeHeat_second_order_pde`, `compositeHeat_ic_bc`,
  `compositeHeat_interface_continuity`.
- Section 4.2 (`main.tex:713-750`): `burgersRarefaction`, `burgersRarefaction_ic`,
  `burgersRarefaction_bc`, `burgersRarefaction_sonic_point`, `burgersRarefaction_continuous_space`,
  `burgersRarefaction_pde_left`, `burgersRarefaction_pde_fan`, `burgersRarefaction_pde_right`.
- Section 4.3 (`main.tex:835-855`), Eq. (31): `poisson1DSol`,
  `poisson1DSource`, `poisson1DSol_bc`, `poisson1DSol_pde`.
- Section 4.4 (`main.tex:1004-1105`), Appendix B (`main.tex:1526-1569`):
  `helmholtzExact`, `helmholtzExactSource`, `helmholtzExact_contDiff`,
  `helmholtzExact_laplacian_add`, `helmholtzExact_bc`, `helmholtzExact_benchmark_cases`,
  `helmholtzMultiK`, `helmholtzMultiSigma`, `helmholtzMultiCenter`, `helmholtzMultiSource`,
  `helmholtzMultiK_mul_sigma`, `helmholtzMultiSource_contDiff`, `helmholtzMultiSource_max`.

## Formalization notes

None in the sections formalized in this module.
-/

public section

namespace Papers.arxiv_2508_15695

open Filter Topology
open scoped Real Laplacian

private lemma hasDerivAt_const_mul_id (c x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ c * ξ) c x :=
  ((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c)

private lemma hasDerivAt_id_mul_const (c x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ ξ * c) c x :=
  ((hasDerivAt_id x).mul_const c).congr_deriv (one_mul c)

private lemma hasDerivAt_sin_mul (c x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ Real.sin (c * ξ)) (c * Real.cos (c * x)) x :=
  ((Real.hasDerivAt_sin (c * x)).comp x (hasDerivAt_const_mul_id c x)).congr_deriv
    (mul_comm _ _)

private lemma hasDerivAt_cos_mul (c x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ Real.cos (c * ξ)) (-(c * Real.sin (c * x))) x := by
  have h := (Real.hasDerivAt_cos (c * x)).comp x (hasDerivAt_const_mul_id c x)
  exact h.congr_deriv (by ring)

section CompositeHeat

/-- Piecewise thermal conductivity $\kappa(x)$ for composite heat conduction: `1` for $x < 0$
($\Omega_1$) and `3π` for $x > 0$
($\Omega_2$). -/
noncomputable def compositeHeatKappa (x : ℝ) : ℝ :=
  if x < 0 then 1 else 3 * π

/-- Exact temperature $u(x, t)$ for composite heat conduction. -/
noncomputable def compositeHeatTemp (x t : ℝ) : ℝ :=
  if x < 0 then t * Real.sin (3 * π * x) else t * x

/-- Exact heat flux $q(x, t) = \kappa(x) \partial_x u(x, t)$ across both subdomains. -/
noncomputable def compositeHeatFlux (x t : ℝ) : ℝ :=
  if x < 0 then 3 * π * t * Real.cos (3 * π * x) else 3 * π * t

/-- Exact volumetric heat source $s(x, t) = \partial_t u - \partial_x q$ across both subdomains. -/
noncomputable def compositeHeatSource (x t : ℝ) : ℝ :=
  if x < 0 then (1 + 9 * π ^ 2 * t) * Real.sin (3 * π * x) else x

/-- First-order PDE residual $\mathcal{F}(x, t) := \partial_t u - \partial_x q - s$. -/
noncomputable def compositeHeatFResidual (u q s : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun τ ↦ u x τ) t - deriv (fun ξ ↦ q ξ t) x - s x t

/-- First-order flux residual $\mathcal{Q}(x, t) := q - \kappa \partial_x u$. -/
noncomputable def compositeHeatQResidual (κ : ℝ → ℝ) (u q : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  q x t - κ x * deriv (fun ξ ↦ u ξ t) x

/-- Boundary residual $\mathcal{B}(x, t) := u(x, t) - g(x, t)$. -/
def compositeHeatBResidual (u g : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t - g x t

/-- Initial condition residual $\mathcal{I}(x) := u(x, 0) - h(x, 0)$. -/
def compositeHeatIResidual (u h : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  u x 0 - h x 0

/-- Time derivative of `compositeHeatTemp x ·` at `(x, t)`. -/
theorem compositeHeatTemp_hasDerivAt_t (x t : ℝ) :
    HasDerivAt (fun τ ↦ compositeHeatTemp x τ)
      (if x < 0 then Real.sin (3 * π * x) else x) t := by
  by_cases hx : x < 0
  · simp only [compositeHeatTemp, hx, ↓reduceIte]
    exact hasDerivAt_id_mul_const (Real.sin (3 * π * x)) t
  · simp only [compositeHeatTemp, hx, ↓reduceIte]
    exact hasDerivAt_id_mul_const x t

/-- Spatial derivative of `compositeHeatTemp · t` on the left subdomain $\{x < 0\}$. -/
theorem compositeHeatTemp_hasDerivAt_x_neg {x : ℝ} (hx : x < 0) (t : ℝ) :
    HasDerivAt (fun ξ ↦ compositeHeatTemp ξ t) (3 * π * t * Real.cos (3 * π * x)) x := by
  have hev : (fun ξ ↦ compositeHeatTemp ξ t) =ᶠ[𝓝 x] fun ξ ↦ t * Real.sin (3 * π * ξ) :=
    eventuallyEq_of_mem (Iio_mem_nhds hx) fun ξ (hξ : ξ < 0) ↦ by
      simp only [compositeHeatTemp, hξ, ↓reduceIte]
  have hd : HasDerivAt (fun ξ ↦ t * Real.sin (3 * π * ξ))
      (t * (3 * π * Real.cos (3 * π * x))) x :=
    (hasDerivAt_sin_mul (3 * π) x).const_mul t
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- Spatial derivative of `compositeHeatTemp · t` on the right subdomain $\{x > 0\}$. -/
theorem compositeHeatTemp_hasDerivAt_x_pos {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun ξ ↦ compositeHeatTemp ξ t) t x := by
  have hev : (fun ξ ↦ compositeHeatTemp ξ t) =ᶠ[𝓝 x] fun ξ ↦ t * ξ :=
    eventuallyEq_of_mem (Ioi_mem_nhds hx) fun ξ hξ ↦ by
      simp only [compositeHeatTemp, not_lt_of_gt hξ, ↓reduceIte]
  exact (hasDerivAt_const_mul_id t x).congr_of_eventuallyEq hev

/-- Spatial derivative of `compositeHeatFlux · t` on the left subdomain $\{x < 0\}$. -/
theorem compositeHeatFlux_hasDerivAt_x_neg {x : ℝ} (hx : x < 0) (t : ℝ) :
    HasDerivAt (fun ξ ↦ compositeHeatFlux ξ t) (-9 * π ^ 2 * t * Real.sin (3 * π * x)) x := by
  have hev : (fun ξ ↦ compositeHeatFlux ξ t) =ᶠ[𝓝 x]
      fun ξ ↦ 3 * π * t * Real.cos (3 * π * ξ) :=
    eventuallyEq_of_mem (Iio_mem_nhds hx) fun ξ (hξ : ξ < 0) ↦ by
      simp only [compositeHeatFlux, hξ, ↓reduceIte]
  have hd : HasDerivAt (fun ξ ↦ 3 * π * t * Real.cos (3 * π * ξ))
      (3 * π * t * -(3 * π * Real.sin (3 * π * x))) x :=
    (hasDerivAt_cos_mul (3 * π) x).const_mul (3 * π * t)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- Spatial derivative of `compositeHeatFlux · t` on the right subdomain $\{x > 0\}$. -/
theorem compositeHeatFlux_hasDerivAt_x_pos {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun ξ ↦ compositeHeatFlux ξ t) 0 x := by
  have hev : (fun ξ ↦ compositeHeatFlux ξ t) =ᶠ[𝓝 x] fun _ ↦ 3 * π * t :=
    eventuallyEq_of_mem (Ioi_mem_nhds hx) fun ξ hξ ↦ by
      simp only [compositeHeatFlux, not_lt_of_gt hξ, ↓reduceIte]
  exact (hasDerivAt_const x (3 * π * t)).congr_of_eventuallyEq hev

/-- Exact first-order PDE and flux residuals vanish on $\Omega_1 = \{x < 0\}$. -/
theorem compositeHeat_residuals_zero_left {x : ℝ} (hx : x < 0) (t : ℝ) :
    compositeHeatFResidual compositeHeatTemp compositeHeatFlux compositeHeatSource x t = 0 ∧
      compositeHeatQResidual compositeHeatKappa compositeHeatTemp compositeHeatFlux x t = 0 := by
  have ht := (compositeHeatTemp_hasDerivAt_t x t).deriv
  have hq := (compositeHeatFlux_hasDerivAt_x_neg hx t).deriv
  have hu := (compositeHeatTemp_hasDerivAt_x_neg hx t).deriv
  simp only [compositeHeatFResidual, compositeHeatQResidual, compositeHeatKappa,
    compositeHeatFlux, compositeHeatSource, hx, ↓reduceIte] at ht hq hu ⊢
  rw [ht, hq, hu]
  constructor <;> ring

/-- Exact first-order PDE and flux residuals vanish on $\Omega_2 = \{x > 0\}$. -/
theorem compositeHeat_residuals_zero_right {x : ℝ} (hx : 0 < x) (t : ℝ) :
    compositeHeatFResidual compositeHeatTemp compositeHeatFlux compositeHeatSource x t = 0 ∧
      compositeHeatQResidual compositeHeatKappa compositeHeatTemp compositeHeatFlux x t = 0 := by
  have ht := (compositeHeatTemp_hasDerivAt_t x t).deriv
  have hq := (compositeHeatFlux_hasDerivAt_x_pos hx t).deriv
  have hu := (compositeHeatTemp_hasDerivAt_x_pos hx t).deriv
  have hnx : ¬ x < 0 := not_lt_of_gt hx
  simp only [compositeHeatFResidual, compositeHeatQResidual, compositeHeatKappa,
    compositeHeatFlux, compositeHeatSource, hnx, ↓reduceIte] at ht hq hu ⊢
  rw [ht, hq, hu]
  constructor <;> ring

/-- Direct second-order composite heat PDE satisfaction
$\partial_t u(x, t) = \partial_x(\kappa(x) \partial_x u(x, t)) + s(x, t)$ across both subdomains
$\Omega_1 = \{x < 0\}$ and $\Omega_2 = \{x > 0\}$. -/
theorem compositeHeat_second_order_pde {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    deriv (fun τ ↦ compositeHeatTemp x τ) t =
      deriv (fun ξ ↦ compositeHeatKappa ξ * deriv (fun ζ ↦ compositeHeatTemp ζ t) ξ) x +
        compositeHeatSource x t := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · have hev : (fun ξ ↦ compositeHeatKappa ξ * deriv (fun ζ ↦ compositeHeatTemp ζ t) ξ) =ᶠ[𝓝 x]
        fun ξ ↦ compositeHeatFlux ξ t := by
      refine eventuallyEq_of_mem (Iio_mem_nhds hx_neg) fun ξ (hξ : ξ < 0) ↦ ?_
      rw [(compositeHeatTemp_hasDerivAt_x_neg hξ t).deriv]
      simp only [compositeHeatKappa, compositeHeatFlux, hξ, ↓reduceIte, one_mul]
    rw [hev.deriv_eq]
    have hf := (compositeHeat_residuals_zero_left hx_neg t).1
    rw [compositeHeatFResidual] at hf
    linarith
  · have hev : (fun ξ ↦ compositeHeatKappa ξ * deriv (fun ζ ↦ compositeHeatTemp ζ t) ξ) =ᶠ[𝓝 x]
        fun ξ ↦ compositeHeatFlux ξ t := by
      refine eventuallyEq_of_mem (Ioi_mem_nhds hx_pos) fun ξ (hξ : 0 < ξ) ↦ ?_
      rw [(compositeHeatTemp_hasDerivAt_x_pos hξ t).deriv]
      simp only [compositeHeatKappa, compositeHeatFlux, not_lt_of_gt hξ, ↓reduceIte]
    rw [hev.deriv_eq]
    have hf := (compositeHeat_residuals_zero_right hx_pos t).1
    rw [compositeHeatFResidual] at hf
    linarith

/-- Initial condition $u(x, 0) = 0$ and Dirichlet boundary values $u(-1, t) = 0$, $u(1, t) = t$,
verified both directly and via `compositeHeatIResidual` and `compositeHeatBResidual`. -/
theorem compositeHeat_ic_bc (x t : ℝ) :
    compositeHeatTemp x 0 = 0 ∧
      compositeHeatTemp (-1) t = 0 ∧
      compositeHeatTemp 1 t = t ∧
      compositeHeatIResidual compositeHeatTemp (fun _ _ ↦ 0) x = 0 ∧
      compositeHeatBResidual compositeHeatTemp (fun _ _ ↦ 0) (-1) t = 0 ∧
      compositeHeatBResidual compositeHeatTemp (fun _ τ ↦ τ) 1 t = 0 := by
  have hic : compositeHeatTemp x 0 = 0 := by
    simp only [compositeHeatTemp]
    split_ifs <;> ring
  have hbl : compositeHeatTemp (-1) t = 0 := by
    have hneg : (-1 : ℝ) < 0 := by norm_num
    simp only [compositeHeatTemp, hneg, ↓reduceIte]
    have hsin : Real.sin (3 * π * (-1 : ℝ)) = 0 := by
      rw [show 3 * π * (-1 : ℝ) = ((-3 : ℤ) : ℝ) * π by push_cast; ring]
      exact Real.sin_int_mul_pi (-3)
    rw [hsin, mul_zero]
  have hbr : compositeHeatTemp 1 t = t := by
    have hnpos : ¬ (1 : ℝ) < 0 := by norm_num
    simp only [compositeHeatTemp, hnpos, ↓reduceIte, mul_one]
  refine ⟨hic, hbl, hbr, ?_, ?_, ?_⟩
  · simpa only [compositeHeatIResidual, sub_zero] using hic
  · simpa only [compositeHeatBResidual, sub_zero] using hbl
  · simpa only [compositeHeatBResidual, sub_self] using congrArg (· - t) hbr

/-- Exact interface temperature continuity ($u(0^\pm, t) = 0$) and heat flux continuity
($q(0^\pm, t) = 3 \pi t$) across $x = 0$ (Section 4.1). -/
theorem compositeHeat_interface_continuity (t : ℝ) :
    Tendsto (fun x ↦ compositeHeatTemp x t) (𝓝[<] 0) (𝓝 0) ∧
      Tendsto (fun x ↦ compositeHeatTemp x t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun x ↦ compositeHeatFlux x t) (𝓝[<] 0) (𝓝 (3 * π * t)) ∧
      Tendsto (fun x ↦ compositeHeatFlux x t) (𝓝[>] 0) (𝓝 (3 * π * t)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcont : Continuous fun x : ℝ ↦ t * Real.sin (3 * π * x) :=
      continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have ht0 : Tendsto (fun x : ℝ ↦ t * Real.sin (3 * π * x)) (𝓝[<] 0) (𝓝 0) := by
      have h0 := (hcont.continuousWithinAt (s := Set.Iio 0) (x := 0)).tendsto
      simpa only [mul_zero, Real.sin_zero] using h0
    exact ht0.congr' (eventually_nhdsWithin_of_forall fun x (hx : x < 0) ↦ by
      simp only [compositeHeatTemp, hx, ↓reduceIte])
  · have hcont : Continuous fun x : ℝ ↦ t * x := continuous_const.mul continuous_id
    have ht0 : Tendsto (fun x : ℝ ↦ t * x) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
      simpa only [mul_zero] using h0
    exact ht0.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ by
      simp only [compositeHeatTemp, not_lt_of_gt hx, ↓reduceIte])
  · have hcont : Continuous fun x : ℝ ↦ 3 * π * t * Real.cos (3 * π * x) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have ht0 : Tendsto (fun x : ℝ ↦ 3 * π * t * Real.cos (3 * π * x))
        (𝓝[<] 0) (𝓝 (3 * π * t)) := by
      have h0 := (hcont.continuousWithinAt (s := Set.Iio 0) (x := 0)).tendsto
      simpa only [mul_zero, Real.cos_zero, mul_one] using h0
    exact ht0.congr' (eventually_nhdsWithin_of_forall fun x (hx : x < 0) ↦ by
      simp only [compositeHeatFlux, hx, ↓reduceIte])
  · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ by
      simp only [compositeHeatFlux, not_lt_of_gt hx, ↓reduceIte])

end CompositeHeat

section BurgersRarefaction

/-- Exact transonic rarefaction solution $u(x, t)$ to the inviscid Burgers equation
(Section 4.2): `-0.2` for $x \le -0.2 t$, `x / t` for $-0.2 t < x < 0.4 t$, and `0.4` for
$x \ge 0.4 t$. -/
noncomputable def burgersRarefaction (x t : ℝ) : ℝ :=
  if x ≤ -(1 / 5 : ℝ) * t then -(1 / 5 : ℝ)
  else if x < (2 / 5 : ℝ) * t then x / t
  else (2 / 5 : ℝ)

/-- Initial contact discontinuity at $t = 0$: `u(x, 0) = -0.2` for $x \le 0$ and `0.4` for
$x > 0$ (Section 4.2). -/
theorem burgersRarefaction_ic (x : ℝ) :
    burgersRarefaction x 0 = if x ≤ 0 then -(1 / 5 : ℝ) else (2 / 5 : ℝ) := by
  by_cases hx : x ≤ 0
  · simp only [burgersRarefaction, mul_zero, hx, ↓reduceIte]
  · simp only [burgersRarefaction, mul_zero, hx, ↓reduceIte,
      not_lt_of_ge (le_of_not_ge hx)]

/-- Exact Dirichlet boundary values on $[-0.5, 0.5] \times [0, 1]$ (Section 4.2). -/
theorem burgersRarefaction_bc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    burgersRarefaction (-(1 / 2 : ℝ)) t = -(1 / 5 : ℝ) ∧
      burgersRarefaction (1 / 2 : ℝ) t = (2 / 5 : ℝ) := by
  constructor
  · have h : -(1 / 2 : ℝ) ≤ -(1 / 5 : ℝ) * t := by linarith
    simp only [burgersRarefaction, h, ↓reduceIte]
  · have h1 : ¬ (1 / 2 : ℝ) ≤ -(1 / 5 : ℝ) * t := by linarith
    have h2 : ¬ (1 / 2 : ℝ) < (2 / 5 : ℝ) * t := by linarith
    simp only [burgersRarefaction, h1, h2, ↓reduceIte]

/-- Sonic point $u(0, t) = 0$ along $x = 0$ for all $t > 0$ (Section 4.2). -/
theorem burgersRarefaction_sonic_point {t : ℝ} (ht : 0 < t) :
    burgersRarefaction 0 t = 0 := by
  have h1 : ¬ (0 : ℝ) ≤ -(1 / 5 : ℝ) * t := by linarith
  have h2 : (0 : ℝ) < (2 / 5 : ℝ) * t := by positivity
  simp only [burgersRarefaction, h1, h2, ↓reduceIte, zero_div]

private theorem burgersRarefaction_eq_clamp {t : ℝ} (ht : 0 < t) (x : ℝ) :
    burgersRarefaction x t = max (-(1 / 5 : ℝ)) (min (2 / 5 : ℝ) (x / t)) := by
  unfold burgersRarefaction
  split_ifs with h1 h2
  · have hx : x / t ≤ -(1 / 5 : ℝ) := (div_le_iff₀ ht).mpr h1
    have hmin : min (2 / 5 : ℝ) (x / t) = x / t := min_eq_right (by linarith)
    rw [hmin, max_eq_left hx]
  · have hx1 : -(1 / 5 : ℝ) ≤ x / t := (le_div_iff₀ ht).mpr (le_of_not_ge h1)
    have hx2 : x / t ≤ (2 / 5 : ℝ) := (div_le_iff₀ ht).mpr h2.le
    rw [min_eq_right hx2, max_eq_right hx1]
  · have hx2 : (2 / 5 : ℝ) ≤ x / t := (le_div_iff₀ ht).mpr (le_of_not_gt h2)
    rw [min_eq_left hx2]
    norm_num

/-- For every positive time $t > 0$, the rarefaction solution is continuous on all of
$\mathbb{R}$. -/
theorem burgersRarefaction_continuous_space {t : ℝ} (ht : 0 < t) :
    Continuous (fun x ↦ burgersRarefaction x t) := by
  simp_rw [burgersRarefaction_eq_clamp ht]
  exact continuous_const.max (continuous_const.min (continuous_id.div_const t))

/-- Inviscid Burgers PDE $\partial_t u + u \partial_x u = 0$ holds strongly on the left constant
sector $x < -0.2 t$. -/
theorem burgersRarefaction_pde_left {x t : ℝ} (hx : x < -(1 / 5 : ℝ) * t) :
    HasDerivAt (fun τ ↦ burgersRarefaction x τ) 0 t ∧
      HasDerivAt (fun ξ ↦ burgersRarefaction ξ t) 0 x ∧
      deriv (fun τ ↦ burgersRarefaction x τ) t +
        burgersRarefaction x t * deriv (fun ξ ↦ burgersRarefaction ξ t) x = 0 := by
  have hev_t : (fun τ ↦ burgersRarefaction x τ) =ᶠ[𝓝 t] fun _ ↦ -(1 / 5 : ℝ) := by
    have hlt : t < -5 * x := by linarith
    exact eventuallyEq_of_mem (Iio_mem_nhds hlt) fun τ (hτ : τ < -5 * x) ↦ by
      have h : x ≤ -(1 / 5 : ℝ) * τ := by linarith
      simp only [burgersRarefaction, h, ↓reduceIte]
  have hev_x : (fun ξ ↦ burgersRarefaction ξ t) =ᶠ[𝓝 x] fun _ ↦ -(1 / 5 : ℝ) :=
    eventuallyEq_of_mem (Iio_mem_nhds hx) fun ξ (hξ : ξ < -(1 / 5 : ℝ) * t) ↦ by
      simp only [burgersRarefaction, hξ.le, ↓reduceIte]
  have hdt : HasDerivAt (fun τ ↦ burgersRarefaction x τ) 0 t :=
    (hasDerivAt_const t _).congr_of_eventuallyEq hev_t
  have hdx : HasDerivAt (fun ξ ↦ burgersRarefaction ξ t) 0 x :=
    (hasDerivAt_const x _).congr_of_eventuallyEq hev_x
  refine ⟨hdt, hdx, ?_⟩
  rw [hdt.deriv, hdx.deriv]
  ring

/-- Inviscid Burgers PDE $\partial_t u + u \partial_x u = 0$ holds strongly inside the transonic
rarefaction fan $-0.2 t < x < 0.4 t$ ($t > 0$), with $\partial_t u = -x / t^2$ and
$\partial_x u = 1 / t$. -/
theorem burgersRarefaction_pde_fan {x t : ℝ} (ht : 0 < t)
    (hx1 : -(1 / 5 : ℝ) * t < x) (hx2 : x < (2 / 5 : ℝ) * t) :
    HasDerivAt (fun τ ↦ burgersRarefaction x τ) (-x / t ^ 2) t ∧
      HasDerivAt (fun ξ ↦ burgersRarefaction ξ t) (1 / t) x ∧
      (-x / t ^ 2) + burgersRarefaction x t * (1 / t) = 0 ∧
      deriv (fun τ ↦ burgersRarefaction x τ) t +
        burgersRarefaction x t * deriv (fun ξ ↦ burgersRarefaction ξ t) x = 0 := by
  have hev_t : (fun τ ↦ burgersRarefaction x τ) =ᶠ[𝓝 t] fun τ ↦ x / τ := by
    have hmem : Set.Ioo (max (-5 * x) ((5 / 2 : ℝ) * x)) (2 * t) ∈ 𝓝 t :=
      Ioo_mem_nhds (max_lt (by linarith) (by linarith)) (by linarith)
    refine eventuallyEq_of_mem hmem fun τ hτ ↦ ?_
    have hlo1 : -5 * x < τ := (max_lt_iff.mp hτ.1).1
    have hlo2 : (5 / 2 : ℝ) * x < τ := (max_lt_iff.mp hτ.1).2
    have hnot1 : ¬ x ≤ -(1 / 5 : ℝ) * τ := by linarith
    have hlt2 : x < (2 / 5 : ℝ) * τ := by linarith
    simp only [burgersRarefaction, hnot1, hlt2, ↓reduceIte]
  have hev_x : (fun ξ ↦ burgersRarefaction ξ t) =ᶠ[𝓝 x] fun ξ ↦ ξ / t :=
    eventuallyEq_of_mem (Ioo_mem_nhds hx1 hx2) fun ξ hξ ↦ by
      have hnot1 : ¬ ξ ≤ -(1 / 5 : ℝ) * t := not_le_of_gt hξ.1
      simp only [burgersRarefaction, hnot1, hξ.2, ↓reduceIte]
  have ht_deriv : HasDerivAt (fun τ : ℝ ↦ x / τ) (-x / t ^ 2) t := by
    have hdiv := (hasDerivAt_inv ht.ne').const_mul x
    refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · exact (div_eq_mul_inv x τ).symm
    · field_simp
  have hx_deriv : HasDerivAt (fun ξ : ℝ ↦ ξ / t) (1 / t) x := by
    have hmul := hasDerivAt_id_mul_const t⁻¹ x
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)).congr_deriv ?_
    · exact (div_eq_mul_inv ξ t).symm
    · exact (one_div t).symm
  have hval : burgersRarefaction x t = x / t := by
    simp only [burgersRarefaction, not_le_of_gt hx1, hx2, ↓reduceIte]
  have hdt' : HasDerivAt (fun τ ↦ burgersRarefaction x τ) (-x / t ^ 2) t :=
    ht_deriv.congr_of_eventuallyEq hev_t
  have hdx' : HasDerivAt (fun ξ ↦ burgersRarefaction ξ t) (1 / t) x :=
    hx_deriv.congr_of_eventuallyEq hev_x
  have hres : (-x / t ^ 2) + burgersRarefaction x t * (1 / t) = 0 := by
    rw [hval]
    field_simp
    ring
  refine ⟨hdt', hdx', hres, ?_⟩
  rw [hdt'.deriv, hdx'.deriv]
  exact hres

/-- Inviscid Burgers PDE $\partial_t u + u \partial_x u = 0$ holds strongly on the right constant
sector $x > 0.4 t$. -/
theorem burgersRarefaction_pde_right {x t : ℝ} (ht : 0 ≤ t) (hx : (2 / 5 : ℝ) * t < x) :
    HasDerivAt (fun τ ↦ burgersRarefaction x τ) 0 t ∧
      HasDerivAt (fun ξ ↦ burgersRarefaction ξ t) 0 x ∧
      deriv (fun τ ↦ burgersRarefaction x τ) t +
        burgersRarefaction x t * deriv (fun ξ ↦ burgersRarefaction ξ t) x = 0 := by
  have hev_t : (fun τ ↦ burgersRarefaction x τ) =ᶠ[𝓝 t] fun _ ↦ (2 / 5 : ℝ) := by
    have hmem : Set.Ioo (-(5 : ℝ) * x) ((5 / 2 : ℝ) * x) ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith) (by linarith)
    refine eventuallyEq_of_mem hmem fun τ hτ ↦ ?_
    have hnot1 : ¬ x ≤ -(1 / 5 : ℝ) * τ := by linarith [hτ.1]
    have hnot2 : ¬ x < (2 / 5 : ℝ) * τ := by linarith [hτ.2]
    simp only [burgersRarefaction, hnot1, hnot2, ↓reduceIte]
  have hev_x : (fun ξ ↦ burgersRarefaction ξ t) =ᶠ[𝓝 x] fun _ ↦ (2 / 5 : ℝ) :=
    eventuallyEq_of_mem (Ioi_mem_nhds hx) fun ξ (hξ : (2 / 5 : ℝ) * t < ξ) ↦ by
      have hnot1 : ¬ ξ ≤ -(1 / 5 : ℝ) * t := by linarith
      have hnot2 : ¬ ξ < (2 / 5 : ℝ) * t := not_lt_of_gt hξ
      simp only [burgersRarefaction, hnot1, hnot2, ↓reduceIte]
  have hdt : HasDerivAt (fun τ ↦ burgersRarefaction x τ) 0 t :=
    (hasDerivAt_const t _).congr_of_eventuallyEq hev_t
  have hdx : HasDerivAt (fun ξ ↦ burgersRarefaction ξ t) 0 x :=
    (hasDerivAt_const x _).congr_of_eventuallyEq hev_x
  refine ⟨hdt, hdx, ?_⟩
  rw [hdt.deriv, hdx.deriv]
  ring

end BurgersRarefaction

section Poisson1D

/-- Exact multi-scale 1D Poisson solution $u(x) = \sin(2\pi x) + 0.1 \sin(b \pi x)$. -/
noncomputable def poisson1DSol (b x : ℝ) : ℝ :=
  Real.sin (2 * π * x) + (1 / 10 : ℝ) * Real.sin (b * π * x)

/-- Exact source function $s(x) = u''(x)$. -/
noncomputable def poisson1DSource (b x : ℝ) : ℝ :=
  -(2 * π) ^ 2 * Real.sin (2 * π * x) - (1 / 10 : ℝ) * (b * π) ^ 2 * Real.sin (b * π * x)

/-- Homogeneous Dirichlet boundary conditions $u(0) = u(1) = 0$ for every integer wavenumber
`b : ℤ` (covering $b \in \{8, 16, 32, 50, 64, 128\}$ in Section 4.3). -/
theorem poisson1DSol_bc (b : ℤ) :
    poisson1DSol b 0 = 0 ∧ poisson1DSol b 1 = 0 := by
  constructor
  · simp [poisson1DSol]
  · simp only [poisson1DSol, mul_one]
    have h1 : Real.sin (2 * π) = 0 := Real.sin_two_pi
    have h2 : Real.sin ((b : ℝ) * π) = 0 := Real.sin_int_mul_pi b
    rw [h1, h2]
    ring

/-- First spatial derivative (`HasDerivAt`) of `poisson1DSol b`. -/
theorem poisson1DSol_hasDerivAt (b x : ℝ) :
    HasDerivAt (poisson1DSol b)
      ((2 * π) * Real.cos (2 * π * x) + (1 / 10 : ℝ) * (b * π) * Real.cos (b * π * x)) x := by
  have h1 := hasDerivAt_sin_mul (2 * π) x
  have h2 := (hasDerivAt_sin_mul (b * π) x).const_mul (1 / 10 : ℝ)
  refine (h1.fun_add h2).congr_deriv ?_
  ring

/-- Second spatial derivative (`HasDerivAt`) of `poisson1DSol b`, equal to `poisson1DSource b`. -/
theorem poisson1DSol_second_hasDerivAt (b x : ℝ) :
    HasDerivAt (deriv (poisson1DSol b)) (poisson1DSource b x) x := by
  have hderiv_eq : deriv (poisson1DSol b) =
      fun y ↦ (2 * π) * Real.cos (2 * π * y) +
        (1 / 10 : ℝ) * (b * π) * Real.cos (b * π * y) :=
    funext fun y ↦ (poisson1DSol_hasDerivAt b y).deriv
  rw [hderiv_eq]
  have h1 := (hasDerivAt_cos_mul (2 * π) x).const_mul (2 * π)
  have h2 := (hasDerivAt_cos_mul (b * π) x).const_mul ((1 / 10 : ℝ) * (b * π))
  refine (h1.fun_add h2).congr_deriv ?_
  simp only [poisson1DSource]
  ring

/-- Exact 1D Poisson PDE satisfaction $u''(x) = s(x)$ for every real wavenumber `b`. -/
theorem poisson1DSol_pde (b x : ℝ) :
    deriv (deriv (poisson1DSol b)) x = poisson1DSource b x :=
  (poisson1DSol_second_hasDerivAt b x).deriv

end Poisson1D

section Helmholtz2D

/-- High-frequency 2D Helmholtz solution $u(x, y) = \sin(a_1 \pi x) \sin(a_2 \pi y)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def helmholtzExact (a₁ a₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (a₁ * π * x 0) * Real.sin (a₂ * π * x 1)

/-- Exact source term $s = \Delta u + k^2 u = (k^2 - (a_1 \pi)^2 - (a_2 \pi)^2) u$. -/
noncomputable def helmholtzExactSource (k a₁ a₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (k ^ 2 - (a₁ * π) ^ 2 - (a₂ * π) ^ 2) * helmholtzExact a₁ a₂ x

/-- Smoothness (`ContDiff ℝ n`) of `helmholtzExact a₁ a₂` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem helmholtzExact_contDiff (a₁ a₂ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (helmholtzExact a₁ a₂) := by
  have hc0 : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (Real.contDiff_sin.comp (contDiff_const.mul hc0)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul hc1))

/-- Exact 2D Helmholtz PDE identity $\Delta u(x) + k^2 u(x) = s(x)$ using
`InnerProductSpace.laplacian` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem helmholtzExact_laplacian_add (k a₁ a₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (helmholtzExact a₁ a₂) x + k ^ 2 * helmholtzExact a₁ a₂ x =
      helmholtzExactSource k a₁ a₂ x := by
  have hlap := EuclideanSpace.laplacian_eq_sum_deriv_deriv_coordUpdateSlice
    (helmholtzExact_contDiff a₁ a₂ (n := 2)).contDiffAt (y := x)
  rw [hlap, Fin.sum_univ_two]
  have hs0 : EuclideanSpace.coordUpdateSlice (helmholtzExact a₁ a₂) x 0 =
      fun r ↦ Real.sin (a₁ * π * r) * Real.sin (a₂ * π * x 1) := by
    ext r
    simp only [EuclideanSpace.coordUpdateSlice_def, helmholtzExact]
    simp [Function.update]
  have hs1 : EuclideanSpace.coordUpdateSlice (helmholtzExact a₁ a₂) x 1 =
      fun r ↦ Real.sin (a₁ * π * x 0) * Real.sin (a₂ * π * r) := by
    ext r
    simp only [EuclideanSpace.coordUpdateSlice_def, helmholtzExact]
    simp [Function.update]
  have hd0 : deriv (deriv (EuclideanSpace.coordUpdateSlice (helmholtzExact a₁ a₂) x 0)) (x 0) =
      -(a₁ * π) ^ 2 * helmholtzExact a₁ a₂ x := by
    rw [hs0]
    have h1 : deriv (fun r : ℝ ↦ Real.sin (a₁ * π * r) * Real.sin (a₂ * π * x 1)) =
        fun r ↦ (a₁ * π * Real.sin (a₂ * π * x 1)) * Real.cos (a₁ * π * r) := by
      ext r
      have ha := (hasDerivAt_sin_mul (a₁ * π) r).mul_const (Real.sin (a₂ * π * x 1))
      rw [ha.deriv]
      ring
    rw [h1]
    have h2 := (hasDerivAt_cos_mul (a₁ * π) (x 0)).const_mul (a₁ * π * Real.sin (a₂ * π * x 1))
    rw [h2.deriv, helmholtzExact]
    ring
  have hd1 : deriv (deriv (EuclideanSpace.coordUpdateSlice (helmholtzExact a₁ a₂) x 1)) (x 1) =
      -(a₂ * π) ^ 2 * helmholtzExact a₁ a₂ x := by
    rw [hs1]
    have h1 : deriv (fun r : ℝ ↦ Real.sin (a₁ * π * x 0) * Real.sin (a₂ * π * r)) =
        fun r ↦ (a₂ * π * Real.sin (a₁ * π * x 0)) * Real.cos (a₂ * π * r) := by
      ext r
      have ha := (hasDerivAt_sin_mul (a₂ * π) r).const_mul (Real.sin (a₁ * π * x 0))
      rw [ha.deriv]
      ring
    rw [h1]
    have h2 := (hasDerivAt_cos_mul (a₂ * π) (x 1)).const_mul (a₂ * π * Real.sin (a₁ * π * x 0))
    rw [h2.deriv, helmholtzExact]
    ring
  rw [hd0, hd1, helmholtzExactSource]
  ring

/-- Zero Dirichlet boundary values on $\partial([-1, 1]^2)$ whenever `a₁ a₂ : ℤ`
(covering $(6, 6)$ in Section 4.4 and $(1, 4)$ in Appendix B). -/
theorem helmholtzExact_bc (a₁ a₂ : ℤ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = -1 ∨ x 0 = 1 ∨ x 1 = -1 ∨ x 1 = 1) :
    helmholtzExact a₁ a₂ x = 0 := by
  simp only [helmholtzExact]
  rcases hx with h | h | h | h
  · rw [h]
    have hs : Real.sin ((a₁ : ℝ) * π * (-1 : ℝ)) = 0 := by
      rw [show (a₁ : ℝ) * π * (-1 : ℝ) = ((-a₁ : ℤ) : ℝ) * π by push_cast; ring]
      exact Real.sin_int_mul_pi (-a₁)
    rw [hs, zero_mul]
  · rw [h, mul_one, Real.sin_int_mul_pi a₁, zero_mul]
  · rw [h]
    have hs : Real.sin ((a₂ : ℝ) * π * (-1 : ℝ)) = 0 := by
      rw [show (a₂ : ℝ) * π * (-1 : ℝ) = ((-a₂ : ℤ) : ℝ) * π by push_cast; ring]
      exact Real.sin_int_mul_pi (-a₂)
    rw [hs, mul_zero]
  · rw [h, mul_one, Real.sin_int_mul_pi a₂, mul_zero]

/-- Exact PDE and boundary specialization for the Section 4.4 benchmark (`k = 1`, `(6, 6)`) and
Appendix B benchmark (`k = 1`, `(1, 4)`). -/
theorem helmholtzExact_benchmark_cases (x : EuclideanSpace ℝ (Fin 2)) :
    (Δ (helmholtzExact 6 6) x + helmholtzExact 6 6 x =
        (1 - 72 * π ^ 2) * helmholtzExact 6 6 x ∧
      ((x 0 = -1 ∨ x 0 = 1 ∨ x 1 = -1 ∨ x 1 = 1) →
        helmholtzExact (6 : ℤ) (6 : ℤ) x = 0)) ∧
    (Δ (helmholtzExact 1 4) x + helmholtzExact 1 4 x =
        (1 - 17 * π ^ 2) * helmholtzExact 1 4 x ∧
      ((x 0 = -1 ∨ x 0 = 1 ∨ x 1 = -1 ∨ x 1 = 1) →
        helmholtzExact (1 : ℤ) (4 : ℤ) x = 0)) := by
  refine ⟨⟨?_, fun hx ↦ helmholtzExact_bc 6 6 hx⟩, ⟨?_, fun hx ↦ helmholtzExact_bc 1 4 hx⟩⟩
  · have h := helmholtzExact_laplacian_add 1 6 6 x
    rw [helmholtzExactSource] at h
    simpa [one_pow, mul_pow] using h.trans (by ring)
  · have h := helmholtzExact_laplacian_add 1 1 4 x
    rw [helmholtzExactSource] at h
    simpa [one_pow, mul_pow] using h.trans (by ring)

/-- Multi-scale Helmholtz wavenumber $k = 2^L \pi / 1.6$. -/
noncomputable def helmholtzMultiK (L : ℕ) : ℝ :=
  (2 : ℝ) ^ L * π / (8 / 5 : ℝ)

/-- Gaussian source width $\sigma = 0.8 / 2^L$. -/
noncomputable def helmholtzMultiSigma (L : ℕ) : ℝ :=
  (4 / 5 : ℝ) / (2 : ℝ) ^ L

/-- Center `(0.5, 0.5)` of the localized source on $[0, 1]^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def helmholtzMultiCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)

/-- Localized Gaussian-like source term $s(\mathbf{x}) = \frac{1}{2 \pi \sigma^2}
\exp(-\|\mathbf{x} - (0.5, 0.5)\|_2^2 / (2 \sigma^2))$. -/
noncomputable def helmholtzMultiSource (L : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (2 * π * helmholtzMultiSigma L ^ 2)) *
    Real.exp (-(‖x - helmholtzMultiCenter‖ ^ 2) / (2 * helmholtzMultiSigma L ^ 2))

/-- Positivity of multi-scale Helmholtz wavenumber and source width together with the invariant
relation $k \sigma = \pi / 2$. -/
theorem helmholtzMultiK_mul_sigma (L : ℕ) :
    0 < helmholtzMultiK L ∧
      0 < helmholtzMultiSigma L ∧
      helmholtzMultiK L * helmholtzMultiSigma L = π / 2 := by
  have hk : 0 < helmholtzMultiK L := by rw [helmholtzMultiK]; positivity
  have hs : 0 < helmholtzMultiSigma L := by rw [helmholtzMultiSigma]; positivity
  refine ⟨hk, hs, ?_⟩
  simp only [helmholtzMultiK, helmholtzMultiSigma]
  have h2 : (2 : ℝ) ^ L ≠ 0 := by positivity
  field_simp
  ring

/-- Smoothness (`ContDiff ℝ n`) of `helmholtzMultiSource L` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem helmholtzMultiSource_contDiff (L : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (helmholtzMultiSource L) := by
  have hnorm : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖x - helmholtzMultiCenter‖ ^ 2 :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact contDiff_const.mul (Real.contDiff_exp.comp ((hnorm.neg).div_const _))

/-- Positivity and strict global maximum of `helmholtzMultiSource L` at
`helmholtzMultiCenter = (0.5, 0.5)`. -/
theorem helmholtzMultiSource_max (L : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < helmholtzMultiSource L x ∧
      helmholtzMultiSource L x ≤ helmholtzMultiSource L helmholtzMultiCenter ∧
      (helmholtzMultiSource L x = helmholtzMultiSource L helmholtzMultiCenter ↔
        x = helmholtzMultiCenter) := by
  have hσ := (helmholtzMultiK_mul_sigma L).2.1
  have hamp : 0 < 1 / (2 * π * helmholtzMultiSigma L ^ 2) := by positivity
  have hpos : 0 < helmholtzMultiSource L x := by
    rw [helmholtzMultiSource]
    exact mul_pos hamp (Real.exp_pos _)
  have hcenter : helmholtzMultiSource L helmholtzMultiCenter =
      1 / (2 * π * helmholtzMultiSigma L ^ 2) := by
    simp [helmholtzMultiSource]
  refine ⟨hpos, ?_, ?_⟩
  · rw [helmholtzMultiSource, hcenter]
    have harg : -(‖x - helmholtzMultiCenter‖ ^ 2) / (2 * helmholtzMultiSigma L ^ 2) ≤ 0 := by
      rw [neg_div, neg_nonpos]
      positivity
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr harg) hamp.le).trans_eq (mul_one _)
  · rw [helmholtzMultiSource, hcenter, mul_eq_left₀ hamp.ne', Real.exp_eq_one_iff]
    have hden : 0 < 2 * helmholtzMultiSigma L ^ 2 := by positivity
    simp only [div_eq_zero_iff, neg_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
      hden.ne', or_false]

end Helmholtz2D

end Papers.arxiv_2508_15695

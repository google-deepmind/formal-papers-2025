module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley J. M. Ridgway, Mohit P. Dalwadi,
   Philip Pearce, S. Jonathan Chapman, "A Weakly Nonlinear Theory for Pattern Formation in
   Structured Models with Localized Solutions", arXiv:2510.20781,
   https://arxiv.org/abs/2510.20781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_20781.LaplaceAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Governing Chemically Structured PDEs and Spatially Homogeneous Steady States

This module formalizes under standard Lean axioms the governing chemically structured
quorum-sensing PDE system, global cell-density conservation, spatial reflection symmetry, and the
spatially homogeneous Gaussian steady-state analysis of Ridgway, Dalwadi, Pearce, and Chapman
(`arXiv:2510.20781v1`).

## Main declarations

- `Papers.arxiv_2510_20781.kinetics`, `Papers.arxiv_2510_20781.stateFlux`,
  `Papers.arxiv_2510_20781.cellDensityPDERHS`, `Papers.arxiv_2510_20781.cellDensityResidual`,
  `Papers.arxiv_2510_20781.signalPDERHS`, `Papers.arxiv_2510_20781.signalResidual`:
  intracellular reaction kinetics, state-space flux, and governing PDE operators for cell density
  $n(x, u, t)$ and autoinducer concentration $c(x, t)$.
- `Papers.arxiv_2510_20781.SatisfiesSpatialNoFlux`,
  `Papers.arxiv_2510_20781.SatisfiesStateNoFlux`,
  `Papers.arxiv_2510_20781.localCellDensity`, `Papers.arxiv_2510_20781.globalCellDensity`:
  physical-space and state-space no-flux boundary conditions and local/global cell densities.
- `Papers.arxiv_2510_20781.cellDensityPDERHS_eq_div`,
  `Papers.arxiv_2510_20781.hasDerivAt_globalCellDensity_zero`,
  `Papers.arxiv_2510_20781.globalCellDensity_eq_of_mem`:
  divergence structure of the structured cell-density PDE and conservation of global cell density.
- `Papers.arxiv_2510_20781.reflectDensity`, `Papers.arxiv_2510_20781.reflectSignal`:
  spatial reflection $x \mapsto L - x$ and equivariance of the PDEs, boundary conditions, and
  global cell density.
- `Papers.arxiv_2510_20781.steadyDensity`, `Papers.arxiv_2510_20781.steadyNormLead`,
  `Papers.arxiv_2510_20781.steadyDensityLead`, `Papers.arxiv_2510_20781.exactNormFactor`,
  `Papers.arxiv_2510_20781.tendsto_integral_steadyDensityLead_mul`,
  `Papers.arxiv_2510_20781.steadyState_algebraic_iff`,
  `Papers.arxiv_2510_20781.exists_pos_steadyState`,
  `Papers.arxiv_2510_20781.exists_pos_steadyState_on_Ici`:
  spatially homogeneous Gaussian steady state, exact PDE and boundary satisfaction, normalization
  asymptotics, Dirac-delta concentration as $\varepsilon \to 0^+$, chemical balance, and existence
  of a positive steady autoinducer concentration $c^* > 0$.

## Source correspondence

- Section 2 (`main.tex`, lines 66–114):
  Eq. (2.1a), and spatial
  reflection symmetry $x \mapsto L - x$ (line 216).
- Section 3 (`main.tex`, lines 116–153):
  Eq. (3.1a), Dirac-delta limit (line 135), and positive
  steady-state existence (line 150).

## Formalization Notes

None.
-/

public section

noncomputable section

open Real Set MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2510_20781

/-! ### Part 1: Governing Chemically Structured Quorum-Sensing PDE Model -/

/-- Intracellular gene-regulatory reaction kinetics $f(u, c) = g(c) - \lambda u$ with production
function $g$ and linear decay rate $\lambda$. -/
def kinetics (g : ℝ → ℝ) (lam u c : ℝ) : ℝ := g c - lam * u

theorem kinetics_def (g : ℝ → ℝ) (lam u c : ℝ) : kinetics g lam u c = g c - lam * u := by rfl
@[simp, grind =]
theorem kinetics_apply (g : ℝ → ℝ) (lam u c : ℝ) : kinetics g lam u c = g c - lam * u := by rfl

/-- State-space diffusive-advective flux
$\varepsilon \partial_u n(x, u, t) - f(u, c(x, t)) n(x, u, t)$. -/
def stateFlux (ε : ℝ) (f : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (x u t : ℝ) : ℝ :=
  ε * deriv (fun u' ↦ n x u' t) u - f u (c x t) * n x u t

theorem stateFlux_def (ε : ℝ) (f : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ)
    (x u t : ℝ) :
    stateFlux ε f n c x u t = ε * deriv (fun u' ↦ n x u' t) u - f u (c x t) * n x u t := by rfl
@[simp, grind =]
theorem stateFlux_apply (ε : ℝ) (f : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ)
    (x u t : ℝ) :
    stateFlux ε f n c x u t = ε * deriv (fun u' ↦ n x u' t) u - f u (c x t) * n x u t := by rfl

/-- Right-hand side $\mathcal{D}(u) \partial_x^2 n + \varepsilon \partial_u^2 n
- \partial_u (f(u, c) n)$ of the structured cell-density PDE. -/
def cellDensityPDERHS (D : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ) (x u t : ℝ) : ℝ :=
  D u * iteratedDeriv 2 (fun x' ↦ n x' u t) x +
    ε * iteratedDeriv 2 (fun u' ↦ n x u' t) u - deriv (fun u' ↦ f u' (c x t) * n x u' t) u

theorem cellDensityPDERHS_def (D : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ) (x u t : ℝ) :
    cellDensityPDERHS D ε f n c x u t =
      D u * iteratedDeriv 2 (fun x' ↦ n x' u t) x +
        ε * iteratedDeriv 2 (fun u' ↦ n x u' t) u -
        deriv (fun u' ↦ f u' (c x t) * n x u' t) u := by rfl
@[simp, grind =]
theorem cellDensityPDERHS_apply (D : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ) (x u t : ℝ) :
    cellDensityPDERHS D ε f n c x u t =
      D u * iteratedDeriv 2 (fun x' ↦ n x' u t) x +
        ε * iteratedDeriv 2 (fun u' ↦ n x u' t) u -
        deriv (fun u' ↦ f u' (c x t) * n x u' t) u := by rfl

/-- Residual $\partial_t n - \mathrm{RHS}_n$ of the structured cell-density PDE. -/
def cellDensityResidual (D : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ) (x u t : ℝ) : ℝ :=
  deriv (fun t' ↦ n x u t') t - cellDensityPDERHS D ε f n c x u t

theorem cellDensityResidual_def (D : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ) (x u t : ℝ) :
    cellDensityResidual D ε f n c x u t =
      deriv (fun t' ↦ n x u t') t - cellDensityPDERHS D ε f n c x u t := by rfl
@[simp, grind =]
theorem cellDensityResidual_apply (D : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ) (x u t : ℝ) :
    cellDensityResidual D ε f n c x u t =
      deriv (fun t' ↦ n x u t') t - cellDensityPDERHS D ε f n c x u t := by rfl

/-- Right-hand side
$D_c \partial_x^2 c - \beta c + \alpha_0 \int_0^\infty u n(x, u, t)\,\mathrm{d}u$ of the nonlocal
external autoinducer PDE. -/
def signalPDERHS (Dc beta alpha0 : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  Dc * iteratedDeriv 2 (fun x' ↦ c x' t) x - beta * c x t +
    alpha0 * ∫ u in Ioi (0 : ℝ), u * n x u t

theorem signalPDERHS_def (Dc beta alpha0 : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ)
    (x t : ℝ) :
    signalPDERHS Dc beta alpha0 n c x t =
      Dc * iteratedDeriv 2 (fun x' ↦ c x' t) x - beta * c x t +
        alpha0 * ∫ u in Ioi (0 : ℝ), u * n x u t := by rfl
@[simp, grind =]
theorem signalPDERHS_apply (Dc beta alpha0 : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ)
    (x t : ℝ) :
    signalPDERHS Dc beta alpha0 n c x t =
      Dc * iteratedDeriv 2 (fun x' ↦ c x' t) x - beta * c x t +
        alpha0 * ∫ u in Ioi (0 : ℝ), u * n x u t := by rfl

/-- Residual $\partial_t c - \mathrm{RHS}_c$ of the external autoinducer PDE. -/
def signalResidual (Dc beta alpha0 : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun t' ↦ c x t') t - signalPDERHS Dc beta alpha0 n c x t

theorem signalResidual_def (Dc beta alpha0 : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ)
    (x t : ℝ) :
    signalResidual Dc beta alpha0 n c x t =
      deriv (fun t' ↦ c x t') t - signalPDERHS Dc beta alpha0 n c x t := by rfl
@[simp, grind =]
theorem signalResidual_apply (Dc beta alpha0 : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ)
    (x t : ℝ) :
    signalResidual Dc beta alpha0 n c x t =
      deriv (fun t' ↦ c x t') t - signalPDERHS Dc beta alpha0 n c x t := by rfl

/-- Homogeneous Neumann (no-flux) boundary conditions in physical space at $x = 0$ and $x = L$
for both $n$ and $c$. -/
def SatisfiesSpatialNoFlux (L : ℝ) (D : ℝ → ℝ) (Dc : ℝ) (n : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ u > 0, D u * deriv (fun x ↦ n x u t) 0 = 0 ∧ D u * deriv (fun x ↦ n x u t) L = 0) ∧
    Dc * deriv (fun x ↦ c x t) 0 = 0 ∧ Dc * deriv (fun x ↦ c x t) L = 0

theorem satisfiesSpatialNoFlux_def (L : ℝ) (D : ℝ → ℝ) (Dc : ℝ) (n : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ) (t : ℝ) :
    SatisfiesSpatialNoFlux L D Dc n c t ↔
      (∀ u > 0, D u * deriv (fun x ↦ n x u t) 0 = 0 ∧ D u * deriv (fun x ↦ n x u t) L = 0) ∧
        Dc * deriv (fun x ↦ c x t) 0 = 0 ∧ Dc * deriv (fun x ↦ c x t) L = 0 := by rfl
@[grind =]
theorem satisfiesSpatialNoFlux_iff (L : ℝ) (D : ℝ → ℝ) (Dc : ℝ) (n : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ) (t : ℝ) :
    SatisfiesSpatialNoFlux L D Dc n c t ↔
      (∀ u > 0, D u * deriv (fun x ↦ n x u t) 0 = 0 ∧ D u * deriv (fun x ↦ n x u t) L = 0) ∧
        Dc * deriv (fun x ↦ c x t) 0 = 0 ∧ Dc * deriv (fun x ↦ c x t) L = 0 := by rfl

/-- Asymptotic no-flux boundary conditions in state space as $u \to 0^+$ and $u \to \infty$
across the spatial domain $(0, L)$. -/
def SatisfiesStateNoFlux (L ε : ℝ) (f : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ Ioo (0 : ℝ) L,
    Tendsto (fun u ↦ stateFlux ε f n c x u t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun u ↦ stateFlux ε f n c x u t) atTop (𝓝 0)

theorem satisfiesStateNoFlux_def (L ε : ℝ) (f : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ) (t : ℝ) :
    SatisfiesStateNoFlux L ε f n c t ↔
      ∀ x ∈ Ioo (0 : ℝ) L,
        Tendsto (fun u ↦ stateFlux ε f n c x u t) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun u ↦ stateFlux ε f n c x u t) atTop (𝓝 0) := by rfl
@[grind =]
theorem satisfiesStateNoFlux_iff (L ε : ℝ) (f : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ) (t : ℝ) :
    SatisfiesStateNoFlux L ε f n c t ↔
      ∀ x ∈ Ioo (0 : ℝ) L,
        Tendsto (fun u ↦ stateFlux ε f n c x u t) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun u ↦ stateFlux ε f n c x u t) atTop (𝓝 0) := by rfl

/-- Local spatial cell density $\rho(x, t) = \int_0^\infty n(x, u, t)\,\mathrm{d}u$. -/
def localCellDensity (n : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), n x u t

theorem localCellDensity_def (n : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    localCellDensity n x t = ∫ u in Ioi (0 : ℝ), n x u t := by rfl
@[simp, grind =]
theorem localCellDensity_apply (n : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    localCellDensity n x t = ∫ u in Ioi (0 : ℝ), n x u t := by rfl

/-- Spatially averaged global cell density
$\rho^*(t) = L^{-1} \int_0^L \rho(x, t)\,\mathrm{d}x$. -/
def globalCellDensity (L : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  L⁻¹ * ∫ x in (0 : ℝ)..L, localCellDensity n x t

theorem globalCellDensity_def (L : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    globalCellDensity L n t = L⁻¹ * ∫ x in (0 : ℝ)..L, localCellDensity n x t := by rfl
@[simp, grind =]
theorem globalCellDensity_apply (L : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    globalCellDensity L n t = L⁻¹ * ∫ x in (0 : ℝ)..L, localCellDensity n x t := by rfl

/-- Divergence form of the structured cell-density PDE right-hand side in $(x, u)$-space:
when $u \mapsto n(x, u, t)$ is $C^2$ at $u$ and $u \mapsto f(u, c(x, t)) n(x, u, t)$ is
differentiable at $u$, `cellDensityPDERHS` is a sum of an $x$-derivative and a $u$-derivative of
`stateFlux`. -/
theorem cellDensityPDERHS_eq_div {D : ℝ → ℝ} {ε : ℝ} {f : ℝ → ℝ → ℝ} {n : ℝ → ℝ → ℝ → ℝ}
    {c : ℝ → ℝ → ℝ} {x u t : ℝ}
    (hu_n : ContDiffAt ℝ 2 (fun u' ↦ n x u' t) u)
    (hu_fn : DifferentiableAt ℝ (fun u' ↦ f u' (c x t) * n x u' t) u) :
    cellDensityPDERHS D ε f n c x u t =
      D u * deriv (fun x' ↦ deriv (fun y ↦ n y u t) x') x +
        deriv (fun u' ↦ stateFlux ε f n c x u' t) u := by
  have hderiv_n : DifferentiableAt ℝ (deriv (fun u' ↦ n x u' t)) u :=
    (hu_n.derivWithin (m := 1) (by norm_num)).differentiableAt_one
  have hflux :
      deriv (fun u' ↦ stateFlux ε f n c x u' t) u =
        ε * deriv (deriv (fun u' ↦ n x u' t)) u - deriv (fun u' ↦ f u' (c x t) * n x u' t) u :=
    ((hderiv_n.hasDerivAt.const_mul ε).sub hu_fn.hasDerivAt).deriv
  rw [cellDensityPDERHS_def, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ,
    iteratedDeriv_one, hflux]
  ring

private lemma integral_Ioi_deriv_eq_zero_of_tendsto_zero {F : ℝ → ℝ}
    (hdiff : ∀ u > 0, DifferentiableAt ℝ F u) (hint : IntegrableOn (deriv F) (Ioi (0 : ℝ)))
    (h0 : Tendsto F (𝓝[>] 0) (𝓝 0)) (htop : Tendsto F atTop (𝓝 0)) :
    ∫ u in Ioi (0 : ℝ), deriv F u = 0 := by
  classical
  let G : ℝ → ℝ := Function.update F 0 0
  have hIci : Ici (0 : ℝ) = insert 0 (Ioi 0) := by ext y; simp [le_iff_eq_or_lt, eq_comm]
  have hG0 : G 0 = 0 := Function.update_self 0 0 F
  have hG_cont : ContinuousWithinAt G (Ici (0 : ℝ)) 0 := by
    rw [hIci, continuousWithinAt_insert_self]
    change Tendsto G (𝓝[>] 0) (𝓝 (G 0))
    rw [hG0]
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (Function.update_of_ne (ne_of_gt hu) 0 F).symm
  have hG_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt G (deriv F u) u := fun u hu ↦ by
    refine (hdiff u hu).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact Function.update_of_ne (ne_of_gt hv) 0 F
  have hG_top : Tendsto G atTop (𝓝 0) := by
    refine htop.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu
    exact (Function.update_of_ne (ne_of_gt hu) 0 F).symm
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hG_cont hG_deriv hint hG_top, hG0, sub_zero]

/-- Conservation of global cell density: when $n$ solves the structured cell-density PDE on
$(0, L) \times (0, \infty)$ under physical-space and state-space no-flux boundary conditions with
positive motility $\mathcal{D}(u) > 0$, the time derivative of `globalCellDensity` vanishes. -/
theorem hasDerivAt_globalCellDensity_zero {L ε Dc : ℝ} {D : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {n : ℝ → ℝ → ℝ → ℝ} {c : ℝ → ℝ → ℝ} {t : ℝ}
    (hL : 0 < L) (hD : ∀ u > 0, 0 < D u)
    (hPDE : ∀ x ∈ Ioo (0 : ℝ) L, ∀ u > 0, cellDensityResidual D ε f n c x u t = 0)
    (hBCx : SatisfiesSpatialNoFlux L D Dc n c t) (hBCu : SatisfiesStateNoFlux L ε f n c t)
    (hLeibniz : HasDerivAt (globalCellDensity L n)
      (L⁻¹ * ∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ), deriv (fun t' ↦ n x u t') t) t)
    (hx_cont : ∀ u > 0, ContinuousOn (deriv (fun x' ↦ n x' u t)) (Icc 0 L))
    (hx_diff : ∀ x ∈ Ioo (0 : ℝ) L, ∀ u > 0, DifferentiableAt ℝ (deriv (fun x' ↦ n x' u t)) x)
    (hu_c2 : ∀ x ∈ Ioo (0 : ℝ) L, ∀ u > 0, ContDiffAt ℝ 2 (fun u' ↦ n x u' t) u)
    (hu_fn : ∀ x ∈ Ioo (0 : ℝ) L, ∀ u > 0,
      DifferentiableAt ℝ (fun u' ↦ f u' (c x t) * n x u' t) u)
    (hint_x : Integrable (Function.uncurry fun x u ↦ D u * iteratedDeriv 2 (fun x' ↦ n x' u t) x)
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hint_u : ∀ x ∈ Ioo (0 : ℝ) L,
      IntegrableOn (fun u ↦ deriv (fun u' ↦ stateFlux ε f n c x u' t) u) (Ioi (0 : ℝ))) :
    HasDerivAt (globalCellDensity L n) 0 t := by
  suffices hzero : (∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ), deriv (fun t' ↦ n x u t') t) = 0 by
    simpa [hzero] using hLeibniz
  rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
  have heq_x : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) L),
      (∫ u in Ioi (0 : ℝ), deriv (fun t' ↦ n x u t') t) =
        ∫ u in Ioi (0 : ℝ), D u * iteratedDeriv 2 (fun x' ↦ n x' u t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hint_x.prod_right_ae] with x hx hx_int
    have hx_int' : IntegrableOn (fun u ↦ D u * iteratedDeriv 2 (fun x' ↦ n x' u t) x) (Ioi 0) :=
      hx_int
    have hpt : EqOn (fun u ↦ deriv (fun t' ↦ n x u t') t)
        (fun u ↦ D u * iteratedDeriv 2 (fun x' ↦ n x' u t) x +
          deriv (fun u' ↦ stateFlux ε f n c x u' t) u) (Ioi (0 : ℝ)) := fun u hu ↦ by
      dsimp only
      rw [sub_eq_zero.mp (hPDE x hx u hu), cellDensityPDERHS_eq_div (hu_c2 x hx u hu)
        (hu_fn x hx u hu), iteratedDeriv_succ, iteratedDeriv_one]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add hx_int' (hint_u x hx)]
    have hflux_diff : ∀ u > 0, DifferentiableAt ℝ (fun u' ↦ stateFlux ε f n c x u' t) u :=
      fun u hu ↦ ((((hu_c2 x hx u hu).derivWithin (m := 1) (by norm_num)).differentiableAt_one
        ).const_mul ε).sub (hu_fn x hx u hu)
    rw [integral_Ioi_deriv_eq_zero_of_tendsto_zero hflux_diff (hint_u x hx) (hBCu x hx).1
      (hBCu x hx).2, add_zero]
  rw [integral_congr_ae heq_x, MeasureTheory.integral_integral_swap hint_x]
  have heq_u : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ x in Ioo (0 : ℝ) L, D u * iteratedDeriv 2 (fun x' ↦ n x' u t) x) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hint_x.prod_left_ae] with u hu hu_int
    have hDu_ne : D u ≠ 0 := (hD u hu).ne'
    have hu_int0 : IntegrableOn (fun x ↦ D u * iteratedDeriv 2 (fun x' ↦ n x' u t) x) (Ioo 0 L) :=
      hu_int
    have hu_int' : IntegrableOn (deriv (deriv (fun x' ↦ n x' u t))) (Ioc (0 : ℝ) L) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      refine IntegrableOn.congr_fun (hu_int0.const_mul (D u)⁻¹) (fun x _ ↦ ?_) measurableSet_Ioo
      change (D u)⁻¹ * (D u * iteratedDeriv 2 (fun x' ↦ n x' u t) x) =
        deriv (deriv (fun x' ↦ n x' u t)) x
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      field_simp [hDu_ne]
    have hInt : IntervalIntegrable (deriv (deriv (fun x' ↦ n x' u t))) volume 0 L :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr hu_int'
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
    have hcongr_ivl :
        (∫ x in (0 : ℝ)..L, D u * iteratedDeriv 2 (fun x' ↦ n x' u t) x) =
          ∫ x in (0 : ℝ)..L, D u * deriv (deriv (fun x' ↦ n x' u t)) x := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hcongr_ivl, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le (hx_cont u hu)
        (fun x hx ↦ (hx_diff x hx u hu).hasDerivAt) hInt]
    linarith [(hBCx.1 u hu).1, (hBCx.1 u hu).2]
  rw [integral_congr_ae heq_u, integral_zero]

private lemma eq_of_hasDerivAt_zero_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Icc a b, HasDerivAt g 0 t) : g a = g b := by
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hab
    (fun t ht ↦ (h t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ h t (Ioo_subset_Icc_self ht))
  linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hab.ne')]

/-- Time-invariance of `globalCellDensity` on any convex time domain $T$ on which its time
derivative vanishes. -/
theorem globalCellDensity_eq_of_mem {L : ℝ} {n : ℝ → ℝ → ℝ → ℝ} {T : Set ℝ}
    (hT : Convex ℝ T) (hderiv : ∀ t ∈ T, HasDerivAt (globalCellDensity L n) 0 t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) :
    globalCellDensity L n t₁ = globalCellDensity L n t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact eq_of_hasDerivAt_zero_Icc hlt fun t ht ↦ hderiv t (hT.ordConnected.out ht₁ ht₂ ht)
  · rfl
  · exact (eq_of_hasDerivAt_zero_Icc hgt fun t ht ↦
      hderiv t (hT.ordConnected.out ht₂ ht₁ ht)).symm

/-! #### Spatial Reflection Symmetry $x \mapsto L - x$ -/

/-- Spatial reflection $n(L - x, u, t)$ of a structured cell density on $(0, L)$. -/
def reflectDensity (L : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (x u t : ℝ) : ℝ := n (L - x) u t

theorem reflectDensity_def (L : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (x u t : ℝ) :
    reflectDensity L n x u t = n (L - x) u t := by rfl
@[simp, grind =]
theorem reflectDensity_apply (L : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (x u t : ℝ) :
    reflectDensity L n x u t = n (L - x) u t := by rfl

/-- Spatial reflection $c(L - x, t)$ of an external autoinducer concentration on $(0, L)$. -/
def reflectSignal (L : ℝ) (c : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := c (L - x) t

theorem reflectSignal_def (L : ℝ) (c : ℝ → ℝ → ℝ) (x t : ℝ) :
    reflectSignal L c x t = c (L - x) t := by rfl
@[simp, grind =]
theorem reflectSignal_apply (L : ℝ) (c : ℝ → ℝ → ℝ) (x t : ℝ) :
    reflectSignal L c x t = c (L - x) t := by rfl

private lemma deriv_comp_sub_left (L : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    deriv (fun x' ↦ g (L - x')) x = -deriv g (L - x) := by
  by_cases hg : DifferentiableAt ℝ g (L - x)
  · have hsub : HasDerivAt (fun x' ↦ L - x') (-1) x := by
      simpa using (hasDerivAt_id x).const_sub L
    have hcomp : HasDerivAt (fun x' ↦ g (L - x')) (deriv g (L - x) * (-1)) x :=
      hg.hasDerivAt.comp x hsub
    simpa using hcomp.deriv
  · have hng : ¬ DifferentiableAt ℝ (fun x' ↦ g (L - x')) x := fun h ↦ hg <| by
      have hsub : DifferentiableAt ℝ (fun y : ℝ ↦ L - y) (L - x) := by fun_prop
      have h' : DifferentiableAt ℝ (fun x' ↦ g (L - x')) (L - (L - x)) := by
        rwa [sub_sub_cancel]
      exact (DifferentiableAt.comp (L - x) h' hsub).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp only [Function.comp_def]; rw [sub_sub_cancel])
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng, neg_zero]

private lemma iteratedDeriv_two_comp_sub_left (L : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 (fun x' ↦ g (L - x')) x = iteratedDeriv 2 g (L - x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun x' ↦ g (L - x')) = fun y ↦ -deriv g (L - y) :=
    funext (deriv_comp_sub_left L g)
  have h2 : deriv (fun y ↦ -deriv g (L - y)) x = -deriv (fun y ↦ deriv g (L - y)) x := deriv.neg
  rw [h1, h2, deriv_comp_sub_left L (deriv g) x, neg_neg]

/-- Spatial reflection equivariance of `stateFlux`. -/
theorem stateFlux_reflect (L ε : ℝ) (f : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ)
    (x u t : ℝ) :
    stateFlux ε f (reflectDensity L n) (reflectSignal L c) x u t =
      stateFlux ε f n c (L - x) u t := by rfl

/-- Spatial reflection equivariance of `cellDensityPDERHS`. -/
theorem cellDensityPDERHS_reflect (L : ℝ) (D : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ)
    (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (x u t : ℝ) :
    cellDensityPDERHS D ε f (reflectDensity L n) (reflectSignal L c) x u t =
      cellDensityPDERHS D ε f n c (L - x) u t := by
  simp only [cellDensityPDERHS_apply, reflectDensity_apply, reflectSignal_apply]
  rw [iteratedDeriv_two_comp_sub_left L (fun x' ↦ n x' u t) x]

/-- Spatial reflection equivariance of `cellDensityResidual`. -/
theorem cellDensityResidual_reflect (L : ℝ) (D : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ)
    (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (x u t : ℝ) :
    cellDensityResidual D ε f (reflectDensity L n) (reflectSignal L c) x u t =
      cellDensityResidual D ε f n c (L - x) u t := by
  simp only [cellDensityResidual_apply, cellDensityPDERHS_reflect, reflectDensity_apply]

/-- Spatial reflection equivariance of `signalPDERHS`. -/
theorem signalPDERHS_reflect (L Dc beta alpha0 : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ)
    (x t : ℝ) :
    signalPDERHS Dc beta alpha0 (reflectDensity L n) (reflectSignal L c) x t =
      signalPDERHS Dc beta alpha0 n c (L - x) t := by
  simp only [signalPDERHS_apply, reflectDensity_apply, reflectSignal_apply]
  rw [iteratedDeriv_two_comp_sub_left L (fun x' ↦ c x' t) x]

/-- Spatial reflection equivariance of `signalResidual`. -/
theorem signalResidual_reflect (L Dc beta alpha0 : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ)
    (x t : ℝ) :
    signalResidual Dc beta alpha0 (reflectDensity L n) (reflectSignal L c) x t =
      signalResidual Dc beta alpha0 n c (L - x) t := by
  simp only [signalResidual_apply, signalPDERHS_reflect, reflectSignal_apply]

/-- Invariance of physical-space no-flux boundary conditions under spatial reflection
$x \mapsto L - x$. -/
theorem satisfiesSpatialNoFlux_reflect_iff (L : ℝ) (D : ℝ → ℝ) (Dc : ℝ)
    (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (t : ℝ) :
    SatisfiesSpatialNoFlux L D Dc (reflectDensity L n) (reflectSignal L c) t ↔
      SatisfiesSpatialNoFlux L D Dc n c t := by
  rw [satisfiesSpatialNoFlux_iff, satisfiesSpatialNoFlux_iff]
  have hn0 : ∀ u, deriv (fun x ↦ reflectDensity L n x u t) 0 = -deriv (fun x ↦ n x u t) L := by
    intro u
    simpa [reflectDensity_apply] using deriv_comp_sub_left L (fun x ↦ n x u t) 0
  have hnL : ∀ u, deriv (fun x ↦ reflectDensity L n x u t) L = -deriv (fun x ↦ n x u t) 0 := by
    intro u
    simpa [reflectDensity_apply] using deriv_comp_sub_left L (fun x ↦ n x u t) L
  have hc0 : deriv (fun x ↦ reflectSignal L c x t) 0 = -deriv (fun x ↦ c x t) L := by
    simpa [reflectSignal_apply] using deriv_comp_sub_left L (fun x ↦ c x t) 0
  have hcL : deriv (fun x ↦ reflectSignal L c x t) L = -deriv (fun x ↦ c x t) 0 := by
    simpa [reflectSignal_apply] using deriv_comp_sub_left L (fun x ↦ c x t) L
  simp_rw [hn0, hnL, hc0, hcL, mul_neg, neg_eq_zero]
  exact ⟨fun ⟨hn, hL', h0'⟩ ↦ ⟨fun u hu ↦ (hn u hu).symm, h0', hL'⟩,
    fun ⟨hn, h0', hL'⟩ ↦ ⟨fun u hu ↦ (hn u hu).symm, hL', h0'⟩⟩

/-- Invariance of state-space asymptotic no-flux boundary conditions under spatial reflection
$x \mapsto L - x$. -/
theorem satisfiesStateNoFlux_reflect_iff (L ε : ℝ) (f : ℝ → ℝ → ℝ)
    (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (t : ℝ) :
    SatisfiesStateNoFlux L ε f (reflectDensity L n) (reflectSignal L c) t ↔
      SatisfiesStateNoFlux L ε f n c t := by
  rw [satisfiesStateNoFlux_iff, satisfiesStateNoFlux_iff]
  simp_rw [stateFlux_reflect]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ h (L - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  simpa [sub_sub_cancel] using h (L - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Spatial reflection equivariance of `localCellDensity`. -/
theorem localCellDensity_reflect (L : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    localCellDensity (reflectDensity L n) x t = localCellDensity n (L - x) t := by rfl

/-- Invariance of `globalCellDensity` under spatial reflection $x \mapsto L - x$. -/
theorem globalCellDensity_reflect (L : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    globalCellDensity L (reflectDensity L n) t = globalCellDensity L n t := by
  simp only [globalCellDensity_apply, localCellDensity_reflect]
  rw [intervalIntegral.integral_comp_sub_left (fun x ↦ localCellDensity n x t) L, sub_self,
    sub_zero]

/-! ### Part 2: Spatially Homogeneous Steady State -/

/-- Canonical Gaussian steady-state cell density
$n^*(u) = N \exp\bigl(-\lambda (u - u^*)^2 / (2 \varepsilon)\bigr)$. -/
def steadyDensity (N lam uStar ε u : ℝ) : ℝ := N * gaussKernel lam uStar ε u

theorem steadyDensity_def (N lam uStar ε u : ℝ) :
    steadyDensity N lam uStar ε u = N * gaussKernel lam uStar ε u := by rfl
@[simp, grind =]
theorem steadyDensity_apply (N lam uStar ε u : ℝ) :
    steadyDensity N lam uStar ε u = N * gaussKernel lam uStar ε u := by rfl

/-- Leading-order Gaussian steady-state normalization factor
$N_0(\varepsilon) = \rho^* \sqrt{\lambda / (2 \pi \varepsilon)}$. -/
def steadyNormLead (rhoStar lam ε : ℝ) : ℝ := rhoStar * Real.sqrt (lam / (2 * Real.pi * ε))

theorem steadyNormLead_def (rhoStar lam ε : ℝ) :
    steadyNormLead rhoStar lam ε = rhoStar * Real.sqrt (lam / (2 * Real.pi * ε)) := by rfl
@[simp, grind =]
theorem steadyNormLead_apply (rhoStar lam ε : ℝ) :
    steadyNormLead rhoStar lam ε = rhoStar * Real.sqrt (lam / (2 * Real.pi * ε)) := by rfl

/-- Leading-order normalized Gaussian steady-state density
$n_0^*(u) = \rho^* \sqrt{\lambda / (2 \pi \varepsilon)}
\exp\bigl(-\lambda (u - u^*)^2 / (2 \varepsilon)\bigr)$. -/
def steadyDensityLead (rhoStar lam uStar ε u : ℝ) : ℝ :=
  steadyNormLead rhoStar lam ε * gaussKernel lam uStar ε u

theorem steadyDensityLead_def (rhoStar lam uStar ε u : ℝ) :
    steadyDensityLead rhoStar lam uStar ε u =
      steadyNormLead rhoStar lam ε * gaussKernel lam uStar ε u := by rfl
@[simp, grind =]
theorem steadyDensityLead_apply (rhoStar lam uStar ε u : ℝ) :
    steadyDensityLead rhoStar lam uStar ε u =
      steadyNormLead rhoStar lam ε * gaussKernel lam uStar ε u := by rfl

/-- First derivative of `steadyDensity` with respect to $u$. -/
theorem hasDerivAt_steadyDensity (N lam uStar ε u : ℝ) :
    HasDerivAt (steadyDensity N lam uStar ε)
      (N * (-lam * (u - uStar) / ε * gaussKernel lam uStar ε u)) u :=
  (hasDerivAt_gaussKernel lam uStar ε u).const_mul N

/-- Formula for `deriv (steadyDensity N lam uStar ε) u`. -/
theorem deriv_steadyDensity (N lam uStar ε u : ℝ) :
    deriv (steadyDensity N lam uStar ε) u =
      N * (-lam * (u - uStar) / ε * gaussKernel lam uStar ε u) :=
  (hasDerivAt_steadyDensity N lam uStar ε u).deriv

/-- Explicit state-space derivative of the leading-order steady density `steadyDensityLead` for
$\lambda > 0$ and $\varepsilon > 0$. -/
theorem deriv_steadyDensityLead (rhoStar : ℝ) {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (uStar u : ℝ) :
    deriv (steadyDensityLead rhoStar lam uStar ε) u =
      -ε ^ (-(3 / 2 : ℝ)) * rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (u - uStar) *
        gaussKernel lam uStar ε u := by
  have hd : deriv (steadyDensityLead rhoStar lam uStar ε) u =
      steadyNormLead rhoStar lam ε * (-lam * (u - uStar) / ε * gaussKernel lam uStar ε u) :=
    ((hasDerivAt_gaussKernel lam uStar ε u).const_mul (steadyNormLead rhoStar lam ε)).deriv
  rw [hd, steadyNormLead_def]
  have h1 : Real.sqrt (lam / (2 * Real.pi * ε)) =
      Real.sqrt (lam / (2 * Real.pi)) * (Real.sqrt ε)⁻¹ := by
    rw [show lam / (2 * Real.pi * ε) = (lam / (2 * Real.pi)) / ε by ring,
      Real.sqrt_div (by positivity), div_eq_mul_inv]
  have h2 : Real.sqrt (lam / (2 * Real.pi)) * lam = Real.sqrt (lam ^ 3 / (2 * Real.pi)) := by
    rw [show lam ^ 3 / (2 * Real.pi) = (lam / (2 * Real.pi)) * lam ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hlam.le]
  have h3 : (Real.sqrt ε)⁻¹ / ε = ε ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← rpow_neg hε.le, div_eq_mul_inv, ← rpow_neg_one ε, ← rpow_add hε]
    congr 1; norm_num
  have hsqrt : Real.sqrt (lam / (2 * Real.pi * ε)) * (lam / ε) =
      ε ^ (-(3 / 2 : ℝ)) * Real.sqrt (lam ^ 3 / (2 * Real.pi)) := by
    rw [h1, show Real.sqrt (lam / (2 * Real.pi)) * (Real.sqrt ε)⁻¹ * (lam / ε) =
      (Real.sqrt (lam / (2 * Real.pi)) * lam) * ((Real.sqrt ε)⁻¹ / ε) by ring, h2, h3, mul_comm]
  calc
    rhoStar * Real.sqrt (lam / (2 * Real.pi * ε)) *
        (-lam * (u - uStar) / ε * gaussKernel lam uStar ε u) =
      -rhoStar * (Real.sqrt (lam / (2 * Real.pi * ε)) * (lam / ε)) * (u - uStar) *
        gaussKernel lam uStar ε u := by ring
    _ = -ε ^ (-(3 / 2 : ℝ)) * rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (u - uStar) *
          gaussKernel lam uStar ε u := by rw [hsqrt]; ring

/-- Exact vanishing of the state-space flux for `steadyDensity` at every $u \in \mathbb{R}$ when
$f(u^*, c^*) = g(c^*) - \lambda u^* = 0$ and $\varepsilon \neq 0$. -/
theorem stateFlux_steadyDensity_eq_zero {g : ℝ → ℝ} {N lam uStar cStar ε : ℝ}
    (hk : kinetics g lam uStar cStar = 0) (hε : ε ≠ 0) (x u t : ℝ) :
    stateFlux ε (kinetics g lam) (fun _ u' _ ↦ steadyDensity N lam uStar ε u')
      (fun _ _ ↦ cStar) x u t = 0 := by
  rw [stateFlux_def, deriv_steadyDensity, kinetics_def, steadyDensity_def, sub_eq_zero.mp hk]
  field_simp [hε]; ring

/-- Exact satisfaction of the structured cell-density PDE by the spatially homogeneous Gaussian
steady state at every $(x, u, t)$ when $g(c^*) - \lambda u^* = 0$ and $\varepsilon \neq 0$. -/
theorem cellDensityResidual_steadyDensity_eq_zero (D : ℝ → ℝ) {g : ℝ → ℝ}
    {N lam uStar cStar ε : ℝ} (hk : kinetics g lam uStar cStar = 0) (hε : ε ≠ 0) (x u t : ℝ) :
    cellDensityResidual D ε (kinetics g lam) (fun _ u' _ ↦ steadyDensity N lam uStar ε u')
      (fun _ _ ↦ cStar) x u t = 0 := by
  have hu_n : ContDiffAt ℝ 2 (steadyDensity N lam uStar ε) u :=
    (show ContDiff ℝ 2 (steadyDensity N lam uStar ε) by
      unfold steadyDensity; fun_prop).contDiffAt
  have hu_fn :
      DifferentiableAt ℝ (fun u' ↦ kinetics g lam u' cStar * steadyDensity N lam uStar ε u') u := by
    unfold kinetics steadyDensity; fun_prop
  rw [cellDensityResidual_def, cellDensityPDERHS_eq_div hu_n hu_fn,
    show (fun u' ↦ stateFlux ε (kinetics g lam) (fun _ v _ ↦ steadyDensity N lam uStar ε v)
      (fun _ _ ↦ cStar) x u' t) = fun _ ↦ 0 from
        funext fun u' ↦ stateFlux_steadyDensity_eq_zero hk hε x u' t]
  simp

/-- Exact satisfaction of both physical-space and state-space no-flux boundary conditions by
`steadyDensity` when $g(c^*) - \lambda u^* = 0$ and $\varepsilon \neq 0$. -/
theorem steadyDensity_satisfies_noFlux (L : ℝ) (D : ℝ → ℝ) (Dc : ℝ) {g : ℝ → ℝ}
    {N lam uStar cStar ε : ℝ} (hk : kinetics g lam uStar cStar = 0) (hε : ε ≠ 0) (t : ℝ) :
    SatisfiesSpatialNoFlux L D Dc (fun _ u' _ ↦ steadyDensity N lam uStar ε u')
        (fun _ _ ↦ cStar) t ∧
      SatisfiesStateNoFlux L ε (kinetics g lam) (fun _ u' _ ↦ steadyDensity N lam uStar ε u')
        (fun _ _ ↦ cStar) t := by
  refine ⟨by simp [SatisfiesSpatialNoFlux], fun x _ ↦ ?_⟩
  rw [show (fun u ↦ stateFlux ε (kinetics g lam) (fun _ u' _ ↦ steadyDensity N lam uStar ε u')
      (fun _ _ ↦ cStar) x u t) = fun _ ↦ 0 from
        funext fun u ↦ stateFlux_steadyDensity_eq_zero hk hε x u t]
  exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

/-- Exact normalization factor
$N_{\mathrm{exact}}(\varepsilon) = \rho^* / \int_0^\infty K_\varepsilon(u)\,\mathrm{d}u$ for the
Gaussian steady state on $(0, \infty)$. -/
def exactNormFactor (rhoStar lam uStar ε : ℝ) : ℝ :=
  rhoStar / ∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u

theorem exactNormFactor_def (rhoStar lam uStar ε : ℝ) :
    exactNormFactor rhoStar lam uStar ε =
      rhoStar / ∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u := by rfl
@[simp, grind =]
theorem exactNormFactor_apply (rhoStar lam uStar ε : ℝ) :
    exactNormFactor rhoStar lam uStar ε =
      rhoStar / ∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u := by rfl

private lemma integral_Ioi_gaussKernel_pos {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (uStar : ℝ) :
    0 < ∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u := by
  have hint : IntegrableOn (gaussKernel lam uStar ε) (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun
      (integrableOn_mul_gaussKernel_Ioi hlam hε aestronglyMeasurable_const
        (IsPolyBoundedOnIoi.const 1 uStar))
      (fun u _ ↦ one_mul _) measurableSet_Ioi
  let m : ℝ := Real.exp (-lam * (|uStar| + 2) ^ 2 / (2 * ε))
  have hmin : ∀ u ∈ Icc (1 : ℝ) 2, m ≤ gaussKernel lam uStar ε u := fun u hu ↦ by
    rw [gaussKernel_def]; apply Real.exp_le_exp.mpr
    have habs : |u - uStar| ≤ |uStar| + 2 := by
      have hu_abs : |u| ≤ 2 := by rw [abs_of_pos (by linarith [hu.1])]; exact hu.2
      linarith [abs_sub u uStar]
    have hsq : (u - uStar) ^ 2 ≤ (|uStar| + 2) ^ 2 := by
      have hpos : 0 ≤ |uStar| + 2 := by positivity
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hpos])
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hIcc : 0 < ∫ u in Icc (1 : ℝ) 2, gaussKernel lam uStar ε u := by
    have hle := setIntegral_mono_on (integrableOn_const (by simp))
      (hint.mono_set (fun u hu ↦ show 0 < u by linarith [hu.1])) measurableSet_Icc hmin
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2),
      smul_eq_mul] at hle
    linarith [Real.exp_pos (-lam * (|uStar| + 2) ^ 2 / (2 * ε))]
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun u hu ↦ show 0 < u by linarith [hu.1]
  exact lt_of_lt_of_le hIcc
    (setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ (gaussKernel_pos _ _ _ _).le)
      hsub.eventuallySubset)

/-- Exact normalization identity on $(0, \infty)$:
$\int_0^\infty n^*(u)\,\mathrm{d}u = \rho^*$ when $N = N_{\mathrm{exact}}(\varepsilon)$. -/
theorem integral_steadyDensity_exactNormFactor (rhoStar : ℝ) {lam ε : ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (uStar : ℝ) :
    (∫ u in Ioi (0 : ℝ),
      steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u) = rhoStar := by
  simp only [steadyDensity_apply, exactNormFactor_apply]
  rw [integral_const_mul, div_mul_cancel₀ _ (integral_Ioi_gaussKernel_pos hlam hε uStar).ne']

/-- Concrete non-vacuous witness for `hasDerivAt_globalCellDensity_zero`: the normalized Gaussian
steady state satisfies every hypothesis of the conservation theorem with global cell density
identically equal to $\rho^*$. -/
theorem steadyDensity_satisfies_conservation {L lam ε Dc : ℝ} {D g : ℝ → ℝ}
    {rhoStar uStar cStar : ℝ}
    (hL : 0 < L) (hlam : 0 < lam) (hε : 0 < ε) (hD : ∀ u > 0, 0 < D u)
    (hk : kinetics g lam uStar cStar = 0) (t : ℝ) :
    globalCellDensity L
        (fun _ u _ ↦ steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u) t =
      rhoStar ∧
      HasDerivAt
        (globalCellDensity L
          (fun _ u _ ↦ steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u))
        0 t := by
  let nSS : ℝ → ℝ → ℝ → ℝ :=
    fun _ u _ ↦ steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u
  let cSS : ℝ → ℝ → ℝ := fun _ _ ↦ cStar
  have hval : ∀ s : ℝ, globalCellDensity L nSS s = rhoStar := fun s ↦ by
    rw [globalCellDensity_def]
    simp_rw [localCellDensity_def, nSS,
      integral_steadyDensity_exactNormFactor rhoStar hlam hε uStar]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ hL.ne']
  have hBC := steadyDensity_satisfies_noFlux L D Dc (N := exactNormFactor rhoStar lam uStar ε)
    hk hε.ne' t
  have hLeibniz : HasDerivAt (globalCellDensity L nSS)
      (L⁻¹ * ∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ), deriv (fun t' ↦ nSS x u t') t) t := by
    simp only [nSS, deriv_const, integral_zero, intervalIntegral.integral_zero, mul_zero]
    rw [funext hval]
    exact hasDerivAt_const t rhoStar
  have hx_zero : ∀ u, deriv (fun x' ↦ nSS x' u t) = fun _ ↦ 0 := fun u ↦
    funext fun _ ↦ deriv_const _ _
  have hint_x : Integrable
      (Function.uncurry fun x u ↦ D u * iteratedDeriv 2 (fun x' ↦ nSS x' u t) x)
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hz : (Function.uncurry fun x u ↦ D u * iteratedDeriv 2 (fun x' ↦ nSS x' u t) x) =
        fun _ ↦ 0 := funext fun ⟨_, _⟩ ↦ by simp [Function.uncurry, nSS, iteratedDeriv_succ]
    rw [hz]; exact integrable_zero _ _ _
  have hint_u : ∀ x ∈ Ioo (0 : ℝ) L,
      IntegrableOn (fun u ↦ deriv (fun u' ↦ stateFlux ε (kinetics g lam) nSS cSS x u' t) u)
        (Ioi (0 : ℝ)) := fun x _ ↦ by
    have hfz : (fun u' ↦ stateFlux ε (kinetics g lam) nSS cSS x u' t) = fun _ ↦ 0 :=
      funext fun u' ↦ stateFlux_steadyDensity_eq_zero hk hε.ne' x u' t
    rw [show (fun u ↦ deriv (fun u' ↦ stateFlux ε (kinetics g lam) nSS cSS x u' t) u) =
      fun _ ↦ 0 from funext fun u ↦ by rw [hfz, deriv_const]]
    exact integrableOn_zero
  refine ⟨hval t, hasDerivAt_globalCellDensity_zero hL hD
    (fun x _ u _ ↦ cellDensityResidual_steadyDensity_eq_zero D hk hε.ne' x u t)
    hBC.1 hBC.2 hLeibniz
    (fun u _ ↦ by rw [hx_zero u]; exact continuousOn_const)
    (fun x _ u _ ↦ by rw [hx_zero u]; exact differentiableAt_const 0)
    (fun _ _ u _ ↦ (show ContDiff ℝ 2 (steadyDensity _ lam uStar ε) by
      unfold steadyDensity; fun_prop).contDiffAt)
    (fun _ _ u _ ↦ by unfold kinetics steadyDensity; fun_prop)
    hint_x hint_u⟩

/-- The difference $N_{\mathrm{exact}}(\varepsilon) - \rho^* \sqrt{\lambda / (2 \pi \varepsilon)}$
is exponentially small as $\varepsilon \to 0^+$ when $\lambda > 0$ and $u^* > 0$. -/
theorem isExpSmall_exactNormFactor_sub_steadyNormLead (rhoStar : ℝ) {lam uStar : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) :
    IsExpSmall (fun ε ↦ exactNormFactor rhoStar lam uStar ε - steadyNormLead rhoStar lam ε) := by
  let r : ℝ → ℝ := fun ε ↦
    (∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u) - Real.sqrt (2 * Real.pi * ε / lam)
  have hr : IsExpSmall r :=
    (isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 0).congr (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [r, pow_zero, one_mul, integral_gaussKernel hlam hε uStar])
  have hratio_tend : Tendsto (fun ε ↦ (∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u) /
      Real.sqrt (2 * Real.pi * ε / lam)) (𝓝[>] 0) (𝓝 1) := by
    have hadd := (((hr.mul_rpow (-(1 / 2 : ℝ))).tendsto_zero).const_mul
      (Real.sqrt (lam / (2 * Real.pi)))).add_const (1 : ℝ)
    rw [mul_zero, zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hden_pos : 0 < Real.sqrt (2 * Real.pi * ε / lam) := Real.sqrt_pos.mpr (by positivity)
    have hden_eq : Real.sqrt (lam / (2 * Real.pi)) * ε ^ (-(1 / 2 : ℝ)) =
        (Real.sqrt (2 * Real.pi * ε / lam))⁻¹ := by
      rw [show 2 * Real.pi * ε / lam = (2 * Real.pi / lam) * ε by ring,
        Real.sqrt_mul (by positivity), mul_inv, Real.sqrt_eq_rpow ε, ← rpow_neg hε.le]
      congr 1; rw [← Real.sqrt_inv, inv_div]
    dsimp only [r]
    rw [← mul_assoc, hden_eq]; field_simp [hden_pos.ne']; ring
  have hge_half : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * ε / lam) ≤
        ∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u := by
    filter_upwards [self_mem_nhdsWithin,
      hratio_tend.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
      ε (hε : 0 < ε) hle
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hle
  refine ((hr.mul_rpow (-1)).const_mul (2 * |rhoStar| * (lam / (2 * Real.pi)))).of_abs_le ?_
  filter_upwards [self_mem_nhdsWithin, hge_half] with ε (hε : 0 < ε) hge
  have hS_pos : 0 < Real.sqrt (2 * Real.pi * ε / lam) := Real.sqrt_pos.mpr (by positivity)
  have hI_pos : 0 < ∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u :=
    lt_of_lt_of_le (by positivity) hge
  have hlead_eq : steadyNormLead rhoStar lam ε = rhoStar / Real.sqrt (2 * Real.pi * ε / lam) := by
    rw [steadyNormLead_def, ← inv_div (2 * Real.pi * ε) lam, Real.sqrt_inv, ← div_eq_mul_inv]
  have hdiff_eq : exactNormFactor rhoStar lam uStar ε - steadyNormLead rhoStar lam ε =
      -rhoStar * r ε / ((∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u) *
        Real.sqrt (2 * Real.pi * ε / lam)) := by
    rw [exactNormFactor_def, hlead_eq]; dsimp only [r]
    field_simp [hI_pos.ne', hS_pos.ne']; ring
  rw [hdiff_eq, abs_div, abs_mul, abs_neg, abs_of_pos (mul_pos hI_pos hS_pos), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * |rhoStar| * (lam / (2 * Real.pi))),
    abs_mul, abs_of_pos (rpow_pos_of_pos hε (-1))]
  have hden_ge : (1 / 2 : ℝ) * (2 * Real.pi * ε / lam) ≤
      (∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u) * Real.sqrt (2 * Real.pi * ε / lam) := by
    calc
      (1 / 2 : ℝ) * (2 * Real.pi * ε / lam) =
          ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * ε / lam)) *
            Real.sqrt (2 * Real.pi * ε / lam) := by
        rw [mul_assoc (1 / 2 : ℝ), Real.mul_self_sqrt (by positivity)]
      _ ≤ (∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u) *
            Real.sqrt (2 * Real.pi * ε / lam) :=
        mul_le_mul_of_nonneg_right hge hS_pos.le
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge).trans_eq ?_
  rw [rpow_neg_one]; field_simp [hlam.ne', hε.ne', Real.pi_pos.ne']

/-! #### Dirac-Delta Concentration & Steady Chemical Balance -/

private lemma isExpSmall_integral_steadyDensityLead_sub (rhoStar : ℝ) {lam uStar : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) :
    IsExpSmall
      (fun ε ↦ (∫ u in Ioi (0 : ℝ), steadyDensityLead rhoStar lam uStar ε u) - rhoStar) := by
  refine (((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 0).mul_rpow
    (-(1 / 2 : ℝ))).const_mul (rhoStar * Real.sqrt (lam / (2 * Real.pi)))).congr ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hN : steadyNormLead rhoStar lam ε =
      rhoStar * Real.sqrt (lam / (2 * Real.pi)) * ε ^ (-(1 / 2 : ℝ)) := by
    rw [steadyNormLead_def, show lam / (2 * Real.pi * ε) = (lam / (2 * Real.pi)) / ε by ring,
      Real.sqrt_div (by positivity), div_eq_mul_inv, Real.sqrt_eq_rpow ε,
      ← rpow_neg hε.le, mul_assoc]
  have hm0 : steadyNormLead rhoStar lam ε * Real.sqrt (2 * Real.pi * ε / lam) = rhoStar := by
    rw [steadyNormLead_def, mul_assoc, ← Real.sqrt_mul (by positivity)]
    have h1 : lam / (2 * Real.pi * ε) * (2 * Real.pi * ε / lam) = 1 := by
      field_simp [hlam.ne', hε.ne', Real.pi_pos.ne']
    rw [h1, Real.sqrt_one, mul_one]
  simp only [steadyDensityLead_apply, integral_const_mul, pow_zero, one_mul,
    integral_gaussKernel hlam hε uStar]
  calc
    rhoStar * Real.sqrt (lam / (2 * Real.pi)) *
        (ε ^ (-(1 / 2 : ℝ)) * ((∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u) -
          Real.sqrt (2 * Real.pi * ε / lam))) =
      steadyNormLead rhoStar lam ε * (∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u) -
        steadyNormLead rhoStar lam ε * Real.sqrt (2 * Real.pi * ε / lam) := by
      rw [hN]; ring
    _ = steadyNormLead rhoStar lam ε * (∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u) -
          rhoStar := by rw [hm0]

/-- Distributional Dirac-delta concentration of `steadyDensityLead` on $(0, \infty)$ as
$\varepsilon \to 0^+$: for any continuous test function $\phi$ with polynomial growth on
$(0, \infty)$, $\int_0^\infty n_0^*(u) \phi(u)\,\mathrm{d}u \to \rho^* \phi(u^*)$. -/
theorem tendsto_integral_steadyDensityLead_mul (rhoStar : ℝ) {lam uStar : ℝ} {ϕ : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar)
    (hϕ_cont : Continuous ϕ) (hϕ_poly : IsPolyBoundedOnIoi ϕ uStar) :
    Tendsto (fun ε ↦ ∫ u in Ioi (0 : ℝ), steadyDensityLead rhoStar lam uStar ε u * ϕ u)
      (𝓝[>] 0) (𝓝 (rhoStar * ϕ uStar)) := by
  have hconst_term : Tendsto (fun ε ↦
      ϕ uStar * ((∫ u in Ioi (0 : ℝ), steadyDensityLead rhoStar lam uStar ε u) - rhoStar))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using
      (isExpSmall_integral_steadyDensityLead_sub rhoStar hlam huStar).tendsto_zero.const_mul
        (ϕ uStar)
  have hosc_term : Tendsto (fun ε ↦
      ∫ u in Ioi (0 : ℝ), steadyDensityLead rhoStar lam uStar ε u * (ϕ u - ϕ uStar))
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let ψ : ℝ → ℝ := fun u ↦ ϕ u - ϕ uStar
    have hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioi (0 : ℝ))) :=
      (hϕ_cont.sub continuous_const).aestronglyMeasurable
    have hψ_poly : IsPolyBoundedOnIoi ψ uStar :=
      hϕ_poly.sub (IsPolyBoundedOnIoi.const (ϕ uStar) uStar)
    rcases (isPolyBoundedOnIoi_iff ..).mp hψ_poly with ⟨Cp, hCp_nn, Np, hNp_bound⟩
    let R0 : ℝ := |rhoStar| + 1
    have hR0_pos : 0 < R0 := by positivity
    obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.continuousAt_iff.mp
      (hϕ_cont.continuousAt.sub continuousAt_const : ContinuousAt ψ uStar)
      (η / (2 * R0)) (by positivity)
    let δ : ℝ := min δ₀ (uStar / 2)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos huStar)
    have hδ_lt : δ < uStar := (min_le_right _ _).trans_lt (half_lt_self huStar)
    let B : Set ℝ := {u : ℝ | |u - uStar| < δ}
    let E : Set ℝ := Ioi (0 : ℝ) \ B
    let S : Set ℝ := {u : ℝ | δ ≤ |u - uStar|}
    have hB_meas : MeasurableSet B :=
      measurableSet_lt (continuous_id.sub continuous_const).abs.measurable measurable_const
    have hS_meas : MeasurableSet S :=
      measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable
    have hB_sub : B ⊆ Ioi (0 : ℝ) := fun u (hu : |u - uStar| < δ) ↦ by
      rw [abs_lt] at hu; exact show 0 < u by linarith
    have hE_sub_S : E ⊆ S := fun u ⟨_, huB⟩ ↦ show δ ≤ |u - uStar| from not_lt.mp huB
    let ψS : ℝ → ℝ := S.indicator (fun u ↦ (Ioi (0 : ℝ)).indicator ψ u)
    have hψS_meas : AEStronglyMeasurable ψS (volume.restrict S) :=
      (((aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hψ_meas).indicator
        hS_meas).restrict
    have hψS_bound : ∀ u, δ ≤ |u - uStar| → |ψS u| ≤ Cp * (1 + |u - uStar| ^ Np) := fun u huS ↦ by
      dsimp only [ψS]; rw [indicator_of_mem huS]
      by_cases hu0 : u ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hu0]; exact hNp_bound u hu0
      · rw [indicator_of_notMem hu0, abs_zero]; positivity
    have htail_tend := (((isExpSmall_integral_exterior_gaussKernel uStar hlam hδ_pos hψS_meas
      hψS_bound).mul_rpow (-(1 / 2 : ℝ))).const_mul
      (|rhoStar| * Real.sqrt (lam / (2 * Real.pi)))).tendsto_zero
    filter_upwards [self_mem_nhdsWithin,
      htail_tend.eventually (gt_mem_nhds (half_pos hη))] with ε (hε : 0 < ε) htail_lt
    rw [Real.dist_eq, sub_zero]
    have hint_ψ := integrableOn_mul_gaussKernel_Ioi hlam hε hψ_meas hψ_poly
    have hint_full : IntegrableOn (fun u ↦ steadyDensityLead rhoStar lam uStar ε u * ψ u)
        (Ioi (0 : ℝ)) :=
      IntegrableOn.congr_fun (hint_ψ.const_mul (steadyNormLead rhoStar lam ε))
        (fun u _ ↦ by rw [steadyDensityLead_apply]; ring) measurableSet_Ioi
    have hsplit : (∫ u in Ioi (0 : ℝ), steadyDensityLead rhoStar lam uStar ε u * ψ u) =
        (∫ u in B, steadyDensityLead rhoStar lam uStar ε u * ψ u) +
          ∫ u in E, steadyDensityLead rhoStar lam uStar ε u * ψ u := by
      rw [← setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioi.diff hB_meas)
        (hint_full.mono_set hB_sub) (hint_full.mono_set sdiff_subset), union_sdiff_cancel hB_sub]
    have hB_bound : |∫ u in B, steadyDensityLead rhoStar lam uStar ε u * ψ u| ≤ η / 2 := by
      rw [← Real.norm_eq_abs]
      have hmaj := integrable_abs_sub_pow_gaussKernel hlam hε uStar 0
      have hpt_B : ∀ u ∈ B, ‖steadyDensityLead rhoStar lam uStar ε u * ψ u‖ ≤
          (|rhoStar| * Real.sqrt (lam / (2 * Real.pi * ε)) * (η / (2 * R0))) *
            (|u - uStar| ^ 0 * gaussKernel lam uStar ε u) := fun u hu ↦ by
        have hlt_δ₀ : dist u uStar < δ₀ := by
          rw [Real.dist_eq]; exact lt_of_lt_of_le hu (min_le_left _ _)
        have hψ_lt : |ψ u| ≤ η / (2 * R0) := by
          have hd := hδ₀_ball hlt_δ₀
          change |ψ u - ψ uStar| < η / (2 * R0) at hd
          rw [show ψ uStar = 0 from sub_self _, sub_zero] at hd
          exact hd.le
        rw [Real.norm_eq_abs, steadyDensityLead_apply, steadyNormLead_apply, abs_mul, abs_mul,
          abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (gaussKernel_pos _ _ _ _),
          pow_zero, one_mul]
        calc
          |rhoStar| * Real.sqrt (lam / (2 * Real.pi * ε)) * gaussKernel lam uStar ε u * |ψ u| ≤
              |rhoStar| * Real.sqrt (lam / (2 * Real.pi * ε)) * gaussKernel lam uStar ε u *
                (η / (2 * R0)) :=
            mul_le_mul_of_nonneg_left hψ_lt
              (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
                (gaussKernel_pos _ _ _ _).le)
          _ = |rhoStar| * Real.sqrt (lam / (2 * Real.pi * ε)) * (η / (2 * R0)) *
                gaussKernel lam uStar ε u := by ring
      have h1 := (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on (hint_full.mono_set hB_sub).norm
          (hmaj.const_mul _).integrableOn hB_meas hpt_B)
      have h2 := h1.trans (setIntegral_le_integral (hmaj.const_mul _)
        (Eventually.of_forall fun _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (by positivity))
            (mul_nonneg (by positivity) (gaussKernel_pos _ _ _ _).le)))
      rw [integral_const_mul, show (∫ u : ℝ, |u - uStar| ^ 0 * gaussKernel lam uStar ε u) =
        Real.sqrt (2 * Real.pi * ε / lam) by
          simpa [pow_zero] using integral_gaussKernel hlam hε uStar] at h2
      have hcancel : Real.sqrt (lam / (2 * Real.pi * ε)) * Real.sqrt (2 * Real.pi * ε / lam) =
          1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have hq : lam / (2 * Real.pi * ε) * (2 * Real.pi * ε / lam) = 1 := by
          field_simp [hlam.ne', hε.ne', Real.pi_pos.ne']
        rw [hq, Real.sqrt_one]
      have h3 : |rhoStar| * Real.sqrt (lam / (2 * Real.pi * ε)) * (η / (2 * R0)) *
          Real.sqrt (2 * Real.pi * ε / lam) = |rhoStar| * (η / (2 * R0)) := by
        calc
          |rhoStar| * Real.sqrt (lam / (2 * Real.pi * ε)) * (η / (2 * R0)) *
              Real.sqrt (2 * Real.pi * ε / lam) =
            |rhoStar| * (η / (2 * R0)) *
              (Real.sqrt (lam / (2 * Real.pi * ε)) * Real.sqrt (2 * Real.pi * ε / lam)) := by ring
          _ = |rhoStar| * (η / (2 * R0)) := by rw [hcancel, mul_one]
      rw [h3] at h2
      refine h2.trans ?_
      have hR : |rhoStar| ≤ R0 := by dsimp only [R0]; linarith
      calc
        |rhoStar| * (η / (2 * R0)) ≤ R0 * (η / (2 * R0)) :=
          mul_le_mul_of_nonneg_right hR (by positivity)
        _ = η / 2 := by field_simp [hR0_pos.ne']
    have hE_bound : |∫ u in E, steadyDensityLead rhoStar lam uStar ε u * ψ u| < η / 2 := by
      rw [← Real.norm_eq_abs]
      have hψS_int : IntegrableOn (fun u ↦ |ψS u| * gaussKernel lam uStar ε u) S := by
        have hdom : IntegrableOn (fun u ↦ Cp * (|u - uStar| ^ 0 * gaussKernel lam uStar ε u +
            |u - uStar| ^ Np * gaussKernel lam uStar ε u)) S :=
          (((integrable_abs_sub_pow_gaussKernel hlam hε uStar 0).add
            (integrable_abs_sub_pow_gaussKernel hlam hε uStar Np)).const_mul Cp).integrableOn
        refine Integrable.mono' hdom
          (hψS_meas.norm.mul (continuous_gaussKernel lam uStar ε).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem hS_meas] with u hu
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (abs_nonneg _) (gaussKernel_pos _ _ _ _).le), pow_zero]
        nlinarith [hψS_bound u hu, gaussKernel_pos lam uStar ε u]
      have hN_abs : |steadyNormLead rhoStar lam ε| =
          |rhoStar| * Real.sqrt (lam / (2 * Real.pi)) * ε ^ (-(1 / 2 : ℝ)) := by
        rw [steadyNormLead_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          show lam / (2 * Real.pi * ε) = (lam / (2 * Real.pi)) / ε by ring,
          Real.sqrt_div (by positivity), div_eq_mul_inv, Real.sqrt_eq_rpow ε,
          ← rpow_neg hε.le, mul_assoc]
      have h1 := norm_integral_le_integral_norm
        (fun u ↦ steadyDensityLead rhoStar lam uStar ε u * ψ u) (μ := volume.restrict E)
      have h2 : (∫ u in E, ‖steadyDensityLead rhoStar lam uStar ε u * ψ u‖) =
          |steadyNormLead rhoStar lam ε| * ∫ u in E, |ψS u| * gaussKernel lam uStar ε u := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_Ioi.diff hB_meas) fun u hu ↦ ?_
        dsimp only [ψS]
        rw [steadyDensityLead_apply, indicator_of_mem (hE_sub_S hu), indicator_of_mem hu.1,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gaussKernel_pos _ _ _ _)]
        ring
      have h3 : |steadyNormLead rhoStar lam ε| * (∫ u in E, |ψS u| * gaussKernel lam uStar ε u) ≤
          |rhoStar| * Real.sqrt (lam / (2 * Real.pi)) *
            (ε ^ (-(1 / 2 : ℝ)) * ∫ u in S, |ψS u| * gaussKernel lam uStar ε u) := by
        rw [hN_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hψS_int
              (Eventually.of_forall fun _ ↦
                mul_nonneg (abs_nonneg _) (gaussKernel_pos _ _ _ _).le)
              hE_sub_S.eventuallySubset)
            (rpow_nonneg hε.le _))
          (by positivity)
      exact (h1.trans_eq h2 |>.trans h3).trans_lt htail_lt
    rw [hsplit]
    linarith [abs_add_le (∫ u in B, steadyDensityLead rhoStar lam uStar ε u * ψ u)
      (∫ u in E, steadyDensityLead rhoStar lam uStar ε u * ψ u)]
  have hsum := (hosc_term.add hconst_term).add_const (rhoStar * ϕ uStar)
  rw [add_zero, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hi_ϕ := integrableOn_mul_gaussKernel_Ioi hlam hε hϕ_cont.aestronglyMeasurable hϕ_poly
  have hi_1 := integrableOn_mul_gaussKernel_Ioi hlam hε aestronglyMeasurable_const
    (IsPolyBoundedOnIoi.const 1 uStar)
  have hi_lead_ϕ : IntegrableOn (fun u ↦ steadyDensityLead rhoStar lam uStar ε u * ϕ u)
      (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun (hi_ϕ.const_mul (steadyNormLead rhoStar lam ε))
      (fun u _ ↦ by rw [steadyDensityLead_apply]; ring) measurableSet_Ioi
  have hi_lead_1 : IntegrableOn (steadyDensityLead rhoStar lam uStar ε) (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun (hi_1.const_mul (steadyNormLead rhoStar lam ε))
      (fun u _ ↦ by rw [steadyDensityLead_apply]; ring) measurableSet_Ioi
  have hdiff_int :
      (∫ u in Ioi (0 : ℝ), steadyDensityLead rhoStar lam uStar ε u * (ϕ u - ϕ uStar)) =
        (∫ u in Ioi (0 : ℝ), steadyDensityLead rhoStar lam uStar ε u * ϕ u) -
          ϕ uStar * ∫ u in Ioi (0 : ℝ), steadyDensityLead rhoStar lam uStar ε u := by
    rw [show (fun u ↦ steadyDensityLead rhoStar lam uStar ε u * (ϕ u - ϕ uStar)) =
        fun u ↦ steadyDensityLead rhoStar lam uStar ε u * ϕ u -
          ϕ uStar * steadyDensityLead rhoStar lam uStar ε u from funext fun _ ↦ by ring,
      integral_sub hi_lead_ϕ (hi_lead_1.const_mul _), integral_const_mul]
  rw [hdiff_int]; ring

private lemma isExpSmall_integral_exactNormFactor_sub_lead_mul (rhoStar : ℝ) {lam uStar : ℝ}
    {ϕ : ℝ → ℝ} (hlam : 0 < lam) (huStar : 0 < uStar)
    (hϕ_meas : AEStronglyMeasurable ϕ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ_poly : IsPolyBoundedOnIoi ϕ uStar) :
    IsExpSmall (fun ε ↦
      (∫ u in Ioi (0 : ℝ),
        steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u * ϕ u) -
      ∫ u in Ioi (0 : ℝ), steadyDensityLead rhoStar lam uStar ε u * ϕ u) := by
  rcases (isPolyBoundedOnIoi_iff ..).mp hϕ_poly with ⟨Cp, hCp_nn, Np, hNp_bound⟩
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_integral_abs_sub_pow_gaussKernel hlam 0
  obtain ⟨Mₙ, hMₙ_pos, hMₙ⟩ := exists_integral_abs_sub_pow_gaussKernel hlam Np
  have hd_abs : IsExpSmall (fun ε ↦ |exactNormFactor rhoStar lam uStar ε -
      steadyNormLead rhoStar lam ε|) :=
    (isExpSmall_exactNormFactor_sub_steadyNormLead rhoStar hlam huStar).of_abs_le
      (Eventually.of_forall fun _ ↦ by rw [abs_abs])
  have hexp_dom :=
    ((hd_abs.mul_rpow ((((0 : ℕ) : ℝ) + 1) / 2)).const_mul (Cp * M₀)).add
      ((hd_abs.mul_rpow (((Np : ℝ) + 1) / 2)).const_mul (Cp * Mₙ))
  refine hexp_dom.of_abs_le ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hi_ϕ := integrableOn_mul_gaussKernel_Ioi hlam hε hϕ_meas hϕ_poly
  have hdiff_eq :
      (∫ u in Ioi (0 : ℝ),
        steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u * ϕ u) -
      (∫ u in Ioi (0 : ℝ), steadyDensityLead rhoStar lam uStar ε u * ϕ u) =
      (exactNormFactor rhoStar lam uStar ε - steadyNormLead rhoStar lam ε) *
        ∫ u in Ioi (0 : ℝ), ϕ u * gaussKernel lam uStar ε u := by
    rw [show (fun u ↦ steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u * ϕ u) =
        fun u ↦ exactNormFactor rhoStar lam uStar ε * (ϕ u * gaussKernel lam uStar ε u) from
      funext fun _ ↦ by rw [steadyDensity_apply]; ring,
      show (fun u ↦ steadyDensityLead rhoStar lam uStar ε u * ϕ u) =
        fun u ↦ steadyNormLead rhoStar lam ε * (ϕ u * gaussKernel lam uStar ε u) from
      funext fun _ ↦ by rw [steadyDensityLead_apply]; ring,
      integral_const_mul, integral_const_mul, ← sub_mul]
  have hmaj0 := integrable_abs_sub_pow_gaussKernel hlam hε uStar 0
  have hmajN := integrable_abs_sub_pow_gaussKernel hlam hε uStar Np
  have hmaj_sum : Integrable
      (fun u : ℝ ↦ Cp * (|u - uStar| ^ 0 * gaussKernel lam uStar ε u +
        |u - uStar| ^ Np * gaussKernel lam uStar ε u)) :=
    (hmaj0.add hmajN).const_mul Cp
  have hI_le : |∫ u in Ioi (0 : ℝ), ϕ u * gaussKernel lam uStar ε u| ≤
      Cp * M₀ * ε ^ ((((0 : ℕ) : ℝ) + 1) / 2) + Cp * Mₙ * ε ^ (((Np : ℝ) + 1) / 2) := by
    rw [← Real.norm_eq_abs]
    calc
      ‖∫ u in Ioi (0 : ℝ), ϕ u * gaussKernel lam uStar ε u‖ ≤
          ∫ u in Ioi (0 : ℝ), Cp * (|u - uStar| ^ 0 * gaussKernel lam uStar ε u +
            |u - uStar| ^ Np * gaussKernel lam uStar ε u) :=
        (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on hi_ϕ.norm
          hmaj_sum.integrableOn measurableSet_Ioi fun u hu ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos _ _ _ _), pow_zero]
            nlinarith [hNp_bound u hu, gaussKernel_pos lam uStar ε u]
      _ ≤ ∫ u : ℝ, Cp * (|u - uStar| ^ 0 * gaussKernel lam uStar ε u +
            |u - uStar| ^ Np * gaussKernel lam uStar ε u) :=
        setIntegral_le_integral hmaj_sum (Eventually.of_forall fun u ↦ by
          have := (gaussKernel_pos lam uStar ε u).le; positivity)
      _ = Cp * M₀ * ε ^ ((((0 : ℕ) : ℝ) + 1) / 2) + Cp * Mₙ * ε ^ (((Np : ℝ) + 1) / 2) := by
        rw [integral_const_mul, integral_add hmaj0 hmajN, hM₀ uStar hε, hMₙ uStar hε]; ring
  let Dε : ℝ := |exactNormFactor rhoStar lam uStar ε - steadyNormLead rhoStar lam ε|
  have hsum_nn : 0 ≤ Cp * M₀ * (ε ^ ((((0 : ℕ) : ℝ) + 1) / 2) * Dε) +
      Cp * Mₙ * (ε ^ (((Np : ℝ) + 1) / 2) * Dε) := by
    have : 0 ≤ Dε := abs_nonneg _; positivity
  rw [hdiff_eq, abs_mul, abs_of_nonneg hsum_nn]
  calc
    Dε * |∫ u in Ioi (0 : ℝ), ϕ u * gaussKernel lam uStar ε u| ≤
        Dε * (Cp * M₀ * ε ^ ((((0 : ℕ) : ℝ) + 1) / 2) +
          Cp * Mₙ * ε ^ (((Np : ℝ) + 1) / 2)) :=
      mul_le_mul_of_nonneg_left hI_le (abs_nonneg _)
    _ = Cp * M₀ * (ε ^ ((((0 : ℕ) : ℝ) + 1) / 2) * Dε) +
          Cp * Mₙ * (ε ^ (((Np : ℝ) + 1) / 2) * Dε) := by ring

/-- Distributional Dirac-delta concentration of the exact normalized Gaussian steady state on
$(0, \infty)$ as $\varepsilon \to 0^+$. -/
theorem tendsto_integral_steadyDensity_exactNormFactor_mul (rhoStar : ℝ) {lam uStar : ℝ}
    {ϕ : ℝ → ℝ} (hlam : 0 < lam) (huStar : 0 < uStar)
    (hϕ_cont : Continuous ϕ) (hϕ_poly : IsPolyBoundedOnIoi ϕ uStar) :
    Tendsto (fun ε ↦ ∫ u in Ioi (0 : ℝ),
        steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u * ϕ u)
      (𝓝[>] 0) (𝓝 (rhoStar * ϕ uStar)) := by
  have herr := (isExpSmall_integral_exactNormFactor_sub_lead_mul rhoStar hlam huStar
    hϕ_cont.aestronglyMeasurable hϕ_poly).tendsto_zero
  have hlead := tendsto_integral_steadyDensityLead_mul rhoStar hlam huStar hϕ_cont hϕ_poly
  have hadd := herr.add hlead
  rw [zero_add] at hadd
  exact hadd.congr (fun _ ↦ sub_add_cancel _ _)

/-- Steady-state autoinducer secretion balance with leading-order normalization:
$\alpha_0 \int_0^\infty u n_0^*(u)\,\mathrm{d}u - \alpha_0 u^* \rho^*$ is exponentially small as
$\varepsilon \to 0^+$ when $\lambda > 0$ and $u^* > 0$. -/
theorem isExpSmall_steadySignalSource_lead_sub (alpha0 rhoStar : ℝ) {lam uStar : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) :
    IsExpSmall (fun ε ↦
      alpha0 * (∫ u in Ioi (0 : ℝ), u * steadyDensityLead rhoStar lam uStar ε u) -
        alpha0 * uStar * rhoStar) := by
  have h1 : IsExpSmall (fun ε ↦
      ∫ u in Ioi (0 : ℝ), (u - uStar) * steadyDensityLead rhoStar lam uStar ε u) := by
    refine (((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 1).mul_rpow
      (-(1 / 2 : ℝ))).const_mul (rhoStar * Real.sqrt (lam / (2 * Real.pi)))).congr ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hN : steadyNormLead rhoStar lam ε =
        rhoStar * Real.sqrt (lam / (2 * Real.pi)) * ε ^ (-(1 / 2 : ℝ)) := by
      rw [steadyNormLead_def, show lam / (2 * Real.pi * ε) = (lam / (2 * Real.pi)) / ε by ring,
        Real.sqrt_div (by positivity), div_eq_mul_inv, Real.sqrt_eq_rpow ε,
        ← rpow_neg hε.le, mul_assoc]
    rw [integral_sub_pow_gaussKernel_of_odd lam uStar ε odd_one, sub_zero,
      show (fun u ↦ (u - uStar) * steadyDensityLead rhoStar lam uStar ε u) =
        fun u ↦ steadyNormLead rhoStar lam ε * ((u - uStar) ^ 1 * gaussKernel lam uStar ε u) from
      funext fun _ ↦ by rw [steadyDensityLead_apply, pow_one]; ring,
      integral_const_mul, hN]
    ring
  have h2 := isExpSmall_integral_steadyDensityLead_sub rhoStar hlam huStar
  refine ((h1.add (h2.const_mul uStar)).const_mul alpha0).congr ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hi_u : IntegrableOn (fun u ↦ u * steadyDensityLead rhoStar lam uStar ε u) (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun
      ((integrableOn_mul_gaussKernel_Ioi hlam hε continuous_id.aestronglyMeasurable
        (IsPolyBoundedOnIoi.id uStar)).const_mul (steadyNormLead rhoStar lam ε))
      (fun u _ ↦ by change steadyNormLead rhoStar lam ε * (u * gaussKernel lam uStar ε u) =
        u * steadyDensityLead rhoStar lam uStar ε u; rw [steadyDensityLead_apply]; ring)
      measurableSet_Ioi
  have hi_1 : IntegrableOn (steadyDensityLead rhoStar lam uStar ε) (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun
      ((integrableOn_mul_gaussKernel_Ioi hlam hε aestronglyMeasurable_const
        (IsPolyBoundedOnIoi.const 1 uStar)).const_mul (steadyNormLead rhoStar lam ε))
      (fun u _ ↦ by rw [steadyDensityLead_apply]; ring) measurableSet_Ioi
  have hsub_int : (∫ u in Ioi (0 : ℝ), (u - uStar) * steadyDensityLead rhoStar lam uStar ε u) =
      (∫ u in Ioi (0 : ℝ), u * steadyDensityLead rhoStar lam uStar ε u) -
        uStar * ∫ u in Ioi (0 : ℝ), steadyDensityLead rhoStar lam uStar ε u := by
    rw [show (fun u ↦ (u - uStar) * steadyDensityLead rhoStar lam uStar ε u) =
        fun u ↦ u * steadyDensityLead rhoStar lam uStar ε u -
          uStar * steadyDensityLead rhoStar lam uStar ε u from funext fun _ ↦ by ring,
      integral_sub hi_u (hi_1.const_mul _), integral_const_mul]
  rw [hsub_int]; ring

/-- Steady-state autoinducer secretion balance with exact normalization:
$\alpha_0 \int_0^\infty u n_{\mathrm{exact}}^*(u)\,\mathrm{d}u - \alpha_0 u^* \rho^*$ is
exponentially small as $\varepsilon \to 0^+$ when $\lambda > 0$ and $u^* > 0$. -/
theorem isExpSmall_steadySignalSource_exactNormFactor_sub (alpha0 rhoStar : ℝ) {lam uStar : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) :
    IsExpSmall (fun ε ↦
      alpha0 * (∫ u in Ioi (0 : ℝ),
        u * steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u) -
        alpha0 * uStar * rhoStar) := by
  have herr := (isExpSmall_integral_exactNormFactor_sub_lead_mul rhoStar hlam huStar
    (ϕ := fun u ↦ u) continuous_id.aestronglyMeasurable (IsPolyBoundedOnIoi.id uStar)).const_mul
    alpha0
  have hlead := isExpSmall_steadySignalSource_lead_sub alpha0 rhoStar hlam huStar
  refine (herr.add hlead).congr ?_
  filter_upwards with ε
  have hc1 : (∫ u in Ioi (0 : ℝ),
      steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u * u) =
      ∫ u in Ioi (0 : ℝ),
        u * steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  have hc2 : (∫ u in Ioi (0 : ℝ), steadyDensityLead rhoStar lam uStar ε u * u) =
      ∫ u in Ioi (0 : ℝ), u * steadyDensityLead rhoStar lam uStar ε u :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  change alpha0 * ((∫ u in Ioi (0 : ℝ),
        steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u * u) -
      ∫ u in Ioi (0 : ℝ), steadyDensityLead rhoStar lam uStar ε u * u) +
    (alpha0 * (∫ u in Ioi (0 : ℝ), u * steadyDensityLead rhoStar lam uStar ε u) -
      alpha0 * uStar * rhoStar) =
    alpha0 * (∫ u in Ioi (0 : ℝ),
      u * steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u) -
      alpha0 * uStar * rhoStar
  rw [hc1, hc2]; ring

/-- Equivalence of the coupled steady-state algebraic system
$g(c^*) - \lambda u^* = 0$ and $\beta c^* = \alpha_0 u^* \rho^*$ with the eliminated scalar fixed
point $u^* = g(c^*) / \lambda$ and $g(c^*) = (\lambda \beta / (\alpha_0 \rho^*)) c^*$. -/
theorem steadyState_algebraic_iff {g : ℝ → ℝ} {lam beta alpha0 rhoStar uStar cStar : ℝ}
    (hlam : lam ≠ 0) (halpha0 : alpha0 ≠ 0) (hrhoStar : rhoStar ≠ 0) :
    (g cStar - lam * uStar = 0 ∧ beta * cStar = alpha0 * uStar * rhoStar) ↔
      (uStar = g cStar / lam ∧ g cStar = (lam * beta / (alpha0 * rhoStar)) * cStar) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hu : uStar = g cStar / lam := by rw [eq_div_iff hlam]; linarith
    refine ⟨hu, ?_⟩
    rw [hu] at h2
    field_simp [hlam, halpha0, hrhoStar] at h2 ⊢
    linarith
  · rintro ⟨hu, hg⟩
    exact ⟨by rw [hu, mul_div_cancel₀ _ hlam, sub_self],
      by rw [hu, hg]; field_simp [hlam, halpha0, hrhoStar]⟩

private lemma exists_pos_steadyState_aux {g : ℝ → ℝ} {lam beta alpha0 rhoStar : ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg0 : 0 < g 0) (hg_bdd : ∃ M, ∀ c ≥ 0, g c ≤ M)
    (hlam : 0 < lam) (hbeta : 0 < beta) (halpha0 : 0 < alpha0) (hrhoStar : 0 < rhoStar) :
    ∃ cStar > 0, ∃ uStar > 0,
      uStar = g cStar / lam ∧ g cStar = (lam * beta / (alpha0 * rhoStar)) * cStar := by
  rcases hg_bdd with ⟨M, hM⟩
  let κ : ℝ := lam * beta / (alpha0 * rhoStar)
  have hκ_pos : 0 < κ := by positivity
  let M' : ℝ := max M 0 + 1
  let C : ℝ := M' / κ
  have hC_pos : 0 < C := div_pos (by positivity) hκ_pos
  let H : ℝ → ℝ := fun c ↦ g c - κ * c
  have hH_cont : ContinuousOn H (Icc 0 C) :=
    (hg_cont.mono Icc_subset_Ici_self).sub (continuous_const.mul continuous_id).continuousOn
  have hH0 : 0 < H 0 := by simp [H, hg0]
  have hHC : H C < 0 := by
    have hMC : g C ≤ M := hM C hC_pos.le
    have hMM' : M < M' := by dsimp only [M']; linarith [le_max_left M 0]
    have hκC : κ * C = M' := mul_div_cancel₀ M' hκ_pos.ne'
    dsimp only [H]; linarith
  obtain ⟨cStar, hc_mem, hc_eq⟩ := intermediate_value_Icc' hC_pos.le hH_cont ⟨hHC.le, hH0.le⟩
  have hc_pos : 0 < cStar := by
    rcases eq_or_lt_of_le hc_mem.1 with rfl | hpos
    · linarith
    · exact hpos
  have hgc : g cStar = κ * cStar := sub_eq_zero.mp hc_eq
  have hgc_pos : 0 < g cStar := by rw [hgc]; positivity
  exact ⟨cStar, hc_pos, g cStar / lam, div_pos hgc_pos hlam, rfl, hgc⟩

/-- Existence of a positive spatially homogeneous steady state: for any continuous production
function $g : \mathbb{R} \to \mathbb{R}$ with $g(0) > 0$ that is bounded above on $[0, \infty)$
and positive parameters $\lambda, \beta, \alpha_0, \rho^* > 0$, there exist $c^* > 0$ and
$u^* > 0$ solving $u^* = g(c^*) / \lambda$ and
$g(c^*) = (\lambda \beta / (\alpha_0 \rho^*)) c^*$. -/
theorem exists_pos_steadyState {g : ℝ → ℝ} {lam beta alpha0 rhoStar : ℝ}
    (hg_cont : Continuous g) (hg0 : 0 < g 0) (hg_bdd : ∃ M, ∀ c ≥ 0, g c ≤ M)
    (hlam : 0 < lam) (hbeta : 0 < beta) (halpha0 : 0 < alpha0) (hrhoStar : 0 < rhoStar) :
    ∃ cStar > 0, ∃ uStar > 0,
      uStar = g cStar / lam ∧ g cStar = (lam * beta / (alpha0 * rhoStar)) * cStar :=
  exists_pos_steadyState_aux hg_cont.continuousOn hg0 hg_bdd hlam hbeta halpha0 hrhoStar

/-- Existence of a positive spatially homogeneous steady state for production functions continuous
on $[0, \infty)$: for any $g : \mathbb{R} \to \mathbb{R}$ continuous on $[0, \infty)$ with
$g(0) > 0$ that is bounded above on $[0, \infty)$ and positive parameters
$\lambda, \beta, \alpha_0, \rho^* > 0$, there exist $c^* > 0$ and $u^* > 0$ solving
$u^* = g(c^*) / \lambda$ and $g(c^*) = (\lambda \beta / (\alpha_0 \rho^*)) c^*$. -/
theorem exists_pos_steadyState_on_Ici {g : ℝ → ℝ} {lam beta alpha0 rhoStar : ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg0 : 0 < g 0) (hg_bdd : ∃ M, ∀ c ≥ 0, g c ≤ M)
    (hlam : 0 < lam) (hbeta : 0 < beta) (halpha0 : 0 < alpha0) (hrhoStar : 0 < rhoStar) :
    ∃ cStar > 0, ∃ uStar > 0,
      uStar = g cStar / lam ∧ g cStar = (lam * beta / (alpha0 * rhoStar)) * cStar :=
  exists_pos_steadyState_aux hg_cont hg0 hg_bdd hlam hbeta halpha0 hrhoStar

end Papers.arxiv_2510_20781

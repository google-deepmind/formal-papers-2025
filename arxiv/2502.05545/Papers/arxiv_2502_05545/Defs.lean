module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, María Fernanda Natale,
   José Abel Semitiel, Domingo Alberto Tarzia, "Relationship among solutions for three-phase
   change problems with Robin, Dirichlet, and Neumann boundary conditions", arXiv:2502.05545,
   https://arxiv.org/abs/2502.05545. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Three-Phase Stefan Problems: Physical Parameters, PDE Formulation, and Core Functions

This module establishes the foundational mathematical definitions and auxiliary calculus lemmas for
the one-dimensional three-phase melting Stefan problem on the semi-infinite domain $x \ge 0$ with
convective (Robin), Dirichlet, or Neumann boundary conditions at the fixed face $x = 0$.

## Main declarations

- `Papers.arxiv_2502_05545.StefanParams` and
  `Papers.arxiv_2502_05545.IsThreePhaseParams`: thermophysical parameters
  $(k_i, c_i, \rho, \ell_i, B, C, D)$, derived thermal diffusivities $\alpha_i$, volumetric latent
  heats $\delta_i$, and Stefan numbers $\mathrm{Ste}_1, \mathrm{Ste}_2$.
- `Papers.arxiv_2502_05545.IsThreePhaseStefanBase`,
  `Papers.arxiv_2502_05545.HasConvectiveBC`, `Papers.arxiv_2502_05545.HasDirichletBC`,
  `Papers.arxiv_2502_05545.HasNeumannBC`, `Papers.arxiv_2502_05545.IsSimilarityAnsatz`,
  `Papers.arxiv_2502_05545.piecewiseTemp`, `Papers.arxiv_2502_05545.SolutionsCoincideOn`:
  genuine classical PDE formulation of the three-phase melting Stefan problem, fixed-face boundary
  conditions, similarity-type solution form, and solution coincidence.
- `Papers.arxiv_2502_05545.phi`, `Papers.arxiv_2502_05545.Hfun`,
  `Papers.arxiv_2502_05545.Qfun`, `Papers.arxiv_2502_05545.z0`: transcendental helper
  functions $\varphi, H, Q$ and the unique positive root $z_0 = H^{-1}(0)$.
- `Papers.arxiv_2502_05545.h2`, `Papers.arxiv_2502_05545.h1`,
  `Papers.arxiv_2502_05545.q2`, `Papers.arxiv_2502_05545.q1`: threshold heat transfer and flux
  constants with strict inequalities $h_1 < h_2$ and $q_1 < q_2$.
- `Papers.arxiv_2502_05545.hasDerivAt_erf_similarity`,
  `Papers.arxiv_2502_05545.contDiff_erf_similarity`,
  `Papers.arxiv_2502_05545.heatEq_erf_similarity`: heat equation verification for similarity
  profiles $A + B\,\mathrm{erf}(x / (2\sqrt{\alpha t}))$.

## Source correspondence

`BoNaSeTa-SubmittedToArXiv-8Feb25.tex` (`arXiv:2502.05545v1`), Section 2:
- Eqs. (2.1)–(2.15): `StefanParams`, `IsThreePhaseParams`, `IsThreePhaseStefanBase`,
  `HasConvectiveBC`, `HasDirichletBC`, `HasNeumannBC`, `piecewiseTemp`.
- Eqs. (2.16)–(2.20): `IsSimilarityAnsatz`.
- Eqs. (2.27)–(2.30), (2.33), (2.39): `Hfun`, `phi`, `z0`, `Qfun`, `h2`.
- Remarks 2.2 and 2.7, Eq. (2.49): `h1`, `h1_lt_h2`, `q2`, `q1`, `q1_lt_q2`.

## Formalization Notes

See `README.md#formalization-notes`. In particular, the unnumbered intermediate formula for
$H(0)$ in §2.1 (`BoNaSeTa-SubmittedToArXiv-8Feb25.tex:296`) contains a denominator typo
($\mathrm{Ste}_2$ instead of $\mathrm{Ste}_1$, proved false when $\mathrm{Ste}_1 \ne \mathrm{Ste}_2$
in `Hfun_zero_ne_typo` alongside the exact identity `Hfun_zero`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Real
open scoped Topology ContDiff

namespace Papers.arxiv_2502_05545

open TauCeti.Real

/-! ### Physical parameters and derived thermophysical constants -/

/-- Thermophysical parameters for the one-dimensional three-phase melting Stefan problem. -/
@[ext]
structure StefanParams where
  /-- Thermal conductivity of phase 1 (`k₁`). -/
  k1 : ℝ
  /-- Thermal conductivity of phase 2 (`k₂`). -/
  k2 : ℝ
  /-- Thermal conductivity of phase 3 (`k₃`). -/
  k3 : ℝ
  /-- Specific heat of phase 1 (`c₁`). -/
  c1 : ℝ
  /-- Specific heat of phase 2 (`c₂`). -/
  c2 : ℝ
  /-- Specific heat of phase 3 (`c₃`). -/
  c3 : ℝ
  /-- Common mass density (`ρ`). -/
  rho : ℝ
  /-- Latent heat per unit mass for the phase 1 to 2 transition (`ℓ₁`). -/
  l1 : ℝ
  /-- Latent heat per unit mass for the phase 2 to 3 transition (`ℓ₂`). -/
  l2 : ℝ
  /-- Phase change temperature between phases 2 and 3 (`B`). -/
  B : ℝ
  /-- Phase change temperature between phases 1 and 2 (`C`). -/
  C : ℝ
  /-- Initial and far-field temperature of phase 1 (`D`). -/
  D : ℝ

namespace StefanParams

/-- Thermal diffusivity of phase 1: $\alpha_1 = k_1 / (\rho c_1)$. -/
def alpha1 (p : StefanParams) : ℝ := p.k1 / (p.rho * p.c1)

/-- Thermal diffusivity of phase 2: $\alpha_2 = k_2 / (\rho c_2)$. -/
def alpha2 (p : StefanParams) : ℝ := p.k2 / (p.rho * p.c2)

/-- Thermal diffusivity of phase 3: $\alpha_3 = k_3 / (\rho c_3)$. -/
def alpha3 (p : StefanParams) : ℝ := p.k3 / (p.rho * p.c3)

/-- Volumetric latent heat for the phase 1 to 2 transition: $\delta_1 = \rho \ell_1$. -/
def delta1 (p : StefanParams) : ℝ := p.rho * p.l1

/-- Volumetric latent heat for the phase 2 to 3 transition: $\delta_2 = \rho \ell_2$. -/
def delta2 (p : StefanParams) : ℝ := p.rho * p.l2

/-- First Stefan number: $\mathrm{Ste}_1 = c_1 (C - D) / \ell_1$. -/
def ste1 (p : StefanParams) : ℝ := p.c1 * (p.C - p.D) / p.l1

/-- Second Stefan number: $\mathrm{Ste}_2 = c_2 (B - C) / \ell_2$. -/
def ste2 (p : StefanParams) : ℝ := p.c2 * (p.B - p.C) / p.l2

theorem alpha1_def (p : StefanParams) : p.alpha1 = p.k1 / (p.rho * p.c1) := by rfl
theorem alpha2_def (p : StefanParams) : p.alpha2 = p.k2 / (p.rho * p.c2) := by rfl
theorem alpha3_def (p : StefanParams) : p.alpha3 = p.k3 / (p.rho * p.c3) := by rfl
theorem delta1_def (p : StefanParams) : p.delta1 = p.rho * p.l1 := by rfl
theorem delta2_def (p : StefanParams) : p.delta2 = p.rho * p.l2 := by rfl
theorem ste1_def (p : StefanParams) : p.ste1 = p.c1 * (p.C - p.D) / p.l1 := by rfl
theorem ste2_def (p : StefanParams) : p.ste2 = p.c2 * (p.B - p.C) / p.l2 := by rfl

end StefanParams

/-- Standing physical assumptions for the three-phase melting Stefan problem: positivity of all
thermophysical constants ($k_i, c_i, \rho, \ell_i > 0$), temperature ordering $D < C < B$, and the
diffusivity condition $\alpha_3 \le \alpha_2$ (which generalizes $\alpha_2 > \alpha_3$). -/
def IsThreePhaseParams (p : StefanParams) : Prop :=
  0 < p.k1 ∧ 0 < p.k2 ∧ 0 < p.k3 ∧
  0 < p.c1 ∧ 0 < p.c2 ∧ 0 < p.c3 ∧
  0 < p.rho ∧ 0 < p.l1 ∧ 0 < p.l2 ∧
  p.D < p.C ∧ p.C < p.B ∧ p.alpha3 ≤ p.alpha2

theorem isThreePhaseParams_def (p : StefanParams) :
    IsThreePhaseParams p ↔
      0 < p.k1 ∧ 0 < p.k2 ∧ 0 < p.k3 ∧
      0 < p.c1 ∧ 0 < p.c2 ∧ 0 < p.c3 ∧
      0 < p.rho ∧ 0 < p.l1 ∧ 0 < p.l2 ∧
      p.D < p.C ∧ p.C < p.B ∧ p.alpha3 ≤ p.alpha2 := by rfl

theorem isThreePhaseParams_iff {p : StefanParams} :
    IsThreePhaseParams p ↔
      0 < p.k1 ∧ 0 < p.k2 ∧ 0 < p.k3 ∧
      0 < p.c1 ∧ 0 < p.c2 ∧ 0 < p.c3 ∧
      0 < p.rho ∧ 0 < p.l1 ∧ 0 < p.l2 ∧
      p.D < p.C ∧ p.C < p.B ∧ p.alpha3 ≤ p.alpha2 := by rfl

namespace IsThreePhaseParams

variable {p : StefanParams} (hp : IsThreePhaseParams p)

include hp

theorem k1_pos : 0 < p.k1 := hp.1
theorem k2_pos : 0 < p.k2 := hp.2.1
theorem k3_pos : 0 < p.k3 := hp.2.2.1
theorem c1_pos : 0 < p.c1 := hp.2.2.2.1
theorem c2_pos : 0 < p.c2 := hp.2.2.2.2.1
theorem c3_pos : 0 < p.c3 := hp.2.2.2.2.2.1
theorem rho_pos : 0 < p.rho := hp.2.2.2.2.2.2.1
theorem l1_pos : 0 < p.l1 := hp.2.2.2.2.2.2.2.1
theorem l2_pos : 0 < p.l2 := hp.2.2.2.2.2.2.2.2.1
theorem D_lt_C : p.D < p.C := hp.2.2.2.2.2.2.2.2.2.1
theorem C_lt_B : p.C < p.B := hp.2.2.2.2.2.2.2.2.2.2.1
theorem alpha3_le_alpha2 : p.alpha3 ≤ p.alpha2 := hp.2.2.2.2.2.2.2.2.2.2.2
theorem D_lt_B : p.D < p.B := hp.D_lt_C.trans hp.C_lt_B

theorem alpha1_pos : 0 < p.alpha1 :=
  div_pos hp.k1_pos (mul_pos hp.rho_pos hp.c1_pos)

theorem alpha2_pos : 0 < p.alpha2 :=
  div_pos hp.k2_pos (mul_pos hp.rho_pos hp.c2_pos)

theorem alpha3_pos : 0 < p.alpha3 :=
  div_pos hp.k3_pos (mul_pos hp.rho_pos hp.c3_pos)

theorem delta1_pos : 0 < p.delta1 :=
  mul_pos hp.rho_pos hp.l1_pos

theorem delta2_pos : 0 < p.delta2 :=
  mul_pos hp.rho_pos hp.l2_pos

theorem ste1_pos : 0 < p.ste1 :=
  div_pos (mul_pos hp.c1_pos (sub_pos.mpr hp.D_lt_C)) hp.l1_pos

theorem ste2_pos : 0 < p.ste2 :=
  div_pos (mul_pos hp.c2_pos (sub_pos.mpr hp.C_lt_B)) hp.l2_pos

end IsThreePhaseParams

/-! ### Genuine PDE formulation of the three-phase Stefan problem -/

/-- Piecewise composite temperature field $\Phi(x, t)$ defined across the three phases separated by
$y_2(t)$ and $y_1(t)$ (`BoNaSeTa`, Eq. (2.1)). -/
def piecewiseTemp (Φ₃ Φ₂ Φ₁ : ℝ → ℝ → ℝ) (y₂ y₁ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x < y₂ t then Φ₃ x t else if x < y₁ t then Φ₂ x t else Φ₁ x t

theorem piecewiseTemp_def (Φ₃ Φ₂ Φ₁ : ℝ → ℝ → ℝ) (y₂ y₁ : ℝ → ℝ) (x t : ℝ) :
    piecewiseTemp Φ₃ Φ₂ Φ₁ y₂ y₁ x t =
      if x < y₂ t then Φ₃ x t else if x < y₁ t then Φ₂ x t else Φ₁ x t := by rfl

theorem piecewiseTemp_phase3 {Φ₃ Φ₂ Φ₁ : ℝ → ℝ → ℝ} {y₂ y₁ : ℝ → ℝ} {x t : ℝ}
    (hx : x < y₂ t) : piecewiseTemp Φ₃ Φ₂ Φ₁ y₂ y₁ x t = Φ₃ x t := by
  simp [piecewiseTemp, hx]

theorem piecewiseTemp_phase2 {Φ₃ Φ₂ Φ₁ : ℝ → ℝ → ℝ} {y₂ y₁ : ℝ → ℝ} {x t : ℝ}
    (hx₂ : y₂ t < x) (hx₁ : x < y₁ t) : piecewiseTemp Φ₃ Φ₂ Φ₁ y₂ y₁ x t = Φ₂ x t := by
  simp [piecewiseTemp, not_lt.mpr hx₂.le, hx₁]

theorem piecewiseTemp_phase1 {Φ₃ Φ₂ Φ₁ : ℝ → ℝ → ℝ} {y₂ y₁ : ℝ → ℝ} {x t : ℝ}
    (hx₁ : y₁ t < x) (horder : y₂ t < y₁ t) :
    piecewiseTemp Φ₃ Φ₂ Φ₁ y₂ y₁ x t = Φ₁ x t := by
  have h1 : ¬ x < y₂ t := not_lt.mpr (horder.le.trans hx₁.le)
  have h2 : ¬ x < y₁ t := not_lt.mpr hx₁.le
  simp [piecewiseTemp, h1, h2]

/-- Base PDE, interface, initial, far-field, and Stefan conditions (Eqs. (2.2)–(2.9)) for the
three-phase melting Stefan problem on $x \ge 0$, $t > 0$. -/
@[expose]
def IsThreePhaseStefanBase (p : StefanParams) (Φ₃ Φ₂ Φ₁ : ℝ → ℝ → ℝ) (y₂ y₁ : ℝ → ℝ) : Prop :=
  (∀ t > 0, 0 < y₂ t ∧ y₂ t < y₁ t) ∧
  (y₂ 0 = 0 ∧ y₁ 0 = 0) ∧
  (Tendsto y₂ (𝓝[>] 0) (𝓝 0) ∧ Tendsto y₁ (𝓝[>] 0) (𝓝 0)) ∧
  (∀ t > 0, ∀ x ∈ Ioo 0 (y₂ t),
    ContDiffAt ℝ 2 (fun z ↦ Φ₃ z t) x ∧
    HasDerivAt (fun s ↦ Φ₃ x s) (p.alpha3 * deriv^[2] (fun z ↦ Φ₃ z t) x) t) ∧
  (∀ t > 0, ∀ x ∈ Ioo (y₂ t) (y₁ t),
    ContDiffAt ℝ 2 (fun z ↦ Φ₂ z t) x ∧
    HasDerivAt (fun s ↦ Φ₂ x s) (p.alpha2 * deriv^[2] (fun z ↦ Φ₂ z t) x) t) ∧
  (∀ t > 0, ∀ x ∈ Ioi (y₁ t),
    ContDiffAt ℝ 2 (fun z ↦ Φ₁ z t) x ∧
    HasDerivAt (fun s ↦ Φ₁ x s) (p.alpha1 * deriv^[2] (fun z ↦ Φ₁ z t) x) t) ∧
  (∀ t > 0, Φ₃ (y₂ t) t = p.B ∧ Φ₂ (y₂ t) t = p.B) ∧
  (∀ t > 0, Φ₂ (y₁ t) t = p.C ∧ Φ₁ (y₁ t) t = p.C) ∧
  (∀ x > 0, Tendsto (fun t ↦ Φ₁ x t) (𝓝[>] 0) (𝓝 p.D)) ∧
  (∀ t > 0, Tendsto (fun x ↦ Φ₁ x t) atTop (𝓝 p.D)) ∧
  (∀ t > 0, ∃ d₂ d₃ dy₂,
    HasDerivWithinAt (fun z ↦ Φ₂ z t) d₂ (Ici (y₂ t)) (y₂ t) ∧
    HasDerivWithinAt (fun z ↦ Φ₃ z t) d₃ (Iic (y₂ t)) (y₂ t) ∧
    HasDerivAt y₂ dy₂ t ∧
    p.k2 * d₂ - p.k3 * d₃ = p.delta2 * dy₂) ∧
  (∀ t > 0, ∃ d₁ d₂ dy₁,
    HasDerivWithinAt (fun z ↦ Φ₁ z t) d₁ (Ici (y₁ t)) (y₁ t) ∧
    HasDerivWithinAt (fun z ↦ Φ₂ z t) d₂ (Iic (y₁ t)) (y₁ t) ∧
    HasDerivAt y₁ dy₁ t ∧
    p.k1 * d₁ - p.k2 * d₂ = p.delta1 * dy₁)

/-- Convective (Robin) boundary condition at the fixed face $x = 0$ (Eq. (2.13)):
$k_3 \partial_x \Phi_3(0, t) = (h_0 / \sqrt{t}) (\Phi_3(0, t) - A_\infty)$. -/
@[expose]
def HasConvectiveBC (p : StefanParams) (h₀ Ainf : ℝ) (Φ₃ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t > 0, ∃ d₀, HasDerivWithinAt (fun z ↦ Φ₃ z t) d₀ (Ici 0) 0 ∧
    p.k3 * d₀ = (h₀ / Real.sqrt t) * (Φ₃ 0 t - Ainf)

/-- Dirichlet temperature boundary condition at $x = 0$ (Eq. (2.14)): $\Phi_3(0, t) = A$. -/
@[expose]
def HasDirichletBC (A : ℝ) (Φ₃ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t > 0, Φ₃ 0 t = A

/-- Neumann heat-flux boundary condition at $x = 0$ (Eq. (2.15)):
$k_3 \partial_x \Phi_3(0, t) = -q_0 / \sqrt{t}$. -/
@[expose]
def HasNeumannBC (p : StefanParams) (q₀ : ℝ) (Φ₃ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t > 0, ∃ d₀, HasDerivWithinAt (fun z ↦ Φ₃ z t) d₀ (Ici 0) 0 ∧
    p.k3 * d₀ = -(q₀ / Real.sqrt t)

/-- Similarity-type solution ansatz (Eqs. (2.16)–(2.20)): $y_i(t) = 2 \xi_i \sqrt{\alpha_1 t}$
and $\Phi_i(x, t) = A_i + B_i\,\mathrm{erf}(x / (2\sqrt{\alpha_i t}))$ on each phase domain. -/
@[expose]
def IsSimilarityAnsatz (p : StefanParams) (Φ₃ Φ₂ Φ₁ : ℝ → ℝ → ℝ) (y₂ y₁ : ℝ → ℝ) : Prop :=
  ∃ A₃ B₃ A₂ B₂ A₁ B₁ ξ₂ ξ₁ : ℝ,
    0 < ξ₂ ∧ ξ₂ < ξ₁ ∧
    y₂ 0 = 0 ∧ y₁ 0 = 0 ∧
    (∀ t > 0, y₂ t = 2 * ξ₂ * Real.sqrt (p.alpha1 * t)) ∧
    (∀ t > 0, y₁ t = 2 * ξ₁ * Real.sqrt (p.alpha1 * t)) ∧
    (∀ t > 0, ∀ x ∈ Icc 0 (y₂ t),
      Φ₃ x t = A₃ + B₃ * erf (x / (2 * Real.sqrt (p.alpha3 * t)))) ∧
    (∀ t > 0, ∀ x ∈ Icc (y₂ t) (y₁ t),
      Φ₂ x t = A₂ + B₂ * erf (x / (2 * Real.sqrt (p.alpha2 * t)))) ∧
    (∀ t > 0, ∀ x ∈ Ici (y₁ t),
      Φ₁ x t = A₁ + B₁ * erf (x / (2 * Real.sqrt (p.alpha1 * t))))

/-- Two three-phase Stefan solutions coincide on the physical space-time domain: free boundaries
agree for all $t \ge 0$ and phase temperatures agree on every phase interval for all $t > 0$. -/
@[expose]
def SolutionsCoincideOn (Φ₃ Φ₂ Φ₁ : ℝ → ℝ → ℝ) (y₂ y₁ : ℝ → ℝ)
    (Φ₃' Φ₂' Φ₁' : ℝ → ℝ → ℝ) (y₂' y₁' : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, y₂ t = y₂' t ∧ y₁ t = y₁' t) ∧
  (∀ t > 0, ∀ x ∈ Icc 0 (y₂ t), Φ₃ x t = Φ₃' x t) ∧
  (∀ t > 0, ∀ x ∈ Icc (y₂ t) (y₁ t), Φ₂ x t = Φ₂' x t) ∧
  (∀ t > 0, ∀ x ∈ Ici (y₁ t), Φ₁ x t = Φ₁' x t)

theorem solutionsCoincideOn_piecewiseTemp {Φ₃ Φ₂ Φ₁ Φ₃' Φ₂' Φ₁' : ℝ → ℝ → ℝ}
    {y₂ y₁ y₂' y₁' : ℝ → ℝ}
    (hco : SolutionsCoincideOn Φ₃ Φ₂ Φ₁ y₂ y₁ Φ₃' Φ₂' Φ₁' y₂' y₁')
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    piecewiseTemp Φ₃ Φ₂ Φ₁ y₂ y₁ x t = piecewiseTemp Φ₃' Φ₂' Φ₁' y₂' y₁' x t := by
  have hy := hco.1 t ht.le
  rw [piecewiseTemp, piecewiseTemp, ← hy.1, ← hy.2]
  by_cases h1 : x < y₂ t
  · simp [h1, hco.2.1 t ht x ⟨hx, h1.le⟩]
  · have h1le : y₂ t ≤ x := not_lt.mp h1
    by_cases h2 : x < y₁ t
    · simp [h1, h2, hco.2.2.1 t ht x ⟨h1le, h2.le⟩]
    · have h2le : y₁ t ≤ x := not_lt.mp h2
      simp [h1, h2, hco.2.2.2 t ht x h2le]

/-! ### Similarity-profile calculus and the 1D heat equation -/

section HeatCalculus

/-- Spatial derivative of a similarity profile
$x \mapsto A_0 + B_0\,\mathrm{erf}(x/(2\sqrt{\alpha t}))$. -/
theorem hasDerivAt_erf_similarity {α t A₀ B₀ : ℝ} (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun z ↦ A₀ + B₀ * erf (z / (2 * Real.sqrt (α * t))))
      (B₀ / Real.sqrt (Real.pi * α * t) * Real.exp (-(x ^ 2 / (4 * α * t)))) x := by
  have hs : 0 < Real.sqrt (α * t) := Real.sqrt_pos.mpr (mul_pos hα ht)
  have hlin : HasDerivAt (fun z ↦ z / (2 * Real.sqrt (α * t))) (1 / (2 * Real.sqrt (α * t))) x :=
    (hasDerivAt_id x).div_const _
  have herf : HasDerivAt (fun z ↦ erf (z / (2 * Real.sqrt (α * t))))
      ((2 / Real.sqrt Real.pi * Real.exp (-(x / (2 * Real.sqrt (α * t))) ^ 2)) *
        (1 / (2 * Real.sqrt (α * t)))) x :=
    (hasDerivAt_erf _).comp x hlin
  refine ((herf.const_mul B₀).const_add A₀).congr_deriv ?_
  have hsq : (x / (2 * Real.sqrt (α * t))) ^ 2 = x ^ 2 / (4 * α * t) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hα ht).le]; ring
  have hrt : Real.sqrt Real.pi * Real.sqrt (α * t) = Real.sqrt (Real.pi * α * t) := by
    rw [← Real.sqrt_mul Real.pi_pos.le, mul_assoc]
  rw [hsq, ← hrt]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi, hs.ne']

/-- Second spatial derivative of a similarity profile at $x$. -/
theorem hasDerivAt_deriv_erf_similarity {α t A₀ B₀ : ℝ} (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun u ↦ deriv (fun z ↦ A₀ + B₀ * erf (z / (2 * Real.sqrt (α * t)))) u)
      (-B₀ * x / (2 * Real.sqrt Real.pi * (α * t) * Real.sqrt (α * t)) *
        Real.exp (-(x ^ 2 / (4 * α * t)))) x := by
  have hfn : (fun u ↦ deriv (fun z ↦ A₀ + B₀ * erf (z / (2 * Real.sqrt (α * t)))) u) =
      fun u ↦ B₀ / Real.sqrt (Real.pi * α * t) * Real.exp (-(u ^ 2 / (4 * α * t))) :=
    funext fun u ↦ (hasDerivAt_erf_similarity hα ht u).deriv
  rw [hfn]
  have hexp : HasDerivAt (fun u ↦ Real.exp (-(u ^ 2 / (4 * α * t))))
      (Real.exp (-(x ^ 2 / (4 * α * t))) * (-(2 * x / (4 * α * t)))) x := by
    refine (((hasDerivAt_pow 2 x).div_const (4 * α * t)).neg.exp).congr_deriv ?_
    dsimp
    ring
  refine (hexp.const_mul (B₀ / Real.sqrt (Real.pi * α * t))).congr_deriv ?_
  have hrt : Real.sqrt (Real.pi * α * t) = Real.sqrt Real.pi * Real.sqrt (α * t) := by
    rw [mul_assoc, Real.sqrt_mul Real.pi_pos.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs : Real.sqrt (α * t) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hα ht)).ne'
  rw [hrt]
  field_simp [hpi, hs, hα.ne', ht.ne']
  norm_num

/-- Spatial smoothness (`ContDiff ℝ 2`) of any similarity profile for fixed $t > 0$. -/
theorem contDiff_erf_similarity (α t A₀ B₀ : ℝ) :
    ContDiff ℝ 2 (fun z ↦ A₀ + B₀ * erf (z / (2 * Real.sqrt (α * t)))) := by
  have herf : ContDiff ℝ 2 erf := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨differentiable_erf, by simp, ?_⟩
    rw [deriv_erf]
    exact contDiff_const.mul (((contDiff_id.pow 2).neg).exp)
  exact contDiff_const.add (contDiff_const.mul (herf.comp (contDiff_id.div_const _)))

/-- Every similarity profile $A_0 + B_0\,\mathrm{erf}(x/(2\sqrt{\alpha t}))$ satisfies the 1D
heat equation $\partial_t u = \alpha \partial_{xx} u$ for all $t > 0$ and $x \in \mathbb{R}$. -/
theorem heatEq_erf_similarity {α t A₀ B₀ : ℝ} (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ A₀ + B₀ * erf (x / (2 * Real.sqrt (α * s))))
      (α * deriv^[2] (fun z ↦ A₀ + B₀ * erf (z / (2 * Real.sqrt (α * t)))) x) t := by
  have hs : 0 < Real.sqrt (α * t) := Real.sqrt_pos.mpr (mul_pos hα ht)
  have hd2 : deriv^[2] (fun z ↦ A₀ + B₀ * erf (z / (2 * Real.sqrt (α * t)))) x =
      -B₀ * x / (2 * Real.sqrt Real.pi * (α * t) * Real.sqrt (α * t)) *
        Real.exp (-(x ^ 2 / (4 * α * t))) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact (hasDerivAt_deriv_erf_similarity hα ht x).deriv
  rw [hd2]
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (α * s)) (α / (2 * Real.sqrt (α * t))) t := by
    have hmul : HasDerivAt (fun s ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
    refine (hmul.sqrt (mul_pos hα ht).ne').congr_deriv ?_
    ring
  have harg : HasDerivAt (fun s ↦ x / (2 * Real.sqrt (α * s)))
      (-x * (α / (2 * Real.sqrt (α * t))) / (2 * (α * t))) t := by
    have h2 : HasDerivAt (fun s ↦ 2 * Real.sqrt (α * s))
        (2 * (α / (2 * Real.sqrt (α * t)))) t := hsqrt.const_mul 2
    have hinv := (h2.inv (by positivity)).const_mul x
    have hfun : (fun y ↦ x * (fun s ↦ 2 * Real.sqrt (α * s))⁻¹ y) =
        fun s ↦ x / (2 * Real.sqrt (α * s)) := by ext s; simp [div_eq_mul_inv]
    rw [hfun] at hinv
    refine hinv.congr_deriv ?_
    have h2sq : (2 * Real.sqrt (α * t)) ^ 2 = 4 * (α * t) := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hα ht).le]; ring
    rw [h2sq]; ring
  have herf : HasDerivAt (fun s ↦ erf (x / (2 * Real.sqrt (α * s))))
      ((2 / Real.sqrt Real.pi * Real.exp (-(x / (2 * Real.sqrt (α * t))) ^ 2)) *
        (-x * (α / (2 * Real.sqrt (α * t))) / (2 * (α * t)))) t :=
    (hasDerivAt_erf _).comp t harg
  refine ((herf.const_mul B₀).const_add A₀).congr_deriv ?_
  have hsq : (x / (2 * Real.sqrt (α * t))) ^ 2 = x ^ 2 / (4 * α * t) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hα ht).le]; ring
  rw [hsq]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi, hs.ne', hα.ne', ht.ne']

/-- Initial temperature limit $\lim_{t \to 0^+} (A_0 + B_0\,\mathrm{erf}(x/(2\sqrt{\alpha t})))
= A_0 + B_0$ for $x > 0$. -/
theorem tendsto_erf_similarity_t_zero {α A₀ B₀ x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    Tendsto (fun t ↦ A₀ + B₀ * erf (x / (2 * Real.sqrt (α * t)))) (𝓝[>] 0) (𝓝 (A₀ + B₀)) := by
  have hden : Tendsto (fun t ↦ 2 * Real.sqrt (α * t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t ↦ 2 * Real.sqrt (α * t)) :=
        continuous_const.mul ((continuous_const.mul continuous_id).sqrt)
      have h0 : Tendsto (fun t ↦ 2 * Real.sqrt (α * t)) (𝓝[>] 0) (𝓝 (2 * Real.sqrt (α * 0))) :=
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hα ht))
  have hdiv : Tendsto (fun t ↦ x / (2 * Real.sqrt (α * t))) (𝓝[>] 0) atTop := by
    have hcomp := (Filter.Tendsto.const_mul_atTop hx tendsto_inv_nhdsGT_zero).comp hden
    refine hcomp.congr fun t ↦ ?_
    dsimp [Function.comp]
    ring
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_erf_atTop.comp hdiv))

/-- Far-field limit $\lim_{x \to +\infty} (A_0 + B_0\,\mathrm{erf}(x/(2\sqrt{\alpha t})))
= A_0 + B_0$ for $t > 0$. -/
theorem tendsto_erf_similarity_x_atTop {α t A₀ B₀ : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Tendsto (fun x ↦ A₀ + B₀ * erf (x / (2 * Real.sqrt (α * t)))) atTop (𝓝 (A₀ + B₀)) := by
  have hdiv : Tendsto (fun x ↦ x / (2 * Real.sqrt (α * t))) atTop atTop :=
    tendsto_id.atTop_div_const (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hα ht)))
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_erf_atTop.comp hdiv))

/-- Scaling boundary limit $\lim_{t \to 0^+} 2 \xi \sqrt{\alpha_1 t} = 0$. -/
theorem tendsto_freeBoundary_zero (ξ α₁ : ℝ) :
    Tendsto (fun t ↦ 2 * ξ * Real.sqrt (α₁ * t)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun t ↦ 2 * ξ * Real.sqrt (α₁ * t)) :=
    continuous_const.mul ((continuous_const.mul continuous_id).sqrt)
  have h0 : Tendsto (fun t ↦ 2 * ξ * Real.sqrt (α₁ * t)) (𝓝[>] 0)
      (𝓝 (2 * ξ * Real.sqrt (α₁ * 0))) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using h0

end HeatCalculus

/-! ### Auxiliary functions $\varphi, H, Q$, unique root $z_0$, and thresholds -/

/-- Auxiliary function $\varphi(z) = z + \frac{\mathrm{Ste}_1}{\sqrt{\pi}}
\frac{\exp(-z^2)}{\mathrm{erfc}(z)}$ (Eq. (2.28)). -/
def phi (p : StefanParams) (z : ℝ) : ℝ :=
  z + p.ste1 / Real.sqrt Real.pi * (Real.exp (-z ^ 2) / erfc z)

theorem phi_def (p : StefanParams) (z : ℝ) :
    phi p z = z + p.ste1 / Real.sqrt Real.pi * (Real.exp (-z ^ 2) / erfc z) := by rfl

@[simp]
theorem phi_zero (p : StefanParams) : phi p 0 = p.ste1 / Real.sqrt Real.pi := by
  rw [phi_def p 0]
  simp

theorem phi_gt_id {p : StefanParams} (hp : IsThreePhaseParams p) (z : ℝ) :
    z < phi p z := by
  rw [phi_def]
  have h1 : 0 < p.ste1 / Real.sqrt Real.pi * (Real.exp (-z ^ 2) / erfc z) :=
    mul_pos (div_pos hp.ste1_pos (Real.sqrt_pos.mpr Real.pi_pos))
      (div_pos (Real.exp_pos _) (erfc_pos z))
  linarith

theorem phi_pos_of_nonneg {p : StefanParams} (hp : IsThreePhaseParams p) {z : ℝ} (hz : 0 ≤ z) :
    0 < phi p z :=
  lt_of_le_of_lt hz (phi_gt_id hp z)

/-- Mills-ratio inequality in error-function form: $\sqrt{\pi}\,z\,\mathrm{erfc}(z) < e^{-z^2}$
for every $z \in \mathbb{R}$. -/
theorem sqrt_pi_mul_erfc_lt_exp (z : ℝ) :
    Real.sqrt Real.pi * z * erfc z < Real.exp (-z ^ 2) := by
  have hm := ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal (Real.sqrt 2 * z)
  rw [ProbabilityTheory.gaussianQ_eq_erfc_div_two,
    mul_div_cancel_left₀ z (Real.sqrt_ne_zero'.mpr two_pos),
    TauCeti.Probability.gaussianPDFReal_zero_one] at hm
  have hsq : -(Real.sqrt 2 * z) ^ 2 / 2 = -z ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
  rw [show -((Real.sqrt 2 * z) ^ 2 / 2) = -z ^ 2 by linarith [hsq]] at hm
  have hrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [hrt] at hm
  have hmul := mul_lt_mul_of_pos_left hm (mul_pos hs2 hsp)
  have hlhs : Real.sqrt 2 * Real.sqrt Real.pi * (Real.sqrt 2 * z * (erfc z / 2)) =
      Real.sqrt Real.pi * z * erfc z := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc Real.sqrt 2 * Real.sqrt Real.pi * (Real.sqrt 2 * z * (erfc z / 2))
        = (Real.sqrt 2 * Real.sqrt 2) / 2 * (Real.sqrt Real.pi * z * erfc z) := by ring
      _ = Real.sqrt Real.pi * z * erfc z := by rw [h2, div_self two_ne_zero, one_mul]
  have hrhs : Real.sqrt 2 * Real.sqrt Real.pi *
      ((Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2)) = Real.exp (-z ^ 2) := by
    rw [← mul_assoc, mul_inv_cancel₀ (mul_pos hs2 hsp).ne', one_mul]
  rwa [hlhs, hrhs] at hmul

/-- Derivative of $\varphi$: $\varphi'(z) > 1$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_phi (p : StefanParams) (z : ℝ) :
    HasDerivAt (phi p)
      (1 + 2 * p.ste1 / Real.sqrt Real.pi * Real.exp (-z ^ 2) *
        (Real.exp (-z ^ 2) / Real.sqrt Real.pi - z * erfc z) / (erfc z) ^ 2) z := by
  have hnum : HasDerivAt (fun u ↦ Real.exp (-u ^ 2)) (-2 * z * Real.exp (-z ^ 2)) z := by
    refine ((hasDerivAt_pow 2 z).neg.exp).congr_deriv ?_
    dsimp
    ring
  have hquot : HasDerivAt (fun u ↦ Real.exp (-u ^ 2) / erfc u)
      ((-2 * z * Real.exp (-z ^ 2) * erfc z -
        Real.exp (-z ^ 2) * (-(2 / Real.sqrt Real.pi * Real.exp (-z ^ 2)))) / (erfc z) ^ 2) z :=
    hnum.div (hasDerivAt_erfc z) (erfc_pos z).ne'
  refine ((hasDerivAt_id z).add (hquot.const_mul (p.ste1 / Real.sqrt Real.pi))).congr_deriv ?_
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have her : erfc z ≠ 0 := (erfc_pos z).ne'
  field_simp [hpi, her]
  ring

theorem strictMono_phi {p : StefanParams} (hp : IsThreePhaseParams p) :
    StrictMono (phi p) := by
  refine strictMono_of_hasDerivAt_pos (hasDerivAt_phi p) fun z ↦ ?_
  have hlt : z * erfc z < Real.exp (-z ^ 2) / Real.sqrt Real.pi := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
    linarith [sqrt_pi_mul_erfc_lt_exp z]
  have hpos : 0 < 2 * p.ste1 / Real.sqrt Real.pi * Real.exp (-z ^ 2) *
      (Real.exp (-z ^ 2) / Real.sqrt Real.pi - z * erfc z) / (erfc z) ^ 2 := by
    have hs := hp.ste1_pos
    have hsp := Real.sqrt_pos.mpr Real.pi_pos
    have hexp := Real.exp_pos (-z ^ 2)
    have her := erfc_pos z
    have hdiff := sub_pos.mpr hlt
    positivity
  linarith

@[fun_prop]
theorem continuous_phi (p : StefanParams) : Continuous (phi p) := by
  unfold phi
  refine continuous_id.add (continuous_const.mul (Continuous.div ?_ continuous_erfc ?_))
  · fun_prop
  · exact fun z ↦ (erfc_pos z).ne'

theorem tendsto_phi_atTop {p : StefanParams} (hp : IsThreePhaseParams p) :
    Tendsto (phi p) atTop atTop :=
  tendsto_atTop_mono (fun z ↦ (phi_gt_id hp z).le) tendsto_id

/-- Auxiliary function $H(z)$ (Eq. (2.27)):
$H(z) = \mathrm{erf}(z \sqrt{\alpha_1/\alpha_2}) -
\frac{\mathrm{Ste}_2}{\sqrt{\pi}} \frac{\ell_2}{\ell_1} \sqrt{\frac{k_2 c_1}{k_1 c_2}}
\frac{\exp(-z^2 \alpha_1/\alpha_2)}{\varphi(z)}$. -/
def Hfun (p : StefanParams) (z : ℝ) : ℝ :=
  erf (z * Real.sqrt (p.alpha1 / p.alpha2)) -
    (p.ste2 / Real.sqrt Real.pi) * (p.l2 / p.l1) *
      Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) *
      (Real.exp (-z ^ 2 * (p.alpha1 / p.alpha2)) / phi p z)

theorem Hfun_def (p : StefanParams) (z : ℝ) :
    Hfun p z = erf (z * Real.sqrt (p.alpha1 / p.alpha2)) -
      (p.ste2 / Real.sqrt Real.pi) * (p.l2 / p.l1) *
        Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) *
        (Real.exp (-z ^ 2 * (p.alpha1 / p.alpha2)) / phi p z) := by rfl

/-- Exact value of $H(0)$:
$H(0) = -\frac{\mathrm{Ste}_2}{\mathrm{Ste}_1} \frac{\ell_2}{\ell_1}
\sqrt{\frac{k_2 c_1}{k_1 c_2}}$. -/
theorem Hfun_zero {p : StefanParams} (hp : IsThreePhaseParams p) :
    Hfun p 0 = -(p.ste2 / p.ste1) * (p.l2 / p.l1) *
      Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) := by
  rw [Hfun_def, zero_mul, erf_zero, zero_sub, zero_pow two_ne_zero, neg_zero, zero_mul,
    Real.exp_zero, phi_zero]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs1 : p.ste1 ≠ 0 := hp.ste1_pos.ne'
  field_simp [hpi, hs1]

/-- Counterexample to the typo in §2.1 displaying $H(0)$ with denominator $\mathrm{Ste}_2$
instead of $\mathrm{Ste}_1$: whenever $\mathrm{Ste}_1 \ne \mathrm{Ste}_2$, the literal display
does not equal `Hfun p 0`. -/
theorem Hfun_zero_ne_typo {p : StefanParams} (hp : IsThreePhaseParams p)
    (hne : p.ste1 ≠ p.ste2) :
    Hfun p 0 ≠ -(p.ste2 / p.ste2) * (p.l2 / p.l1) *
      Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) := by
  rw [Hfun_zero hp]
  have hs2 : p.ste2 ≠ 0 := hp.ste2_pos.ne'
  have hl : p.l2 / p.l1 ≠ 0 := (div_pos hp.l2_pos hp.l1_pos).ne'
  have hk : Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (mul_pos hp.k2_pos hp.c1_pos)
      (mul_pos hp.k1_pos hp.c2_pos))).ne'
  intro heq
  apply hne
  have hcancel : -(p.ste2 / p.ste1) = -(p.ste2 / p.ste2) := by
    have hmul : -(p.ste2 / p.ste1) * (p.l2 / p.l1 * Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2))) =
        -(p.ste2 / p.ste2) * (p.l2 / p.l1 * Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2))) := by
      linarith
    exact mul_right_cancel₀ (mul_ne_zero hl hk) hmul
  rw [div_self hs2] at hcancel
  have h1 : p.ste2 / p.ste1 = 1 := by linarith
  exact ((div_eq_one_iff_eq hp.ste1_pos.ne').mp h1).symm

theorem Hfun_lt_one {p : StefanParams} (hp : IsThreePhaseParams p) {z : ℝ} (hz : 0 ≤ z) :
    Hfun p z < 1 := by
  rw [Hfun_def]
  have hc : 0 < (p.ste2 / Real.sqrt Real.pi) * (p.l2 / p.l1) *
      Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) := by
    have hs2 := hp.ste2_pos
    have hsp := Real.sqrt_pos.mpr Real.pi_pos
    have hl1 := hp.l1_pos; have hl2 := hp.l2_pos
    have hrt := Real.sqrt_pos.mpr (div_pos (mul_pos hp.k2_pos hp.c1_pos)
      (mul_pos hp.k1_pos hp.c2_pos))
    positivity
  have hterm : 0 < (p.ste2 / Real.sqrt Real.pi) * (p.l2 / p.l1) *
      Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) *
      (Real.exp (-z ^ 2 * (p.alpha1 / p.alpha2)) / phi p z) :=
    mul_pos hc (div_pos (Real.exp_pos _) (phi_pos_of_nonneg hp hz))
  linarith [erf_lt_one (z * Real.sqrt (p.alpha1 / p.alpha2))]

theorem strictMonoOn_Hfun {p : StefanParams} (hp : IsThreePhaseParams p) :
    StrictMonoOn (Hfun p) (Ici 0) := by
  intro a ha b hb hab
  rw [Hfun_def, Hfun_def]
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  have hr : 0 < Real.sqrt (p.alpha1 / p.alpha2) :=
    Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)
  have h1 : erf (a * Real.sqrt (p.alpha1 / p.alpha2)) <
      erf (b * Real.sqrt (p.alpha1 / p.alpha2)) :=
    strictMono_erf (mul_lt_mul_of_pos_right hab hr)
  have hratio : Real.exp (-b ^ 2 * (p.alpha1 / p.alpha2)) / phi p b <
      Real.exp (-a ^ 2 * (p.alpha1 / p.alpha2)) / phi p a := by
    have hexp : Real.exp (-b ^ 2 * (p.alpha1 / p.alpha2)) <
        Real.exp (-a ^ 2 * (p.alpha1 / p.alpha2)) := by
      rw [Real.exp_lt_exp]
      have hsq : a ^ 2 < b ^ 2 := by nlinarith [ha0, hb0]
      have har : 0 < p.alpha1 / p.alpha2 := div_pos hp.alpha1_pos hp.alpha2_pos
      nlinarith
    have hphi : phi p a < phi p b := strictMono_phi hp hab
    rw [div_lt_div_iff₀ (phi_pos_of_nonneg hp hb0) (phi_pos_of_nonneg hp ha0)]
    calc Real.exp (-b ^ 2 * (p.alpha1 / p.alpha2)) * phi p a
        < Real.exp (-a ^ 2 * (p.alpha1 / p.alpha2)) * phi p a :=
          mul_lt_mul_of_pos_right hexp (phi_pos_of_nonneg hp ha0)
      _ < Real.exp (-a ^ 2 * (p.alpha1 / p.alpha2)) * phi p b :=
          mul_lt_mul_of_pos_left hphi (Real.exp_pos _)
  have hc : 0 < (p.ste2 / Real.sqrt Real.pi) * (p.l2 / p.l1) *
      Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) := by
    have hs2 := hp.ste2_pos; have hsp := Real.sqrt_pos.mpr Real.pi_pos
    have hl1 := hp.l1_pos; have hl2 := hp.l2_pos
    have hrt := Real.sqrt_pos.mpr (div_pos (mul_pos hp.k2_pos hp.c1_pos)
      (mul_pos hp.k1_pos hp.c2_pos))
    positivity
  linarith [mul_lt_mul_of_pos_left hratio hc]

theorem continuousOn_Hfun {p : StefanParams} (hp : IsThreePhaseParams p) :
    ContinuousOn (Hfun p) (Ici 0) := by
  intro z hz
  have hz0 : 0 ≤ z := hz
  have hden : ContinuousWithinAt (phi p) (Ici 0) z :=
    (continuous_phi p).continuousWithinAt
  have hnum : ContinuousWithinAt (fun u ↦ Real.exp (-u ^ 2 * (p.alpha1 / p.alpha2))) (Ici 0) z :=
    (by fun_prop : Continuous fun u ↦ Real.exp (-u ^ 2 * (p.alpha1 / p.alpha2))).continuousWithinAt
  have hquot := hnum.div hden (phi_pos_of_nonneg hp hz0).ne'
  have herf : ContinuousWithinAt (fun u ↦ erf (u * Real.sqrt (p.alpha1 / p.alpha2))) (Ici 0) z :=
    (continuous_erf.comp (continuous_id.mul continuous_const)).continuousWithinAt
  exact herf.sub (continuousWithinAt_const.mul hquot)

theorem tendsto_Hfun_atTop {p : StefanParams} (hp : IsThreePhaseParams p) :
    Tendsto (Hfun p) atTop (𝓝 1) := by
  have har : 0 < Real.sqrt (p.alpha1 / p.alpha2) :=
    Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)
  have h1 : Tendsto (fun z ↦ erf (z * Real.sqrt (p.alpha1 / p.alpha2))) atTop (𝓝 1) :=
    tendsto_erf_atTop.comp (tendsto_id.atTop_mul_const har)
  have h2 : Tendsto (fun z ↦ Real.exp (-z ^ 2 * (p.alpha1 / p.alpha2)) / phi p z)
      atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun z hz ↦
      (div_pos (Real.exp_pos _) (phi_pos_of_nonneg hp (by linarith))).le)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun z hz ↦ ?_)
      (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop tendsto_id)
    have hle1 : Real.exp (-z ^ 2 * (p.alpha1 / p.alpha2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have har' : 0 ≤ p.alpha1 / p.alpha2 := (div_pos hp.alpha1_pos hp.alpha2_pos).le
      nlinarith [sq_nonneg z]
    have hzp : (0 : ℝ) < id z := by simpa using lt_of_lt_of_le zero_lt_one hz
    exact div_le_div₀ zero_le_one hle1 hzp (phi_gt_id hp z).le
  set c := (p.ste2 / Real.sqrt Real.pi) * (p.l2 / p.l1) *
    Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2))
  have hsub := h1.sub (tendsto_const_nhds (x := c) |>.mul h2)
  rw [mul_zero, sub_zero] at hsub
  exact hsub.congr fun z ↦ (Hfun_def p z).symm

/-- Existence and uniqueness of the positive root $z_0 > 0$ of $H(z_0) = 0$ (Eq. (2.30)). -/
theorem existsUnique_z0 {p : StefanParams} (hp : IsThreePhaseParams p) :
    ∃! z₀ : ℝ, 0 < z₀ ∧ Hfun p z₀ = 0 := by
  have h0 : Hfun p 0 < 0 := by
    rw [Hfun_zero hp]
    have hs1 := hp.ste1_pos; have hs2 := hp.ste2_pos
    have hl1 := hp.l1_pos; have hl2 := hp.l2_pos
    have hrt := Real.sqrt_pos.mpr (div_pos (mul_pos hp.k2_pos hp.c1_pos)
      (mul_pos hp.k1_pos hp.c2_pos))
    nlinarith [mul_pos (div_pos hs2 hs1) (div_pos hl2 hl1)]
  obtain ⟨z₁, hz₁_gt, hz₁_ge⟩ :=
    ((tendsto_Hfun_atTop hp).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (eventually_ge_atTop (1 : ℝ)) |>.exists
  have hcont : ContinuousOn (Hfun p) (Icc 0 z₁) :=
    (continuousOn_Hfun hp).mono Icc_subset_Ici_self
  have hzero_mem : (0 : ℝ) ∈ Icc (Hfun p 0) (Hfun p z₁) := ⟨h0.le, by linarith⟩
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := intermediate_value_Icc (by linarith) hcont hzero_mem
  have hz₀_pos : 0 < z₀ := by
    rcases eq_or_lt_of_le hz₀_mem.1 with h | h
    · rw [← h] at hz₀_eq; rw [hz₀_eq] at h0; exact absurd h0 (lt_irrefl 0)
    · exact h
  refine ⟨z₀, ⟨hz₀_pos, hz₀_eq⟩, fun z hz ↦ ?_⟩
  rcases lt_trichotomy z z₀ with hlt | rfl | hgt
  · have := strictMonoOn_Hfun hp hz.1.le hz₀_pos.le hlt; linarith [hz.2, hz₀_eq]
  · rfl
  · have := strictMonoOn_Hfun hp hz₀_pos.le hz.1.le hgt; linarith [hz.2, hz₀_eq]

/-- Unique positive root $z_0 = H^{-1}(0)$ (Eq. (2.30)). -/
def z0 (p : StefanParams) : ℝ :=
  Classical.epsilon fun z ↦ 0 < z ∧ Hfun p z = 0

theorem z0_pos {p : StefanParams} (hp : IsThreePhaseParams p) : 0 < z0 p :=
  (Classical.epsilon_spec (existsUnique_z0 hp).exists).1

theorem Hfun_z0 {p : StefanParams} (hp : IsThreePhaseParams p) : Hfun p (z0 p) = 0 :=
  (Classical.epsilon_spec (existsUnique_z0 hp).exists).2

theorem z0_unique {p : StefanParams} (hp : IsThreePhaseParams p) {z : ℝ}
    (hz : 0 ≤ z) (hHz : Hfun p z = 0) : z = z0 p := by
  have hz_pos : 0 < z := by
    rcases eq_or_lt_of_le hz with rfl | hpos
    · have h0 : Hfun p 0 < 0 := by
        rw [Hfun_zero hp]
        have hs1 := hp.ste1_pos; have hs2 := hp.ste2_pos
        have hl1 := hp.l1_pos; have hl2 := hp.l2_pos
        have hrt := Real.sqrt_pos.mpr (div_pos (mul_pos hp.k2_pos hp.c1_pos)
          (mul_pos hp.k1_pos hp.c2_pos))
        nlinarith [mul_pos (div_pos hs2 hs1) (div_pos hl2 hl1)]
      linarith
    · exact hpos
  exact (existsUnique_z0 hp).unique ⟨hz_pos, hHz⟩ ⟨z0_pos hp, Hfun_z0 hp⟩

theorem Hfun_pos_iff {p : StefanParams} (hp : IsThreePhaseParams p) {z : ℝ} (hz : 0 ≤ z) :
    0 < Hfun p z ↔ z0 p < z := by
  constructor
  · intro hpos
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith [Hfun_z0 hp]
    · have hlt2 := strictMonoOn_Hfun hp hz (z0_pos hp).le hlt
      linarith [Hfun_z0 hp]
  · intro hgt
    rw [← Hfun_z0 hp]
    exact strictMonoOn_Hfun hp (z0_pos hp).le hz hgt

theorem Hfun_mem_Ioo_of_gt_z0 {p : StefanParams} (hp : IsThreePhaseParams p) {z : ℝ}
    (hz : z0 p < z) : Hfun p z ∈ Ioo (-1) 1 := by
  have hz0 : 0 ≤ z := (z0_pos hp).le.trans hz.le
  exact ⟨by linarith [(Hfun_pos_iff hp hz0).mpr hz], Hfun_lt_one hp hz0⟩

/-- Auxiliary function $Q(z) = \frac{\ell_1}{\ell_2} \varphi(z)
\exp\left(z^2 \frac{\alpha_1}{\alpha_2}\right)$ (Eq. (2.33)). -/
def Qfun (p : StefanParams) (z : ℝ) : ℝ :=
  (p.l1 / p.l2) * phi p z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2))

theorem Qfun_def (p : StefanParams) (z : ℝ) :
    Qfun p z = (p.l1 / p.l2) * phi p z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) := by rfl

@[fun_prop]
theorem continuous_Qfun (p : StefanParams) : Continuous (Qfun p) := by
  unfold Qfun
  exact (continuous_const.mul (continuous_phi p)).mul (by fun_prop)

theorem Qfun_pos_of_nonneg {p : StefanParams} (hp : IsThreePhaseParams p) {z : ℝ} (hz : 0 ≤ z) :
    0 < Qfun p z := by
  rw [Qfun_def]
  exact mul_pos (mul_pos (div_pos hp.l1_pos hp.l2_pos) (phi_pos_of_nonneg hp hz)) (Real.exp_pos _)

theorem strictMonoOn_Qfun {p : StefanParams} (hp : IsThreePhaseParams p) :
    StrictMonoOn (Qfun p) (Ici 0) := by
  intro a ha b hb hab
  rw [Qfun_def, Qfun_def]
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  have h1 : phi p a < phi p b := strictMono_phi hp hab
  have h2 : Real.exp (a ^ 2 * (p.alpha1 / p.alpha2)) <
      Real.exp (b ^ 2 * (p.alpha1 / p.alpha2)) := by
    rw [Real.exp_lt_exp]
    have hsq : a ^ 2 < b ^ 2 := by nlinarith [ha0, hb0]
    exact mul_lt_mul_of_pos_right hsq (div_pos hp.alpha1_pos hp.alpha2_pos)
  have hl : 0 < p.l1 / p.l2 := div_pos hp.l1_pos hp.l2_pos
  have hp_a : 0 < phi p a := phi_pos_of_nonneg hp ha0
  have he_b : 0 < Real.exp (b ^ 2 * (p.alpha1 / p.alpha2)) := Real.exp_pos _
  nlinarith [mul_lt_mul_of_pos_left h1 hl, mul_pos hl hp_a]

theorem tendsto_Qfun_atTop {p : StefanParams} (hp : IsThreePhaseParams p) :
    Tendsto (Qfun p) atTop atTop := by
  refine tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun z hz ↦ ?_)
    ((tendsto_phi_atTop hp).const_mul_atTop (div_pos hp.l1_pos hp.l2_pos))
  have hexp : 1 ≤ Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) := by
    rw [Real.one_le_exp_iff]
    exact mul_nonneg (sq_nonneg z) (div_pos hp.alpha1_pos hp.alpha2_pos).le
  have hpos : 0 ≤ p.l1 / p.l2 * phi p z :=
    mul_nonneg (div_pos hp.l1_pos hp.l2_pos).le (phi_pos_of_nonneg hp hz).le
  simpa [Qfun_def] using le_mul_of_one_le_right hpos hexp

/-- Identity relating $Q(z_0)$ to $\mathrm{erf}(z_0 \sqrt{\alpha_1 / \alpha_2})$ via
$H(z_0) = 0$. -/
theorem Qfun_z0_eq {p : StefanParams} (hp : IsThreePhaseParams p) :
    Qfun p (z0 p) =
      (p.B - p.C) / (p.l2 * Real.sqrt Real.pi) * Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1) /
        erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) := by
  have hHz := Hfun_z0 hp
  rw [Hfun_def] at hHz
  have hphi := phi_pos_of_nonneg hp (z0_pos hp).le
  have herf : 0 < erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) :=
    erf_pos (mul_pos (z0_pos hp) (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)))
  have heq : erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) =
      (p.ste2 / Real.sqrt Real.pi) * (p.l2 / p.l1) *
        Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) *
        (Real.exp (-(z0 p) ^ 2 * (p.alpha1 / p.alpha2)) / phi p (z0 p)) := by linarith
  have hQ : Qfun p (z0 p) =
      (p.l1 / p.l2) * (phi p (z0 p) / Real.exp (-(z0 p) ^ 2 * (p.alpha1 / p.alpha2))) := by
    rw [Qfun_def, show -(z0 p) ^ 2 * (p.alpha1 / p.alpha2) =
      -((z0 p) ^ 2 * (p.alpha1 / p.alpha2)) by ring, Real.exp_neg, div_inv_eq_mul]
    ring
  rw [hQ]
  have hinv : phi p (z0 p) / Real.exp (-(z0 p) ^ 2 * (p.alpha1 / p.alpha2)) =
      (p.ste2 / Real.sqrt Real.pi) * (p.l2 / p.l1) *
        Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) /
        erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) := by
    rw [eq_div_iff herf.ne']
    calc phi p (z0 p) / Real.exp (-(z0 p) ^ 2 * (p.alpha1 / p.alpha2)) *
          erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))
        = (phi p (z0 p) / Real.exp (-(z0 p) ^ 2 * (p.alpha1 / p.alpha2))) *
            ((p.ste2 / Real.sqrt Real.pi) * (p.l2 / p.l1) *
              Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) *
              (Real.exp (-(z0 p) ^ 2 * (p.alpha1 / p.alpha2)) / phi p (z0 p))) := by rw [heq]
      _ = (p.ste2 / Real.sqrt Real.pi) * (p.l2 / p.l1) *
            Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) := by
          field_simp [hphi.ne', (Real.exp_pos (-(z0 p) ^ 2 * (p.alpha1 / p.alpha2))).ne']
  rw [hinv, StefanParams.ste2_def]
  have hrt : p.c2 * Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) =
      Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1) := by
    calc p.c2 * Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2))
        = Real.sqrt (p.c2 ^ 2) * Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) := by
          rw [Real.sqrt_sq hp.c2_pos.le]
      _ = Real.sqrt (p.c2 ^ 2 * ((p.k2 * p.c1) / (p.k1 * p.c2))) :=
          (Real.sqrt_mul (sq_nonneg p.c2) _).symm
      _ = Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1) := by
          congr 1
          field_simp [hp.k1_pos.ne', hp.c2_pos.ne']
  have hl1 : p.l1 ≠ 0 := hp.l1_pos.ne'
  have hl2 : p.l2 ≠ 0 := hp.l2_pos.ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show p.l1 / p.l2 * (p.c2 * (p.B - p.C) / p.l2 / Real.sqrt Real.pi * (p.l2 / p.l1) *
      Real.sqrt (p.k2 * p.c1 / (p.k1 * p.c2)) / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) =
      (p.B - p.C) / (p.l2 * Real.sqrt Real.pi) *
        (p.c2 * Real.sqrt (p.k2 * p.c1 / (p.k1 * p.c2))) /
        erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) by field_simp [hl1, hl2, hpi]]
  rw [hrt]

/-! ### Threshold convective and flux constants $h_2, h_1, q_2, q_1$ -/

/-- Threshold convective coefficient $h_2$ (Eq. (2.39)):
$h_2 = \frac{B - C}{A_\infty - B} \sqrt{\frac{k_2 k_3 c_2}{\pi c_3 \alpha_3}}
\frac{1}{\mathrm{erf}(z_0 \sqrt{\alpha_1/\alpha_2})}$. -/
def h2 (p : StefanParams) (Ainf : ℝ) : ℝ :=
  (p.B - p.C) / (Ainf - p.B) *
    Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) /
    erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))

/-- Two-phase convective threshold $h_1$ (Remark 2.2):
$h_1 = \frac{k_1}{\sqrt{\pi \alpha_1}} \frac{C - D}{A_\infty - C}$. -/
def h1 (p : StefanParams) (Ainf : ℝ) : ℝ :=
  p.k1 / Real.sqrt (Real.pi * p.alpha1) * ((p.C - p.D) / (Ainf - p.C))

/-- Threshold heat flux $q_2$ (Eq. (2.49)):
$q_2 = \frac{k_2 (B - C)}{\sqrt{\alpha_2 \pi}\,\mathrm{erf}(z_0 \sqrt{\alpha_1 / \alpha_2})}$. -/
def q2 (p : StefanParams) : ℝ :=
  p.k2 * (p.B - p.C) / (Real.sqrt (p.alpha2 * Real.pi) *
    erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)))

/-- Two-phase flux threshold $q_1$ (Remark 2.7):
$q_1 = \frac{k_1 (C - D)}{\sqrt{\pi \alpha_1}}$. -/
def q1 (p : StefanParams) : ℝ :=
  p.k1 * (p.C - p.D) / Real.sqrt (Real.pi * p.alpha1)

theorem h2_def (p : StefanParams) (Ainf : ℝ) :
    h2 p Ainf = (p.B - p.C) / (Ainf - p.B) *
      Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) /
      erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) := by rfl

theorem h1_def (p : StefanParams) (Ainf : ℝ) :
    h1 p Ainf = p.k1 / Real.sqrt (Real.pi * p.alpha1) * ((p.C - p.D) / (Ainf - p.C)) := by rfl

theorem q2_def (p : StefanParams) :
    q2 p = p.k2 * (p.B - p.C) / (Real.sqrt (p.alpha2 * Real.pi) *
      erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) := by rfl

theorem q1_def (p : StefanParams) :
    q1 p = p.k1 * (p.C - p.D) / Real.sqrt (Real.pi * p.alpha1) := by rfl

theorem h2_pos {p : StefanParams} (hp : IsThreePhaseParams p) {Ainf : ℝ} (hA : p.B < Ainf) :
    0 < h2 p Ainf := by
  rw [h2_def]
  have h1' : 0 < p.B - p.C := sub_pos.mpr hp.C_lt_B
  have h2' : 0 < Ainf - p.B := sub_pos.mpr hA
  have h3 : 0 < Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos hp.k2_pos hp.k3_pos) hp.c2_pos)
      (mul_pos (mul_pos Real.pi_pos hp.c3_pos) hp.alpha3_pos))
  have h4 : 0 < erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) :=
    erf_pos (mul_pos (z0_pos hp) (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)))
  positivity

theorem q2_pos {p : StefanParams} (hp : IsThreePhaseParams p) : 0 < q2 p := by
  rw [q2_def]
  have h1' : 0 < p.k2 * (p.B - p.C) := mul_pos hp.k2_pos (sub_pos.mpr hp.C_lt_B)
  have h2' : 0 < Real.sqrt (p.alpha2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos hp.alpha2_pos Real.pi_pos)
  have h3 : 0 < erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) :=
    erf_pos (mul_pos (z0_pos hp) (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)))
  positivity

theorem q2_eq_mul_h2 {p : StefanParams} (hp : IsThreePhaseParams p) (Ainf : ℝ)
    (hA : Ainf ≠ p.B) : q2 p = (Ainf - p.B) * h2 p Ainf := by
  rw [q2_def, h2_def]
  have hrad : Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) =
      p.k2 / Real.sqrt (p.alpha2 * Real.pi) := by
    have hk2 : p.k2 = Real.sqrt (p.k2 ^ 2) := (Real.sqrt_sq hp.k2_pos.le).symm
    conv_rhs => rw [hk2, ← Real.sqrt_div (sq_nonneg p.k2)]
    congr 1
    rw [StefanParams.alpha2_def, StefanParams.alpha3_def]
    field_simp [hp.k2_pos.ne', hp.k3_pos.ne', hp.c2_pos.ne', hp.c3_pos.ne', hp.rho_pos.ne',
      Real.pi_pos.ne']
  rw [hrad]
  have hsub : Ainf - p.B ≠ 0 := sub_ne_zero.mpr hA
  field_simp [hsub]

theorem q2_eq_Qfun_z0 {p : StefanParams} (hp : IsThreePhaseParams p) :
    q2 p = p.l2 * Real.sqrt (p.rho * p.k1 / p.c1) * Qfun p (z0 p) := by
  rw [q2_def, Qfun_z0_eq hp]
  have hrt : Real.sqrt (p.rho * p.k1 / p.c1) * Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1) =
      p.k2 / Real.sqrt p.alpha2 := by
    have hk2 : p.k2 = Real.sqrt (p.k2 ^ 2) := (Real.sqrt_sq hp.k2_pos.le).symm
    rw [← Real.sqrt_mul (div_nonneg (mul_nonneg hp.rho_pos.le hp.k1_pos.le) hp.c1_pos.le)]
    conv_rhs => rw [hk2, ← Real.sqrt_div (sq_nonneg p.k2)]
    congr 1
    rw [StefanParams.alpha2_def]
    field_simp [hp.k1_pos.ne', hp.k2_pos.ne', hp.c1_pos.ne', hp.c2_pos.ne', hp.rho_pos.ne']
  have hsp : Real.sqrt (p.alpha2 * Real.pi) = Real.sqrt p.alpha2 * Real.sqrt Real.pi :=
    Real.sqrt_mul hp.alpha2_pos.le Real.pi
  have hl2 : p.l2 ≠ 0 := hp.l2_pos.ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ha2 : Real.sqrt p.alpha2 ≠ 0 := (Real.sqrt_pos.mpr hp.alpha2_pos).ne'
  have herf : erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) ≠ 0 :=
    (erf_pos (mul_pos (z0_pos hp) (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)))).ne'
  calc p.k2 * (p.B - p.C) / (Real.sqrt (p.alpha2 * Real.pi) *
        erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)))
      = (p.k2 / Real.sqrt p.alpha2) * (p.B - p.C) /
          (Real.sqrt Real.pi * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) := by
        rw [hsp]; field_simp [hpi, ha2, herf]
    _ = (Real.sqrt (p.rho * p.k1 / p.c1) * Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1)) *
          (p.B - p.C) / (Real.sqrt Real.pi * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) := by
        rw [hrt]
    _ = p.l2 * Real.sqrt (p.rho * p.k1 / p.c1) *
          ((p.B - p.C) / (p.l2 * Real.sqrt Real.pi) * Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1) /
            erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) := by
        field_simp [hl2, hpi, herf]

/-- Strict threshold ordering $q_1 < q_2$ (Remark 2.7). -/
theorem q1_lt_q2 {p : StefanParams} (hp : IsThreePhaseParams p) : q1 p < q2 p := by
  rw [q2_eq_Qfun_z0 hp, q1_def, Qfun_def]
  have hphi_lt : p.ste1 / Real.sqrt Real.pi < phi p (z0 p) := by
    rw [← phi_zero p]
    exact strictMono_phi hp (z0_pos hp)
  have hexp_gt : 1 < Real.exp ((z0 p) ^ 2 * (p.alpha1 / p.alpha2)) := by
    rw [Real.one_lt_exp_iff]
    exact mul_pos (sq_pos_of_pos (z0_pos hp)) (div_pos hp.alpha1_pos hp.alpha2_pos)
  have hQ_gt : (p.l1 / p.l2) * (p.ste1 / Real.sqrt Real.pi) <
      (p.l1 / p.l2) * phi p (z0 p) * Real.exp ((z0 p) ^ 2 * (p.alpha1 / p.alpha2)) := by
    have hl : 0 < p.l1 / p.l2 := div_pos hp.l1_pos hp.l2_pos
    have h1' : (p.l1 / p.l2) * (p.ste1 / Real.sqrt Real.pi) < (p.l1 / p.l2) * phi p (z0 p) :=
      mul_lt_mul_of_pos_left hphi_lt hl
    have h2' : (p.l1 / p.l2) * phi p (z0 p) <
        (p.l1 / p.l2) * phi p (z0 p) * Real.exp ((z0 p) ^ 2 * (p.alpha1 / p.alpha2)) :=
      lt_mul_of_one_lt_right (mul_pos hl (phi_pos_of_nonneg hp (z0_pos hp).le)) hexp_gt
    exact h1'.trans h2'
  have hcoef_pos : 0 < p.l2 * Real.sqrt (p.rho * p.k1 / p.c1) :=
    mul_pos hp.l2_pos (Real.sqrt_pos.mpr (div_pos (mul_pos hp.rho_pos hp.k1_pos) hp.c1_pos))
  have hmul := mul_lt_mul_of_pos_left hQ_gt hcoef_pos
  have hlhs : p.l2 * Real.sqrt (p.rho * p.k1 / p.c1) *
      ((p.l1 / p.l2) * (p.ste1 / Real.sqrt Real.pi)) =
      p.k1 * (p.C - p.D) / Real.sqrt (Real.pi * p.alpha1) := by
    rw [StefanParams.ste1_def]
    have hrt : p.c1 * Real.sqrt (p.rho * p.k1 / p.c1) = p.k1 / Real.sqrt p.alpha1 := by
      calc p.c1 * Real.sqrt (p.rho * p.k1 / p.c1)
          = Real.sqrt (p.c1 ^ 2) * Real.sqrt (p.rho * p.k1 / p.c1) := by
            rw [Real.sqrt_sq hp.c1_pos.le]
        _ = Real.sqrt (p.c1 ^ 2 * (p.rho * p.k1 / p.c1)) :=
            (Real.sqrt_mul (sq_nonneg p.c1) _).symm
        _ = Real.sqrt (p.k1 ^ 2 / p.alpha1) := by
            congr 1
            rw [StefanParams.alpha1_def]
            field_simp [hp.k1_pos.ne', hp.c1_pos.ne', hp.rho_pos.ne']
        _ = Real.sqrt (p.k1 ^ 2) / Real.sqrt p.alpha1 := Real.sqrt_div (sq_nonneg p.k1) _
        _ = p.k1 / Real.sqrt p.alpha1 := by rw [Real.sqrt_sq hp.k1_pos.le]
    have hsp : Real.sqrt (Real.pi * p.alpha1) = Real.sqrt Real.pi * Real.sqrt p.alpha1 :=
      Real.sqrt_mul Real.pi_pos.le p.alpha1
    have hgroup : p.l2 * Real.sqrt (p.rho * p.k1 / p.c1) *
        (p.l1 / p.l2 * (p.c1 * (p.C - p.D) / p.l1 / Real.sqrt Real.pi)) =
        (p.c1 * Real.sqrt (p.rho * p.k1 / p.c1)) * (p.C - p.D) / Real.sqrt Real.pi := by
      field_simp [hp.l1_pos.ne', hp.l2_pos.ne']
    rw [hgroup, hrt, hsp]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have ha1 : Real.sqrt p.alpha1 ≠ 0 := (Real.sqrt_pos.mpr hp.alpha1_pos).ne'
    field_simp [hpi, ha1]
  linarith

/-- Strict threshold ordering $h_1 < h_2$ for $A_\infty > B$ (Remark 2.2). -/
theorem h1_lt_h2 {p : StefanParams} (hp : IsThreePhaseParams p) {Ainf : ℝ} (hA : p.B < Ainf) :
    h1 p Ainf < h2 p Ainf := by
  have hq : q1 p < q2 p := q1_lt_q2 hp
  rw [q2_eq_mul_h2 hp Ainf hA.ne'] at hq
  have hAB : 0 < Ainf - p.B := sub_pos.mpr hA
  have hq1_pos : 0 < q1 p := by
    rw [q1_def]
    exact div_pos (mul_pos hp.k1_pos (sub_pos.mpr hp.D_lt_C))
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha1_pos))
  have hlt1 : q1 p / (Ainf - p.C) < q1 p / (Ainf - p.B) :=
    div_lt_div_of_pos_left hq1_pos hAB (by linarith [hp.C_lt_B])
  have hlt2 : q1 p / (Ainf - p.B) < h2 p Ainf := by
    rw [div_lt_iff₀ hAB, mul_comm]; exact hq
  have heq : h1 p Ainf = q1 p / (Ainf - p.C) := by
    rw [h1_def, q1_def]; ring
  rw [heq]
  exact hlt1.trans hlt2

end Papers.arxiv_2502_05545

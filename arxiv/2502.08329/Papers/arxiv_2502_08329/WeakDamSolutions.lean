module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalal Daw, Marko Nedeljkov, Sanja Ružičić,
   "Maximal dissipation and shallow water flow -- the dam-break problem", arXiv:2502.08329,
   https://arxiv.org/abs/2502.08329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08329.EnergyAdmissibility

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise-Smooth Weak PDE Solutions for the Dam-Break Problem

Formalization of piecewise-smooth PDE solution primitives for the shallow-water system over
smooth strips and ordered wave chains:

* Smooth $C^1$ shallow-water PDE solutions `IsSmoothSWOn`, Rankine–Hugoniot jump conditions
  `IsRankineHugoniotJump`, and Lax shock admissibility `IsLaxShock`.
* Leibniz's rule (`hasDerivWithinAt_strip`) for the energy integral on $C^1$ PDE strips and
  centered rarefaction sectors, together with the modified literal energy flux `swLitEnergyFlux`.
* Exact Lax shock energy-dissipation negativity (`isLaxShock_energyProd_neg`) and wave-chain
  collapse along ordered elementary waves (`IsSWChain`, `isSWChain_hasDerivWithinAt_any_bed`).

The piecewise-smooth PDE competitor classes `IsWeakDamSolution` (fixed bed traces at $\tau > 0$)
and `IsWeakDamSolutionCadlag` (unrestricted càdlàg bed traces) are built on top of these primitives
in `WeakDamClass.lean`.

## Source correspondence

Compiled source: `shallow_variable_2.tex` (`arXiv:2502.08329v2`).
* Section 1 & Section 3 (Eq. (2), Definition 3.1; `shallow_variable_2.tex:57-70,442-483`).
* Section 5 (Theorem 5.1; `shallow_variable_2.tex:1115-1227`).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open MeasureTheory Set Filter Topology

/-! ### 1. Smooth PDE equations, Rankine–Hugoniot / Lax shocks, and modified flux -/

section SmoothAndShocks

/-- Modified literal energy flux $Q_{\mathrm{lit}}(b; h, u) := Q(b; h, u) + (1 - g) b h u$, which
makes $\partial_t \eta(b; h, u) + \partial_x Q_{\mathrm{lit}}(b; h, u) = 0$ exact for smooth
solutions of mass and momentum conservation over a flat bed $b$. -/
@[expose] def swLitEnergyFlux (g b : ℝ) (V : Fin 2 → ℝ) : ℝ :=
  swEnergyFlux g b V + (1 - g) * b * V 0 * V 1

theorem swLitEnergyFlux_def (g b : ℝ) (V : Fin 2 → ℝ) :
    swLitEnergyFlux g b V = swEnergyFlux g b V + (1 - g) * b * V 0 * V 1 := rfl

@[simp, grind =] theorem swLitEnergyFlux_pair (g b h u : ℝ) :
    swLitEnergyFlux g b ![h, u] = swEnergyFlux g b ![h, u] + (1 - g) * b * h * u := rfl

@[simp] theorem swLitEnergyFlux_phys (g b : ℝ) (V : Fin 2 → ℝ) :
    swLitEnergyFlux g (g * b) V = swEnergyFlux g b V := by
  simp only [swLitEnergyFlux_def, swEnergyFlux_def]
  ring

@[simp] theorem swLitEnergyFlux_g_one (b : ℝ) (V : Fin 2 → ℝ) :
    swLitEnergyFlux 1 b V = swEnergyFlux 1 b V := by
  simp [swLitEnergyFlux_def]

theorem swLitEnergyFlux_zero_depth (g b u : ℝ) :
    swLitEnergyFlux g b ![0, u] = 0 := by
  simp [swLitEnergyFlux_def, swEnergyFlux_def]

/-- Smooth $C^1$ shallow-water PDE predicate on `U : Set (ℝ × ℝ)`: `W` is $C^1$ on `U`, has
non-negative depth `0 ≤ W x t 0`, and satisfies mass conservation
$\partial_t h + \partial_x (h u) = 0$ and momentum conservation
$\partial_t (h u) + \partial_x (h u^2 + \frac{g}{2} h^2) = 0$ everywhere on `U`. -/
@[expose] def IsSmoothSWOn (g : ℝ) (W : ℝ → ℝ → Fin 2 → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ W p.1 p.2) U ∧
  ∀ x t : ℝ, (x, t) ∈ U →
    0 ≤ W x t 0 ∧
    ∃ ht hx ut ux : ℝ,
      HasDerivAt (fun s ↦ W x s 0) ht t ∧
      HasDerivAt (fun y ↦ W y t 0) hx x ∧
      HasDerivAt (fun s ↦ W x s 1) ut t ∧
      HasDerivAt (fun y ↦ W y t 1) ux x ∧
      ht + (hx * W x t 1 + W x t 0 * ux) = 0 ∧
      ht * W x t 1 + W x t 0 * ut +
        (hx * W x t 1 ^ 2 + 2 * W x t 0 * W x t 1 * ux + g * W x t 0 * hx) = 0

/-- Rankine–Hugoniot jump relations across a discontinuity of speed `dc` separating `V_L` and
`V_R` for the homogeneous shallow-water system. -/
@[expose] def IsRankineHugoniotJump (g dc : ℝ) (V_L V_R : Fin 2 → ℝ) : Prop :=
  dc * (V_R 0 - V_L 0) = V_R 0 * V_R 1 - V_L 0 * V_L 1 ∧
  dc * (V_R 0 * V_R 1 - V_L 0 * V_L 1) =
    (V_R 0 * V_R 1 ^ 2 + g / 2 * V_R 0 ^ 2) - (V_L 0 * V_L 1 ^ 2 + g / 2 * V_L 0 ^ 2)

/-- Lax-admissible shock discontinuity of speed `dc` between positive-depth states `V_L` and
`V_R`: Rankine–Hugoniot jump plus either Lax $1$-shock ($\lambda_1(V_R) < c < \lambda_1(V_L)$) or
Lax $2$-shock ($\lambda_2(V_R) < c < \lambda_2(V_L)$) entropy inequalities. -/
@[expose] def IsLaxShock (g dc : ℝ) (V_L V_R : Fin 2 → ℝ) : Prop :=
  IsRankineHugoniotJump g dc V_L V_R ∧
  0 < V_L 0 ∧ 0 < V_R 0 ∧
  ((PDE.ShallowWater.swEigenvalues g V_R 0 < dc ∧
      dc < PDE.ShallowWater.swEigenvalues g V_L 0) ∨
   (PDE.ShallowWater.swEigenvalues g V_R 1 < dc ∧
      dc < PDE.ShallowWater.swEigenvalues g V_L 1))

/-- Exact shock energy-production identity in terms of the relative mass flux
$m = h_L (u_L - c) = h_R (u_R - c)$:
$\mathcal{D} = -c(\eta(V_R) - \eta(V_L)) + (Q_{\mathrm{lit}}(V_R) - Q_{\mathrm{lit}}(V_L))
= -\frac{g m (h_R - h_L)^3}{4 h_L h_R}$. -/
theorem shockEnergyProduction_eq_neg_mass {g b dc : ℝ} {V_L V_R : Fin 2 → ℝ}
    (hhL : V_L 0 ≠ 0) (hhR : V_R 0 ≠ 0)
    (hRH : IsRankineHugoniotJump g dc V_L V_R) :
    -dc * (swEnergy g b V_R - swEnergy g b V_L) +
        (swLitEnergyFlux g b V_R - swLitEnergyFlux g b V_L) =
      -g * (V_L 0 * (V_L 1 - dc)) * (V_R 0 - V_L 0) ^ 3 / (4 * V_L 0 * V_R 0) := by
  rcases hRH with ⟨hmass, hmom⟩
  set hL := V_L 0
  set uL := V_L 1
  set hR := V_R 0
  set uR := V_R 1
  set m := hL * (uL - dc)
  have hmR : hR * (uR - dc) = m := by dsimp [m]; linarith
  have huL : uL = dc + m / hL := by
    have : hL * (uL - dc) = m := rfl
    field_simp [hhL]
    linarith
  have huR : uR = dc + m / hR := by
    field_simp [hhR]
    linarith
  have hmom_rel : m ^ 2 * (1 / hR - 1 / hL) + g / 2 * (hR ^ 2 - hL ^ 2) = 0 := by
    have h1 : hR * (uR - dc) ^ 2 - hL * (uL - dc) ^ 2 + g / 2 * (hR ^ 2 - hL ^ 2) = 0 := by
      have hexp : hR * (uR - dc) ^ 2 - hL * (uL - dc) ^ 2 + g / 2 * (hR ^ 2 - hL ^ 2) =
          ((hR * uR ^ 2 + g / 2 * hR ^ 2) - (hL * uL ^ 2 + g / 2 * hL ^ 2) -
            dc * (hR * uR - hL * uL)) -
          dc * ((hR * uR - hL * uL) - dc * (hR - hL)) := by ring
      rw [hexp, hmass, hmom]
      ring
    have h2 : hR * (uR - dc) ^ 2 - hL * (uL - dc) ^ 2 = m ^ 2 * (1 / hR - 1 / hL) := by
      rw [huL, huR]
      field_simp [hhL, hhR]
      ring
    linarith
  have hgm : g * hL * hR * (hR - hL) * (hR + hL) = 2 * m ^ 2 * (hR - hL) := by
    have hmul : (m ^ 2 * (1 / hR - 1 / hL) + g / 2 * (hR ^ 2 - hL ^ 2)) * (2 * hL * hR) = 0 := by
      rw [hmom_rel, zero_mul]
    have hexp : (m ^ 2 * (1 / hR - 1 / hL) + g / 2 * (hR ^ 2 - hL ^ 2)) * (2 * hL * hR) =
        g * hL * hR * (hR - hL) * (hR + hL) - 2 * m ^ 2 * (hR - hL) := by
      field_simp [hhL, hhR]
      ring
    linarith
  have hm_sq : m ^ 2 * (hR - hL) = g / 2 * hL * hR * (hR + hL) * (hR - hL) := by linarith
  have hLhs : -dc * (swEnergy g b V_R - swEnergy g b V_L) +
      (swLitEnergyFlux g b V_R - swLitEnergyFlux g b V_L) =
      m ^ 3 / 2 * (1 / hR ^ 2 - 1 / hL ^ 2) + g * m * (hR - hL) := by
    simp only [swEnergy_def, swLitEnergyFlux_def, swEnergyFlux_def]
    change -dc * (hR * (uR ^ 2 / 2) + g / 2 * hR ^ 2 + b * hR -
        (hL * (uL ^ 2 / 2) + g / 2 * hL ^ 2 + b * hL)) +
      (g * uR * hR * (hR + b) + hR * (uR ^ 3 / 2) + (1 - g) * b * hR * uR -
        (g * uL * hL * (hL + b) + hL * (uL ^ 3 / 2) + (1 - g) * b * hL * uL)) = _
    rw [huL, huR]
    have hkill : dc * (hR - hL) * (g / 2 * hL * hR * (hL + hR) - m ^ 2) = 0 := by
      have : g / 2 * hL * hR * (hL + hR) * (hR - hL) - m ^ 2 * (hR - hL) = 0 := by linarith
      calc dc * (hR - hL) * (g / 2 * hL * hR * (hL + hR) - m ^ 2)
          = dc * (g / 2 * hL * hR * (hL + hR) * (hR - hL) - m ^ 2 * (hR - hL)) := by ring
        _ = 0 := by rw [this, mul_zero]
    field_simp [hhL, hhR]
    linear_combination 2 * hL * hR * hkill
  rw [hLhs]
  have hid : m ^ 3 * (hL ^ 2 - hR ^ 2) + 2 * g * m * (hR - hL) * hL ^ 2 * hR ^ 2 =
      -g * m * (hR - hL) ^ 3 * (hL * hR / 2) := by
    have h1 : m ^ 3 * (hL ^ 2 - hR ^ 2) = -(m * (hL + hR)) * (m ^ 2 * (hR - hL)) := by ring
    rw [h1, hm_sq]
    ring
  field_simp [hhL, hhR]
  linarith

private lemma twoShock_rankineHugoniot {g : ℝ} {V_L V_R : Fin 2 → ℝ}
    (hg : 0 < g) (hS2 : IsTwoShock g V_L V_R) :
    let dc := twoShockSpeed g (V_L 0) (V_L 1) (V_R 0);
    IsRankineHugoniotJump g dc V_L V_R ∧
      PDE.ShallowWater.swEigenvalues g V_R 1 < dc ∧
      dc < PDE.ShallowWater.swEigenvalues g V_L 1 := by
  rcases hS2 with ⟨hhR, hhRL, huR⟩
  have hhL : 0 < V_L 0 := hhR.trans hhRL
  set hL := V_L 0
  set uL := V_L 1
  set hR := V_R 0
  set K := Real.sqrt (g / 2 * (1 / hR + 1 / hL))
  set S := Real.sqrt (g * (hR + hL) * hR / (2 * hL))
  set dc := twoShockSpeed g hL uL hR
  have hdc_def : dc = uL + S := rfl
  have huR_eq : V_R 1 = uL - K * (hL - hR) := by
    simpa [twoShockVelocity_def, K] using huR
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hK_sq : K ^ 2 = g / 2 * (1 / hR + 1 / hL) := Real.sq_sqrt (by positivity)
  have hS_eq : S = K * hR := by
    have hmul : g * (hR + hL) * hR / (2 * hL) = g / 2 * (1 / hR + 1 / hL) * hR ^ 2 := by
      field_simp [hhR.ne', hhL.ne']; ring
    rw [show S = Real.sqrt (g * (hR + hL) * hR / (2 * hL)) from rfl, hmul,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hhR.le]
  have hmass : dc * (hR - hL) = hR * V_R 1 - hL * uL := by
    rw [hdc_def, hS_eq, huR_eq]
    ring
  have hmom : dc * (hR * V_R 1 - hL * uL) =
      (hR * V_R 1 ^ 2 + g / 2 * hR ^ 2) - (hL * uL ^ 2 + g / 2 * hL ^ 2) := by
    rw [hdc_def, hS_eq, huR_eq]
    have hdiff : (uL + K * hR) * (hR * (uL - K * (hL - hR)) - hL * uL) -
        ((hR * (uL - K * (hL - hR)) ^ 2 + g / 2 * hR ^ 2) - (hL * uL ^ 2 + g / 2 * hL ^ 2)) =
        (hL - hR) * (g / 2 * (hL + hR) - K ^ 2 * hR * hL) := by ring
    have hzero : g / 2 * (hL + hR) - K ^ 2 * hR * hL = 0 := by
      rw [hK_sq]; field_simp [hhR.ne', hhL.ne']; ring
    rw [hzero, mul_zero] at hdiff
    linarith
  have heigR : PDE.ShallowWater.swEigenvalues g V_R 1 < dc := by
    rw [PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.waveSpeed_def, hdc_def, hS_eq, huR_eq]
    have hK_gt : Real.sqrt (g * hR) < K * hL := by
      have h1 : g * hR < g / 2 * (1 / hR + 1 / hL) * hL ^ 2 := by
        have hdiff : g / 2 * (1 / hR + 1 / hL) * hL ^ 2 - g * hR =
            g * (hL - hR) * (hL + 2 * hR) / (2 * hR) := by
          field_simp [hhR.ne', hhL.ne']; ring
        have hpos : 0 < g * (hL - hR) * (hL + 2 * hR) / (2 * hR) := by
          have : 0 < hL - hR := sub_pos.mpr hhRL
          positivity
        linarith
      calc Real.sqrt (g * hR) < Real.sqrt (K ^ 2 * hL ^ 2) := by
            rw [hK_sq]; exact Real.sqrt_lt_sqrt (by positivity) h1
        _ = K * hL := by rw [← mul_pow, Real.sqrt_sq (by positivity)]
    linarith
  have heigL : dc < PDE.ShallowWater.swEigenvalues g V_L 1 := by
    rw [PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.waveSpeed_def, hdc_def, hS_eq]
    have hK_lt : K * hR < Real.sqrt (g * hL) := by
      have h1 : g / 2 * (1 / hR + 1 / hL) * hR ^ 2 < g * hL := by
        have hdiff : g * hL - g / 2 * (1 / hR + 1 / hL) * hR ^ 2 =
            g * (hL - hR) * (2 * hL + hR) / (2 * hL) := by
          field_simp [hhR.ne', hhL.ne']; ring
        have hpos : 0 < g * (hL - hR) * (2 * hL + hR) / (2 * hL) := by
          have : 0 < hL - hR := sub_pos.mpr hhRL
          positivity
        linarith
      calc K * hR = Real.sqrt (K ^ 2 * hR ^ 2) := by
            rw [← mul_pow, Real.sqrt_sq (by positivity)]
        _ < Real.sqrt (g * hL) := by rw [hK_sq]; exact Real.sqrt_lt_sqrt (by positivity) h1
    linarith
  exact ⟨⟨hmass, hmom⟩, heigR, heigL⟩

/-- An admissible $1$-shock satisfies `IsLaxShock`. -/
theorem isOneShock_isLaxShock {g : ℝ} {V_L V_R : Fin 2 → ℝ} (hg : 0 < g)
    (hS1 : IsOneShock g V_L V_R) :
    IsLaxShock g (oneShockSpeed g (V_L 0) (V_L 1) (V_R 0)) V_L V_R := by
  have ⟨hRH, hlR, hlL⟩ := isOneShock_rankineHugoniot hg hS1
  have hhL : 0 < V_L 0 := hS1.1
  have hhR : 0 < V_R 0 := hhL.trans hS1.2.1
  rw [PDE.ShallowWater.swFlux_primToCons g hhR.ne',
    PDE.ShallowWater.swFlux_primToCons g hhL.ne'] at hRH
  refine ⟨⟨?_, ?_⟩, hhL, hhR, Or.inl ⟨hlR, hlL⟩⟩
  · have h0 := congrArg (fun f : Fin 2 → ℝ ↦ f 0) hRH
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      PDE.ShallowWater.primToCons_zero, Matrix.cons_val_zero] at h0
    linarith
  · have h1 := congrArg (fun f : Fin 2 → ℝ ↦ f 1) hRH
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      PDE.ShallowWater.primToCons_one, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith

/-- An admissible $2$-shock satisfies `IsLaxShock`. -/
theorem isTwoShock_isLaxShock {g : ℝ} {V_L V_R : Fin 2 → ℝ} (hg : 0 < g)
    (hS2 : IsTwoShock g V_L V_R) :
    IsLaxShock g (twoShockSpeed g (V_L 0) (V_L 1) (V_R 0)) V_L V_R := by
  have ⟨hRH, hlR, hlL⟩ := twoShock_rankineHugoniot hg hS2
  exact ⟨hRH, hS2.1.trans hS2.2.1, hS2.1, Or.inr ⟨hlR, hlL⟩⟩

/-- Any `IsLaxShock` is either an admissible $1$-shock at `oneShockSpeed` or an admissible
$2$-shock at `twoShockSpeed`. -/
theorem isLaxShock_iff_oneOrTwoShock {g dc : ℝ} {V_L V_R : Fin 2 → ℝ} (hg : 0 < g) :
    IsLaxShock g dc V_L V_R ↔
      (IsOneShock g V_L V_R ∧ dc = oneShockSpeed g (V_L 0) (V_L 1) (V_R 0)) ∨
      (IsTwoShock g V_L V_R ∧ dc = twoShockSpeed g (V_L 0) (V_L 1) (V_R 0)) := by
  constructor
  · rintro ⟨⟨hmass, hmom⟩, hhL, hhR, hLax⟩
    set hL := V_L 0
    set uL := V_L 1
    set hR := V_R 0
    set uR := V_R 1
    set m := hL * (uL - dc)
    have hmR : hR * (uR - dc) = m := by dsimp [m]; linarith
    have huL : uL = dc + m / hL := by field_simp [hhL.ne']; linarith
    have huR : uR = dc + m / hR := by field_simp [hhR.ne']; linarith
    have hmom_rel : (hR - hL) * (g / 2 * hL * hR * (hL + hR) - m ^ 2) = 0 := by
      have h1 : hR * (uR - dc) ^ 2 - hL * (uL - dc) ^ 2 + g / 2 * (hR ^ 2 - hL ^ 2) = 0 := by
        have hexp : hR * (uR - dc) ^ 2 - hL * (uL - dc) ^ 2 + g / 2 * (hR ^ 2 - hL ^ 2) =
            ((hR * uR ^ 2 + g / 2 * hR ^ 2) - (hL * uL ^ 2 + g / 2 * hL ^ 2) -
              dc * (hR * uR - hL * uL)) -
            dc * ((hR * uR - hL * uL) - dc * (hR - hL)) := by ring
        rw [hexp, hmass, hmom]; ring
      rw [huL, huR] at h1
      have h2 : (hR * (dc + m / hR - dc) ^ 2 - hL * (dc + m / hL - dc) ^ 2 +
          g / 2 * (hR ^ 2 - hL ^ 2)) * (2 * hL * hR) =
          (hR - hL) * (g * hL * hR * (hL + hR) - 2 * m ^ 2) := by
        field_simp [hhL.ne', hhR.ne']; ring
      rw [h1, zero_mul] at h2
      linarith
    have hne : hR ≠ hL := by
      intro heq
      have hmeq : m = hL * (uR - dc) := by rw [← heq]; exact hmR.symm
      have hu_eq : uR = uL := by
        have : hL * (uR - uL) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hhL.ne')
      have hV_eq : V_R = V_L := by ext i; fin_cases i <;> assumption
      rw [hV_eq] at hLax
      rcases hLax with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have hm_sq : m ^ 2 = g / 2 * hL * hR * (hL + hR) := by
      have hzero : g / 2 * hL * hR * (hL + hR) - m ^ 2 = 0 :=
        (mul_eq_zero.mp hmom_rel).resolve_left (sub_ne_zero.mpr hne)
      linarith
    have hm_ne : m ≠ 0 := by
      intro hm0
      rw [hm0] at hm_sq
      have hpos : 0 < g / 2 * hL * hR * (hL + hR) := by positivity
      linarith
    rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
    · right
      have hL1 : ¬ (PDE.ShallowWater.swEigenvalues g V_R 0 < dc ∧
          dc < PDE.ShallowWater.swEigenvalues g V_L 0) := by
        rintro ⟨_, hlt⟩
        rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def] at hlt
        have hsqrt : 0 ≤ Real.sqrt (g * hL) := Real.sqrt_nonneg _
        have hudc : uL - dc < 0 := by
          have : hL * (uL - dc) < 0 := hm_neg
          nlinarith
        linarith
      have hLax2 : PDE.ShallowWater.swEigenvalues g V_R 1 < dc ∧
          dc < PDE.ShallowWater.swEigenvalues g V_L 1 := hLax.resolve_left hL1
      rw [PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.waveSpeed_def,
        PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.waveSpeed_def] at hLax2
      have hdc_uL : 0 < dc - uL := by
        have : hL * (uL - dc) < 0 := hm_neg
        nlinarith
      have hdc_lt : dc - uL < Real.sqrt (g * hL) := by linarith [hLax2.2]
      have hm_lt_sq : m ^ 2 < g * hL ^ 3 := by
        have h1 : (-m / hL) ^ 2 < Real.sqrt (g * hL) ^ 2 := by
          have heq : -m / hL = dc - uL := by dsimp [m]; field_simp [hhL.ne']; ring
          rw [heq]
          exact sq_lt_sq' (by linarith) hdc_lt
        rw [Real.sq_sqrt (by positivity)] at h1
        rw [div_pow, neg_sq, div_lt_iff₀ (by positivity)] at h1
        linarith
      have hhRL : hR < hL := by
        rw [hm_sq] at hm_lt_sq
        have hdiff : 0 < g * hL * ((hL - hR) * (2 * hL + hR)) / 2 := by linarith
        by_contra! hle
        have hnonpos : (hL - hR) * (2 * hL + hR) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
        have : g * hL * ((hL - hR) * (2 * hL + hR)) / 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg.le hhL.le) hnonpos) (by norm_num)
        linarith
      have hm_val : m = -Real.sqrt (g / 2 * hL * hR * (hL + hR)) := by
        have hneg_pos : 0 < -m := neg_pos.mpr hm_neg
        have hsq : (-m) ^ 2 = g / 2 * hL * hR * (hL + hR) := by linarith
        have := congrArg Real.sqrt hsq
        rw [Real.sqrt_sq hneg_pos.le] at this
        linarith
      have hS_eq : Real.sqrt (g * (hR + hL) * hR / (2 * hL)) = -m / hL := by
        have hrad : g * (hR + hL) * hR / (2 * hL) = (-m / hL) ^ 2 := by
          rw [div_pow, neg_sq, hm_sq]
          field_simp [hhL.ne', hhR.ne']; ring
        rw [hrad, Real.sqrt_sq (by have := neg_pos.mpr hm_neg; positivity)]
      have hK_eq : Real.sqrt (g / 2 * (1 / hR + 1 / hL)) = -m / (hL * hR) := by
        have hrad : g / 2 * (1 / hR + 1 / hL) = (-m / (hL * hR)) ^ 2 := by
          rw [div_pow, neg_sq, hm_sq]
          field_simp [hhL.ne', hhR.ne']
        rw [hrad, Real.sqrt_sq (by have := neg_pos.mpr hm_neg; positivity)]
      refine ⟨⟨hhR, hhRL, ?_⟩, ?_⟩
      · rw [twoShockVelocity_def, hK_eq]
        change uR = uL - -m / (hL * hR) * (hL - hR)
        rw [huL, huR]
        field_simp [hhL.ne', hhR.ne']; ring
      · rw [twoShockSpeed_def, hS_eq]
        rw [huL]
        field_simp [hhL.ne']; ring
    · left
      have hL2 : ¬ (PDE.ShallowWater.swEigenvalues g V_R 1 < dc ∧
          dc < PDE.ShallowWater.swEigenvalues g V_L 1) := by
        rintro ⟨hgt, _⟩
        rw [PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.waveSpeed_def] at hgt
        have hsqrt : 0 ≤ Real.sqrt (g * hR) := Real.sqrt_nonneg _
        have hudc : 0 < uR - dc := by
          have : 0 < hR * (uR - dc) := by linarith
          nlinarith
        linarith
      have hLax1 : PDE.ShallowWater.swEigenvalues g V_R 0 < dc ∧
          dc < PDE.ShallowWater.swEigenvalues g V_L 0 := hLax.resolve_right hL2
      rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def,
        PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def] at hLax1
      have hlt_dc : Real.sqrt (g * hL) < uL - dc := by linarith [hLax1.2]
      have hm_gt_sq : g * hL ^ 3 < m ^ 2 := by
        have h1 : Real.sqrt (g * hL) ^ 2 < (m / hL) ^ 2 := by
          have heq : m / hL = uL - dc := by dsimp [m]; field_simp [hhL.ne']
          rw [heq]
          exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (g * hL)]) hlt_dc
        rw [Real.sq_sqrt (by positivity), div_pow, lt_div_iff₀ (by positivity)] at h1
        linarith
      have hhLR : hL < hR := by
        rw [hm_sq] at hm_gt_sq
        have hdiff : 0 < g * hL * ((hR - hL) * (2 * hL + hR)) / 2 := by linarith
        by_contra! hle
        have hnonpos : (hR - hL) * (2 * hL + hR) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
        have : g * hL * ((hR - hL) * (2 * hL + hR)) / 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg.le hhL.le) hnonpos) (by norm_num)
        linarith
      have hS_eq : Real.sqrt (g * (hR + hL) * hR / (2 * hL)) = m / hL := by
        have hrad : g * (hR + hL) * hR / (2 * hL) = (m / hL) ^ 2 := by
          rw [div_pow, hm_sq]; field_simp [hhL.ne', hhR.ne']; ring
        rw [hrad, Real.sqrt_sq (by positivity)]
      have hK_eq : Real.sqrt (g / 2 * (1 / hR + 1 / hL)) = m / (hL * hR) := by
        have hrad : g / 2 * (1 / hR + 1 / hL) = (m / (hL * hR)) ^ 2 := by
          rw [div_pow, hm_sq]; field_simp [hhL.ne', hhR.ne']
        rw [hrad, Real.sqrt_sq (by positivity)]
      refine ⟨⟨hhL, hhLR, ?_⟩, ?_⟩
      · rw [oneShockVelocity_def, hK_eq]
        change uR = uL - m / (hL * hR) * (hR - hL)
        rw [huL, huR]
        field_simp [hhL.ne', hhR.ne']; ring
      · rw [oneShockSpeed_def, hS_eq]
        rw [huL]
        field_simp [hhL.ne']; ring
  · rintro (⟨hS1, rfl⟩ | ⟨hS2, rfl⟩)
    · exact isOneShock_isLaxShock hg hS1
    · exact isTwoShock_isLaxShock hg hS2

/-- Every Lax shock has strictly negative energy production `-dc * (η(V_R) - η(V_L)) +
(Q_lit(V_R) - Q_lit(V_L)) < 0`. -/
theorem isLaxShock_energyProd_neg {g b dc : ℝ} {V_L V_R : Fin 2 → ℝ}
    (hg : 0 < g) (hLax : IsLaxShock g dc V_L V_R) :
    -dc * (swEnergy g b V_R - swEnergy g b V_L) +
        (swLitEnergyFlux g b V_R - swLitEnergyFlux g b V_L) < 0 := by
  have hhL : 0 < V_L 0 := hLax.2.1
  have hhR : 0 < V_R 0 := hLax.2.2.1
  rw [shockEnergyProduction_eq_neg_mass hhL.ne' hhR.ne' hLax.1]
  rcases (isLaxShock_iff_oneOrTwoShock hg).mp hLax with ⟨hS1, rfl⟩ | ⟨hS2, rfl⟩
  · have hm_pos : 0 < V_L 0 * (V_L 1 - oneShockSpeed g (V_L 0) (V_L 1) (V_R 0)) := by
      rw [oneShockSpeed_def]
      have hsq : 0 < Real.sqrt (g * (V_R 0 + V_L 0) * V_R 0 / (2 * V_L 0)) :=
        Real.sqrt_pos.mpr (by positivity)
      have h1 : V_L 1 - (V_L 1 - Real.sqrt (g * (V_R 0 + V_L 0) * V_R 0 / (2 * V_L 0))) =
          Real.sqrt (g * (V_R 0 + V_L 0) * V_R 0 / (2 * V_L 0)) := by ring
      rw [h1]
      exact mul_pos hhL hsq
    have hdiff : 0 < V_R 0 - V_L 0 := sub_pos.mpr hS1.2.1
    exact div_neg_of_neg_of_pos (by nlinarith [pow_pos hdiff 3, mul_pos hg hm_pos]) (by positivity)
  · have hm_neg : V_L 0 * (V_L 1 - twoShockSpeed g (V_L 0) (V_L 1) (V_R 0)) < 0 := by
      rw [twoShockSpeed_def]
      have hsq : 0 < Real.sqrt (g * (V_R 0 + V_L 0) * V_R 0 / (2 * V_L 0)) :=
        Real.sqrt_pos.mpr (by positivity)
      have h1 : V_L 1 - (V_L 1 + Real.sqrt (g * (V_R 0 + V_L 0) * V_R 0 / (2 * V_L 0))) =
          -Real.sqrt (g * (V_R 0 + V_L 0) * V_R 0 / (2 * V_L 0)) := by ring
      rw [h1]
      nlinarith
    have hdiff : V_R 0 - V_L 0 < 0 := sub_neg.mpr hS2.2.1
    have hpow : (V_R 0 - V_L 0) ^ 3 < 0 := Odd.pow_neg (by decide) hdiff
    have hpos_num : 0 < (-g * (V_L 0 * (V_L 1 - twoShockSpeed g (V_L 0) (V_L 1) (V_R 0)))) *
        (-(V_R 0 - V_L 0) ^ 3) :=
      mul_pos (by nlinarith) (neg_pos.mpr hpow)
    have hnum_neg : -g * (V_L 0 * (V_L 1 - twoShockSpeed g (V_L 0) (V_L 1) (V_R 0))) *
        (V_R 0 - V_L 0) ^ 3 < 0 := by linarith
    exact div_neg_of_neg_of_pos hnum_neg (by positivity)

end SmoothAndShocks

/-! ### 2. Leibniz's rule on smooth PDE strips and centered rarefaction sectors -/

section StripEnergyRates

/-- Mean-value-theorem right-derivative criterion: if `F` is continuous on `[τ, τ + δ)`,
differentiable on `(τ, τ + δ)` with derivative `F'`, and `F'(s) → d` as `s → τ⁺`, then `F` has
right derivative `d` at `τ`. -/
lemma hasDerivWithinAt_Ici_of_tendsto_deriv {F F' : ℝ → ℝ} {τ δ d : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn F (Ico τ (τ + δ)))
    (hderiv : ∀ s ∈ Ioo τ (τ + δ), HasDerivAt F (F' s) s)
    (htend : Tendsto F' (𝓝[>] τ) (𝓝 d)) :
    HasDerivWithinAt F d (Ici τ) τ := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have heq : (𝓝[>] τ) = (𝓝[Ioi τ] τ) := rfl
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨r₁, hr₁, hball⟩ := (Metric.tendsto_nhdsWithin_nhds.mp htend) ε hε
  refine ⟨min r₁ δ, lt_min hr₁ hδ, fun t ht_mem ht_dist ↦ ?_⟩
  rw [Set.mem_sdiff] at ht_mem
  have hτ_lt : τ < t :=
    lt_of_le_of_ne (mem_Ici.mp ht_mem.1) (Ne.symm (mem_singleton_iff.mp.mt ht_mem.2))
  have ht_lt : t < τ + δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ_lt)] at ht_dist
    linarith [min_le_right r₁ δ]
  have ht_r1 : t - τ < r₁ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ_lt)] at ht_dist
    exact lt_of_lt_of_le ht_dist (min_le_left r₁ δ)
  have hcont_Icc : ContinuousOn F (Icc τ t) :=
    hcont.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt ht_lt⟩
  have hdiff_Ioo : ∀ s ∈ Ioo τ t, HasDerivAt F (F' s) s :=
    fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans ht_lt⟩
  obtain ⟨s, hs_mem, hs_slope⟩ := exists_hasDerivAt_eq_slope F F' hτ_lt hcont_Icc hdiff_Ioo
  rw [slope_def_field, ← hs_slope]
  refine hball hs_mem.1 ?_
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_mem.1)]
  exact (sub_lt_sub_right hs_mem.2 τ).trans ht_r1

private lemma hasDerivAt_fin2_apply {f : ℝ → Fin 2 → ℝ} {df : Fin 2 → ℝ} {t : ℝ}
    (hf : HasDerivAt f df t) (i : Fin 2) :
    HasDerivAt (fun s ↦ f s i) (df i) t := by
  have h := (hasDerivAt_const t
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i)).clm_apply hf
  exact h.congr_deriv (by simp)

private lemma hasDerivAt_swEnergy_comp_vec {g b : ℝ} {f : ℝ → Fin 2 → ℝ} {df : Fin 2 → ℝ} {t : ℝ}
    (hf : HasDerivAt f df t) :
    HasDerivAt (fun s ↦ swEnergy g b (f s))
      (df 0 * (f t 1 ^ 2 / 2 + g * f t 0 + b) + f t 0 * f t 1 * df 1) t := by
  have hf0 : HasDerivAt (fun s ↦ f s 0) (df 0) t := hasDerivAt_fin2_apply hf 0
  have hf1 : HasDerivAt (fun s ↦ f s 1) (df 1) t := hasDerivAt_fin2_apply hf 1
  have h1 : HasDerivAt (fun s ↦ f s 0 * (f s 1 ^ 2 / 2))
      (df 0 * (f t 1 ^ 2 / 2) + f t 0 * ((2 * f t 1 * df 1) / 2)) t :=
    hf0.fun_mul (((hf1.fun_pow 2).div_const 2).congr_deriv (by simp))
  have h2 : HasDerivAt (fun s ↦ g / 2 * f s 0 ^ 2) (g / 2 * (2 * f t 0 * df 0)) t :=
    ((hf0.fun_pow 2).const_mul (g / 2)).congr_deriv (by simp)
  have h3 : HasDerivAt (fun s ↦ b * f s 0) (b * df 0) t := hf0.const_mul b
  refine ((h1.fun_add h2).fun_add h3).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    |>.congr_deriv (by ring)
  simp [swEnergy_def]

private lemma hasDerivAt_swLitEnergyFlux_comp_vec {g b : ℝ} {f : ℝ → Fin 2 → ℝ}
    {df : Fin 2 → ℝ} {x : ℝ} (hf : HasDerivAt f df x) :
    HasDerivAt (fun y ↦ swLitEnergyFlux g b (f y))
      ((2 * g * f x 0 * f x 1 + b * f x 1 + f x 1 ^ 3 / 2) * df 0 +
        (3 / 2 * f x 0 * f x 1 ^ 2 + g * f x 0 ^ 2 + b * f x 0) * df 1) x := by
  have hf0 : HasDerivAt (fun y ↦ f y 0) (df 0) x := hasDerivAt_fin2_apply hf 0
  have hf1 : HasDerivAt (fun y ↦ f y 1) (df 1) x := hasDerivAt_fin2_apply hf 1
  have h1 : HasDerivAt (fun y ↦ g * f y 1 * f y 0 * (f y 0 + b))
      (((0 * f x 1 + g * df 1) * f x 0 + g * f x 1 * df 0) * (f x 0 + b) +
        g * f x 1 * f x 0 * (df 0 + 0)) x :=
    (((hasDerivAt_const x g).fun_mul hf1).fun_mul hf0).fun_mul
      (hf0.fun_add (hasDerivAt_const x b))
  have h2 : HasDerivAt (fun y ↦ f y 0 * (f y 1 ^ 3 / 2))
      (df 0 * (f x 1 ^ 3 / 2) + f x 0 * ((3 * f x 1 ^ 2 * df 1) / 2)) x :=
    hf0.fun_mul (((hf1.fun_pow 3).div_const 2).congr_deriv (by simp))
  have h3 : HasDerivAt (fun y ↦ (1 - g) * b * f y 0 * f y 1)
      ((1 - g) * b * df 0 * f x 1 + (1 - g) * b * f x 0 * df 1) x := by
    have h0 := (hf0.const_mul ((1 - g) * b)).fun_mul hf1
    exact h0.congr_deriv (by ring)
  refine ((h1.fun_add h2).fun_add h3).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    |>.congr_deriv (by ring)
  simp [swLitEnergyFlux_def, swEnergyFlux_def]

private lemma smoothSW_lit_conservation {g b x t : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hSW : IsSmoothSWOn g W U) (hxt : (x, t) ∈ U) :
    let D := fderiv ℝ (fun q : ℝ × ℝ ↦ W q.1 q.2) (x, t)
    let df_t := D (0, 1)
    let df_x := D (1, 0)
    let ηt := df_t 0 * (W x t 1 ^ 2 / 2 + g * W x t 0 + b) + W x t 0 * W x t 1 * df_t 1
    let Qx := (2 * g * W x t 0 * W x t 1 + b * W x t 1 + W x t 1 ^ 3 / 2) * df_x 0 +
      (3 / 2 * W x t 0 * W x t 1 ^ 2 + g * W x t 0 ^ 2 + b * W x t 0) * df_x 1
    ηt + Qx = 0 := by
  obtain ⟨_, ht, hx, ut, ux, hht, hhx, hut, hux, hmass, hmom⟩ := hSW.2 x t hxt
  have hW_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ W q.1 q.2)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ W q.1 q.2) (x, t)) (x, t) :=
    ((hSW.1.differentiableOn (by simp) (x, t) hxt).differentiableAt
      (hU.mem_nhds hxt)).hasFDerivAt
  have hdt : HasDerivAt (fun s ↦ W x s) (fderiv ℝ (fun q : ℝ × ℝ ↦ W q.1 q.2) (x, t) (0, 1)) t := by
    have hpath : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact hW_fd.comp_hasDerivAt t hpath
  have hdx : HasDerivAt (fun y ↦ W y t) (fderiv ℝ (fun q : ℝ × ℝ ↦ W q.1 q.2) (x, t) (1, 0)) x := by
    have hpath : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    exact hW_fd.comp_hasDerivAt x hpath
  have hht' : fderiv ℝ (fun q : ℝ × ℝ ↦ W q.1 q.2) (x, t) (0, 1) 0 = ht :=
    (hasDerivAt_fin2_apply hdt 0).unique hht
  have hut' : fderiv ℝ (fun q : ℝ × ℝ ↦ W q.1 q.2) (x, t) (0, 1) 1 = ut :=
    (hasDerivAt_fin2_apply hdt 1).unique hut
  have hhx' : fderiv ℝ (fun q : ℝ × ℝ ↦ W q.1 q.2) (x, t) (1, 0) 0 = hx :=
    (hasDerivAt_fin2_apply hdx 0).unique hhx
  have hux' : fderiv ℝ (fun q : ℝ × ℝ ↦ W q.1 q.2) (x, t) (1, 0) 1 = ux :=
    (hasDerivAt_fin2_apply hdx 1).unique hux
  dsimp only
  rw [hht', hut', hhx', hux']
  linear_combination W x t 1 * hmom + (g * W x t 0 + b - W x t 1 ^ 2 / 2) * hmass

/-- Leibniz's rule and conservation-law integration on an open $C^1$ shallow-water PDE strip
`{(x, t) | t ∈ Ioo τ (τ + δ), α t ≤ x ≤ β t}`: for every `t ∈ Ioo τ (τ + δ)`, the time
derivative of $\int_{\alpha(t)}^{\beta(t)} \eta(b; W(x, t))\,dx$ equals
$\beta'(t)\eta(W(\beta(t), t)) - \alpha'(t)\eta(W(\alpha(t), t)) +
Q_{\mathrm{lit}}(W(\alpha(t), t)) - Q_{\mathrm{lit}}(W(\beta(t), t))$. -/
theorem hasDerivAt_integral_strip_open {g b τ δ : ℝ} {α β α' β' : ℝ → ℝ}
    {W_ext : ℝ → ℝ → Fin 2 → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hSW : IsSmoothSWOn g W_ext U)
    (hα : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt α (α' t) t)
    (hβ : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt β (β' t) t)
    (hα'_cont : ContinuousOn α' (Ioo τ (τ + δ)))
    (hβ'_cont : ContinuousOn β' (Ioo τ (τ + δ)))
    (hle : ∀ t ∈ Ioo τ (τ + δ), α t ≤ β t)
    (hsub : ∀ t ∈ Ioo τ (τ + δ), ∀ x ∈ Icc (α t) (β t), (x, t) ∈ U) :
    ∀ t ∈ Ioo τ (τ + δ),
      HasDerivAt (fun s ↦ ∫ x in (α s)..(β s), swEnergy g b (W_ext x s))
        (β' t * swEnergy g b (W_ext (β t) t) - α' t * swEnergy g b (W_ext (α t) t) +
          swLitEnergyFlux g b (W_ext (α t) t) - swLitEnergyFlux g b (W_ext (β t) t)) t := by
  intro t₀ ht₀
  let pos : ℝ → ℝ → ℝ := fun s θ ↦ α s + θ * (β s - α s)
  let F : ℝ → ℝ → ℝ := fun s θ ↦ swEnergy g b (W_ext (pos s θ) s)
  have hIoo_mem : Ioo τ (τ + δ) ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.mp hIoo_mem
  let ε₁ := ε / 2
  have hε₁ : 0 < ε₁ := half_pos hε
  have hIcc_sub : Icc (t₀ - ε₁) (t₀ + ε₁) ⊆ Ioo τ (τ + δ) := by
    intro s hs
    refine hball_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hε_eq : ε₁ = ε / 2 := rfl
    constructor <;> linarith [hs.1, hs.2, hε, hε_eq]
  have hIcc_mem : Icc (t₀ - ε₁) (t₀ + ε₁) ∈ 𝓝 t₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hα_cont : ContinuousOn α (Icc (t₀ - ε₁) (t₀ + ε₁)) := fun s hs ↦
    (hα s (hIcc_sub hs)).continuousAt.continuousWithinAt
  have hβ_cont : ContinuousOn β (Icc (t₀ - ε₁) (t₀ + ε₁)) := fun s hs ↦
    (hβ s (hIcc_sub hs)).continuousAt.continuousWithinAt
  have hpos_mem : ∀ s ∈ Icc (t₀ - ε₁) (t₀ + ε₁), ∀ θ ∈ Icc (0 : ℝ) 1,
      (pos s θ, s) ∈ U := by
    intro s hs θ hθ
    refine hsub s (hIcc_sub hs) (pos s θ) ⟨?_, ?_⟩
    · have := mul_nonneg hθ.1 (sub_nonneg.mpr (hle s (hIcc_sub hs)))
      dsimp [pos]; linarith
    · have := mul_le_of_le_one_left (sub_nonneg.mpr (hle s (hIcc_sub hs))) hθ.2
      dsimp [pos]; linarith
  have hW_fderiv : ∀ p ∈ U,
      HasFDerivAt (fun q : ℝ × ℝ ↦ W_ext q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) p) p := fun p hp ↦
    ((hSW.1.differentiableOn (by simp) p hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  have hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W_ext p.1 p.2) U :=
    hSW.1.continuousOn
  have hW_fderiv_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) p) U :=
    (hSW.1.continuousOn_fderivWithin (fun _ hp ↦ hU.uniqueDiffWithinAt hp) (by simp)).congr
      fun p hp ↦ (fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hp)
        ((hSW.1.differentiableOn (by simp) p hp).differentiableAt (hU.mem_nhds hp))).symm
  let dη : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun V dV ↦
    dV 0 * (V 1 ^ 2 / 2 + g * V 0 + b) + V 0 * V 1 * dV 1
  let F' : ℝ → ℝ → ℝ := fun s θ ↦
    let D := fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos s θ, s)
    dη (W_ext (pos s θ) s) (D (α' s + θ * (β' s - α' s), 1))
  have hpos_cont_prod : ContinuousOn (fun p : ℝ × ℝ ↦ (pos p.1 p.2, p.1))
      (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) := by
    have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) :=
      continuous_fst.continuousOn
    have hp2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) :=
      continuous_snd.continuousOn
    have hαc := hα_cont.comp hp1 fun p hp ↦ hp.1
    have hβc := hβ_cont.comp hp1 fun p hp ↦ hp.1
    exact (hαc.fun_add (hp2.fun_mul (hβc.fun_sub hαc))).prodMk hp1
  have hF_cont_prod : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) := by
    have hWc : ContinuousOn (fun p : ℝ × ℝ ↦ W_ext (pos p.1 p.2) p.1)
        (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) :=
      hW_cont.comp hpos_cont_prod fun p hp ↦ hpos_mem p.1 hp.1 p.2 hp.2
    have h0 : ContinuousOn (fun p : ℝ × ℝ ↦ W_ext (pos p.1 p.2) p.1 0)
        (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_apply 0).comp_continuousOn hWc
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ W_ext (pos p.1 p.2) p.1 1)
        (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_apply 1).comp_continuousOn hWc
    change ContinuousOn (fun p : ℝ × ℝ ↦
      W_ext (pos p.1 p.2) p.1 0 * (W_ext (pos p.1 p.2) p.1 1 ^ 2 / 2) +
        g / 2 * W_ext (pos p.1 p.2) p.1 0 ^ 2 +
        b * W_ext (pos p.1 p.2) p.1 0)
      (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1)
    exact ((h0.fun_mul ((h1.fun_pow 2).div_const 2)).fun_add
      ((continuousOn_const (c := g / 2)).fun_mul (h0.fun_pow 2))).fun_add
      ((continuousOn_const (c := b)).fun_mul h0)
  have hF'_cont_prod : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2)
      (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) := by
    have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) :=
      continuous_fst.continuousOn
    have hp2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) :=
      continuous_snd.continuousOn
    have hα'c := (hα'_cont.mono hIcc_sub).comp hp1 fun p hp ↦ hp.1
    have hβ'c := (hβ'_cont.mono hIcc_sub).comp hp1 fun p hp ↦ hp.1
    have hvel : ContinuousOn (fun p : ℝ × ℝ ↦ (α' p.1 + p.2 * (β' p.1 - α' p.1), (1 : ℝ)))
        (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) :=
      (hα'c.fun_add (hp2.fun_mul (hβ'c.fun_sub hα'c))).prodMk continuousOn_const
    have hDc := hW_fderiv_cont.comp hpos_cont_prod fun p hp ↦ hpos_mem p.1 hp.1 p.2 hp.2
    have hDv : ContinuousOn (fun p : ℝ × ℝ ↦
        (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos p.1 p.2, p.1))
          (α' p.1 + p.2 * (β' p.1 - α' p.1), 1))
        (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) :=
      hDc.clm_apply hvel
    have hWc : ContinuousOn (fun p : ℝ × ℝ ↦ W_ext (pos p.1 p.2) p.1)
        (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) :=
      hW_cont.comp hpos_cont_prod fun p hp ↦ hpos_mem p.1 hp.1 p.2 hp.2
    have hV0 : ContinuousOn (fun p : ℝ × ℝ ↦ W_ext (pos p.1 p.2) p.1 0)
        (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_apply 0).comp_continuousOn hWc
    have hV1 : ContinuousOn (fun p : ℝ × ℝ ↦ W_ext (pos p.1 p.2) p.1 1)
        (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_apply 1).comp_continuousOn hWc
    have hd0 : ContinuousOn (fun p : ℝ × ℝ ↦
        (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos p.1 p.2, p.1))
          (α' p.1 + p.2 * (β' p.1 - α' p.1), 1) 0)
        (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_apply 0).comp_continuousOn hDv
    have hd1 : ContinuousOn (fun p : ℝ × ℝ ↦
        (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos p.1 p.2, p.1))
          (α' p.1 + p.2 * (β' p.1 - α' p.1), 1) 1)
        (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_apply 1).comp_continuousOn hDv
    change ContinuousOn (fun p : ℝ × ℝ ↦
      (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos p.1 p.2, p.1))
          (α' p.1 + p.2 * (β' p.1 - α' p.1), 1) 0 *
          (W_ext (pos p.1 p.2) p.1 1 ^ 2 / 2 + g * W_ext (pos p.1 p.2) p.1 0 + b) +
        W_ext (pos p.1 p.2) p.1 0 * W_ext (pos p.1 p.2) p.1 1 *
          (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos p.1 p.2, p.1))
            (α' p.1 + p.2 * (β' p.1 - α' p.1), 1) 1)
      (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1)
    exact (hd0.fun_mul (((hV1.fun_pow 2).div_const 2).fun_add
      ((continuousOn_const (c := g)).fun_mul hV0) |>.fun_add
        (continuousOn_const (c := b)))).fun_add
      ((hV0.fun_mul hV1).fun_mul hd1)
  have hcomp : IsCompact (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(t₀, 0), ⟨by linarith, by linarith⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨⟨sm, θm⟩, _, hm_max⟩ := hcomp.exists_isMaxOn hne hF'_cont_prod.norm
  set C := ‖F' sm θm‖ + 1
  have hF_meas : ∀ᶠ s in 𝓝 t₀, AEStronglyMeasurable (F s) (volume.restrict (uIoc 0 1)) := by
    filter_upwards [hIcc_mem] with s hs
    have hcont_θ : ContinuousOn (F s) (Icc (0 : ℝ) 1) :=
      hF_cont_prod.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦ ⟨hs, hθ⟩
    rw [uIoc_of_le zero_le_one]
    exact (hcont_θ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F t₀) volume 0 1 := by
    have ht₀_mem : t₀ ∈ Icc (t₀ - ε₁) (t₀ + ε₁) := ⟨by linarith, by linarith⟩
    have hcont_θ : ContinuousOn (F t₀) (Icc (0 : ℝ) 1) :=
      hF_cont_prod.comp (continuous_const.prodMk continuous_id).continuousOn
        fun θ hθ ↦ ⟨ht₀_mem, hθ⟩
    exact hcont_θ.intervalIntegrable_of_Icc zero_le_one
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (uIoc 0 1)) := by
    have ht₀_mem : t₀ ∈ Icc (t₀ - ε₁) (t₀ + ε₁) := ⟨by linarith, by linarith⟩
    have hcont_θ : ContinuousOn (F' t₀) (Icc (0 : ℝ) 1) :=
      hF'_cont_prod.comp (continuous_const.prodMk continuous_id).continuousOn
        fun θ hθ ↦ ⟨ht₀_mem, hθ⟩
    rw [uIoc_of_le zero_le_one]
    exact (hcont_θ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ θ ∂ volume, θ ∈ uIoc 0 1 → ∀ s ∈ Icc (t₀ - ε₁) (t₀ + ε₁), ‖F' s θ‖ ≤ C := by
    rw [uIoc_of_le zero_le_one]
    filter_upwards with θ hθ s hs
    have hθ_icc : θ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hθ
    have hle_max : ‖F' s θ‖ ≤ ‖F' sm θm‖ := by
      simpa using hm_max (show (s, θ) ∈ Icc (t₀ - ε₁) (t₀ + ε₁) ×ˢ Icc (0 : ℝ) 1 from ⟨hs, hθ_icc⟩)
    linarith
  have h_diff : ∀ᵐ θ ∂ volume, θ ∈ uIoc 0 1 → ∀ s ∈ Icc (t₀ - ε₁) (t₀ + ε₁),
      HasDerivAt (fun r ↦ F r θ) (F' s θ) s := by
    rw [uIoc_of_le zero_le_one]
    filter_upwards with θ hθ s hs
    have hθ_icc : θ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hθ
    have hs_oo := hIcc_sub hs
    have hpos_d : HasDerivAt (fun r ↦ (pos r θ, r)) (α' s + θ * (β' s - α' s), 1) s :=
      ((hα s hs_oo).fun_add (((hβ s hs_oo).fun_sub (hα s hs_oo)).const_mul θ)).prodMk
        (hasDerivAt_id s)
    have hcomp : HasDerivAt (fun r ↦ W_ext (pos r θ) r)
        ((fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos s θ, s))
          (α' s + θ * (β' s - α' s), 1)) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun r ↦ (pos r θ, r)) s
        (hW_fderiv (pos s θ, s) (hpos_mem s hs θ hθ_icc)) hpos_d
    exact hasDerivAt_swEnergy_comp_vec hcomp
  have hint_deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hIcc_mem hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff
  have hG_deriv : HasDerivAt
      (fun s ↦ (β s - α s) * ∫ θ in (0 : ℝ)..1, F s θ)
      ((β' t₀ - α' t₀) * (∫ θ in (0 : ℝ)..1, F t₀ θ) +
        (β t₀ - α t₀) * (∫ θ in (0 : ℝ)..1, F' t₀ θ)) t₀ :=
    ((hβ t₀ ht₀).fun_sub (hα t₀ ht₀)).fun_mul hint_deriv.2
  have hG_eq : ∀ s, (β s - α s) * ∫ θ in (0 : ℝ)..1, F s θ =
      ∫ x in (α s)..(β s), swEnergy g b (W_ext x s) := by
    intro s
    have h := intervalIntegral.smul_integral_comp_add_mul
      (fun x ↦ swEnergy g b (W_ext x s)) (β s - α s) (α s) (a := (0 : ℝ)) (b := 1)
    simpa [smul_eq_mul, F, pos, mul_comm _ (β s - α s)] using h
  set L := β t₀ - α t₀
  have hL_nonneg : 0 ≤ L := sub_nonneg.mpr (hle t₀ ht₀)
  have ht₀_mem : t₀ ∈ Icc (t₀ - ε₁) (t₀ + ε₁) := ⟨by linarith, by linarith⟩
  let Gθ : ℝ → ℝ := fun θ ↦ (α' t₀ + θ * (β' t₀ - α' t₀)) * swEnergy g b (W_ext (pos t₀ θ) t₀)
  let Gθ' : ℝ → ℝ := fun θ ↦
    (β' t₀ - α' t₀) * F t₀ θ +
    (α' t₀ + θ * (β' t₀ - α' t₀)) *
      (L * dη (W_ext (pos t₀ θ) t₀)
        ((fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos t₀ θ, t₀)) (1, 0)))
  have hGθ_deriv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt Gθ (Gθ' θ) θ := by
    intro θ hθ
    rw [uIcc_of_le zero_le_one] at hθ
    have hmem : (pos t₀ θ, t₀) ∈ U := hpos_mem t₀ ht₀_mem θ hθ
    have hlin : HasDerivAt (fun φ : ℝ ↦ α' t₀ + φ * (β' t₀ - α' t₀)) (β' t₀ - α' t₀) θ := by
      simpa using (hasDerivAt_const θ (α' t₀)).fun_add ((hasDerivAt_id θ).mul_const (β' t₀ - α' t₀))
    have hpos_θ : HasDerivAt (fun φ : ℝ ↦ (pos t₀ φ, t₀)) (L, 0) θ := by
      have h1 : HasDerivAt (fun φ : ℝ ↦ α t₀ + φ * L) L θ := by
        simpa [L] using (hasDerivAt_const θ (α t₀)).fun_add ((hasDerivAt_id θ).mul_const L)
      exact h1.prodMk (hasDerivAt_const θ t₀)
    have hW_θ : HasDerivAt (fun φ ↦ W_ext (pos t₀ φ) t₀)
        ((fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos t₀ θ, t₀)) (L, 0)) θ :=
      HasFDerivAt.comp_hasDerivAt (f := fun φ ↦ (pos t₀ φ, t₀)) θ
        (hW_fderiv (pos t₀ θ, t₀) hmem) hpos_θ
    have hsmul : (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos t₀ θ, t₀)) (L, 0) =
        L • (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos t₀ θ, t₀)) (1, 0) := by
      rw [← ContinuousLinearMap.map_smul]; congr 1; ext <;> simp
    have hη_θ := hasDerivAt_swEnergy_comp_vec (g := g) (b := b) hW_θ
    have hprod := hlin.fun_mul hη_θ
    refine hprod.congr_deriv ?_
    dsimp only [Gθ', F]
    rw [hsmul]
    simp only [Pi.smul_apply, smul_eq_mul, dη]
    ring
  have hGθ'_cont : ContinuousOn Gθ' (Icc (0 : ℝ) 1) := by
    have hpos_θ : ContinuousOn (fun θ ↦ (pos t₀ θ, t₀)) (Icc (0 : ℝ) 1) :=
      hpos_cont_prod.comp (continuous_const.prodMk continuous_id).continuousOn
        fun θ hθ ↦ ⟨ht₀_mem, hθ⟩
    have hF_θ : ContinuousOn (F t₀) (Icc (0 : ℝ) 1) :=
      hF_cont_prod.comp (continuous_const.prodMk continuous_id).continuousOn
        fun θ hθ ↦ ⟨ht₀_mem, hθ⟩
    have hW_θ : ContinuousOn (fun θ ↦ W_ext (pos t₀ θ) t₀) (Icc (0 : ℝ) 1) :=
      hW_cont.comp hpos_θ fun θ hθ ↦ hpos_mem t₀ ht₀_mem θ hθ
    have hD_θ := hW_fderiv_cont.comp hpos_θ fun θ hθ ↦ hpos_mem t₀ ht₀_mem θ hθ
    have hDx_θ : ContinuousOn (fun θ ↦
        (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos t₀ θ, t₀)) (1, 0)) (Icc (0 : ℝ) 1) :=
      hD_θ.clm_apply continuousOn_const
    have hV0 : ContinuousOn (fun θ ↦ W_ext (pos t₀ θ) t₀ 0) (Icc (0 : ℝ) 1) :=
      (continuous_apply 0).comp_continuousOn hW_θ
    have hV1 : ContinuousOn (fun θ ↦ W_ext (pos t₀ θ) t₀ 1) (Icc (0 : ℝ) 1) :=
      (continuous_apply 1).comp_continuousOn hW_θ
    have hDx0 : ContinuousOn (fun θ ↦
        (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos t₀ θ, t₀)) (1, 0) 0) (Icc (0 : ℝ) 1) :=
      (continuous_apply 0).comp_continuousOn hDx_θ
    have hDx1 : ContinuousOn (fun θ ↦
        (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos t₀ θ, t₀)) (1, 0) 1) (Icc (0 : ℝ) 1) :=
      (continuous_apply 1).comp_continuousOn hDx_θ
    have hlin : ContinuousOn (fun θ ↦ α' t₀ + θ * (β' t₀ - α' t₀)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.fun_add (continuous_id.continuousOn.fun_mul continuousOn_const)
    change ContinuousOn (fun θ ↦
      (β' t₀ - α' t₀) * F t₀ θ +
        (α' t₀ + θ * (β' t₀ - α' t₀)) *
          (L * (dη (W_ext (pos t₀ θ) t₀)
            ((fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos t₀ θ, t₀)) (1, 0)))))
      (Icc (0 : ℝ) 1)
    exact (continuousOn_const.fun_mul hF_θ).fun_add (hlin.fun_mul (continuousOn_const.fun_mul
      ((hDx0.fun_mul (((hV1.fun_pow 2).div_const 2).fun_add
        ((continuousOn_const (c := g)).fun_mul hV0) |>.fun_add
          (continuousOn_const (c := b)))).fun_add
        ((hV0.fun_mul hV1).fun_mul hDx1))))
  have hFTC1 : ∫ θ in (0 : ℝ)..1, Gθ' θ = Gθ 1 - Gθ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hGθ_deriv
      (hGθ'_cont.intervalIntegrable_of_Icc zero_le_one)
  let Qθ : ℝ → ℝ := fun θ ↦ swLitEnergyFlux g b (W_ext (pos t₀ θ) t₀)
  let Qθ' : ℝ → ℝ := fun θ ↦
    let V := W_ext (pos t₀ θ) t₀
    let dx := (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos t₀ θ, t₀)) (1, 0)
    L * ((2 * g * V 0 * V 1 + b * V 1 + V 1 ^ 3 / 2) * dx 0 +
      (3 / 2 * V 0 * V 1 ^ 2 + g * V 0 ^ 2 + b * V 0) * dx 1)
  have hQθ_deriv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt Qθ (Qθ' θ) θ := by
    intro θ hθ
    rw [uIcc_of_le zero_le_one] at hθ
    have hmem : (pos t₀ θ, t₀) ∈ U := hpos_mem t₀ ht₀_mem θ hθ
    have hpos_θ : HasDerivAt (fun φ : ℝ ↦ (pos t₀ φ, t₀)) (L, 0) θ := by
      have h1 : HasDerivAt (fun φ : ℝ ↦ α t₀ + φ * L) L θ := by
        simpa [L] using (hasDerivAt_const θ (α t₀)).fun_add ((hasDerivAt_id θ).mul_const L)
      exact h1.prodMk (hasDerivAt_const θ t₀)
    have hW_θ : HasDerivAt (fun φ ↦ W_ext (pos t₀ φ) t₀)
        ((fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos t₀ θ, t₀)) (L, 0)) θ :=
      HasFDerivAt.comp_hasDerivAt (f := fun φ ↦ (pos t₀ φ, t₀)) θ
        (hW_fderiv (pos t₀ θ, t₀) hmem) hpos_θ
    have hsmul : (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos t₀ θ, t₀)) (L, 0) =
        L • (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos t₀ θ, t₀)) (1, 0) := by
      rw [← ContinuousLinearMap.map_smul]; congr 1; ext <;> simp
    have hQ := hasDerivAt_swLitEnergyFlux_comp_vec (g := g) (b := b) hW_θ
    refine hQ.congr_deriv ?_
    dsimp only [Qθ']
    rw [hsmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hQθ'_cont : ContinuousOn Qθ' (Icc (0 : ℝ) 1) := by
    have hpos_θ : ContinuousOn (fun θ ↦ (pos t₀ θ, t₀)) (Icc (0 : ℝ) 1) :=
      hpos_cont_prod.comp (continuous_const.prodMk continuous_id).continuousOn
        fun θ hθ ↦ ⟨ht₀_mem, hθ⟩
    have hW_θ : ContinuousOn (fun θ ↦ W_ext (pos t₀ θ) t₀) (Icc (0 : ℝ) 1) :=
      hW_cont.comp hpos_θ fun θ hθ ↦ hpos_mem t₀ ht₀_mem θ hθ
    have hD_θ := hW_fderiv_cont.comp hpos_θ fun θ hθ ↦ hpos_mem t₀ ht₀_mem θ hθ
    have hDx_θ : ContinuousOn (fun θ ↦
        (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos t₀ θ, t₀)) (1, 0)) (Icc (0 : ℝ) 1) :=
      hD_θ.clm_apply continuousOn_const
    have hV0 : ContinuousOn (fun θ ↦ W_ext (pos t₀ θ) t₀ 0) (Icc (0 : ℝ) 1) :=
      (continuous_apply 0).comp_continuousOn hW_θ
    have hV1 : ContinuousOn (fun θ ↦ W_ext (pos t₀ θ) t₀ 1) (Icc (0 : ℝ) 1) :=
      (continuous_apply 1).comp_continuousOn hW_θ
    have hDx0 : ContinuousOn (fun θ ↦
        (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos t₀ θ, t₀)) (1, 0) 0) (Icc (0 : ℝ) 1) :=
      (continuous_apply 0).comp_continuousOn hDx_θ
    have hDx1 : ContinuousOn (fun θ ↦
        (fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos t₀ θ, t₀)) (1, 0) 1) (Icc (0 : ℝ) 1) :=
      (continuous_apply 1).comp_continuousOn hDx_θ
    exact continuousOn_const.fun_mul
      ((((((continuousOn_const.fun_mul hV0).fun_mul hV1).fun_add
          (continuousOn_const.fun_mul hV1)).fun_add
          ((hV1.fun_pow 3).div_const 2)).fun_mul hDx0).fun_add
        (((((continuousOn_const.fun_mul hV0).fun_mul (hV1.fun_pow 2)).fun_add
            (continuousOn_const.fun_mul (hV0.fun_pow 2))).fun_add
            (continuousOn_const.fun_mul hV0)).fun_mul hDx1))
  have hFTC2 : ∫ θ in (0 : ℝ)..1, Qθ' θ = Qθ 1 - Qθ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hQθ_deriv
      (hQθ'_cont.intervalIntegrable_of_Icc zero_le_one)
  have hpt : ∀ θ ∈ Icc (0 : ℝ) 1,
      (β' t₀ - α' t₀) * F t₀ θ + L * F' t₀ θ = Gθ' θ - Qθ' θ := by
    intro θ hθ
    have hmem : (pos t₀ θ, t₀) ∈ U := hpos_mem t₀ ht₀_mem θ hθ
    have hcons := smoothSW_lit_conservation (b := b) hU hSW hmem
    set D := fderiv ℝ (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) (pos t₀ θ, t₀)
    have hD_split : D (α' t₀ + θ * (β' t₀ - α' t₀), 1) =
        (α' t₀ + θ * (β' t₀ - α' t₀)) • D (1, 0) + D (0, 1) := by
      have hvec : (α' t₀ + θ * (β' t₀ - α' t₀), (1 : ℝ)) =
          (α' t₀ + θ * (β' t₀ - α' t₀)) • (1, 0) + (0, 1) := by ext <;> simp
      rw [hvec, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]
    dsimp only [F', Gθ', Qθ']
    change (β' t₀ - α' t₀) * F t₀ θ +
        L * dη (W_ext (pos t₀ θ) t₀) (D (α' t₀ + θ * (β' t₀ - α' t₀), 1)) = _
    rw [hD_split]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dη]
    dsimp only [D] at hcons
    linear_combination L * hcons
  have hi_G : IntervalIntegrable Gθ' volume 0 1 := hGθ'_cont.intervalIntegrable_of_Icc zero_le_one
  have hi_Q : IntervalIntegrable Qθ' volume 0 1 := hQθ'_cont.intervalIntegrable_of_Icc zero_le_one
  have hi_F : IntervalIntegrable (F t₀) volume 0 1 := hF_int
  have hi_F' : IntervalIntegrable (F' t₀) volume 0 1 := hint_deriv.1
  have hint_eq : (β' t₀ - α' t₀) * (∫ θ in (0 : ℝ)..1, F t₀ θ) +
      L * (∫ θ in (0 : ℝ)..1, F' t₀ θ) =
      (Gθ 1 - Gθ 0) - (Qθ 1 - Qθ 0) := by
    have hlin : ∫ θ in (0 : ℝ)..1, ((β' t₀ - α' t₀) * F t₀ θ + L * F' t₀ θ) =
        (β' t₀ - α' t₀) * (∫ θ in (0 : ℝ)..1, F t₀ θ) +
          L * (∫ θ in (0 : ℝ)..1, F' t₀ θ) := by
      rw [intervalIntegral.integral_add (hi_F.const_mul _) (hi_F'.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [← hlin, ← hFTC1, ← hFTC2, ← intervalIntegral.integral_sub hi_G hi_Q]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hθ
    exact hpt θ hθ
  have hG1 : Gθ 1 = β' t₀ * swEnergy g b (W_ext (β t₀) t₀) := by
    simp [Gθ, pos]
  have hG0 : Gθ 0 = α' t₀ * swEnergy g b (W_ext (α t₀) t₀) := by
    simp [Gθ, pos]
  have hQ1 : Qθ 1 = swLitEnergyFlux g b (W_ext (β t₀) t₀) := by
    simp [Qθ, pos]
  have hQ0 : Qθ 0 = swLitEnergyFlux g b (W_ext (α t₀) t₀) := by
    simp [Qθ, pos]
  have hfinal : (β' t₀ - α' t₀) * (∫ θ in (0 : ℝ)..1, F t₀ θ) +
      L * (∫ θ in (0 : ℝ)..1, F' t₀ θ) =
      β' t₀ * swEnergy g b (W_ext (β t₀) t₀) - α' t₀ * swEnergy g b (W_ext (α t₀) t₀) +
        swLitEnergyFlux g b (W_ext (α t₀) t₀) - swLitEnergyFlux g b (W_ext (β t₀) t₀) := by
    rw [hint_eq, hG1, hG0, hQ1, hQ0]; ring
  refine (hG_deriv.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (hG_eq s).symm)).congr_deriv ?_
  simpa [L] using hfinal

private lemma ae_ne_real (c : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ c := by
  simp [ae_iff]

/-- Forward derivative of the energy integral on a strip `[α(t), β(t)]` at `t = τ` when `W`
matches a $C^1$ smooth shallow-water solution `W_ext` on `Ioo (α t) (β t)` for `t ∈ Ioo τ (τ + δ)`
and `W_ext` has limiting edge states `A, B` along `α(t), β(t)` as `t → τ⁺`. Works identically
for both non-degenerate (`α τ < β τ`) and degenerate (`α τ = β τ`) strips! -/
theorem hasDerivWithinAt_strip_of_smooth {g b τ δ : ℝ} {α β α' β' : ℝ → ℝ}
    {W W_ext : ℝ → ℝ → Fin 2 → ℝ} {U : Set (ℝ × ℝ)} {A B : Fin 2 → ℝ}
    (hδ : 0 < δ) (hU : IsOpen U) (hSW : IsSmoothSWOn g W_ext U)
    (hα : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt α (α' t) t)
    (hβ : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt β (β' t) t)
    (hα'_cont : ContinuousOn α' (Ioo τ (τ + δ)))
    (hβ'_cont : ContinuousOn β' (Ioo τ (τ + δ)))
    (hα'_tend : Tendsto α' (𝓝[>] τ) (𝓝 (α' τ)))
    (hβ'_tend : Tendsto β' (𝓝[>] τ) (𝓝 (β' τ)))
    (hle : ∀ t ∈ Ico τ (τ + δ), α t ≤ β t)
    (hsub : ∀ t ∈ Ioo τ (τ + δ), ∀ x ∈ Icc (α t) (β t), (x, t) ∈ U)
    (hW_eq : ∀ t ∈ Ioo τ (τ + δ), ∀ x ∈ Ioo (α t) (β t), W x t = W_ext x t)
    (hA_tend : Tendsto (fun t ↦ W_ext (α t) t) (𝓝[>] τ) (𝓝 A))
    (hB_tend : Tendsto (fun t ↦ W_ext (β t) t) (𝓝[>] τ) (𝓝 B))
    (hcont_zero : ContinuousWithinAt
      (fun t ↦ ∫ x in (α t)..(β t), swEnergy g b (W x t)) (Ici τ) τ) :
    HasDerivWithinAt (fun t ↦ ∫ x in (α t)..(β t), swEnergy g b (W x t))
      (β' τ * swEnergy g b B - α' τ * swEnergy g b A +
        swLitEnergyFlux g b A - swLitEnergyFlux g b B) (Ici τ) τ := by
  let G : ℝ → ℝ := fun t ↦ ∫ x in (α t)..(β t), swEnergy g b (W x t)
  let G_ext : ℝ → ℝ := fun t ↦ ∫ x in (α t)..(β t), swEnergy g b (W_ext x t)
  let G' : ℝ → ℝ := fun t ↦
    β' t * swEnergy g b (W_ext (β t) t) - α' t * swEnergy g b (W_ext (α t) t) +
      swLitEnergyFlux g b (W_ext (α t) t) - swLitEnergyFlux g b (W_ext (β t) t)
  have hG_eq_oo : ∀ t ∈ Ioo τ (τ + δ), G t = G_ext t := by
    intro t ht
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le (hle t ⟨ht.1.le, ht.2⟩)]
    filter_upwards [ae_ne_real (β t)] with x hx_ne hx_mem
    have hx_oo : x ∈ Ioo (α t) (β t) := ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hx_ne⟩
    rw [hW_eq t ht x hx_oo]
  have hderiv_ext := hasDerivAt_integral_strip_open (b := b) hU hSW hα hβ hα'_cont hβ'_cont
    (fun t ht ↦ hle t ⟨ht.1.le, ht.2⟩) hsub
  have hderiv_G : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt G (G' t) t := by
    intro t ht
    have hev : G =ᶠ[𝓝 t] G_ext := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hG_eq_oo s hs
    exact (hderiv_ext t ht).congr_of_eventuallyEq hev
  have hcont_G : ContinuousOn G (Ico τ (τ + δ)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
    · exact hcont_zero.mono Ico_subset_Ici_self
    · exact (hderiv_G t ⟨ht_gt, ht.2⟩).continuousAt.continuousWithinAt
  have hη_cont : Continuous (swEnergy g b) := by
    change Continuous (fun V : Fin 2 → ℝ ↦ V 0 * (V 1 ^ 2 / 2) + g / 2 * V 0 ^ 2 + b * V 0)
    fun_prop
  have hQ_cont : Continuous (swLitEnergyFlux g b) := by
    change Continuous (fun V : Fin 2 → ℝ ↦
      (g * V 1 * V 0 * (V 0 + b) + V 0 * (V 1 ^ 3 / 2)) + (1 - g) * b * V 0 * V 1)
    fun_prop
  have htend : Tendsto G' (𝓝[>] τ)
      (𝓝 (β' τ * swEnergy g b B - α' τ * swEnergy g b A +
        swLitEnergyFlux g b A - swLitEnergyFlux g b B)) := by
    have h1 := hβ'_tend.mul (hη_cont.continuousAt.tendsto.comp hB_tend)
    have h2 := hα'_tend.mul (hη_cont.continuousAt.tendsto.comp hA_tend)
    have h3 := hQ_cont.continuousAt.tendsto.comp hA_tend
    have h4 := hQ_cont.continuousAt.tendsto.comp hB_tend
    exact ((h1.sub h2).add h3).sub h4
  exact hasDerivWithinAt_Ici_of_tendsto_deriv hδ hcont_G hderiv_G htend

/-- Self-similar $2$-rarefaction fan state $(h(\xi), u(\xi))$ along similarity ray $\xi = x / t$
emanating from $(h_1, u_1)$. -/
@[expose] def rarefactionTwoFan (g h₁ u₁ ξ : ℝ) : Fin 2 → ℝ :=
  let dm := u₁ - 2 * Real.sqrt (g * h₁)
  ![(ξ - dm) ^ 2 / (9 * g), (dm + 2 * ξ) / 3]

theorem rarefactionTwoFan_def (g h₁ u₁ ξ : ℝ) :
    rarefactionTwoFan g h₁ u₁ ξ =
      let dm := u₁ - 2 * Real.sqrt (g * h₁)
      ![(ξ - dm) ^ 2 / (9 * g), (dm + 2 * ξ) / 3] := rfl

@[simp, grind =] theorem rarefactionTwoFan_zero (g h₁ u₁ ξ : ℝ) :
    rarefactionTwoFan g h₁ u₁ ξ 0 = (ξ - (u₁ - 2 * Real.sqrt (g * h₁))) ^ 2 / (9 * g) := rfl

@[simp, grind =] theorem rarefactionTwoFan_one (g h₁ u₁ ξ : ℝ) :
    rarefactionTwoFan g h₁ u₁ ξ 1 = (u₁ - 2 * Real.sqrt (g * h₁) + 2 * ξ) / 3 := rfl

theorem rarefactionTwoFan_left_eq {g h₁ u₁ : ℝ} (hg : 0 < g) (hh₁ : 0 ≤ h₁) :
    rarefactionTwoFan g h₁ u₁ (u₁ + Real.sqrt (g * h₁)) = ![h₁, u₁] := by
  have hsq : Real.sqrt (g * h₁) ^ 2 = g * h₁ := Real.sq_sqrt (mul_nonneg hg.le hh₁)
  ext i; fin_cases i
  · change rarefactionTwoFan g h₁ u₁ (u₁ + Real.sqrt (g * h₁)) 0 = ![h₁, u₁] 0
    rw [rarefactionTwoFan_zero, Matrix.cons_val_zero]
    have hexp : (u₁ + Real.sqrt (g * h₁) - (u₁ - 2 * Real.sqrt (g * h₁))) ^ 2 =
        9 * (g * h₁) := by
      calc (u₁ + Real.sqrt (g * h₁) - (u₁ - 2 * Real.sqrt (g * h₁))) ^ 2
          = 9 * Real.sqrt (g * h₁) ^ 2 := by ring
        _ = 9 * (g * h₁) := by rw [hsq]
    rw [hexp]
    field_simp [hg.ne']
  · change rarefactionTwoFan g h₁ u₁ (u₁ + Real.sqrt (g * h₁)) 1 = ![h₁, u₁] 1
    rw [rarefactionTwoFan_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

theorem rarefactionTwoFan_right_eq {g : ℝ} {V₁ V₂ : Fin 2 → ℝ} (hg : 0 < g)
    (hR2 : IsTwoRarefaction g V₁ V₂) :
    rarefactionTwoFan g (V₁ 0) (V₁ 1) (V₂ 1 + Real.sqrt (g * V₂ 0)) = V₂ := by
  rcases hR2 with ⟨hh₁, hh12, hu₂⟩
  rw [twoRarefactionVelocity_def] at hu₂
  have hh₂ : 0 < V₂ 0 := hh₁.trans hh12
  have hsq : Real.sqrt (g * V₂ 0) ^ 2 = g * V₂ 0 := Real.sq_sqrt (mul_nonneg hg.le hh₂.le)
  ext i; fin_cases i
  · change rarefactionTwoFan g (V₁ 0) (V₁ 1) (V₂ 1 + Real.sqrt (g * V₂ 0)) 0 = V₂ 0
    rw [rarefactionTwoFan_zero]
    have hdiff : V₂ 1 + Real.sqrt (g * V₂ 0) - (V₁ 1 - 2 * Real.sqrt (g * V₁ 0)) =
        3 * Real.sqrt (g * V₂ 0) := by linarith
    rw [hdiff]
    have hexp : (3 * Real.sqrt (g * V₂ 0)) ^ 2 = 9 * (g * V₂ 0) := by
      calc (3 * Real.sqrt (g * V₂ 0)) ^ 2 = 9 * Real.sqrt (g * V₂ 0) ^ 2 := by ring
        _ = 9 * (g * V₂ 0) := by rw [hsq]
    rw [hexp]
    field_simp [hg.ne']
  · change rarefactionTwoFan g (V₁ 0) (V₁ 1) (V₂ 1 + Real.sqrt (g * V₂ 0)) 1 = V₂ 1
    rw [rarefactionTwoFan_one]
    linarith

theorem rarefactionTwoFan_isSmoothSWOn {g h₁ u₁ : ℝ} (hg : 0 < g) :
    IsSmoothSWOn g (fun x t ↦ rarefactionTwoFan g h₁ u₁ (x / t)) { p : ℝ × ℝ | 0 < p.2 } := by
  set D := u₁ - 2 * Real.sqrt (g * h₁)
  have hdiv : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 / p.2) { p : ℝ × ℝ | 0 < p.2 } :=
    contDiffOn_fst.div contDiffOn_snd fun p hp ↦ hp.ne'
  have hcd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ rarefactionTwoFan g h₁ u₁ (p.1 / p.2))
      { p : ℝ × ℝ | 0 < p.2 } := by
    have h0 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 / p.2 - D) ^ 2 / (9 * g))
        { p : ℝ × ℝ | 0 < p.2 } :=
      ((hdiv.sub contDiffOn_const).pow 2).div_const (9 * g)
    have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (D + 2 * (p.1 / p.2)) / 3)
        { p : ℝ × ℝ | 0 < p.2 } :=
      (contDiffOn_const.add (contDiffOn_const.mul hdiv)).div_const 3
    have hpi : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ ![((p.1 / p.2 - D) ^ 2 / (9 * g)),
        ((D + 2 * (p.1 / p.2)) / 3)]) { p : ℝ × ℝ | 0 < p.2 } := by
      rw [contDiffOn_pi]
      intro i; fin_cases i
      · exact h0
      · exact h1
    simpa only [rarefactionTwoFan_def, D] using hpi
  refine ⟨hcd, fun x t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht
  refine ⟨by dsimp only; rw [rarefactionTwoFan_zero]; positivity, ?_⟩
  have hs_div : HasDerivAt (fun s ↦ x / s) (-x / t ^ 2) t := by
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht_pos.ne'
    refine ((hinv.const_mul x).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp [div_eq_mul_inv]
    · field_simp [ht_pos.ne']
  have hx_div : HasDerivAt (fun y ↦ y / t) (1 / t) x := (hasDerivAt_id x).div_const t
  refine ⟨2 * (x / t - D) / (9 * g) * (-x / t ^ 2),
      2 * (x / t - D) / (9 * g) * (1 / t),
      2 * (-x / t ^ 2) / 3,
      2 * (1 / t) / 3,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsub := hs_div.sub_const D
    exact (((hsub.fun_pow 2).div_const (9 * g)).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring))
  · have hsub := hx_div.sub_const D
    exact (((hsub.fun_pow 2).div_const (9 * g)).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring))
  · exact (((hasDerivAt_const t D).fun_add (hs_div.const_mul 2)).div_const 3).congr_deriv (by ring)
  · exact (((hasDerivAt_const x D).fun_add (hx_div.const_mul 2)).div_const 3).congr_deriv (by ring)
  · simp only [rarefactionTwoFan_zero, rarefactionTwoFan_one, D]
    field_simp [hg.ne', ht_pos.ne']; ring
  · simp only [rarefactionTwoFan_zero, rarefactionTwoFan_one, D]
    field_simp [hg.ne', ht_pos.ne']; ring

theorem rarefactionOneFan_isSmoothSWOn {g h₁ u₁ : ℝ} (hg : 0 < g) :
    IsSmoothSWOn g (fun x t ↦ rarefactionOneFan g h₁ u₁ (x / t)) { p : ℝ × ℝ | 0 < p.2 } := by
  set A := u₁ + 2 * Real.sqrt (g * h₁)
  have hdiv : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 / p.2) { p : ℝ × ℝ | 0 < p.2 } :=
    contDiffOn_fst.div contDiffOn_snd fun p hp ↦ hp.ne'
  have hcd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ rarefactionOneFan g h₁ u₁ (p.1 / p.2))
      { p : ℝ × ℝ | 0 < p.2 } := by
    have h0 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (A - p.1 / p.2) ^ 2 / (9 * g))
        { p : ℝ × ℝ | 0 < p.2 } :=
      ((contDiffOn_const.sub hdiv).pow 2).div_const (9 * g)
    have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (A + 2 * (p.1 / p.2)) / 3)
        { p : ℝ × ℝ | 0 < p.2 } :=
      (contDiffOn_const.add (contDiffOn_const.mul hdiv)).div_const 3
    have hpi : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ ![((A - p.1 / p.2) ^ 2 / (9 * g)),
        ((A + 2 * (p.1 / p.2)) / 3)]) { p : ℝ × ℝ | 0 < p.2 } := by
      rw [contDiffOn_pi]
      intro i; fin_cases i
      · exact h0
      · exact h1
    simpa only [rarefactionOneFan_def, A] using hpi
  refine ⟨hcd, fun x t ht ↦ ?_⟩
  obtain ⟨ht', hx', ut', ux', _, _, hht, hhx, hut, hux, hmass, hmom, _⟩ :=
    rarefactionOneFan_satisfies_pde (b := 0) (h₁ := h₁) (u₁ := u₁) (x := x) hg ht
  exact ⟨by dsimp only; rw [rarefactionOneFan_zero]; positivity,
    ht', hx', ut', ux', hht, hhx, hut, hux, hmass, hmom⟩

end StripEnergyRates

end Papers.arxiv_2502_08329


module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashvi Srivastava, Justin Eilertsen,
   Victoria Booth, Santiago Schnell, "Accuracy versus Predominance: Reassessing the validity of
   the quasi-steady-state approximation", arXiv:2501.06406 (v2),
   https://arxiv.org/abs/2501.06406. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.MassAction
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Core Definitions for the Michaelis--Menten Phase-Plane and QSSA Analysis

Definitions and algebraic/analytic API for Kashvi Srivastava, Justin Eilertsen, Victoria Booth,
and Santiago Schnell, *"Accuracy versus Predominance: Reassessing the validity of the
quasi-steady-state approximation"* (`arXiv:2501.06406v2`):

1. **Kinetic constants (`ksConst`, `vanSlykeConst`, `kmConst`, `epsRS`)**: equilibrium constant
   $K_S = k_{-1}/k_1$, Van Slyke--Cullen constant $K = k_2/k_1$, Michaelis constant
   $K_M = K_S + K = (k_{-1}+k_2)/k_1$, and Reich--Sel'kov parameter $\varepsilon_{RS} = e_0/K_M$.
2. **Planar mass-action field and CRNT bridge**: `mmDs`, `mmDc`, `mmField`, `mmState`, exact bridge
   to `ODE.michaelisMentenNetwork`, polynomial $C^\infty$ regularity, phase-plane polynomial
   numerators/denominators `mmPhaseF`/`mmPhaseG`, and scalar slope `mmSlope` (`\eqref{1D}`).
3. **Nullclines, anti-funnel fences, and trapping regions**: `gammaC`, `gammaS`, `alphaCS`,
   `gammaImproved`, `gammaSP`, `regionGamma`, `regionGammaCS`, `regionGamma0`, `regionGammaSP`.
4. **Origin eigenvalues, slow/fast slopes, reduced rates, and error quantities**:
   `originEigenPlus`, `originEigenMinus`, `slowSlope`, `fastSlope`, `sQSSARate`, `csRate`,
   `improvedQSSARate`, `spQSSARate`, `spQSSADc`, `spQSSATrueDc`, `phiBound`, `muBound`, `sStar`,
   and `modifiedInitS`.

## Source correspondence

- `sm145_6-preprint.tex`, `\label{S:intro}` (`\eqref{mmMA}`, `\eqref{sQSSA}`): `mmDs`, `mmDc`,
  `mmField`, `mmState`, `ksConst`, `vanSlykeConst`, `kmConst`, `epsRS`, `sQSSARate`.
- `\label{SEC2}` (`\eqref{sQSSA2}`, `\eqref{slowp}`, `\eqref{eig}`): `spQSSARate`, `spQSSADc`,
  `spQSSATrueDc`.
- `\label{sec:preliminaries}` (`\eqref{1D}`, `\eqref{graphC}`, `\eqref{eq:alpha}`,
  `\eqref{CSfence}`, `\eqref{CSR}`): `mmSlope`, `mmPhaseF`, `mmPhaseG`, `gammaC`, `gammaS`,
  `regionGamma`, `originEigenPlus`, `originEigenMinus`, `slowSlope`, `fastSlope`, `alphaCS`,
  `regionGammaCS`, `csRate`.
- `\label{sec:trapping}` (`\eqref{eq:improvedQSSreduction}`, `\eqref{eq:improvedQSS}`,
  `\eqref{gamma}`, `\eqref{sbound}`, `\eqref{sbound2}`): `improvedQSSARate`, `gammaImproved`,
  `regionGamma0`, `phiBound`, `muBound`.
- `\label{sec:trapping_spQSS}` & `\label{sec:appendix_initialdata}` (`\eqref{eq:qss_sp}`,
  `\eqref{eq:sp_intersection}`, `\eqref{gamma_SP}`): `gammaSP`, `sStar`, `regionGammaSP`,
  `modifiedInitS`.

## Formalization Notes

None in the definitions collected here; see `README.md#formalization-notes` for discrepancies
in the compiled equation `\eqref{slowp}`/`\eqref{slowp2}`, Section 4.2, Theorem 3, and
Appendix F (`modifiedInitS`).
-/

public section

namespace Papers.arxiv_2501_06406

noncomputable section

open Real Set

/-! ## Kinetic Constants -/

/-- Equilibrium (dissociation) constant $K_S = k_{-1} / k_1$. -/
def ksConst (k₁ km₁ : ℝ) : ℝ := km₁ / k₁

/-- Defining equality for `ksConst`. -/
theorem ksConst_def (k₁ km₁ : ℝ) : ksConst k₁ km₁ = km₁ / k₁ := by rfl

/-- Positivity of `ksConst` for positive rate constants. -/
theorem ksConst_pos {k₁ km₁ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) : 0 < ksConst k₁ km₁ :=
  div_pos hkm₁ hk₁

/-- Identity $k_1 K_S = k_{-1}$ when $k_1 \ne 0$. -/
theorem mul_ksConst {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (km₁ : ℝ) : k₁ * ksConst k₁ km₁ = km₁ := by
  rw [ksConst_def, mul_div_cancel₀ _ hk₁]

/-- Van Slyke--Cullen constant $K = k_2 / k_1$. -/
def vanSlykeConst (k₁ k₂ : ℝ) : ℝ := k₂ / k₁

/-- Defining equality for `vanSlykeConst`. -/
theorem vanSlykeConst_def (k₁ k₂ : ℝ) : vanSlykeConst k₁ k₂ = k₂ / k₁ := by rfl

/-- Positivity of `vanSlykeConst` for positive rate constants. -/
theorem vanSlykeConst_pos {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) : 0 < vanSlykeConst k₁ k₂ :=
  div_pos hk₂ hk₁

/-- Identity $k_1 K = k_2$ when $k_1 \ne 0$. -/
theorem mul_vanSlykeConst {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (k₂ : ℝ) : k₁ * vanSlykeConst k₁ k₂ = k₂ := by
  rw [vanSlykeConst_def, mul_div_cancel₀ _ hk₁]

/-- Michaelis constant $K_M = (k_{-1} + k_2) / k_1$. -/
def kmConst (k₁ km₁ k₂ : ℝ) : ℝ := (km₁ + k₂) / k₁

/-- Defining equality for `kmConst`. -/
theorem kmConst_def (k₁ km₁ k₂ : ℝ) : kmConst k₁ km₁ k₂ = (km₁ + k₂) / k₁ := by rfl

/-- Decomposition $K_M = K_S + K$. -/
theorem kmConst_eq_add (k₁ km₁ k₂ : ℝ) :
    kmConst k₁ km₁ k₂ = ksConst k₁ km₁ + vanSlykeConst k₁ k₂ := by
  rw [kmConst_def, ksConst_def, vanSlykeConst_def, add_div]

/-- Positivity of `kmConst` for positive rate constants. -/
theorem kmConst_pos {k₁ km₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) :
    0 < kmConst k₁ km₁ k₂ :=
  div_pos (add_pos hkm₁ hk₂) hk₁

/-- Strict inequality $K_S < K_M$ for positive $k_1, k_2$. -/
theorem ksConst_lt_kmConst {k₁ : ℝ} (hk₁ : 0 < k₁) (km₁ : ℝ) {k₂ : ℝ} (hk₂ : 0 < k₂) :
    ksConst k₁ km₁ < kmConst k₁ km₁ k₂ := by
  rw [kmConst_eq_add]
  linarith [vanSlykeConst_pos hk₁ hk₂]

/-- Identity $k_1 K_M = k_{-1} + k_2$ when $k_1 \ne 0$. -/
theorem mul_kmConst {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (km₁ k₂ : ℝ) : k₁ * kmConst k₁ km₁ k₂ = km₁ + k₂ := by
  rw [kmConst_def, mul_div_cancel₀ _ hk₁]

/-- Reich--Sel'kov dimensionless ratio $\varepsilon_{RS} = e_0 / K_M$. -/
def epsRS (k₁ km₁ k₂ e₀ : ℝ) : ℝ := e₀ / kmConst k₁ km₁ k₂

/-- Defining equality for `epsRS`. -/
theorem epsRS_def (k₁ km₁ k₂ e₀ : ℝ) : epsRS k₁ km₁ k₂ e₀ = e₀ / kmConst k₁ km₁ k₂ := by rfl

/-- Positivity of `epsRS` for positive parameters. -/
theorem epsRS_pos {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂)
    (he₀ : 0 < e₀) : 0 < epsRS k₁ km₁ k₂ e₀ :=
  div_pos he₀ (kmConst_pos hk₁ hkm₁ hk₂)

/-- Nonnegativity of `epsRS` when `e₀ ≥ 0` and rates are positive. -/
theorem epsRS_nonneg {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂)
    (he₀ : 0 ≤ e₀) : 0 ≤ epsRS k₁ km₁ k₂ e₀ :=
  div_nonneg he₀ (kmConst_pos hk₁ hkm₁ hk₂).le

/-! ## Planar Michaelis--Menten Mass-Action Field and CRNT Bridge -/

/-- Substrate rate $\dot{s}(s, c) = -k_1 (e_0 - c) s + k_{-1} c$ in `\eqref{mms}`. -/
def mmDs (k₁ km₁ e₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  -k₁ * (e₀ - p.2) * p.1 + km₁ * p.2

/-- Defining equality for `mmDs`. -/
theorem mmDs_def (k₁ km₁ e₀ : ℝ) :
    mmDs k₁ km₁ e₀ = fun p ↦ -k₁ * (e₀ - p.2) * p.1 + km₁ * p.2 := by rfl

/-- Pointwise evaluation of `mmDs`. -/
@[simp, grind =]
theorem mmDs_apply (k₁ km₁ e₀ : ℝ) (p : ℝ × ℝ) :
    mmDs k₁ km₁ e₀ p = -k₁ * (e₀ - p.2) * p.1 + km₁ * p.2 := by rfl

/-- Rewriting $\dot{s}$ in terms of $K_S$: $\dot{s} = -k_1 e_0 s + k_1 (K_S + s) c$. -/
theorem mmDs_eq_ks {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (km₁ e₀ s c : ℝ) :
    mmDs k₁ km₁ e₀ (s, c) = -k₁ * e₀ * s + k₁ * (ksConst k₁ km₁ + s) * c := by
  rw [mmDs_apply]
  linear_combination c * (mul_ksConst hk₁ km₁).symm

/-- Complex rate $\dot{c}(s, c) = k_1 (e_0 - c) s - (k_{-1} + k_2) c$ in `\eqref{mmc}`. -/
def mmDc (k₁ km₁ k₂ e₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  k₁ * (e₀ - p.2) * p.1 - (km₁ + k₂) * p.2

/-- Defining equality for `mmDc`. -/
theorem mmDc_def (k₁ km₁ k₂ e₀ : ℝ) :
    mmDc k₁ km₁ k₂ e₀ = fun p ↦ k₁ * (e₀ - p.2) * p.1 - (km₁ + k₂) * p.2 := by rfl

/-- Pointwise evaluation of `mmDc`. -/
@[simp, grind =]
theorem mmDc_apply (k₁ km₁ k₂ e₀ : ℝ) (p : ℝ × ℝ) :
    mmDc k₁ km₁ k₂ e₀ p = k₁ * (e₀ - p.2) * p.1 - (km₁ + k₂) * p.2 := by rfl

/-- Rewriting $\dot{c}$ in terms of $K_M$: $\dot{c} = k_1 e_0 s - k_1 (K_M + s) c$. -/
theorem mmDc_eq_km {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (km₁ k₂ e₀ s c : ℝ) :
    mmDc k₁ km₁ k₂ e₀ (s, c) = k₁ * e₀ * s - k₁ * (kmConst k₁ km₁ k₂ + s) * c := by
  rw [mmDc_apply]
  linear_combination -c * (mul_kmConst hk₁ km₁ k₂).symm

/-- Conservation identity $\dot{s} + \dot{c} + k_2 c = 0$. -/
theorem mmDs_add_mmDc (k₁ km₁ k₂ e₀ : ℝ) (p : ℝ × ℝ) :
    mmDs k₁ km₁ e₀ p + mmDc k₁ km₁ k₂ e₀ p = -k₂ * p.2 := by
  rw [mmDs_apply, mmDc_apply]
  ring

/-- Planar Michaelis--Menten vector field $(\dot{s}, \dot{c})$ in `\eqref{mmMA}`. -/
def mmField (k₁ km₁ k₂ e₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (mmDs k₁ km₁ e₀ p, mmDc k₁ km₁ k₂ e₀ p)

/-- Defining equality for `mmField`. -/
theorem mmField_def (k₁ km₁ k₂ e₀ : ℝ) :
    mmField k₁ km₁ k₂ e₀ = fun p ↦ (mmDs k₁ km₁ e₀ p, mmDc k₁ km₁ k₂ e₀ p) := by rfl

/-- Pointwise evaluation of `mmField`. -/
theorem mmField_apply (k₁ km₁ k₂ e₀ : ℝ) (p : ℝ × ℝ) :
    mmField k₁ km₁ k₂ e₀ p = (mmDs k₁ km₁ e₀ p, mmDc k₁ km₁ k₂ e₀ p) := by rfl

/-- First coordinate of `mmField`. -/
theorem mmField_fst (k₁ km₁ k₂ e₀ : ℝ) (p : ℝ × ℝ) :
    (mmField k₁ km₁ k₂ e₀ p).1 = mmDs k₁ km₁ e₀ p := by rfl

/-- Second coordinate of `mmField`. -/
theorem mmField_snd (k₁ km₁ k₂ e₀ : ℝ) (p : ℝ × ℝ) :
    (mmField k₁ km₁ k₂ e₀ p).2 = mmDc k₁ km₁ k₂ e₀ p := by rfl

/-- Embedding `(s, c, p)` into the 4-species mass-action state `![e₀ - c, s, c, p]` for
`ODE.michaelisMentenNetwork`. -/
def mmState (e₀ s c p : ℝ) : Fin 4 → ℝ :=
  ![e₀ - c, s, c, p]

/-- Defining equality for `mmState`. -/
theorem mmState_def (e₀ s c p : ℝ) : mmState e₀ s c p = ![e₀ - c, s, c, p] := by rfl

@[simp] theorem mmState_zero (e₀ s c p : ℝ) : mmState e₀ s c p 0 = e₀ - c := by rfl
@[simp] theorem mmState_one (e₀ s c p : ℝ) : mmState e₀ s c p 1 = s := by rfl
@[simp] theorem mmState_two (e₀ s c p : ℝ) : mmState e₀ s c p 2 = c := by rfl
@[simp] theorem mmState_three (e₀ s c p : ℝ) : mmState e₀ s c p 3 = p := by rfl

/-- Exact correspondence between the canonical 4-species `ODE.michaelisMentenNetwork` drift with
irreversible product step (`km₂ = 0`) and the planar field `mmField`. -/
theorem massActionDrift_michaelisMentenNetwork_mmState (k₁ km₁ k₂ e₀ s c p : ℝ) :
    (ODE.michaelisMentenNetwork k₁ km₁ k₂ 0).massActionDrift (mmState e₀ s c p) =
      ![-mmDc k₁ km₁ k₂ e₀ (s, c), mmDs k₁ km₁ e₀ (s, c), mmDc k₁ km₁ k₂ e₀ (s, c), k₂ * c] := by
  rw [ODE.massActionDrift_michaelisMentenNetwork]
  ext i
  fin_cases i <;> simp [mmState_zero, mmState_one, mmState_two]

/-- Smoothness (`ContDiff ℝ ⊤`) of `mmField`. -/
theorem contDiff_mmField (k₁ km₁ k₂ e₀ : ℝ) : ContDiff ℝ ⊤ (mmField k₁ km₁ k₂ e₀) := by
  rw [mmField_def]
  have hds : ContDiff ℝ ⊤ (mmDs k₁ km₁ e₀) := by
    rw [mmDs_def]
    exact ((contDiff_const.mul (contDiff_const.sub contDiff_snd)).mul contDiff_fst).add
      (contDiff_const.mul contDiff_snd)
  have hdc : ContDiff ℝ ⊤ (mmDc k₁ km₁ k₂ e₀) := by
    rw [mmDc_def]
    exact ((contDiff_const.mul (contDiff_const.sub contDiff_snd)).mul contDiff_fst).sub
      (contDiff_const.mul contDiff_snd)
  exact hds.prodMk hdc

/-- Continuity of `mmField`. -/
theorem continuous_mmField (k₁ km₁ k₂ e₀ : ℝ) : Continuous (mmField k₁ km₁ k₂ e₀) :=
  (contDiff_mmField k₁ km₁ k₂ e₀).continuous

/-- Desingularized phase-plane denominator $G(s, c) = -e_0 s + (K_S + s) c$ (equal to
$\dot{s}/k_1$). -/
def mmPhaseG (k₁ km₁ e₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  -e₀ * p.1 + (ksConst k₁ km₁ + p.1) * p.2

/-- Defining equality for `mmPhaseG`. -/
theorem mmPhaseG_def (k₁ km₁ e₀ : ℝ) :
    mmPhaseG k₁ km₁ e₀ = fun p ↦ -e₀ * p.1 + (ksConst k₁ km₁ + p.1) * p.2 := by rfl

/-- Pointwise evaluation of `mmPhaseG`. -/
@[simp, grind =]
theorem mmPhaseG_apply (k₁ km₁ e₀ : ℝ) (p : ℝ × ℝ) :
    mmPhaseG k₁ km₁ e₀ p = -e₀ * p.1 + (ksConst k₁ km₁ + p.1) * p.2 := by rfl

/-- Desingularized phase-plane numerator $F(s, c) = e_0 s - (K_M + s) c$ (equal to
$\dot{c}/k_1$). -/
def mmPhaseF (k₁ km₁ k₂ e₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  e₀ * p.1 - (kmConst k₁ km₁ k₂ + p.1) * p.2

/-- Defining equality for `mmPhaseF`. -/
theorem mmPhaseF_def (k₁ km₁ k₂ e₀ : ℝ) :
    mmPhaseF k₁ km₁ k₂ e₀ = fun p ↦ e₀ * p.1 - (kmConst k₁ km₁ k₂ + p.1) * p.2 := by rfl

/-- Pointwise evaluation of `mmPhaseF`. -/
@[simp, grind =]
theorem mmPhaseF_apply (k₁ km₁ k₂ e₀ : ℝ) (p : ℝ × ℝ) :
    mmPhaseF k₁ km₁ k₂ e₀ p = e₀ * p.1 - (kmConst k₁ km₁ k₂ + p.1) * p.2 := by rfl

/-- Scaling identity `mmDs = k₁ * mmPhaseG`. -/
theorem mmDs_eq_mul_mmPhaseG {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (km₁ e₀ : ℝ) (p : ℝ × ℝ) :
    mmDs k₁ km₁ e₀ p = k₁ * mmPhaseG k₁ km₁ e₀ p := by
  rw [mmDs_eq_ks hk₁, mmPhaseG_apply]
  ring

/-- Scaling identity `mmDc = k₁ * mmPhaseF`. -/
theorem mmDc_eq_mul_mmPhaseF {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (km₁ k₂ e₀ : ℝ) (p : ℝ × ℝ) :
    mmDc k₁ km₁ k₂ e₀ p = k₁ * mmPhaseF k₁ km₁ k₂ e₀ p := by
  rw [mmDc_eq_km hk₁, mmPhaseF_apply]
  ring

/-- Phase-plane scalar ODE slope $f(s, c) = -(e_0 s - (K_M + s) c) / (e_0 s - (K_S + s) c)$
from `\eqref{1D}` (`c'(s) = mmSlope k₁ km₁ k₂ e₀ s c`). -/
def mmSlope (k₁ km₁ k₂ e₀ s c : ℝ) : ℝ :=
  -(e₀ * s - (kmConst k₁ km₁ k₂ + s) * c) / (e₀ * s - (ksConst k₁ km₁ + s) * c)

/-- Defining equality for `mmSlope`. -/
theorem mmSlope_def (k₁ km₁ k₂ e₀ : ℝ) :
    mmSlope k₁ km₁ k₂ e₀ = fun s c ↦
      -(e₀ * s - (kmConst k₁ km₁ k₂ + s) * c) / (e₀ * s - (ksConst k₁ km₁ + s) * c) := by rfl

/-- Pointwise evaluation of `mmSlope`. -/
@[simp, grind =]
theorem mmSlope_apply (k₁ km₁ k₂ e₀ s c : ℝ) :
    mmSlope k₁ km₁ k₂ e₀ s c =
      -(e₀ * s - (kmConst k₁ km₁ k₂ + s) * c) / (e₀ * s - (ksConst k₁ km₁ + s) * c) := by rfl

/-- Exact quotient relation $\dot{c}(s, c) / \dot{s}(s, c) = \mathrm{mmSlope}(s, c)$ for
$k_1 \ne 0$. -/
theorem mmDc_div_mmDs_eq_mmSlope {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (km₁ k₂ e₀ s c : ℝ) :
    mmDc k₁ km₁ k₂ e₀ (s, c) / mmDs k₁ km₁ e₀ (s, c) = mmSlope k₁ km₁ k₂ e₀ s c := by
  rw [mmDc_eq_mul_mmPhaseF hk₁, mmDs_eq_mul_mmPhaseG hk₁, mul_div_mul_left _ _ hk₁,
    mmPhaseF_apply, mmPhaseG_apply, mmSlope_apply]
  dsimp only
  rw [neg_div, ← div_neg]
  congr 1; ring

/-- Real-analyticity of `mmPhaseF` and `mmPhaseG` at `(0, 0)` with explicit linearizations. -/
theorem analyticAt_and_fderiv_mmPhase_zero (k₁ km₁ k₂ e₀ : ℝ) :
    AnalyticAt ℝ (mmPhaseF k₁ km₁ k₂ e₀) (0, 0) ∧
      AnalyticAt ℝ (mmPhaseG k₁ km₁ e₀) (0, 0) ∧
      HasFDerivAt (mmPhaseG k₁ km₁ e₀)
        ((-e₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ksConst k₁ km₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) ∧
      HasFDerivAt (mmPhaseF k₁ km₁ k₂ e₀)
        (e₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-kmConst k₁ km₁ k₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
  have hF_eq : mmPhaseF k₁ km₁ k₂ e₀ =
      fun p ↦ e₀ * p.1 - (kmConst k₁ km₁ k₂ + p.1) * p.2 := mmPhaseF_def k₁ km₁ k₂ e₀
  have hG_eq : mmPhaseG k₁ km₁ e₀ =
      fun p ↦ -e₀ * p.1 + (ksConst k₁ km₁ + p.1) * p.2 := mmPhaseG_def k₁ km₁ e₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF_eq]
    exact (analyticAt_const.mul analyticAt_fst).sub
      ((analyticAt_const.add analyticAt_fst).mul analyticAt_snd)
  · rw [hG_eq]
    exact (analyticAt_const.mul analyticAt_fst).add
      ((analyticAt_const.add analyticAt_fst).mul analyticAt_snd)
  · rw [hG_eq]
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -e₀ * p.1)
        ((-e₀) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
      simpa using (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (-e₀)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (ksConst k₁ km₁ + p.1) * p.2)
        (ksConst k₁ km₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      have ha : HasFDerivAt (fun p : ℝ × ℝ ↦ ksConst k₁ km₁ + p.1)
          (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_add (ksConst k₁ km₁)
      have hm := (ha.mul (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by rfl)
      refine hm.congr_fderiv ?_
      ext <;> simp
    exact h1.add h2
  · rw [hF_eq]
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ e₀ * p.1)
        (e₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
      simpa using (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul e₀
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (kmConst k₁ km₁ k₂ + p.1) * p.2)
        (kmConst k₁ km₁ k₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      have ha : HasFDerivAt (fun p : ℝ × ℝ ↦ kmConst k₁ km₁ k₂ + p.1)
          (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_add (kmConst k₁ km₁ k₂)
      have hm := (ha.mul (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by rfl)
      refine hm.congr_fderiv ?_
      ext <;> simp
    refine (h1.sub h2).congr_fderiv ?_
    ext <;> simp [sub_eq_add_neg]

/-! ## Origin Spectrum and Characteristic Slopes -/

/-- Discriminant $(k_{-1} + k_2 + k_1 e_0)^2 - 4 k_1 k_2 e_0$ of the origin Jacobian. -/
def originDisc (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  (km₁ + k₂ + k₁ * e₀) ^ 2 - 4 * k₁ * k₂ * e₀

/-- Defining equality for `originDisc`. -/
theorem originDisc_def (k₁ km₁ k₂ e₀ : ℝ) :
    originDisc k₁ km₁ k₂ e₀ = (km₁ + k₂ + k₁ * e₀) ^ 2 - 4 * k₁ * k₂ * e₀ := by rfl

/-- Positivity of `originDisc` for positive `k₁`, `km₁`, `e₀` (valid for all `k₂ : ℝ`). -/
theorem originDisc_pos {k₁ km₁ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (k₂ : ℝ)
    {e₀ : ℝ} (he₀ : 0 < e₀) : 0 < originDisc k₁ km₁ k₂ e₀ := by
  rw [originDisc_def]
  nlinarith [sq_nonneg (km₁ + k₂ - k₁ * e₀), mul_pos (mul_pos hk₁ hkm₁) he₀]

/-- Larger (slow) eigenvalue $\lambda_+$ at the origin (`\lambda_+` in Section 3). -/
def originEigenPlus (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  (k₁ / 2) * (kmConst k₁ km₁ k₂ + e₀) *
    (-1 + Real.sqrt (1 - 4 * vanSlykeConst k₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + e₀) ^ 2))

/-- Defining equality for `originEigenPlus`. -/
theorem originEigenPlus_def (k₁ km₁ k₂ e₀ : ℝ) :
    originEigenPlus k₁ km₁ k₂ e₀ =
      (k₁ / 2) * (kmConst k₁ km₁ k₂ + e₀) *
        (-1 + Real.sqrt (1 - 4 * vanSlykeConst k₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + e₀) ^ 2)) := by
  rfl

/-- Smaller (fast) eigenvalue $\lambda_-$ at the origin (`\lambda_-` in Section 3). -/
def originEigenMinus (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  (k₁ / 2) * (kmConst k₁ km₁ k₂ + e₀) *
    (-1 - Real.sqrt (1 - 4 * vanSlykeConst k₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + e₀) ^ 2))

/-- Defining equality for `originEigenMinus`. -/
theorem originEigenMinus_def (k₁ km₁ k₂ e₀ : ℝ) :
    originEigenMinus k₁ km₁ k₂ e₀ =
      (k₁ / 2) * (kmConst k₁ km₁ k₂ + e₀) *
        (-1 - Real.sqrt (1 - 4 * vanSlykeConst k₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + e₀) ^ 2)) := by
  rfl

/-- Slow eigenspace slope $m$ at $(0, 0)$ from `\eqref{eq:alpha}`. -/
def slowSlope (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  (-km₁ - k₂ + k₁ * e₀ + Real.sqrt (originDisc k₁ km₁ k₂ e₀)) / (2 * km₁)

/-- Defining equality for `slowSlope`. -/
theorem slowSlope_def (k₁ km₁ k₂ e₀ : ℝ) :
    slowSlope k₁ km₁ k₂ e₀ =
      (-km₁ - k₂ + k₁ * e₀ + Real.sqrt (originDisc k₁ km₁ k₂ e₀)) / (2 * km₁) := by rfl

/-- Fast eigenspace slope $m_2 < 0$ at $(0, 0)$. -/
def fastSlope (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  (-km₁ - k₂ + k₁ * e₀ - Real.sqrt (originDisc k₁ km₁ k₂ e₀)) / (2 * km₁)

/-- Defining equality for `fastSlope`. -/
theorem fastSlope_def (k₁ km₁ k₂ e₀ : ℝ) :
    fastSlope k₁ km₁ k₂ e₀ =
      (-km₁ - k₂ + k₁ * e₀ - Real.sqrt (originDisc k₁ km₁ k₂ e₀)) / (2 * km₁) := by rfl

/-- Positivity of the slow slope `slowSlope` for positive `k₁`, `km₁`, `e₀`. -/
theorem slowSlope_pos {k₁ km₁ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (k₂ : ℝ)
    {e₀ : ℝ} (he₀ : 0 < e₀) : 0 < slowSlope k₁ km₁ k₂ e₀ := by
  rw [slowSlope_def]
  apply div_pos _ (by linarith)
  have hdisc : (km₁ + k₂ - k₁ * e₀) ^ 2 < originDisc k₁ km₁ k₂ e₀ := by
    rw [originDisc_def]
    nlinarith [mul_pos (mul_pos hk₁ hkm₁) he₀]
  have hsqrt : km₁ + k₂ - k₁ * e₀ < Real.sqrt (originDisc k₁ km₁ k₂ e₀) :=
    Real.lt_sqrt_of_sq_lt hdisc
  linarith

/-- Negativity of the fast slope `fastSlope` for positive `k₁`, `km₁`, `e₀`. -/
theorem fastSlope_neg {k₁ km₁ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (k₂ : ℝ)
    {e₀ : ℝ} (he₀ : 0 < e₀) : fastSlope k₁ km₁ k₂ e₀ < 0 := by
  rw [fastSlope_def]
  apply div_neg_of_neg_of_pos _ (by linarith)
  have hdisc : (-(km₁ + k₂ - k₁ * e₀)) ^ 2 < originDisc k₁ km₁ k₂ e₀ := by
    rw [originDisc_def]
    nlinarith [mul_pos (mul_pos hk₁ hkm₁) he₀]
  have hsqrt : -(km₁ + k₂ - k₁ * e₀) < Real.sqrt (originDisc k₁ km₁ k₂ e₀) :=
    Real.lt_sqrt_of_sq_lt hdisc
  linarith

/-- Characteristic quadratic equation for `slowSlope` and `fastSlope` in normalized form
`K_S * m^2 + (K_M - e₀) * m - e₀ = 0`. -/
theorem slope_quad_ks {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : k₁ ≠ 0) (hkm₁ : km₁ ≠ 0)
    (hnn : 0 ≤ originDisc k₁ km₁ k₂ e₀) :
    let m₁ := slowSlope k₁ km₁ k₂ e₀
    let m₂ := fastSlope k₁ km₁ k₂ e₀
    (ksConst k₁ km₁ * m₁ ^ 2 + (kmConst k₁ km₁ k₂ - e₀) * m₁ - e₀ = 0) ∧
      (ksConst k₁ km₁ * m₂ ^ 2 + (kmConst k₁ km₁ k₂ - e₀) * m₂ - e₀ = 0) := by
  intro m₁ m₂
  have hsq : Real.sqrt (originDisc k₁ km₁ k₂ e₀) ^ 2 =
      (km₁ + k₂ + k₁ * e₀) ^ 2 - 4 * k₁ * k₂ * e₀ :=
    (Real.sq_sqrt hnn).trans (originDisc_def k₁ km₁ k₂ e₀)
  have hq₁ : km₁ * m₁ ^ 2 + (km₁ + k₂ - k₁ * e₀) * m₁ - k₁ * e₀ = 0 := by
    dsimp [m₁]
    rw [slowSlope_def]
    field_simp
    ring_nf
    rw [hsq]
    ring
  have hq₂ : km₁ * m₂ ^ 2 + (km₁ + k₂ - k₁ * e₀) * m₂ - k₁ * e₀ = 0 := by
    dsimp [m₂]
    rw [fastSlope_def]
    field_simp
    ring_nf
    rw [hsq]
    ring
  constructor
  · rw [ksConst_def, kmConst_def]
    field_simp
    linear_combination hq₁
  · rw [ksConst_def, kmConst_def]
    field_simp
    linear_combination hq₂

/-- Upper bound `slowSlope < e₀ / K_S` (equivalently `k₁ * e₀ - km₁ * slowSlope > 0`). -/
theorem slowSlope_lt_div_ksConst {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    slowSlope k₁ km₁ k₂ e₀ < e₀ / ksConst k₁ km₁ := by
  have hks : ksConst k₁ km₁ = km₁ / k₁ := ksConst_def k₁ km₁
  have hq : originDisc k₁ km₁ k₂ e₀ < (km₁ + k₂ + k₁ * e₀) ^ 2 := by
    rw [originDisc_def]
    nlinarith [mul_pos (mul_pos hk₁ hk₂) he₀]
  have hsqrt : Real.sqrt (originDisc k₁ km₁ k₂ e₀) < km₁ + k₂ + k₁ * e₀ :=
    Real.sqrt_lt' (by positivity) |>.mpr hq
  rw [slowSlope_def, hks, div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) hkm₁]
  nlinarith

/-- Strictly positive rate factor `0 < k₁ * e₀ - km₁ * slowSlope` in `\eqref{CSR}`. -/
theorem sub_mul_slowSlope_pos {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂)
    (he₀ : 0 < e₀) : 0 < k₁ * e₀ - km₁ * slowSlope k₁ km₁ k₂ e₀ := by
  have hlt := slowSlope_lt_div_ksConst hk₁ hkm₁ hk₂ he₀
  rw [ksConst_def, div_div_eq_mul_div, lt_div_iff₀ hkm₁] at hlt
  linarith

/-- Lower bound `e₀ / K_M < slowSlope` on the slow slope vs. the $c$-nullcline slope at $0$. -/
theorem div_kmConst_lt_slowSlope {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    e₀ / kmConst k₁ km₁ k₂ < slowSlope k₁ km₁ k₂ e₀ := by
  have hdisc := originDisc_pos hk₁ hkm₁ k₂ he₀
  set m := slowSlope k₁ km₁ k₂ e₀
  obtain ⟨hq₁, _⟩ := slope_quad_ks hk₁.ne' hkm₁.ne' hdisc.le
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hK := vanSlykeConst_pos hk₁ hk₂
  have hkm_eq := kmConst_eq_add k₁ km₁ k₂
  let r := e₀ / kmConst k₁ km₁ k₂
  have hval : ksConst k₁ km₁ * r ^ 2 + (kmConst k₁ km₁ k₂ - e₀) * r - e₀ =
      -(vanSlykeConst k₁ k₂ * e₀ ^ 2 / (kmConst k₁ km₁ k₂) ^ 2) := by
    dsimp [r]
    field_simp
    rw [hkm_eq]
    ring
  have hneg : ksConst k₁ km₁ * r ^ 2 + (kmConst k₁ km₁ k₂ - e₀) * r - e₀ < 0 := by
    rw [hval]
    exact neg_lt_zero.mpr (div_pos (mul_pos hK (sq_pos_of_pos he₀)) (sq_pos_of_pos hkm))
  have hm_pos : 0 < m := slowSlope_pos hk₁ hkm₁ k₂ he₀
  have hr_pos : 0 < r := div_pos he₀ hkm
  have hdiff : ksConst k₁ km₁ * (r - m) * (r + m) + (kmConst k₁ km₁ k₂ - e₀) * (r - m) < 0 := by
    dsimp [m] at hq₁ ⊢
    linear_combination hneg - hq₁
  have hfac : (r - m) * (ksConst k₁ km₁ * (r + m) + (kmConst k₁ km₁ k₂ - e₀)) < 0 := by
    linarith
  have hsum_pos : 0 < ksConst k₁ km₁ * (r + m) + (kmConst k₁ km₁ k₂ - e₀) := by
    have he₀_eq : (kmConst k₁ km₁ k₂ - e₀) * m = e₀ - ksConst k₁ km₁ * m ^ 2 := by
      dsimp [m] at hq₁ ⊢
      linear_combination hq₁
    nlinarith [mul_pos hks hr_pos, mul_pos hks hm_pos]
  nlinarith

/-- Ordering and strict negativity of the origin eigenvalues `\lambda_- < \lambda_+ < 0`,
together with directional eigenvalue expressions via `slowSlope` and `fastSlope`. -/
theorem originEigen_lt_and_eq_slope {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    originEigenMinus k₁ km₁ k₂ e₀ < originEigenPlus k₁ km₁ k₂ e₀ ∧
      originEigenPlus k₁ km₁ k₂ e₀ < 0 ∧
      originEigenPlus k₁ km₁ k₂ e₀ = k₁ * (-e₀ + ksConst k₁ km₁ * slowSlope k₁ km₁ k₂ e₀) ∧
      originEigenMinus k₁ km₁ k₂ e₀ = k₁ * (-e₀ + ksConst k₁ km₁ * fastSlope k₁ km₁ k₂ e₀) := by
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hK := vanSlykeConst_pos hk₁ hk₂
  have hsum_pos : 0 < kmConst k₁ km₁ k₂ + e₀ := add_pos hkm he₀
  have hdisc := originDisc_pos hk₁ hkm₁ k₂ he₀
  have hinner_lt : 1 - 4 * vanSlykeConst k₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + e₀) ^ 2 < 1 := by
    have h4 : 0 < 4 * vanSlykeConst k₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + e₀) ^ 2 :=
      div_pos (mul_pos (mul_pos (by positivity) hK) he₀) (sq_pos_of_pos hsum_pos)
    linarith
  have hinner_pos : 0 < 1 - 4 * vanSlykeConst k₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + e₀) ^ 2 := by
    have hscale :
        1 - 4 * vanSlykeConst k₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + e₀) ^ 2 =
          originDisc k₁ km₁ k₂ e₀ / (km₁ + k₂ + k₁ * e₀) ^ 2 := by
      rw [vanSlykeConst_def, kmConst_def, originDisc_def]
      field_simp
    rw [hscale]
    exact div_pos hdisc (sq_pos_of_pos (by positivity))
  have hsqrt_pos :
      0 < Real.sqrt (1 - 4 * vanSlykeConst k₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + e₀) ^ 2) :=
    Real.sqrt_pos.mpr hinner_pos
  have hsqrt_lt :
      Real.sqrt (1 - 4 * vanSlykeConst k₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + e₀) ^ 2) < 1 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hinner_lt)
  have hscale_sqrt :
      k₁ * (kmConst k₁ km₁ k₂ + e₀) *
          Real.sqrt (1 - 4 * vanSlykeConst k₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + e₀) ^ 2) =
        Real.sqrt (originDisc k₁ km₁ k₂ e₀) := by
    have hmul : k₁ * (kmConst k₁ km₁ k₂ + e₀) = km₁ + k₂ + k₁ * e₀ := by
      rw [kmConst_def]; field_simp
    have hnonneg : 0 ≤ km₁ + k₂ + k₁ * e₀ := by positivity
    rw [hmul, ← Real.sqrt_sq hnonneg, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    rw [vanSlykeConst_def, kmConst_def, originDisc_def]
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [originEigenMinus_def, originEigenPlus_def]
    exact mul_lt_mul_of_pos_left (by linarith) (mul_pos (by positivity) hsum_pos)
  · rw [originEigenPlus_def]
    exact mul_neg_of_pos_of_neg (mul_pos (by positivity) hsum_pos) (by linarith)
  · rw [originEigenPlus_def, slowSlope_def, ksConst_def, kmConst_def, vanSlykeConst_def]
    have h1 := hscale_sqrt
    rw [kmConst_def, vanSlykeConst_def] at h1
    have hsplit : (k₁ / 2) * ((km₁ + k₂) / k₁ + e₀) *
        (-1 + Real.sqrt (1 - 4 * (k₂ / k₁) * e₀ / ((km₁ + k₂) / k₁ + e₀) ^ 2)) =
        -(km₁ + k₂ + k₁ * e₀) / 2 +
          (k₁ * ((km₁ + k₂) / k₁ + e₀) *
            Real.sqrt (1 - 4 * (k₂ / k₁) * e₀ / ((km₁ + k₂) / k₁ + e₀) ^ 2)) / 2 := by
      field_simp
    rw [hsplit, h1]
    field_simp
    ring
  · rw [originEigenMinus_def, fastSlope_def, ksConst_def, kmConst_def, vanSlykeConst_def]
    have h1 := hscale_sqrt
    rw [kmConst_def, vanSlykeConst_def] at h1
    have hsplit : (k₁ / 2) * ((km₁ + k₂) / k₁ + e₀) *
        (-1 - Real.sqrt (1 - 4 * (k₂ / k₁) * e₀ / ((km₁ + k₂) / k₁ + e₀) ^ 2)) =
        -(km₁ + k₂ + k₁ * e₀) / 2 -
          (k₁ * ((km₁ + k₂) / k₁ + e₀) *
            Real.sqrt (1 - 4 * (k₂ / k₁) * e₀ / ((km₁ + k₂) / k₁ + e₀) ^ 2)) / 2 := by
      field_simp
    rw [hsplit, h1]
    field_simp
    ring

/-! ## Nullclines, Anti-Funnel Fences, and Trapping Regions -/

/-- Horizontal ($c$-) nullcline $\gamma_c(s) = e_0 s / (K_M + s)$ in `\eqref{graphC}`. -/
def gammaC (k₁ km₁ k₂ e₀ s : ℝ) : ℝ :=
  e₀ * s / (kmConst k₁ km₁ k₂ + s)

/-- Defining equality for `gammaC`. -/
theorem gammaC_def (k₁ km₁ k₂ e₀ : ℝ) :
    gammaC k₁ km₁ k₂ e₀ = fun s ↦ e₀ * s / (kmConst k₁ km₁ k₂ + s) := by rfl

/-- Pointwise evaluation of `gammaC`. -/
@[simp, grind =]
theorem gammaC_apply (k₁ km₁ k₂ e₀ s : ℝ) :
    gammaC k₁ km₁ k₂ e₀ s = e₀ * s / (kmConst k₁ km₁ k₂ + s) := by rfl

/-- Value $\gamma_c(0) = 0$. -/
theorem gammaC_zero (k₁ km₁ k₂ e₀ : ℝ) : gammaC k₁ km₁ k₂ e₀ 0 = 0 := by simp

/-- Vertical ($s$-) nullcline $\gamma_s(s) = e_0 s / (K_S + s)$. -/
def gammaS (k₁ km₁ e₀ s : ℝ) : ℝ :=
  e₀ * s / (ksConst k₁ km₁ + s)

/-- Defining equality for `gammaS`. -/
theorem gammaS_def (k₁ km₁ e₀ : ℝ) :
    gammaS k₁ km₁ e₀ = fun s ↦ e₀ * s / (ksConst k₁ km₁ + s) := by rfl

/-- Pointwise evaluation of `gammaS`. -/
@[simp, grind =]
theorem gammaS_apply (k₁ km₁ e₀ s : ℝ) :
    gammaS k₁ km₁ e₀ s = e₀ * s / (ksConst k₁ km₁ + s) := by rfl

/-- Value $\gamma_s(0) = 0$. -/
theorem gammaS_zero (k₁ km₁ e₀ : ℝ) : gammaS k₁ km₁ e₀ 0 = 0 := by simp

/-- Calder--Siegel lower fence $\alpha_{cs}(s) = m e_0 s / (e_0 + m s)$ in `\eqref{CSfence}`. -/
def alphaCS (k₁ km₁ k₂ e₀ s : ℝ) : ℝ :=
  slowSlope k₁ km₁ k₂ e₀ * e₀ * s / (e₀ + slowSlope k₁ km₁ k₂ e₀ * s)

/-- Defining equality for `alphaCS`. -/
theorem alphaCS_def (k₁ km₁ k₂ e₀ : ℝ) :
    alphaCS k₁ km₁ k₂ e₀ = fun s ↦
      slowSlope k₁ km₁ k₂ e₀ * e₀ * s / (e₀ + slowSlope k₁ km₁ k₂ e₀ * s) := by rfl

/-- Pointwise evaluation of `alphaCS`. -/
@[simp, grind =]
theorem alphaCS_apply (k₁ km₁ k₂ e₀ s : ℝ) :
    alphaCS k₁ km₁ k₂ e₀ s =
      slowSlope k₁ km₁ k₂ e₀ * e₀ * s / (e₀ + slowSlope k₁ km₁ k₂ e₀ * s) := by rfl

/-- Kumar--Josi\'c improved lower fence $\gamma(s)$ from `\eqref{eq:improvedQSS}`. -/
def gammaImproved (k₁ km₁ k₂ e₀ s : ℝ) : ℝ :=
  e₀ * s / (ksConst k₁ km₁ + s) -
    vanSlykeConst k₁ k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s) /
      ((ksConst k₁ km₁ + s) * (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2))

/-- Defining equality for `gammaImproved`. -/
theorem gammaImproved_def (k₁ km₁ k₂ e₀ : ℝ) :
    gammaImproved k₁ km₁ k₂ e₀ = fun s ↦
      e₀ * s / (ksConst k₁ km₁ + s) -
        vanSlykeConst k₁ k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s) /
          ((ksConst k₁ km₁ + s) * (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2)) := by
  rfl

/-- Pointwise evaluation of `gammaImproved`. -/
@[simp, grind =]
theorem gammaImproved_apply (k₁ km₁ k₂ e₀ s : ℝ) :
    gammaImproved k₁ km₁ k₂ e₀ s =
      e₀ * s / (ksConst k₁ km₁ + s) -
        vanSlykeConst k₁ k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s) /
          ((ksConst k₁ km₁ + s) * (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2)) := by
  rfl

/-- Slow-product QSS variety $\gamma_{SP}(s)$ from `\eqref{eq:qss_sp}`. -/
def gammaSP (k₁ km₁ k₂ e₀ s : ℝ) : ℝ :=
  e₀ * s / (ksConst k₁ km₁ + s) -
    vanSlykeConst k₁ k₂ * e₀ * s / (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2)

/-- Defining equality for `gammaSP`. -/
theorem gammaSP_def (k₁ km₁ k₂ e₀ : ℝ) :
    gammaSP k₁ km₁ k₂ e₀ = fun s ↦
      e₀ * s / (ksConst k₁ km₁ + s) -
        vanSlykeConst k₁ k₂ * e₀ * s / (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2) := by
  rfl

/-- Pointwise evaluation of `gammaSP`. -/
@[simp, grind =]
theorem gammaSP_apply (k₁ km₁ k₂ e₀ s : ℝ) :
    gammaSP k₁ km₁ k₂ e₀ s =
      e₀ * s / (ksConst k₁ km₁ + s) -
        vanSlykeConst k₁ k₂ * e₀ * s / (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2) := by
  rfl

/-- Trapping region $\Gamma = \{(s, c) \in \mathbb{R}^2_{\ge 0} : \gamma_c(s) \le c \le
\gamma_s(s)\}$ between the two nullclines. -/
def regionGamma (k₁ km₁ k₂ e₀ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ gammaC k₁ km₁ k₂ e₀ p.1 ≤ p.2 ∧ p.2 ≤ gammaS k₁ km₁ e₀ p.1}

/-- Membership characterization for `regionGamma`. -/
theorem mem_regionGamma_iff {k₁ km₁ k₂ e₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ regionGamma k₁ km₁ k₂ e₀ ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ gammaC k₁ km₁ k₂ e₀ p.1 ≤ p.2 ∧ p.2 ≤ gammaS k₁ km₁ e₀ p.1 := by
  rfl

/-- Calder--Siegel anti-funnel $\Gamma_{cs} = \{(s, c) : a \le s,\; \gamma_c(s) \le c \le
\alpha_{cs}(s)\}$ over $[a, \infty)$. -/
def regionGammaCS (k₁ km₁ k₂ e₀ a : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | a ≤ p.1 ∧ gammaC k₁ km₁ k₂ e₀ p.1 ≤ p.2 ∧ p.2 ≤ alphaCS k₁ km₁ k₂ e₀ p.1}

/-- Membership characterization for `regionGammaCS`. -/
theorem mem_regionGammaCS_iff {k₁ km₁ k₂ e₀ a : ℝ} {p : ℝ × ℝ} :
    p ∈ regionGammaCS k₁ km₁ k₂ e₀ a ↔
      a ≤ p.1 ∧ gammaC k₁ km₁ k₂ e₀ p.1 ≤ p.2 ∧ p.2 ≤ alphaCS k₁ km₁ k₂ e₀ p.1 := by
  rfl

/-- Standard QSSA trapping region $\Gamma_0 = \{(s, c) \in \mathbb{R}^2_{\ge 0} : \gamma_c(s) \le
c \le \gamma(s)\}$ in `\eqref{gamma}`. -/
def regionGamma0 (k₁ km₁ k₂ e₀ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ gammaC k₁ km₁ k₂ e₀ p.1 ≤ p.2 ∧ p.2 ≤ gammaImproved k₁ km₁ k₂ e₀ p.1}

/-- Membership characterization for `regionGamma0`. -/
theorem mem_regionGamma0_iff {k₁ km₁ k₂ e₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ regionGamma0 k₁ km₁ k₂ e₀ ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ gammaC k₁ km₁ k₂ e₀ p.1 ≤ p.2 ∧ p.2 ≤ gammaImproved k₁ km₁ k₂ e₀ p.1 := by
  rfl

/-- Slow-product QSSA trapping region $\Gamma_{SP} = \{(s, c) \in \mathbb{R}^2_{\ge 0} :
\gamma_{SP}(s) \le c \le \gamma(s)\}$ in `\eqref{gamma_SP}`. -/
def regionGammaSP (k₁ km₁ k₂ e₀ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ gammaSP k₁ km₁ k₂ e₀ p.1 ≤ p.2 ∧ p.2 ≤ gammaImproved k₁ km₁ k₂ e₀ p.1}

/-- Membership characterization for `regionGammaSP`. -/
theorem mem_regionGammaSP_iff {k₁ km₁ k₂ e₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ regionGammaSP k₁ km₁ k₂ e₀ ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ gammaSP k₁ km₁ k₂ e₀ p.1 ≤ p.2 ∧
        p.2 ≤ gammaImproved k₁ km₁ k₂ e₀ p.1 := by rfl

/-! ## Reduced Rates, Error Bounds, and Intersection Quantities -/

/-- Standard QSSA substrate depletion rate `\eqref{sQSSA}`. -/
def sQSSARate (k₁ km₁ k₂ e₀ s : ℝ) : ℝ :=
  -(k₂ * e₀ * s) / (kmConst k₁ km₁ k₂ + s)

/-- Defining equality for `sQSSARate`. -/
theorem sQSSARate_def (k₁ km₁ k₂ e₀ : ℝ) :
    sQSSARate k₁ km₁ k₂ e₀ = fun s ↦ -(k₂ * e₀ * s) / (kmConst k₁ km₁ k₂ + s) := by rfl

/-- Pointwise evaluation of `sQSSARate`. -/
@[simp, grind =]
theorem sQSSARate_apply (k₁ km₁ k₂ e₀ s : ℝ) :
    sQSSARate k₁ km₁ k₂ e₀ s = -(k₂ * e₀ * s) / (kmConst k₁ km₁ k₂ + s) := by rfl

/-- Calder--Siegel reduced rate `\eqref{CSR}`. -/
def csRate (k₁ km₁ k₂ e₀ s : ℝ) : ℝ :=
  -(e₀ * s / (e₀ + slowSlope k₁ km₁ k₂ e₀ * s)) * (k₁ * e₀ - km₁ * slowSlope k₁ km₁ k₂ e₀)

/-- Defining equality for `csRate`. -/
theorem csRate_def (k₁ km₁ k₂ e₀ : ℝ) :
    csRate k₁ km₁ k₂ e₀ = fun s ↦
      -(e₀ * s / (e₀ + slowSlope k₁ km₁ k₂ e₀ * s)) *
        (k₁ * e₀ - km₁ * slowSlope k₁ km₁ k₂ e₀) := by rfl

/-- Pointwise evaluation of `csRate`. -/
@[simp, grind =]
theorem csRate_apply (k₁ km₁ k₂ e₀ s : ℝ) :
    csRate k₁ km₁ k₂ e₀ s =
      -(e₀ * s / (e₀ + slowSlope k₁ km₁ k₂ e₀ * s)) *
        (k₁ * e₀ - km₁ * slowSlope k₁ km₁ k₂ e₀) := by rfl

/-- Improved upper-fence substrate depletion rate `\eqref{eq:improvedQSSreduction}`. -/
def improvedQSSARate (k₁ km₁ k₂ e₀ s : ℝ) : ℝ :=
  -(k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s)) /
    (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2)

/-- Defining equality for `improvedQSSARate`. -/
theorem improvedQSSARate_def (k₁ km₁ k₂ e₀ : ℝ) :
    improvedQSSARate k₁ km₁ k₂ e₀ = fun s ↦
      -(k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s)) /
        (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2) := by rfl

/-- Pointwise evaluation of `improvedQSSARate`. -/
@[simp, grind =]
theorem improvedQSSARate_apply (k₁ km₁ k₂ e₀ s : ℝ) :
    improvedQSSARate k₁ km₁ k₂ e₀ s =
      -(k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s)) /
        (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2) := by rfl

/-- Slow-product QSS substrate depletion rate in `\eqref{slowp}`. -/
def spQSSARate (k₁ km₁ k₂ e₀ s : ℝ) : ℝ :=
  -(k₂ * e₀ * s * (ksConst k₁ km₁ + s)) /
    (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2)

/-- Defining equality for `spQSSARate`. -/
theorem spQSSARate_def (k₁ km₁ k₂ e₀ : ℝ) :
    spQSSARate k₁ km₁ k₂ e₀ = fun s ↦
      -(k₂ * e₀ * s * (ksConst k₁ km₁ + s)) /
        (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2) := by rfl

/-- Pointwise evaluation of `spQSSARate`. -/
@[simp, grind =]
theorem spQSSARate_apply (k₁ km₁ k₂ e₀ s : ℝ) :
    spQSSARate k₁ km₁ k₂ e₀ s =
      -(k₂ * e₀ * s * (ksConst k₁ km₁ + s)) /
        (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2) := by rfl

/-- Second component of the paper's `\eqref{slowp}` / `\eqref{slowp2}` formula, obtained by
evaluating $\dot{c}(s, \gamma_{SP}(s))$. -/
def spQSSADc (k₁ km₁ k₂ e₀ s : ℝ) : ℝ :=
  spQSSARate k₁ km₁ k₂ e₀ s *
    ((ksConst k₁ km₁ * e₀ - vanSlykeConst k₁ k₂ * (ksConst k₁ km₁ + s)) /
      (ksConst k₁ km₁ + s) ^ 2)

/-- Defining equality for `spQSSADc`. -/
theorem spQSSADc_def (k₁ km₁ k₂ e₀ : ℝ) :
    spQSSADc k₁ km₁ k₂ e₀ = fun s ↦
      spQSSARate k₁ km₁ k₂ e₀ s *
        ((ksConst k₁ km₁ * e₀ - vanSlykeConst k₁ k₂ * (ksConst k₁ km₁ + s)) /
          (ksConst k₁ km₁ + s) ^ 2) := by rfl

/-- Second component of the exact TFPV projection $\pi^s f_1|_{S_0}$ tangent to
$S_0 = \{c = e_0 s / (K_S + s)\}$ for small $k_2$. -/
def spQSSATrueDc (k₁ km₁ k₂ e₀ s : ℝ) : ℝ :=
  spQSSARate k₁ km₁ k₂ e₀ s * (ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2)

/-- Defining equality for `spQSSATrueDc`. -/
theorem spQSSATrueDc_def (k₁ km₁ k₂ e₀ : ℝ) :
    spQSSATrueDc k₁ km₁ k₂ e₀ = fun s ↦
      spQSSARate k₁ km₁ k₂ e₀ s * (ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2) := by rfl

/-- Local error bound function $\varphi(s) = K_M e_0 / (K_M + s)^2$ in `\eqref{sbound}`. -/
def phiBound (k₁ km₁ k₂ e₀ s : ℝ) : ℝ :=
  kmConst k₁ km₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + s) ^ 2

/-- Defining equality for `phiBound`. -/
theorem phiBound_def (k₁ km₁ k₂ e₀ : ℝ) :
    phiBound k₁ km₁ k₂ e₀ = fun s ↦ kmConst k₁ km₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + s) ^ 2 := by rfl

/-- Pointwise evaluation of `phiBound`. -/
@[simp, grind =]
theorem phiBound_apply (k₁ km₁ k₂ e₀ s : ℝ) :
    phiBound k₁ km₁ k₂ e₀ s = kmConst k₁ km₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + s) ^ 2 := by rfl

/-- Ratio $\mu = \varepsilon_{RS} / (1 + \varepsilon_{RS})^2$ from `\eqref{sbound2}`. -/
def muBound (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  epsRS k₁ km₁ k₂ e₀ / (1 + epsRS k₁ km₁ k₂ e₀) ^ 2

/-- Defining equality for `muBound`. -/
theorem muBound_def (k₁ km₁ k₂ e₀ : ℝ) :
    muBound k₁ km₁ k₂ e₀ = epsRS k₁ km₁ k₂ e₀ / (1 + epsRS k₁ km₁ k₂ e₀) ^ 2 := by rfl

/-- Value $\varphi(e_0) = \mu$. -/
theorem phiBound_at_e₀ {k₁ km₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂)
    (e₀ : ℝ) : phiBound k₁ km₁ k₂ e₀ e₀ = muBound k₁ km₁ k₂ e₀ := by
  have hkm : kmConst k₁ km₁ k₂ ≠ 0 := (kmConst_pos hk₁ hkm₁ hk₂).ne'
  rw [phiBound_apply, muBound_def, epsRS_def]
  field_simp

/-- Intersection substrate value $s^* = (k_{-1}/k_2)(e_0 - K)$ from `\eqref{eq:sp_intersection}`. -/
def sStar (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  (km₁ / k₂) * (e₀ - vanSlykeConst k₁ k₂)

/-- Defining equality for `sStar`. -/
theorem sStar_def (k₁ km₁ k₂ e₀ : ℝ) :
    sStar k₁ km₁ k₂ e₀ = (km₁ / k₂) * (e₀ - vanSlykeConst k₁ k₂) := by rfl

/-- Expanded form $s^* = k_{-1} e_0 / k_2 - k_{-1} / k_1$ when $k_2 \ne 0$. -/
theorem sStar_eq_sub (k₁ km₁ : ℝ) {k₂ : ℝ} (hk₂ : k₂ ≠ 0) (e₀ : ℝ) :
    sStar k₁ km₁ k₂ e₀ = km₁ * e₀ / k₂ - km₁ / k₁ := by
  rw [sStar_def, vanSlykeConst_def]
  field_simp

/-- Repaired modified initial substrate $\tilde{s}$ on the small-$k_2$ fast fiber
$s + e_0 s / (K_S + s) = s_0$ from Appendix F (restoring factor `4` in the discriminant). -/
def modifiedInitS (k₁ km₁ e₀ s₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (s₀ - e₀ - ksConst k₁ km₁ +
      Real.sqrt ((s₀ - e₀ - ksConst k₁ km₁) ^ 2 + 4 * s₀ * ksConst k₁ km₁))

/-- Defining equality for `modifiedInitS`. -/
theorem modifiedInitS_def (k₁ km₁ e₀ s₀ : ℝ) :
    modifiedInitS k₁ km₁ e₀ s₀ =
      (1 / 2 : ℝ) *
        (s₀ - e₀ - ksConst k₁ km₁ +
          Real.sqrt ((s₀ - e₀ - ksConst k₁ km₁) ^ 2 + 4 * s₀ * ksConst k₁ km₁)) := by rfl

/-! ## Curve Ordering, Derivatives, and Phase-Plane Monotonicity -/

/-- Difference $\gamma(s) - \gamma_c(s) > 0$ for $s > 0$. -/
theorem gammaImproved_sub_gammaC_eq {k₁ km₁ k₂ e₀ s : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) (hs : 0 ≤ s) :
    gammaImproved k₁ km₁ k₂ e₀ s - gammaC k₁ km₁ k₂ e₀ s =
      vanSlykeConst k₁ k₂ * kmConst k₁ km₁ k₂ * e₀ ^ 2 * s /
        ((ksConst k₁ km₁ + s) * (kmConst k₁ km₁ k₂ + s) *
          (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2)) := by
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hadd := kmConst_eq_add k₁ km₁ k₂
  have hd1 : ksConst k₁ km₁ + s ≠ 0 := by linarith
  have hd2 : kmConst k₁ km₁ k₂ + s ≠ 0 := by linarith
  have hd3 : kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2 ≠ 0 := by positivity
  rw [gammaImproved_apply, gammaC_apply]
  field_simp
  linear_combination (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2) * e₀ * s * hadd

/-- Strict ordering $\gamma_c(s) < \gamma(s) < \gamma_s(s)$ for all $s > 0$. -/
theorem gammaC_lt_gammaImproved_lt_gammaS {k₁ km₁ k₂ e₀ s : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    gammaC k₁ km₁ k₂ e₀ s < gammaImproved k₁ km₁ k₂ e₀ s ∧
      gammaImproved k₁ km₁ k₂ e₀ s < gammaS k₁ km₁ e₀ s := by
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hK := vanSlykeConst_pos hk₁ hk₂
  have hden : 0 < (ksConst k₁ km₁ + s) * (kmConst k₁ km₁ k₂ + s) *
      (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2) := by positivity
  constructor
  · rw [← sub_pos, gammaImproved_sub_gammaC_eq hk₁ hkm₁ hk₂ he₀.le hs.le]
    exact div_pos (by positivity) hden
  · rw [gammaImproved_apply, gammaS_apply, sub_lt_self_iff]
    exact div_pos (by positivity) (by positivity)

/-- Derivative of `mmSlope` with respect to $c$ is $\frac{K e_0 s}{(e_0 s - (K_S + s) c)^2}$. -/
theorem hasDerivAt_mmSlope_c {k₁ km₁ k₂ e₀ s c : ℝ}
    (hden : e₀ * s - (ksConst k₁ km₁ + s) * c ≠ 0) :
    HasDerivAt (mmSlope k₁ km₁ k₂ e₀ s)
      (vanSlykeConst k₁ k₂ * e₀ * s / (e₀ * s - (ksConst k₁ km₁ + s) * c) ^ 2) c := by
  have hnum : HasDerivAt (fun y ↦ -(e₀ * s - (kmConst k₁ km₁ k₂ + s) * y))
      (kmConst k₁ km₁ k₂ + s) c := by
    have h1 : HasDerivAt (fun y ↦ (kmConst k₁ km₁ k₂ + s) * y - e₀ * s)
        (kmConst k₁ km₁ k₂ + s) c := by
      simpa using ((hasDerivAt_id c).const_mul (kmConst k₁ km₁ k₂ + s)).sub_const (e₀ * s)
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by ring)
  have hden_d : HasDerivAt (fun y ↦ e₀ * s - (ksConst k₁ km₁ + s) * y)
      (-(ksConst k₁ km₁ + s)) c := by
    have h1 : HasDerivAt (fun y ↦ e₀ * s + (-(ksConst k₁ km₁ + s)) * y)
        (-(ksConst k₁ km₁ + s)) c := by
      simpa using ((hasDerivAt_id c).const_mul (-(ksConst k₁ km₁ + s))).const_add (e₀ * s)
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by ring)
  rw [mmSlope_def]
  refine (hnum.div hden_d hden).congr_deriv ?_
  congr 1
  rw [kmConst_eq_add k₁ km₁ k₂]
  ring

/-- Positivity of $e_0 s - (K_S + s) c$ whenever $s > 0$ and $c < \gamma_s(s)$. -/
theorem phaseDen_pos_of_lt_gammaS {k₁ km₁ e₀ s c : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hs : 0 < s) (hc : c < gammaS k₁ km₁ e₀ s) :
    0 < e₀ * s - (ksConst k₁ km₁ + s) * c := by
  have hden : 0 < ksConst k₁ km₁ + s := by linarith [ksConst_pos hk₁ hkm₁]
  rw [gammaS_apply, lt_div_iff₀ hden] at hc
  linarith

/-- Differentiability and nonnegativity of $\partial_c f(s, c)$ below $\gamma_s(s)$ for $s > 0$. -/
theorem deriv_mmSlope_nonneg {k₁ km₁ k₂ e₀ s c : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) (hs : 0 < s) (hc : c < gammaS k₁ km₁ e₀ s) :
    0 ≤ deriv (mmSlope k₁ km₁ k₂ e₀ s) c := by
  have hden := (phaseDen_pos_of_lt_gammaS hk₁ hkm₁ hs hc).ne'
  rw [(hasDerivAt_mmSlope_c hden).deriv]
  exact div_nonneg (mul_nonneg (mul_nonneg (vanSlykeConst_pos hk₁ hk₂).le he₀) hs.le)
    (sq_nonneg _)

/-- Smoothness (`ContDiffOn ℝ 1`) of `mmSlope` away from the $s$-nullcline $c = \gamma_s(s)$. -/
theorem contDiffOn_mmSlope {k₁ km₁ k₂ e₀ : ℝ} :
    ContDiffOn ℝ 1 (Function.uncurry (mmSlope k₁ km₁ k₂ e₀))
      {p : ℝ × ℝ | e₀ * p.1 - (ksConst k₁ km₁ + p.1) * p.2 ≠ 0} := by
  have hnum : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ -(e₀ * p.1 - (kmConst k₁ km₁ k₂ + p.1) * p.2)) :=
    ((contDiff_const.mul contDiff_fst).sub
      ((contDiff_const.add contDiff_fst).mul contDiff_snd)).neg
  have hden : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ e₀ * p.1 - (ksConst k₁ km₁ + p.1) * p.2) :=
    (contDiff_const.mul contDiff_fst).sub ((contDiff_const.add contDiff_fst).mul contDiff_snd)
  exact (hnum.contDiffOn.div hden.contDiffOn fun _ hp ↦ hp).congr fun p _ ↦ by rfl

end

end Papers.arxiv_2501_06406

end

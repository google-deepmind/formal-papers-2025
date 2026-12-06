module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangyang Cao, Qian Huang, Julian
   Koellermeier, Alexander Kurganov, Yongle Liu, "Flux Globalization Based Well-Balanced
   Path-Conservative Central-Upwind Schemes for Shallow Water Linearized Moment Equations",
   arXiv:2505.23144, https://arxiv.org/abs/2505.23144. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2505_23144.Scheme

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Numerical Examples, CFL Time-Step Rule, and Source Discrepancies Analysis

This module formalizes Section 4 and explicit counterexamples with sharp repairs
for the four mathematical discrepancies in the compiled source of Cao, Huang, Koellermeier,
Kurganov, and Liu (`arXiv:2505.23144`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_23144.hswlmeMaxWaveSpeed`, `hswlmeCflTimeStep`,
  `satisfiesCFLCondition_hswlmeCflTimeStep`: global maximum wave speed and explicit CFL time step
  $\Delta t = 0.45\,\Delta x / a_{\max}$ for SSP-RK3 time integration.
- `Papers.arxiv_2505_23144.ex1ContTopo`, `ex1DiscontTopo`, `ex1InitStateA`, `ex1InitStateB`,
  `ex1InitStateC`, `ex1InflowStateA`, `ex1OutflowStateB`, `ex1OutflowStateC`,
  `ex1_wb_vs_nwb_step_witness`: Example 1 smooth and discontinuous bed profiles, initial depth
  positivity, vanishing initial friction, Froude-regime wave-speed bounds for Cases (a)–(c), and
  joint lake-at-rest WB preservation vs. NWB failure at the step discontinuity.
- `Papers.arxiv_2505_23144.ex2PerturbedDepth`: Example 2 perturbed initial depth profile with
  positivity and exact perturbation gap on $[5.75, 6.25]$.
- `Papers.arxiv_2505_23144.ex3InitDepth`, `ex3InitAlpha`, `ex3InitState`: Example 3 dam-break
  setup ($N = 8$, $g = 1$), exact acoustic wave speeds, and inviscid vs. viscous friction.
- `Papers.arxiv_2505_23144.ex4Alpha`, `ex4InitState`, `ex4Alpha_eq_formula`: Example 4
  square-root velocity profile coefficients, closed-form identity, and eigenvalue enclosure.
- `Papers.arxiv_2505_23144.printedSteadyEq15`, `isHSWLMESteadyState_iff_sub_friction`,
  `erratum1_counterexample`, `erratum2_path_counterexample`, `erratum2_cell_counterexample`,
  `printedBComponentBuggy`, `erratum3_counterexample`, `printedBPhiPrevIndex`,
  `erratum4_counterexample`: genuine HSWLME counterexamples and sharp repairs for the four compiled
  source discrepancies.

## Source correspondence

- `\label{sec5}` (`arXiv:2505.23144`, lines 570–751):
  - CFL rule (lines 575–578): `hswlmeMaxWaveSpeed`, `hswlmeCflTimeStep`,
    `satisfiesCFLCondition_hswlmeCflTimeStep`.
  - Example 1 & Eq. `(4.1)` (lines 580–632): `ex1ContTopo`, `ex1DiscontTopo`, `ex1InitStateA`,
    `ex1InitStateB`, `ex1InitStateC`, `ex1_caseA_inflow_supercritical`,
    `ex1_caseB_outflow_subcritical`, `ex1_caseC_outflow_supercritical`,
    `ex1_wb_vs_nwb_step_witness`.
  - Example 2 (lines 683–697): `ex2PerturbedDepth`.
  - Example 3 (lines 699–720): `ex3InitDepth`, `ex3InitAlpha`, `ex3InitState`.
  - Example 4 (lines 737–751): `ex4Alpha`, `ex4InitState`, `ex4Alpha_eq_formula`.
- Errata locations (`arXiv:2505.23144`):
  - Eq. `(1.5)` (line 213): `printedSteadyEq15`, `isHSWLMESteadyState_iff_sub_friction`,
    `erratum1_counterexample`.
  - Section 3.2 (lines 479–480): `erratum2_path_counterexample`, `erratum2_cell_counterexample`.
  - Section 3.2 (lines 525 & 528): `printedBComponentBuggy`, `erratum3_counterexample`.
  - Section 3.2 (line 530): `printedBPhiPrevIndex`, `erratum4_counterexample`.

## Formalization Notes

- Eq. `(1.5)` (line 213) prints `+ \bm P(\bm U)` instead of `- \bm P(\bm U)` on the left-hand
  side; `erratum1_counterexample` constructs an explicit exponential steady state satisfying all
  standing assumptions where Eq. `(1.5)` fails at $x = 0$ in both momentum and moment equations.
- Section 3.2 (lines 479–480) prints a leading minus sign before the integrals defining
  $(R^{(i)})^\pm_{k+1/2}$; `erratum2_path_counterexample` and `erratum2_cell_counterexample`
  verify `+` against `trapPathQuad` and `globalSourceIntegrand`.
- Section 3.2 (lines 525 & 528) prints `-\frac{1}{2}` instead of `-1` on
  $((\alpha_i)_R + (\alpha_i)_L)(q_R - q_L)$ in $B_k^{(i)}$ and $B_{\bm\Psi, k+1/2}^{(i)}$;
  `erratum3_counterexample` exhibits the failure of `globalFluxPlus_sub_globalFluxMinus`.
- Section 3.2 (line 530) prints left-sided interface index `k - 1/2` in place of `k + 1/2` inside
  $B_{\bm\Psi, k+1/2}^{(i)}$; `erratum4_counterexample` verifies the resulting jump mismatch.
-/

@[expose] public section

open MeasureTheory Filter Set Topology Matrix NumericalAnalysis.FiniteVolume

namespace Papers.arxiv_2505_23144

/-! ### 1. CFL Time-Step Rule -/

section CFLRule

/-- Maximum characteristic propagation speed across `Nx` cell interfaces, defined as
`sup_{k : Fin Nx} max (aPlus k) (-aMinus k)`. -/
noncomputable def hswlmeMaxWaveSpeed {Nx : ℕ} [NeZero Nx]
    (aMinus aPlus : Fin Nx → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ max (aPlus k) (-aMinus k)

/-- Definitional unfolding lemma for `hswlmeMaxWaveSpeed`. -/
theorem hswlmeMaxWaveSpeed_def {Nx : ℕ} [NeZero Nx] (aMinus aPlus : Fin Nx → ℝ) :
    hswlmeMaxWaveSpeed aMinus aPlus =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ max (aPlus k) (-aMinus k) := rfl

/-- Each interface maximum `max (aPlus k) (-aMinus k)` is bounded by `hswlmeMaxWaveSpeed`. -/
theorem le_hswlmeMaxWaveSpeed {Nx : ℕ} [NeZero Nx] (aMinus aPlus : Fin Nx → ℝ) (k : Fin Nx) :
    max (aPlus k) (-aMinus k) ≤ hswlmeMaxWaveSpeed aMinus aPlus :=
  Finset.le_sup' (fun j ↦ max (aPlus j) (-aMinus j)) (Finset.mem_univ k)

/-- Upper propagation speed bound `aPlus k ≤ hswlmeMaxWaveSpeed aMinus aPlus`. -/
theorem aPlus_le_hswlmeMaxWaveSpeed {Nx : ℕ} [NeZero Nx] (aMinus aPlus : Fin Nx → ℝ)
    (k : Fin Nx) : aPlus k ≤ hswlmeMaxWaveSpeed aMinus aPlus :=
  (le_max_left _ _).trans (le_hswlmeMaxWaveSpeed aMinus aPlus k)

/-- Lower propagation speed magnitude bound `-aMinus k ≤ hswlmeMaxWaveSpeed aMinus aPlus`. -/
theorem neg_aMinus_le_hswlmeMaxWaveSpeed {Nx : ℕ} [NeZero Nx] (aMinus aPlus : Fin Nx → ℝ)
    (k : Fin Nx) : -aMinus k ≤ hswlmeMaxWaveSpeed aMinus aPlus :=
  (le_max_right _ _).trans (le_hswlmeMaxWaveSpeed aMinus aPlus k)

/-- Nonnegativity of `hswlmeMaxWaveSpeed` whenever `aMinus k ≤ 0` and `0 ≤ aPlus k` at every
interface `k : Fin Nx`. -/
theorem hswlmeMaxWaveSpeed_nonneg {Nx : ℕ} [NeZero Nx] {aMinus aPlus : Fin Nx → ℝ}
    (haM : ∀ k : Fin Nx, aMinus k ≤ 0) (haP : ∀ k : Fin Nx, 0 ≤ aPlus k) :
    0 ≤ hswlmeMaxWaveSpeed aMinus aPlus := by
  have havg : 0 ≤ (aPlus 0 + (-aMinus 0)) / 2 := by linarith [haP 0, haM 0]
  have hmax : (aPlus 0 + (-aMinus 0)) / 2 ≤ max (aPlus 0) (-aMinus 0) := by
    linarith [le_max_left (aPlus 0) (-aMinus 0), le_max_right (aPlus 0) (-aMinus 0)]
  exact havg.trans (hmax.trans (le_hswlmeMaxWaveSpeed aMinus aPlus 0))

/-- Strict positivity of `hswlmeMaxWaveSpeed` whenever at least one interface satisfies
`aMinus k < aPlus k`. -/
theorem hswlmeMaxWaveSpeed_pos_of_lt {Nx : ℕ} [NeZero Nx] {aMinus aPlus : Fin Nx → ℝ}
    (hlt : ∃ k : Fin Nx, aMinus k < aPlus k) :
    0 < hswlmeMaxWaveSpeed aMinus aPlus := by
  obtain ⟨k, hk⟩ := hlt
  have havg : 0 < (aPlus k + (-aMinus k)) / 2 := by linarith
  have hmax : (aPlus k + (-aMinus k)) / 2 ≤ max (aPlus k) (-aMinus k) := by
    linarith [le_max_left (aPlus k) (-aMinus k), le_max_right (aPlus k) (-aMinus k)]
  exact lt_of_lt_of_le (lt_of_lt_of_le havg hmax) (le_hswlmeMaxWaveSpeed aMinus aPlus k)

/-- Any value `μ ∈ [aMinus k, aPlus k]` has magnitude at most `hswlmeMaxWaveSpeed aMinus aPlus`.
-/
theorem abs_mem_Icc_le_hswlmeMaxWaveSpeed {Nx : ℕ} [NeZero Nx] (aMinus aPlus : Fin Nx → ℝ)
    {k : Fin Nx} {μ : ℝ} (hμ : μ ∈ Set.Icc (aMinus k) (aPlus k)) :
    |μ| ≤ hswlmeMaxWaveSpeed aMinus aPlus := by
  rw [abs_le]
  exact ⟨by linarith [neg_aMinus_le_hswlmeMaxWaveSpeed aMinus aPlus k, hμ.1],
    hμ.2.trans (aPlus_le_hswlmeMaxWaveSpeed aMinus aPlus k)⟩

/-- Explicit HSWLME CFL time step `0.45 * dx / aMax`. -/
noncomputable def hswlmeCflTimeStep (dx aMax : ℝ) : ℝ :=
  cflTimeStep (9 / 20 : ℝ) dx aMax

/-- Definitional unfolding lemma for `hswlmeCflTimeStep`. -/
theorem hswlmeCflTimeStep_def (dx aMax : ℝ) :
    hswlmeCflTimeStep dx aMax = cflTimeStep (9 / 20 : ℝ) dx aMax := rfl

/-- Decimal form `0.45 * dx / aMax` of `hswlmeCflTimeStep`. -/
theorem hswlmeCflTimeStep_eq_decimal (dx aMax : ℝ) :
    hswlmeCflTimeStep dx aMax = 0.45 * dx / aMax := by
  rw [hswlmeCflTimeStep_def, cflTimeStep_def]; norm_num

/-- Positivity of `hswlmeCflTimeStep` when `0 < dx` and `0 < aMax`. -/
theorem hswlmeCflTimeStep_pos {dx aMax : ℝ} (hdx : 0 < dx) (ha : 0 < aMax) :
    0 < hswlmeCflTimeStep dx aMax :=
  cflTimeStep_pos (by norm_num) hdx ha

/-- Verification that `hswlmeCflTimeStep dx aMax` satisfies `SatisfiesCFLCondition` with Courant
number `0.45` whenever `0 < dx` and `0 < aMax`. -/
theorem satisfiesCFLCondition_hswlmeCflTimeStep {dx aMax : ℝ} (hdx : 0 < dx) (ha : 0 < aMax) :
    SatisfiesCFLCondition (hswlmeCflTimeStep dx aMax) dx aMax (9 / 20 : ℝ) :=
  satisfiesCFLCondition_cflTimeStep (by norm_num) (by norm_num) hdx ha

/-- Global CFL stability and eigenvalue enclosure across all `Nx` interfaces using one-sided local
propagation speeds `localSpeedMinusOfConserved` and `localSpeedPlusOfConserved`. -/
theorem hswlmeCflTimeStep_conserved_enclosure {N Nx : ℕ} [NeZero Nx] {g dx : ℝ}
    (UMinus UPlus : Fin Nx → Fin (N + 2) → ℝ) (hdx : 0 < dx)
    (hdepth : ∀ k : Fin Nx, 0 < g * UMinus k 0 ∧ 0 < g * UPlus k 0) :
    let aMinus : Fin Nx → ℝ := fun k ↦ localSpeedMinusOfConserved g (UMinus k) (UPlus k)
    let aPlus : Fin Nx → ℝ := fun k ↦ localSpeedPlusOfConserved g (UMinus k) (UPlus k)
    let aMax : ℝ := hswlmeMaxWaveSpeed aMinus aPlus
    0 < aMax ∧ SatisfiesCFLCondition (hswlmeCflTimeStep dx aMax) dx aMax (9 / 20 : ℝ) ∧
      ∀ (k : Fin Nx) (μ : ℝ),
        ((μ • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) -
            hswlmeSystemMatrix g (UMinus k 0) (velocityOfConserved (UMinus k))
              (momentCoeffOfConserved (UMinus k))).det = 0 ∨
          (μ • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) -
            hswlmeSystemMatrix g (UPlus k 0) (velocityOfConserved (UPlus k))
              (momentCoeffOfConserved (UPlus k))).det = 0) →
        |μ| ≤ aMax := by
  intro aMinus aPlus aMax
  have hlt0 : aMinus 0 < aPlus 0 :=
    localSpeedMinus_lt_localSpeedPlus _ _ _ _ (Or.inl (hdepth 0).1)
  have haMax : 0 < aMax := hswlmeMaxWaveSpeed_pos_of_lt ⟨0, hlt0⟩
  refine ⟨haMax, satisfiesCFLCondition_hswlmeCflTimeStep hdx haMax, fun k μ hdet ↦ ?_⟩
  have hIcc : μ ∈ Set.Icc (aMinus k) (aPlus k) := by
    refine mem_Icc_localSpeed_of_det_eq_zero g (UMinus k 0) (velocityOfConserved (UMinus k))
      (momentCoeffOfConserved (UMinus k)) (UPlus k 0) (velocityOfConserved (UPlus k))
      (momentCoeffOfConserved (UPlus k)) ?_
    rcases hdet with hL | hR
    · exact Or.inl ⟨(hdepth k).1.le, hL⟩
    · exact Or.inr ⟨(hdepth k).2.le, hR⟩
  exact abs_mem_Icc_le_hswlmeMaxWaveSpeed aMinus aPlus hIcc

end CFLRule

/-! ### 2. Steady-State Convergence Benchmarks -/

section Example1

/-- Continuous quadratic hump bottom topography on $[8, 12]$ supported on $\mathbb{R}$. -/
noncomputable def ex1ContTopo (x : ℝ) : ℝ :=
  if 8 ≤ x ∧ x ≤ 12 then 0.2 - 0.05 * (x - 10) ^ 2 else 0

/-- Definitional unfolding lemma for `ex1ContTopo`. -/
theorem ex1ContTopo_def (x : ℝ) :
    ex1ContTopo x = if 8 ≤ x ∧ x ≤ 12 then 0.2 - 0.05 * (x - 10) ^ 2 else 0 := rfl

/-- Representation of `ex1ContTopo` as the positive part `max (0.2 - 0.05 * (x - 10) ^ 2) 0`. -/
theorem ex1ContTopo_eq_max (x : ℝ) :
    ex1ContTopo x = max (0.2 - 0.05 * (x - 10) ^ 2) 0 := by
  rw [ex1ContTopo_def]
  split_ifs with h
  · symm; apply max_eq_left
    have hsq : (x - 10) ^ 2 ≤ 4 := by nlinarith [h.1, h.2]
    linarith
  · symm; apply max_eq_right
    have hx : x < 8 ∨ 12 < x := by
      rcases le_or_gt 8 x with h1 | h1
      · exact Or.inr (not_le.mp fun h2 ↦ h ⟨h1, h2⟩)
      · exact Or.inl h1
    rcases hx with h1 | h2 <;> nlinarith

/-- Continuity of the parabolic hump topography `ex1ContTopo` everywhere on $\mathbb{R}$. -/
theorem continuous_ex1ContTopo : Continuous ex1ContTopo := by
  simp_rw [funext ex1ContTopo_eq_max]
  exact ((continuous_const.sub (((continuous_id.sub continuous_const).pow 2).const_mul _)).max
    continuous_const)

/-- Range bound `0 ≤ ex1ContTopo x ≤ 0.2` everywhere on $\mathbb{R}$. -/
theorem ex1ContTopo_mem_Icc (x : ℝ) : ex1ContTopo x ∈ Set.Icc 0 0.2 := by
  rw [ex1ContTopo_def]
  split_ifs with h
  · refine ⟨?_, ?_⟩
    · have hsq : (x - 10) ^ 2 ≤ 4 := by nlinarith [h.1, h.2]
      linarith
    · have hsq : 0 ≤ (x - 10) ^ 2 := sq_nonneg (x - 10)
      linarith
  · norm_num

/-- Discontinuous step bottom topography on $[8, 12]$ supported on $\mathbb{R}$. -/
noncomputable def ex1DiscontTopo (x : ℝ) : ℝ :=
  if 8 ≤ x ∧ x ≤ 12 then 0.2 else 0

/-- Definitional unfolding lemma for `ex1DiscontTopo`. -/
theorem ex1DiscontTopo_def (x : ℝ) :
    ex1DiscontTopo x = if 8 ≤ x ∧ x ≤ 12 then 0.2 else 0 := rfl

/-- Range bound `0 ≤ ex1DiscontTopo x ≤ 0.2` everywhere on $\mathbb{R}$. -/
theorem ex1DiscontTopo_mem_Icc (x : ℝ) : ex1DiscontTopo x ∈ Set.Icc 0 0.2 := by
  rw [ex1DiscontTopo_def]; split_ifs <;> norm_num

/-- Shared inflow moment vector `(0.5, 0.5)` for the $N = 2$ steady-state hump benchmarks. -/
noncomputable def ex1AlphaBdry : Fin 2 → ℝ := ![0.5, 0.5]

/-- Definitional unfolding lemma for `ex1AlphaBdry`. -/
theorem ex1AlphaBdry_def : ex1AlphaBdry = ![0.5, 0.5] := rfl

/-- Initial conserved state for the supercritical hump benchmark ($N = 2$, $h_0 = 2 - Z$). -/
noncomputable def ex1InitStateA (Z : ℝ → ℝ) (x : ℝ) : Fin 4 → ℝ :=
  conservedOfPrim (2 - Z x) 0 (0 : Fin 2 → ℝ)

/-- Initial conserved state for the subcritical hump benchmark ($N = 2$, $h_0 = 2 - Z$). -/
noncomputable def ex1InitStateB (Z : ℝ → ℝ) (x : ℝ) : Fin 4 → ℝ :=
  conservedOfPrim (2 - Z x) 0 (0 : Fin 2 → ℝ)

/-- Initial conserved state for the transcritical hump benchmark ($N = 2$, $h_0 = 0.93 - Z$). -/
noncomputable def ex1InitStateC (Z : ℝ → ℝ) (x : ℝ) : Fin 4 → ℝ :=
  conservedOfPrim (0.93 - Z x) 0 (0 : Fin 2 → ℝ)

/-- Inflow conserved boundary state at $x = 0$ for the supercritical hump benchmark. -/
noncomputable def ex1InflowStateA : Fin 4 → ℝ :=
  conservedOfPrim 2 (24 / 2) ex1AlphaBdry

/-- Outflow conserved boundary state parametrized by moment coefficients `α` for the subcritical
hump benchmark ($h = 2, q = 4.42$). -/
noncomputable def ex1OutflowStateB (α : Fin 2 → ℝ) : Fin 4 → ℝ :=
  conservedOfPrim 2 (4.42 / 2) α

/-- Outflow conserved boundary state parametrized by moment coefficients `α` for the transcritical
hump benchmark ($h = 0.93, q = 4.42$). -/
noncomputable def ex1OutflowStateC (α : Fin 2 → ℝ) : Fin 4 → ℝ :=
  conservedOfPrim 0.93 (4.42 / 0.93) α

/-- Definitional unfolding lemma for `ex1InitStateA`. -/
theorem ex1InitStateA_def (Z : ℝ → ℝ) (x : ℝ) :
    ex1InitStateA Z x = conservedOfPrim (2 - Z x) 0 (0 : Fin 2 → ℝ) := rfl

/-- Definitional unfolding lemma for `ex1InitStateB`. -/
theorem ex1InitStateB_def (Z : ℝ → ℝ) (x : ℝ) :
    ex1InitStateB Z x = conservedOfPrim (2 - Z x) 0 (0 : Fin 2 → ℝ) := rfl

/-- Definitional unfolding lemma for `ex1InitStateC`. -/
theorem ex1InitStateC_def (Z : ℝ → ℝ) (x : ℝ) :
    ex1InitStateC Z x = conservedOfPrim (0.93 - Z x) 0 (0 : Fin 2 → ℝ) := rfl

/-- Definitional unfolding lemma for `ex1InflowStateA`. -/
theorem ex1InflowStateA_def :
    ex1InflowStateA = conservedOfPrim 2 (24 / 2) ex1AlphaBdry := rfl

/-- Definitional unfolding lemma for `ex1OutflowStateB`. -/
theorem ex1OutflowStateB_def (α : Fin 2 → ℝ) :
    ex1OutflowStateB α = conservedOfPrim 2 (4.42 / 2) α := rfl

/-- Definitional unfolding lemma for `ex1OutflowStateC`. -/
theorem ex1OutflowStateC_def (α : Fin 2 → ℝ) :
    ex1OutflowStateC α = conservedOfPrim 0.93 (4.42 / 0.93) α := rfl

/-- Strict initial water depth positivity and vanishing initial friction for the supercritical and
subcritical hump benchmarks whenever `Z x ≤ 0.2`. -/
theorem ex1InitStateAB_pos_and_zero_friction {Z : ℝ → ℝ} (hZ : ∀ x : ℝ, Z x ≤ 0.2) (ν x : ℝ) :
    0 < ex1InitStateA Z x 0 ∧ 1.8 ≤ ex1InitStateA Z x 0 ∧
      frictionSource ν 1 (ex1InitStateA Z x) = 0 ∧
      0 < ex1InitStateB Z x 0 ∧ frictionSource ν 1 (ex1InitStateB Z x) = 0 := by
  have hdepth : 1.8 ≤ 2 - Z x := by linarith [hZ x]
  have hpos : 0 < 2 - Z x := by linarith
  have hfr : frictionSource ν 1 (conservedOfPrim (2 - Z x) 0 (0 : Fin 2 → ℝ)) = 0 := by
    rw [frictionSource_conservedOfPrim ν 1 hpos.ne', frictionSourcePrim_zero_vel]
  exact ⟨hpos, hdepth, hfr, hpos, hfr⟩

/-- Strict initial water depth positivity and vanishing initial friction for the transcritical
hump benchmark whenever `Z x ≤ 0.2`. -/
theorem ex1InitStateC_pos_and_zero_friction {Z : ℝ → ℝ} (hZ : ∀ x : ℝ, Z x ≤ 0.2) (ν x : ℝ) :
    0 < ex1InitStateC Z x 0 ∧ 0.73 ≤ ex1InitStateC Z x 0 ∧
      frictionSource ν 1 (ex1InitStateC Z x) = 0 := by
  have hdepth : 0.73 ≤ 0.93 - Z x := by linarith [hZ x]
  have hpos : 0 < 0.93 - Z x := by linarith
  have hfr : frictionSource ν 1 (conservedOfPrim (0.93 - Z x) 0 (0 : Fin 2 → ℝ)) = 0 := by
    rw [frictionSource_conservedOfPrim ν 1 hpos.ne', frictionSourcePrim_zero_vel]
  exact ⟨hpos, hdepth, hfr⟩

/-- Specialization of initial depth positivity and vanishing friction across both `ex1ContTopo`
and `ex1DiscontTopo` with `ν = 0.005` (supercritical/subcritical) and `ν = 0.001`
(transcritical). -/
theorem ex1_initial_wellposed (x : ℝ) :
    (0 < ex1InitStateA ex1ContTopo x 0 ∧ frictionSource 0.005 1 (ex1InitStateA ex1ContTopo x) = 0) ∧
    (0 < ex1InitStateA ex1DiscontTopo x 0 ∧
      frictionSource 0.005 1 (ex1InitStateA ex1DiscontTopo x) = 0) ∧
    (0 < ex1InitStateC ex1ContTopo x 0 ∧ frictionSource 0.001 1 (ex1InitStateC ex1ContTopo x) = 0) ∧
    (0 < ex1InitStateC ex1DiscontTopo x 0 ∧
      frictionSource 0.001 1 (ex1InitStateC ex1DiscontTopo x) = 0) := by
  have hC := ex1InitStateAB_pos_and_zero_friction (fun y ↦ (ex1ContTopo_mem_Icc y).2) 0.005 x
  have hD := ex1InitStateAB_pos_and_zero_friction (fun y ↦ (ex1DiscontTopo_mem_Icc y).2) 0.005 x
  have hTC := ex1InitStateC_pos_and_zero_friction (fun y ↦ (ex1ContTopo_mem_Icc y).2) 0.001 x
  have hTD := ex1InitStateC_pos_and_zero_friction (fun y ↦ (ex1DiscontTopo_mem_Icc y).2) 0.001 x
  exact ⟨⟨hC.1, hC.2.2.1⟩, ⟨hD.1, hD.2.2.1⟩, ⟨hTC.1, hTC.2.2⟩, ⟨hTD.1, hTD.2.2⟩⟩

/-- Supercritical inflow Froude-regime bound (`c < u`) for `g = 9.812`, `h = 2`, `q = 24`, and
`α = (0.5, 0.5)`: all characteristic speeds `u - c, u, u + c` are strictly positive. -/
theorem ex1_caseA_inflow_supercritical :
    let u := velocityOfConserved ex1InflowStateA
    let c := hswlmeWaveSpeed 9.812 (ex1InflowStateA 0) (momentCoeffOfConserved ex1InflowStateA)
    c < u ∧ 0 < u - c := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hu : velocityOfConserved ex1InflowStateA = 12 := by
    rw [ex1InflowStateA_def, velocityOfConserved_conservedOfPrim h2]; norm_num
  have hα : momentCoeffOfConserved ex1InflowStateA = ex1AlphaBdry :=
    funext (momentCoeffOfConserved_conservedOfPrim h2 (24 / 2) ex1AlphaBdry)
  have hh : ex1InflowStateA 0 = 2 := by rw [ex1InflowStateA_def, conservedOfPrim_zero]
  have hc_lt : hswlmeWaveSpeed 9.812 2 ex1AlphaBdry < 12 := by
    rw [hswlmeWaveSpeed_def, Real.sqrt_lt' (by norm_num)]
    rw [Fin.sum_univ_two, ex1AlphaBdry_def]
    norm_num
  refine ⟨?_, ?_⟩
  · simpa [hu, hα, hh] using hc_lt
  · simpa [hu, hα, hh] using sub_pos.mpr hc_lt

/-- Subcritical outflow Froude-regime bound (`u < c`) for `g = 9.812`, `h = 2`, `q = 4.42`, and
arbitrary moment vector `α : Fin 2 → ℝ`: `u - c < 0 < u + c`. -/
theorem ex1_caseB_outflow_subcritical (α : Fin 2 → ℝ) :
    let u := velocityOfConserved (ex1OutflowStateB α)
    let c := hswlmeWaveSpeed 9.812 (ex1OutflowStateB α 0)
      (momentCoeffOfConserved (ex1OutflowStateB α))
    u < c ∧ u - c < 0 ∧ 0 < u + c := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hu : velocityOfConserved (ex1OutflowStateB α) = 4.42 / 2 := by
    rw [ex1OutflowStateB_def, velocityOfConserved_conservedOfPrim h2]
  have hα : momentCoeffOfConserved (ex1OutflowStateB α) = α :=
    funext (momentCoeffOfConserved_conservedOfPrim h2 (4.42 / 2) α)
  have hh : ex1OutflowStateB α 0 = 2 := by rw [ex1OutflowStateB_def, conservedOfPrim_zero]
  have hlt : 4.42 / 2 < hswlmeWaveSpeed 9.812 2 α := by
    rw [hswlmeWaveSpeed_def]
    refine Real.lt_sqrt_of_sq_lt ?_
    have hsum : 0 ≤ ∑ i : Fin 2, 3 * (α i) ^ 2 / (2 * (i : ℝ) + 3) :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    linarith [show (4.42 / 2 : ℝ) ^ 2 < 9.812 * 2 by norm_num]
  refine ⟨?_, ?_, ?_⟩
  · simpa [hu, hα, hh] using hlt
  · have hsub : 4.42 / 2 - hswlmeWaveSpeed 9.812 2 α < 0 := sub_neg.mpr hlt
    simpa [hu, hα, hh] using hsub
  · have hadd : 0 < 4.42 / 2 + hswlmeWaveSpeed 9.812 2 α := by
      linarith [hswlmeWaveSpeed_nonneg 9.812 2 α]
    simpa [hu, hα, hh] using hadd

/-- Transcritical outflow Froude-regime bound (`c < u`) for `g = 9.812`, `h = 0.93`, `q = 4.42`,
covering both `α = 0` and `α = (0.5, 0.5)`. -/
theorem ex1_caseC_outflow_supercritical :
    (let u := velocityOfConserved (ex1OutflowStateC ex1AlphaBdry)
      let c := hswlmeWaveSpeed 9.812 (ex1OutflowStateC ex1AlphaBdry 0)
        (momentCoeffOfConserved (ex1OutflowStateC ex1AlphaBdry))
      c < u ∧ 0 < u - c) ∧
    (let u := velocityOfConserved (ex1OutflowStateC 0)
      let c := hswlmeWaveSpeed 9.812 (ex1OutflowStateC 0 0)
        (momentCoeffOfConserved (ex1OutflowStateC 0))
      c < u ∧ 0 < u - c) := by
  have h93 : (0.93 : ℝ) ≠ 0 := by norm_num
  have hgen : ∀ α : Fin 2 → ℝ, ∑ i : Fin 2, 3 * (α i) ^ 2 / (2 * (i : ℝ) + 3) ≤ 13 →
      let u := velocityOfConserved (ex1OutflowStateC α)
      let c := hswlmeWaveSpeed 9.812 (ex1OutflowStateC α 0)
        (momentCoeffOfConserved (ex1OutflowStateC α))
      c < u ∧ 0 < u - c := by
    intro α hαbound
    have hu : velocityOfConserved (ex1OutflowStateC α) = 4.42 / 0.93 := by
      rw [ex1OutflowStateC_def, velocityOfConserved_conservedOfPrim h93]
    have hα : momentCoeffOfConserved (ex1OutflowStateC α) = α :=
      funext (momentCoeffOfConserved_conservedOfPrim h93 (4.42 / 0.93) α)
    have hh : ex1OutflowStateC α 0 = 0.93 := by rw [ex1OutflowStateC_def, conservedOfPrim_zero]
    have hlt : hswlmeWaveSpeed 9.812 0.93 α < 4.42 / 0.93 := by
      rw [hswlmeWaveSpeed_def, Real.sqrt_lt' (by norm_num)]
      linarith [show (9.812 : ℝ) * 0.93 + 13 < (4.42 / 0.93) ^ 2 by norm_num]
    exact ⟨by simpa [hu, hα, hh] using hlt, by simpa [hu, hα, hh] using sub_pos.mpr hlt⟩
  refine ⟨hgen ex1AlphaBdry ?_, hgen 0 ?_⟩
  · rw [Fin.sum_univ_two, ex1AlphaBdry_def]; norm_num
  · norm_num

/-- Joint non-vacuity and well-balancing vs. non-well-balancing witness on the $N = 2$,
$g = 9.812$, $\theta = 1.3$, $\lambda = 1$, $\Delta x = 0.25$ discontinuous-bed grid: lake-at-rest
data `Ubar j = conservedOfPrim (2 - Zbar j) 0 0` has positive depth everywhere, yields zero
WB PCCU residual (`wbPccuRhs = 0`), is preserved at every SSP-RK3 stage `i ≤ 3`, and produces a
nonzero NWB PCCU mass residual (`nwbPccuRhs ... 32 0 ≠ 0`) at the step jump
`cellCenter 0.25 31 = 7.75` to `cellCenter 0.25 32 = 8`. -/
theorem ex1_wb_vs_nwb_step_witness (subcrit : Bool) (ν ε Δt hB : ℝ) :
    let Zbar : ℤ → ℝ := fun j ↦ ex1DiscontTopo (cellCenter 0.25 j)
    let Ubar : ℤ → Fin 4 → ℝ := fun j ↦ conservedOfPrim (2 - Zbar j) 0 (0 : Fin 2 → ℝ)
    (∀ j : ℤ, 0 < Ubar j 0 ∧ Ubar j 0 + Zbar j = 2) ∧
      wbPccuRhs subcrit 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar = 0 ∧
      (∀ i ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun U ↦ wbPccuRhs subcrit 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) U Zbar)
        Δt Ubar i = Ubar) ∧
      nwbPccuRhs subcrit 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar 32 0 ≠ 0 := by
  intro Zbar Ubar
  have hLake : ∀ j : ℤ, 0 < Ubar j 0 ∧ Ubar j 1 = 0 ∧ (∀ i : Fin 2, Ubar j i.succ.succ = 0) ∧
      Ubar j 0 + Zbar j = 2 := fun j ↦ by
    have hZ : Zbar j ≤ 0.2 := (ex1DiscontTopo_mem_Icc _).2
    refine ⟨?_, by simp [Ubar], fun i ↦ by simp [Ubar], by simp [Ubar]⟩
    simp only [Ubar, conservedOfPrim_zero]; linarith
  have hwb := (wbPccuRhs_lakeAtRest_eq_zero subcrit 9.812 ν 1 ε 0.25 1.3 hB 2
    (by norm_num) (by norm_num) (by norm_num) hLake).1
  have hrk := (shuOsherStages_wbPccu_lakeAtRest_eq subcrit 9.812 ν 1 ε 0.25 Δt 1.3 hB 2
    (by norm_num) (by norm_num) (by norm_num) hLake).1
  let c : Fin 4 → ℝ := Fin.cons 0 (Fin.cons (9.812 * 2) (0 : Fin 2 → ℝ))
  have hcCell : ∀ k : ℕ, 1 ≤ k →
      cellEqVars 9.812 ν 1 ε 0.25 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar k = c := fun k _ ↦
    cellEqVars_lakeAtRest 9.812 ν 1 ε 0.25 hB 2 (fun j _ _ ↦ ⟨(hLake j).2.1, (hLake j).2.2.1⟩)
      (hLake k).2.1 (hLake k).2.2.1 (hLake k).2.2.2
  have hEM : ∀ k : ℕ,
      ifaceEqMinus 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar k = c :=
    fun k ↦ ifaceEqMinus_const hcCell k
  have hEP : ∀ k : ℕ,
      ifaceEqPlus 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar k = c :=
    fun k ↦ ifaceEqPlus_const hcCell k
  have hc0 : c 0 = 0 := rfl
  have hc1 : c 1 = 9.812 * 2 := by
    dsimp only [c]; rw [← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]
  have hci : (fun i : Fin 2 ↦ c i.succ.succ) = 0 := by ext i; simp [c]
  have hP0 : ∀ k : ℕ, ifaceFrictionPot0 ν 1 ε 0.25 Ubar k = 0 := fun k ↦
    ifaceFrictionPot0_zero_vel ν 1 ε 0.25 fun j _ _ ↦ ⟨(hLake j).2.1, (hLake j).2.2.1⟩
  have hPi : ∀ k : ℕ, ifaceFrictionPotMoment ν 1 ε 0.25 Ubar k = 0 := fun k ↦
    ifaceFrictionPotMoment_zero_vel ν 1 ε 0.25 fun j _ _ ↦ ⟨(hLake j).2.1, (hLake j).2.2.1⟩
  have hZ30 : Zbar 30 = 0 := by norm_num [Zbar, ex1DiscontTopo_def, cellCenter_def]
  have hZ31 : Zbar 31 = 0 := by norm_num [Zbar, ex1DiscontTopo_def, cellCenter_def]
  have hZ32 : Zbar 32 = 0.2 := by norm_num [Zbar, ex1DiscontTopo_def, cellCenter_def]
  have hZ33 : Zbar 33 = 0.2 := by norm_num [Zbar, ex1DiscontTopo_def, cellCenter_def]
  have hZ34 : Zbar 34 = 0.2 := by norm_num [Zbar, ex1DiscontTopo_def, cellCenter_def]
  have hZM31 : ifaceTopoMinus 1.3 Zbar 31 = 0 := by
    change ifaceMinus 1.3 Zbar 31 = 0
    rw [ifaceMinus_def, show (31 - 1 : ℤ) = 30 from rfl, show (31 + 1 : ℤ) = 32 from rfl,
      hZ30, hZ31, hZ32, genMusclRightMinus_def, minmod3_eq_ite]; norm_num
  have hZP31 : ifaceTopoPlus 1.3 Zbar 31 = 0.2 := by
    change ifacePlus 1.3 Zbar 31 = 0.2
    rw [ifacePlus_def, show (31 + 1 : ℤ) = 32 from rfl, show (31 + 2 : ℤ) = 33 from rfl,
      hZ31, hZ32, hZ33, genMusclLeftPlus_def, minmod3_eq_ite]; norm_num
  have hZM32 : ifaceTopoMinus 1.3 Zbar 32 = 0.2 := by
    change ifaceMinus 1.3 Zbar 32 = 0.2
    rw [ifaceMinus_def, show (32 - 1 : ℤ) = 31 from rfl, show (32 + 1 : ℤ) = 33 from rfl,
      hZ31, hZ32, hZ33, genMusclRightMinus_def, minmod3_eq_ite]; norm_num
  have hZP32 : ifaceTopoPlus 1.3 Zbar 32 = 0.2 := by
    change ifacePlus 1.3 Zbar 32 = 0.2
    rw [ifacePlus_def, show (32 + 1 : ℤ) = 33 from rfl, show (32 + 2 : ℤ) = 34 from rfl,
      hZ32, hZ33, hZ34, genMusclLeftPlus_def, minmod3_eq_ite]; norm_num
  have hpiZero : ∀ h : ℝ, piAlphaRecon (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) h = 0 := fun h ↦ by
    ext i; rw [piAlphaRecon_apply, Pi.zero_apply, add_zero, alphaRecon_def, zero_mul]
  let hMinus := ifaceDepthMinus subcrit 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar
  let hPlus := ifaceDepthPlus subcrit 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar
  let UMinus := ifaceStateMinus 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar hMinus
  let UPlus := ifaceStatePlus 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar hPlus
  have hdepM31 : hMinus 31 = 2 := by
    change branchDepthRoot subcrit 9.812 _ _ _ _ _ = 2
    rw [hEM 31, hc0, hc1, hPi 31, hP0 31]
    change branchDepthRoot subcrit 9.812 (9.812 * 2) 0 0 (fun i ↦ c i.succ.succ + 0) _ = 2
    simp [hci, branchDepthRoot_zero_vel, lakeAtRestDepthRoot_def, hZM31]; norm_num
  have hdepP31 : hPlus 31 = 1.8 := by
    change branchDepthRoot subcrit 9.812 _ _ _ _ _ = 1.8
    rw [hEP 31, hc0, hc1, hPi 31, hP0 31]
    change branchDepthRoot subcrit 9.812 (9.812 * 2) 0 0 (fun i ↦ c i.succ.succ + 0) _ = 1.8
    simp [hci, branchDepthRoot_zero_vel, lakeAtRestDepthRoot_def, hZP31]; norm_num
  have hdepM32 : hMinus 32 = 1.8 := by
    change branchDepthRoot subcrit 9.812 _ _ _ _ _ = 1.8
    rw [hEM 32, hc0, hc1, hPi 32, hP0 32]
    change branchDepthRoot subcrit 9.812 (9.812 * 2) 0 0 (fun i ↦ c i.succ.succ + 0) _ = 1.8
    simp [hci, branchDepthRoot_zero_vel, lakeAtRestDepthRoot_def, hZM32]; norm_num
  have hdepP32 : hPlus 32 = 1.8 := by
    change branchDepthRoot subcrit 9.812 _ _ _ _ _ = 1.8
    rw [hEP 32, hc0, hc1, hPi 32, hP0 32]
    change branchDepthRoot subcrit 9.812 (9.812 * 2) 0 0 (fun i ↦ c i.succ.succ + 0) _ = 1.8
    simp [hci, branchDepthRoot_zero_vel, lakeAtRestDepthRoot_def, hZP32]; norm_num
  have hUM_all : ∀ j : ℕ, UMinus j = conservedOfPrim (hMinus j) 0 (0 : Fin 2 → ℝ) := fun j ↦ by
    change conservedOfPrim (hMinus j)
        (ifaceEqMinus 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar j 0 / hMinus j)
        (piAlphaRecon (fun i ↦ ifaceEqMinus 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ)
          Ubar Zbar j i.succ.succ) (ifaceFrictionPotMoment ν 1 ε 0.25 Ubar j) (hMinus j)) =
      conservedOfPrim (hMinus j) 0 0
    rw [hEM j, hc0, hPi j, zero_div, hci, hpiZero]
  have hUP_all : ∀ j : ℕ, UPlus j = conservedOfPrim (hPlus j) 0 (0 : Fin 2 → ℝ) := fun j ↦ by
    change conservedOfPrim (hPlus j)
        (ifaceEqPlus 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar j 0 / hPlus j)
        (piAlphaRecon (fun i ↦ ifaceEqPlus 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ)
          Ubar Zbar j i.succ.succ) (ifaceFrictionPotMoment ν 1 ε 0.25 Ubar j) (hPlus j)) =
      conservedOfPrim (hPlus j) 0 0
    rw [hEP j, hc0, hPi j, zero_div, hci, hpiZero]
  have hU0_eq : ∀ j : ℕ,
      ifaceEqMinus 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar j 0 = UMinus j 1 ∧
        ifaceEqPlus 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar j 0 = UPlus j 1 :=
    fun j ↦ by
      rw [hEM j, hEP j, hc0, hUM_all j, hUP_all j, conservedOfPrim_one, conservedOfPrim_one]
      norm_num
  have hK0 : ∀ k : ℕ,
      globalFluxMinus 9.812 UMinus UPlus
        (ifaceEqMinus 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar)
        (ifaceEqPlus 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar) k 0 = 0 ∧
      globalFluxPlus 9.812 UMinus UPlus
        (ifaceEqMinus 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar)
        (ifaceEqPlus 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar) k 0 = 0 := fun k ↦ by
    obtain ⟨hm, hp⟩ := globalFlux_zero_eq 9.812 hU0_eq k
    exact ⟨hm.trans (by rw [hUM_all k, conservedOfPrim_one, mul_zero]),
      hp.trans (by rw [hUP_all k, conservedOfPrim_one, mul_zero])⟩
  have hUM31 : UMinus 31 = conservedOfPrim 2 0 (0 : Fin 2 → ℝ) := by rw [hUM_all 31, hdepM31]
  have hUP31 : UPlus 31 = conservedOfPrim 1.8 0 (0 : Fin 2 → ℝ) := by rw [hUP_all 31, hdepP31]
  have hUM32 : UMinus 32 = conservedOfPrim 1.8 0 (0 : Fin 2 → ℝ) := by rw [hUM_all 32, hdepM32]
  have hUP32 : UPlus 32 = conservedOfPrim 1.8 0 (0 : Fin 2 → ℝ) := by rw [hUP_all 32, hdepP32]
  have h18lt : Real.sqrt (9.812 * 1.8) ≤ Real.sqrt (9.812 * 2) :=
    Real.sqrt_le_sqrt (by norm_num)
  have h2pos : 0 < Real.sqrt (9.812 * 2) := Real.sqrt_pos.mpr (by norm_num)
  have haM31 :
      localSpeedMinusOfConserved 9.812 (UMinus 31) (UPlus 31) = -Real.sqrt (9.812 * 2) := by
    rw [hUM31, hUP31, localSpeedMinusOfConserved_conservedOfPrim 9.812 (by norm_num) (by norm_num)]
    simp only [localSpeedMinus_def, hswlmeWaveSpeed_def, Pi.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, Finset.sum_const_zero,
      add_zero, zero_sub]
    rw [min_eq_left (show -Real.sqrt (9.812 * 2) ≤ 0 by linarith),
      min_eq_right (by linarith)]
  have haP31 :
      localSpeedPlusOfConserved 9.812 (UMinus 31) (UPlus 31) = Real.sqrt (9.812 * 2) := by
    rw [hUM31, hUP31, localSpeedPlusOfConserved_conservedOfPrim 9.812 (by norm_num) (by norm_num)]
    simp only [localSpeedPlus_def, hswlmeWaveSpeed_def, Pi.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, Finset.sum_const_zero,
      add_zero, zero_add]
    rw [max_eq_left h2pos.le, max_eq_right h18lt]
  have hflux31 :
      nwbPccuIfaceFlux subcrit 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar 31 0 =
        0.1 * Real.sqrt (9.812 * 2) := by
    change nwbPccuFlux (localSpeedMinusOfConserved 9.812 (UMinus 31) (UPlus 31))
        (localSpeedPlusOfConserved 9.812 (UMinus 31) (UPlus 31)) (UMinus 31) (UPlus 31)
        (globalFluxMinus 9.812 UMinus UPlus _ _ 31)
        (globalFluxPlus 9.812 UMinus UPlus _ _ 31) 0 =
      0.1 * Real.sqrt (9.812 * 2)
    rw [nwbPccuFlux_def, hllStarFlux_def, haM31, haP31]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    rw [(hK0 31).1, (hK0 31).2, hUM31, hUP31, conservedOfPrim_zero, conservedOfPrim_zero]
    have hsq : Real.sqrt (9.812 * 2) * Real.sqrt (9.812 * 2) = 9.812 * 2 :=
      Real.mul_self_sqrt (by norm_num)
    rw [show Real.sqrt (9.812 * 2) - -Real.sqrt (9.812 * 2) = 2 * Real.sqrt (9.812 * 2) by ring]
    field_simp [h2pos.ne']; nlinarith [hsq]
  have hflux32 :
      nwbPccuIfaceFlux subcrit 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar 32 0 = 0 := by
    change nwbPccuFlux (localSpeedMinusOfConserved 9.812 (UMinus 32) (UPlus 32))
        (localSpeedPlusOfConserved 9.812 (UMinus 32) (UPlus 32)) (UMinus 32) (UPlus 32)
        (globalFluxMinus 9.812 UMinus UPlus _ _ 32)
        (globalFluxPlus 9.812 UMinus UPlus _ _ 32) 0 = 0
    rw [nwbPccuFlux_def, hllStarFlux_def]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    rw [(hK0 32).1, (hK0 32).2, hUM32, hUP32, sub_self]; ring
  have hrhs32 :
      nwbPccuRhs subcrit 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar 32 0 =
        0.4 * Real.sqrt (9.812 * 2) := by
    change -(1 / 0.25) *
        (nwbPccuIfaceFlux subcrit 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar 32 0 -
          nwbPccuIfaceFlux subcrit 9.812 ν 1 ε 0.25 1.3 hB 0 (0 : Fin 2 → ℝ) Ubar Zbar 31 0) =
      0.4 * Real.sqrt (9.812 * 2)
    rw [hflux32, hflux31]; ring
  refine ⟨fun j ↦ ⟨(hLake j).1, (hLake j).2.2.2⟩, hwb, hrk, ?_⟩
  rw [hrhs32]; exact (mul_pos (by norm_num) h2pos).ne'

end Example1

/-! ### 3. Small Perturbations of Steady States -/

section Example2

/-- Small positive perturbation of an equilibrium depth profile `hEq` on `[5.75, 6.25]` with
amplitude `0.001`. -/
noncomputable def ex2PerturbedDepth (hEq : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 5.75 ≤ x ∧ x ≤ 6.25 then hEq x + 0.001 else hEq x

/-- Definitional unfolding lemma for `ex2PerturbedDepth`. -/
theorem ex2PerturbedDepth_def (hEq : ℝ → ℝ) (x : ℝ) :
    ex2PerturbedDepth hEq x = if 5.75 ≤ x ∧ x ≤ 6.25 then hEq x + 0.001 else hEq x := rfl

/-- Positivity of `ex2PerturbedDepth hEq x` whenever `0 < hEq x`. -/
theorem ex2PerturbedDepth_pos {hEq : ℝ → ℝ} {x : ℝ} (hh : 0 < hEq x) :
    0 < ex2PerturbedDepth hEq x := by
  rw [ex2PerturbedDepth_def]; split_ifs <;> linarith

/-- Exact difference `ex2PerturbedDepth hEq x - hEq x` everywhere on $\mathbb{R}$. -/
theorem ex2PerturbedDepth_sub_eq (hEq : ℝ → ℝ) (x : ℝ) :
    ex2PerturbedDepth hEq x - hEq x = if 5.75 ≤ x ∧ x ≤ 6.25 then 0.001 else 0 := by
  rw [ex2PerturbedDepth_def]; split_ifs <;> ring

/-- Exact perturbation amplitude `0.001` inside $[5.75, 6.25]$. -/
theorem ex2PerturbedDepth_sub_of_mem (hEq : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc 5.75 6.25) :
    ex2PerturbedDepth hEq x - hEq x = 0.001 := by
  rw [ex2PerturbedDepth_sub_eq]; split_ifs with h
  · rfl
  · exact absurd hx h

/-- Vanishing perturbation outside $[5.75, 6.25]$. -/
theorem ex2PerturbedDepth_sub_of_not_mem (hEq : ℝ → ℝ) {x : ℝ} (hx : x ∉ Set.Icc 5.75 6.25) :
    ex2PerturbedDepth hEq x - hEq x = 0 := by
  rw [ex2PerturbedDepth_sub_eq]; split_ifs with h
  · exact absurd h hx
  · rfl

/-- Range enclosure `ex2PerturbedDepth hEq x - hEq x ∈ Set.Icc 0 0.001`. -/
theorem ex2PerturbedDepth_mem_Icc (hEq : ℝ → ℝ) (x : ℝ) :
    ex2PerturbedDepth hEq x - hEq x ∈ Set.Icc 0 0.001 := by
  rw [ex2PerturbedDepth_sub_eq]; split_ifs <;> norm_num

/-- On the perturbation support $[5.75, 6.25]$, both steady-state hump topographies vanish. -/
theorem ex2_perturbation_flat_bed {x : ℝ} (hx : x ∈ Set.Icc 5.75 6.25) :
    ex1ContTopo x = 0 ∧ ex1DiscontTopo x = 0 := by
  have hnot : ¬ (8 ≤ x ∧ x ≤ 12) := fun h ↦ by linarith [hx.2, h.1]
  refine ⟨?_, ?_⟩
  · rw [ex1ContTopo_def]; split_ifs; rfl
  · rw [ex1DiscontTopo_def]; split_ifs; rfl

end Example2

/-! ### 4. Dam-Break Problem -/

section Example3

/-- Dam-break initial water depth (`5` for `x < 0` and `1` for `0 ≤ x`). -/
noncomputable def ex3InitDepth (x : ℝ) : ℝ :=
  if x < 0 then 5 else 1

/-- Definitional unfolding lemma for `ex3InitDepth`. -/
theorem ex3InitDepth_def (x : ℝ) : ex3InitDepth x = if x < 0 then 5 else 1 := rfl

/-- Dam-break initial moment vector (`-0.25` at index `0`, `0.25` at index `7`, and `0` elsewhere)
for $N = 8$. -/
noncomputable def ex3InitAlpha : Fin 8 → ℝ :=
  fun i ↦ if i = 0 then -0.25 else if i = 7 then 0.25 else 0

/-- Definitional unfolding lemma for `ex3InitAlpha`. -/
theorem ex3InitAlpha_def :
    ex3InitAlpha = fun i : Fin 8 ↦ if i = 0 then -0.25 else if i = 7 then 0.25 else 0 := rfl

/-- Dam-break initial conserved state vector in $\mathbb{R}^{10}$ ($N = 8$, $u_0 = 0.25$). -/
noncomputable def ex3InitState (x : ℝ) : Fin 10 → ℝ :=
  conservedOfPrim (ex3InitDepth x) 0.25 ex3InitAlpha

/-- Definitional unfolding lemma for `ex3InitState`. -/
theorem ex3InitState_def (x : ℝ) :
    ex3InitState x = conservedOfPrim (ex3InitDepth x) 0.25 ex3InitAlpha := rfl

/-- Uniform lower bound `1 ≤ ex3InitDepth x` everywhere on $\mathbb{R}$. -/
theorem one_le_ex3InitDepth (x : ℝ) : 1 ≤ ex3InitDepth x := by
  rw [ex3InitDepth_def]; split_ifs <;> norm_num

/-- Strict positivity of `ex3InitDepth` everywhere on $\mathbb{R}$. -/
theorem ex3InitDepth_pos (x : ℝ) : 0 < ex3InitDepth x :=
  lt_of_lt_of_le zero_lt_one (one_le_ex3InitDepth x)

/-- Exact cancellation of the initial moment sum $\sum_{i=1}^8 \alpha_i = 0$. -/
theorem sum_ex3InitAlpha_eq_zero : ∑ i : Fin 8, ex3InitAlpha i = 0 := by
  rw [Fin.sum_univ_eight]; norm_num [ex3InitAlpha_def]

private theorem ex3_moment_wave_sum :
    ∑ i : Fin 8, 3 * (ex3InitAlpha i) ^ 2 / (2 * (i : ℝ) + 3) = 5 / 68 := by
  rw [Fin.sum_univ_eight]; norm_num [ex3InitAlpha_def]

/-- Exact dam-break acoustic wave speed on the left half-line `x < 0` (`√(345 / 68)`). -/
theorem ex3_waveSpeed_left {x : ℝ} (hx : x < 0) :
    hswlmeWaveSpeed 1 (ex3InitDepth x) ex3InitAlpha = Real.sqrt (345 / 68) := by
  rw [ex3InitDepth_def]; split_ifs
  rw [hswlmeWaveSpeed_def, ex3_moment_wave_sum]; norm_num

/-- Exact dam-break acoustic wave speed on the right half-line `0 ≤ x` (`√(73 / 68)`). -/
theorem ex3_waveSpeed_right {x : ℝ} (hx : 0 ≤ x) :
    hswlmeWaveSpeed 1 (ex3InitDepth x) ex3InitAlpha = Real.sqrt (73 / 68) := by
  rw [ex3InitDepth_def]; split_ifs
  · linarith
  · rw [hswlmeWaveSpeed_def, ex3_moment_wave_sum]; norm_num

/-- Exact local propagation speeds at the dam-break jump interface `x = 0`. -/
theorem ex3_localSpeed_jump :
    localSpeedPlus 1 5 0.25 ex3InitAlpha 1 0.25 ex3InitAlpha = 0.25 + Real.sqrt (345 / 68) ∧
      localSpeedMinus 1 5 0.25 ex3InitAlpha 1 0.25 ex3InitAlpha = 0.25 - Real.sqrt (345 / 68) ∧
      localSpeedMinus 1 5 0.25 ex3InitAlpha 1 0.25 ex3InitAlpha < 0 ∧
      0 < localSpeedPlus 1 5 0.25 ex3InitAlpha 1 0.25 ex3InitAlpha := by
  have h5 : hswlmeWaveSpeed 1 5 ex3InitAlpha = Real.sqrt (345 / 68) := by
    have h := ex3_waveSpeed_left (x := -1) (by norm_num)
    rw [ex3InitDepth_def] at h; split_ifs at h
    · exact h
    · linarith
  have h1 : hswlmeWaveSpeed 1 1 ex3InitAlpha = Real.sqrt (73 / 68) := by
    have h := ex3_waveSpeed_right (x := 1) (by norm_num)
    rw [ex3InitDepth_def] at h; split_ifs at h
    · linarith
    · exact h
  have h1_lt_5 : Real.sqrt (73 / 68) ≤ Real.sqrt (345 / 68) := Real.sqrt_le_sqrt (by norm_num)
  have h1_gt_one : 1 < Real.sqrt (73 / 68) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hpos : 0 ≤ 0.25 + Real.sqrt (345 / 68) := by linarith
  have hneg : 0.25 - Real.sqrt (345 / 68) < 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [localSpeedPlus_def, h5, h1, max_eq_left hpos, max_eq_right (by linarith)]
  · rw [localSpeedMinus_def, h5, h1, min_eq_left hneg.le, min_eq_right (by linarith)]
  · rw [localSpeedMinus_def, h5, h1, min_eq_left hneg.le, min_eq_right (by linarith)]; exact hneg
  · rw [localSpeedPlus_def, h5, h1, max_eq_left hpos, max_eq_right (by linarith)]; linarith

/-- Vanishing friction in the inviscid case (`ν = 0`) and nonvanishing friction in the viscous
case (`ν = 0.001`) for the dam-break initial data. -/
theorem ex3_friction_inviscid_and_viscous (x : ℝ) :
    frictionSource 0 1 (ex3InitState x) = 0 ∧
      frictionSource 0.001 1 (ex3InitState x) 1 = -(0.001 : ℝ) * 0.25 ∧
      frictionSource 0.001 1 (ex3InitState x) ≠ 0 := by
  have hh : ex3InitDepth x ≠ 0 := (ex3InitDepth_pos x).ne'
  have h0 : frictionSource 0 1 (ex3InitState x) = 0 := by
    rw [ex3InitState_def, frictionSource_conservedOfPrim 0 1 hh, frictionSourcePrim_zero_viscosity]
  have h1 : frictionSource 0.001 1 (ex3InitState x) 1 = -(0.001 : ℝ) * 0.25 := by
    rw [ex3InitState_def, frictionSource_conservedOfPrim 0.001 1 hh, frictionSourcePrim_one,
      sum_ex3InitAlpha_eq_zero]
    ring
  have hne : frictionSource 0.001 1 (ex3InitState x) ≠ 0 := fun h ↦ by
    have hz := congrFun h 1
    rw [h1, Pi.zero_apply] at hz
    norm_num at hz
  exact ⟨h0, h1, hne⟩

end Example3

/-! ### 5. Dam-Break Problem with Square-Root Velocity Profile -/

section Example4

/-- Initial moment coefficients for the $N = 8$ square-root velocity profile expansion. -/
noncomputable def ex4Alpha : Fin 8 → ℝ :=
  ![-3 / 5, -1 / 7, -1 / 15, -3 / 77, -1 / 39, -1 / 55, -3 / 221, -1 / 95]

/-- Definitional unfolding lemma for `ex4Alpha`. -/
theorem ex4Alpha_def :
    ex4Alpha = ![-3 / 5, -1 / 7, -1 / 15, -3 / 77, -1 / 39, -1 / 55, -3 / 221, -1 / 95] := rfl

/-- Initial conserved state vector in $\mathbb{R}^{10}$ ($N = 8$, $u_0 = 1$) for the square-root
velocity profile dam-break setup. -/
noncomputable def ex4InitState (x : ℝ) : Fin 10 → ℝ :=
  conservedOfPrim (ex3InitDepth x) 1 ex4Alpha

/-- Definitional unfolding lemma for `ex4InitState`. -/
theorem ex4InitState_def (x : ℝ) :
    ex4InitState x = conservedOfPrim (ex3InitDepth x) 1 ex4Alpha := rfl

/-- Closed-form Legendre expansion formula `ex4Alpha i = -3 / ((2 * i + 1) * (2 * i + 5))` across
all `i : Fin 8`. -/
theorem ex4Alpha_eq_formula (i : Fin 8) :
    ex4Alpha i = -3 / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 5)) := by
  fin_cases i <;> norm_num [ex4Alpha_def]

/-- Strict positivity and unit lower bound `1 < hswlmeWaveSpeed 1 (ex3InitDepth x) ex4Alpha`
everywhere on $\mathbb{R}$. -/
theorem one_lt_ex4_waveSpeed (x : ℝ) :
    1 < hswlmeWaveSpeed 1 (ex3InitDepth x) ex4Alpha ∧
      0 < hswlmeWaveSpeed 1 (ex3InitDepth x) ex4Alpha := by
  have h1 : 1 < 1 * ex3InitDepth x + ∑ i : Fin 8, 3 * (ex4Alpha i) ^ 2 / (2 * (i : ℝ) + 3) := by
    have hd : 1 ≤ 1 * ex3InitDepth x := by linarith [one_le_ex3InitDepth x]
    have h0 : 0 < 3 * (ex4Alpha 0) ^ 2 / (2 * ((0 : Fin 8) : ℝ) + 3) := by
      rw [ex4Alpha_def]; norm_num
    have hle : 3 * (ex4Alpha 0) ^ 2 / (2 * ((0 : Fin 8) : ℝ) + 3) ≤
        ∑ i : Fin 8, 3 * (ex4Alpha i) ^ 2 / (2 * (i : ℝ) + 3) :=
      Finset.single_le_sum (f := fun i : Fin 8 ↦ 3 * (ex4Alpha i) ^ 2 / (2 * (i : ℝ) + 3))
        (fun i _ ↦ by positivity) (Finset.mem_univ (0 : Fin 8))
    linarith
  have hlt : 1 < hswlmeWaveSpeed 1 (ex3InitDepth x) ex4Alpha := by
    rw [hswlmeWaveSpeed_def]
    refine Real.lt_sqrt_of_sq_lt ?_
    simpa using h1
  exact ⟨hlt, zero_lt_one.trans hlt⟩

/-- Eigenvalue enclosure and jump local-speed bounds for the square-root velocity profile
dam-break initial data. -/
theorem ex4_eigenvalue_enclosure (x μ : ℝ)
    (hdet : (μ • (1 : Matrix (Fin 10) (Fin 10) ℝ) -
      hswlmeSystemMatrix 1 (ex3InitDepth x) 1 ex4Alpha).det = 0) :
    μ ∈ Set.Icc (1 - hswlmeWaveSpeed 1 (ex3InitDepth x) ex4Alpha)
        (1 + hswlmeWaveSpeed 1 (ex3InitDepth x) ex4Alpha) ∧
      μ ∈ Set.Icc (localSpeedMinus 1 5 1 ex4Alpha 1 1 ex4Alpha)
        (localSpeedPlus 1 5 1 ex4Alpha 1 1 ex4Alpha) ∧
      localSpeedMinus 1 5 1 ex4Alpha 1 1 ex4Alpha < 0 ∧
      0 < localSpeedPlus 1 5 1 ex4Alpha 1 1 ex4Alpha := by
  obtain ⟨hlo, hhi⟩ := abs_sub_vel_le_waveSpeed_of_det_eq_zero
    (by linarith [ex3InitDepth_pos x]) hdet
  rw [← hswlmeWaveSpeed_def] at hlo hhi
  have hIcc_jump : μ ∈ Set.Icc (localSpeedMinus 1 5 1 ex4Alpha 1 1 ex4Alpha)
      (localSpeedPlus 1 5 1 ex4Alpha 1 1 ex4Alpha) := by
    rw [ex3InitDepth_def] at hdet
    split_ifs at hdet with hx
    · exact mem_Icc_localSpeed_of_det_eq_zero_left (by norm_num) 1 ex4Alpha 1 1 ex4Alpha hdet
    · exact mem_Icc_localSpeed_of_det_eq_zero_right 5 1 ex4Alpha (by norm_num) 1 ex4Alpha hdet
  have hc1 : 1 < hswlmeWaveSpeed 1 1 ex4Alpha := by
    have h := (one_lt_ex4_waveSpeed 1).1
    rw [ex3InitDepth_def] at h; split_ifs at h
    · linarith
    · exact h
  have hc5 : 1 < hswlmeWaveSpeed 1 5 ex4Alpha := by
    have h := (one_lt_ex4_waveSpeed (-1)).1
    rw [ex3InitDepth_def] at h; split_ifs at h
    · exact h
    · linarith
  have haM : localSpeedMinus 1 5 1 ex4Alpha 1 1 ex4Alpha < 0 := by
    rw [localSpeedMinus_def]
    exact min_lt_iff.mpr (Or.inr (min_lt_iff.mpr (Or.inl (by linarith))))
  have haP : 0 < localSpeedPlus 1 5 1 ex4Alpha 1 1 ex4Alpha := by
    rw [localSpeedPlus_def]
    exact lt_max_of_lt_left (by linarith)
  exact ⟨⟨hlo, hhi⟩, hIcc_jump, haM, haP⟩

end Example4

/-! ### 6. Compiled-Source Discrepancy Counterexamples and Sharp Repairs -/

section ErrataAnalysis

/-- Literal printed steady-state condition with `+ P(U)` instead of `- P(U)` on the left-hand
side. -/
def printedSteadyEq15 {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) : Prop :=
  (∀ x : ℝ, DifferentiableAt ℝ U x) ∧
  (∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ flux g (U y)) x) ∧
  (∀ x : ℝ, deriv (fun y ↦ flux g (U y)) x - ncMatrixOfConserved (U x) *ᵥ deriv U x -
    topoSource g (U x 0) (Z' x) + frictionSource ν lam (U x) = 0)

/-- Equivalence lemma unfolding `printedSteadyEq15`. -/
theorem printedSteadyEq15_iff {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) :
    printedSteadyEq15 g ν lam Z' U ↔
      (∀ x : ℝ, DifferentiableAt ℝ U x) ∧
      (∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ flux g (U y)) x) ∧
      (∀ x : ℝ, deriv (fun y ↦ flux g (U y)) x - ncMatrixOfConserved (U x) *ᵥ deriv U x -
        topoSource g (U x 0) (Z' x) + frictionSource ν lam (U x) = 0) := Iff.rfl

/-- Sharp repair of the steady-state equation: `IsHSWLMESteadyState` holds if and only if
`U` and `flux g ∘ U` are differentiable and `F(U)_x - Q(U) U_x - S(U) - P(U) = 0` everywhere. -/
theorem isHSWLMESteadyState_iff_sub_friction {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) :
    IsHSWLMESteadyState g ν lam Z' U ↔
      (∀ x : ℝ, DifferentiableAt ℝ U x) ∧
      (∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ flux g (U y)) x) ∧
      (∀ x : ℝ, deriv (fun y ↦ flux g (U y)) x - ncMatrixOfConserved (U x) *ᵥ deriv U x -
        topoSource g (U x 0) (Z' x) - frictionSource ν lam (U x) = 0) := by
  constructor
  · rintro ⟨hU, hF, hEq⟩
    exact ⟨hU, hF, fun x ↦ by rw [hEq x]; abel⟩
  · rintro ⟨hU, hF, hEq⟩
    exact ⟨hU, hF, fun x ↦ eq_of_sub_eq_zero (by rw [← hEq x]; abel)⟩

/-- For any genuine steady state `IsHSWLMESteadyState`, the printed `+ P(U)` condition holds if and
only if the friction source vanishes identically (`∀ x, frictionSource ν lam (U x) = 0`). -/
theorem printedSteadyEq15_iff_friction_zero_of_steady {N : ℕ} {g ν lam : ℝ} {Z' : ℝ → ℝ}
    {U : ℝ → Fin (N + 2) → ℝ} (hS : IsHSWLMESteadyState g ν lam Z' U) :
    printedSteadyEq15 g ν lam Z' U ↔ ∀ x : ℝ, frictionSource ν lam (U x) = 0 := by
  obtain ⟨hU, hF, hEq⟩ := (isHSWLMESteadyState_iff_sub_friction g ν lam Z' U).mp hS
  rw [printedSteadyEq15_iff]
  constructor
  · rintro ⟨_, _, hP⟩ x
    have h2 : (2 : ℝ) • frictionSource ν lam (U x) = 0 := by
      have hx1 := hEq x; have hx2 := hP x
      calc (2 : ℝ) • frictionSource ν lam (U x)
          = (deriv (fun y ↦ flux g (U y)) x - ncMatrixOfConserved (U x) *ᵥ deriv U x -
              topoSource g (U x 0) (Z' x) + frictionSource ν lam (U x)) -
            (deriv (fun y ↦ flux g (U y)) x - ncMatrixOfConserved (U x) *ᵥ deriv U x -
              topoSource g (U x 0) (Z' x) - frictionSource ν lam (U x)) := by module
        _ = 0 - 0 := by rw [hx2, hx1]
        _ = 0 := sub_self 0
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · intro hfr
    exact ⟨hU, hF, fun x ↦ by
      have hx := hEq x
      rw [hfr x, sub_zero] at hx
      rw [hx, hfr x, add_zero]⟩

/-- Counterexample showing that the printed `+ P(U)` steady-state condition is false on a genuine
viscous moving-water steady state (`N = 1, g = 1, ν = 1, λ = 1`), failing at `x = 0` in both the
momentum and moment equations (`-2 ≠ 0` and `-6 ≠ 0`). -/
theorem erratum1_counterexample :
    let U : ℝ → Fin 3 → ℝ := fun x ↦ conservedOfPrim 1 1 (fun _ ↦ Real.exp (-3 * x) - 1)
    let Z : ℝ → ℝ := fun x ↦ -(1 / 3 : ℝ) * Real.exp (-6 * x) + Real.exp (-3 * x)
    let Z' : ℝ → ℝ := fun x ↦
      2 * Real.exp (-3 * x) * (Real.exp (-3 * x) - 1) - Real.exp (-3 * x)
    (∀ x : ℝ, 0 < U x 0 ∧ U x 1 ≠ 0) ∧
      (∀ x : ℝ, HasDerivAt Z (Z' x) x) ∧
      IsHSWLMESteadyState 1 1 1 Z' U ∧
      IsHSWLMESolution 1 1 1 Z' (fun _ x ↦ U x) ∧
      (∀ x : ℝ, eqMatrix (U x) *ᵥ deriv (eqVarsProfile 1 1 1 Z U 0) x = 0) ∧
      ¬ printedSteadyEq15 1 1 1 Z' U ∧
      (deriv (fun y ↦ flux 1 (U y)) 0 - ncMatrixOfConserved (U 0) *ᵥ deriv U 0 -
        topoSource (N := 1) 1 (U 0 0) (Z' 0) + frictionSource 1 1 (U 0)) 1 = -2 ∧
      (deriv (fun y ↦ flux 1 (U y)) 0 - ncMatrixOfConserved (U 0) *ᵥ deriv U 0 -
        topoSource (N := 1) 1 (U 0 0) (Z' 0) + frictionSource 1 1 (U 0)) 2 = -6 := by
  intro U Z Z'
  have hpos : ∀ x : ℝ, 0 < U x 0 ∧ U x 1 ≠ 0 := fun x ↦ by simp [U]
  have hd_exp3 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (-3 * y)) (-3 * Real.exp (-3 * x)) x :=
    fun x ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ -3 * y) (-3) x := by
        simpa using (hasDerivAt_id x).const_mul (-3 : ℝ)
      exact ((Real.hasDerivAt_exp (-3 * x)).comp x hlin).congr_deriv (by ring)
  have hd_exp6 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (-6 * y)) (-6 * Real.exp (-6 * x)) x :=
    fun x ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ -6 * y) (-6) x := by
        simpa using (hasDerivAt_id x).const_mul (-6 : ℝ)
      exact ((Real.hasDerivAt_exp (-6 * x)).comp x hlin).congr_deriv (by ring)
  have hZ : ∀ x : ℝ, HasDerivAt Z (Z' x) x := fun x ↦ by
    have h1 := ((hd_exp6 x).const_mul (-(1 / 3 : ℝ))).add (hd_exp3 x)
    refine h1.congr_deriv ?_
    have hexp : Real.exp (-3 * x) ^ 2 = Real.exp (-6 * x) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    dsimp only [Z']; rw [← hexp]; ring
  have hU_deriv : ∀ x : ℝ,
      HasDerivAt U (Fin.cons 0 (Fin.cons 0 (fun _ : Fin 1 ↦ -3 * Real.exp (-3 * x)))) x :=
    fun x ↦ by
      rw [hasDerivAt_pi]; intro j
      refine Fin.cases ?_ (fun j1 ↦ Fin.cases ?_ (fun i ↦ ?_) j1) j
      · simpa [U] using hasDerivAt_const x (1 : ℝ)
      · rw [Fin.succ_zero_eq_one]; simpa [U] using hasDerivAt_const x (1 : ℝ)
      · simpa [U] using ((hd_exp3 x).sub_const 1).const_mul (1 : ℝ)
  have hU_diff : ∀ x : ℝ, DifferentiableAt ℝ U x := fun x ↦ (hU_deriv x).differentiableAt
  have hF_eq : ∀ y : ℝ, flux 1 (U y) =
      Fin.cons 1 (Fin.cons (3 / 2 + (Real.exp (-3 * y) - 1) ^ 2 / 3)
        (fun _ : Fin 1 ↦ 2 * (Real.exp (-3 * y) - 1))) := fun y ↦ by
    rw [show U y = conservedOfPrim 1 1 (fun _ ↦ Real.exp (-3 * y) - 1) from rfl,
      flux_conservedOfPrim 1 one_ne_zero, fluxPrim_def]
    ext j
    refine Fin.cases (by simp) (fun j1 ↦ Fin.cases ?_ (fun i ↦ ?_) j1) j
    · rw [Fin.succ_zero_eq_one]; norm_num
    · simp
  have hF_deriv : ∀ x : ℝ, HasDerivAt (fun y ↦ flux 1 (U y))
      (Fin.cons 0 (Fin.cons (-2 * Real.exp (-3 * x) * (Real.exp (-3 * x) - 1))
        (fun _ : Fin 1 ↦ -6 * Real.exp (-3 * x)))) x := fun x ↦ by
    refine (hasDerivAt_pi.mpr fun j ↦ ?_).congr_of_eventuallyEq (Eventually.of_forall hF_eq)
    refine Fin.cases ?_ (fun j1 ↦ Fin.cases ?_ (fun i ↦ ?_) j1) j
    · simpa using hasDerivAt_const x (1 : ℝ)
    · rw [Fin.succ_zero_eq_one]
      have hsq : HasDerivAt (fun y : ℝ ↦ 3 / 2 + (Real.exp (-3 * y) - 1) ^ 2 / 3)
          (-2 * Real.exp (-3 * x) * (Real.exp (-3 * x) - 1)) x := by
        have hpow := (((hd_exp3 x).sub_const 1).pow 2).div_const 3
        convert (hasDerivAt_const x (3 / 2 : ℝ)).add hpow using 1
        norm_num; ring
      simpa using hsq
    · have h2 : HasDerivAt (fun y : ℝ ↦ 2 * (Real.exp (-3 * y) - 1)) (-6 * Real.exp (-3 * x)) x :=
        (((hd_exp3 x).sub_const 1).const_mul 2).congr_deriv (by ring)
      simpa using h2
  have hF_diff : ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ flux 1 (U y)) x :=
    fun x ↦ (hF_deriv x).differentiableAt
  have hSteady : IsHSWLMESteadyState 1 1 1 Z' U := by
    refine ⟨hU_diff, hF_diff, fun x ↦ ?_⟩
    rw [(hF_deriv x).deriv, (hU_deriv x).deriv]
    have hnc : ncMatrixOfConserved (U x) = ncMatrix 1 := by simp [U]
    have hfr : frictionSource 1 1 (U x) =
        frictionSourcePrim 1 1 1 1 (fun _ ↦ Real.exp (-3 * x) - 1) := by simp [U]
    rw [hnc, hfr]
    ext j
    refine Fin.cases ?_ (fun j1 ↦ Fin.cases ?_ (fun i ↦ ?_) j1) j
    · simp
    · rw [Fin.succ_zero_eq_one]; simp [U, Z']; ring
    · have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      simp only [Pi.add_apply, Fin.cons_succ, ncMatrix_mulVec_succ_succ, topoSource_succ_succ,
        frictionSourcePrim_succ_succ, Fin.sum_univ_one, Fin.val_zero, zero_add,
        frictionCoupling_one_one]
      ring
  have hSol : IsHSWLMESolution 1 1 1 Z' (fun _ x ↦ U x) :=
    (isHSWLMESteadyState_iff_solution_const_time 1 1 1 Z' U).mp hSteady
  have hc0 : Continuous (frictionPotential0Integrand 1 1 U) := by
    have heq : frictionPotential0Integrand 1 1 U = fun ξ ↦ -Real.exp (-3 * ξ) -
        (3 * Real.exp (-3 * ξ) * (Real.exp (-3 * ξ) - 1)) / 3 := by
      ext ξ
      simp [frictionPotential0Integrand_def, U]
      ring
    rw [heq]; fun_prop
  have hci : ∀ i : Fin 1, Continuous (frictionPotentialMomentIntegrand 1 1 U i) := fun i ↦ by
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    have heq : frictionPotentialMomentIntegrand 1 1 U 0 = fun ξ ↦ -3 * Real.exp (-3 * ξ) := by
      ext ξ
      dsimp only [frictionPotentialMomentIntegrand_def, U]
      rw [conservedOfPrim_zero, conservedOfPrim_one,
        frictionSource_conservedOfPrim 1 1 one_ne_zero]
      simp only [frictionSourcePrim_succ_succ, Fin.sum_univ_one, Fin.val_zero, zero_add,
        frictionCoupling_one_one]
      ring
    rw [heq]; fun_prop
  have hEqM : ∀ x : ℝ, eqMatrix (U x) *ᵥ deriv (eqVarsProfile 1 1 1 Z U 0) x = 0 := fun x ↦ by
    rw [← deriv_flux_sub_eq_eqMatrix_mulVec_deriv_eqVarsProfile 1 1 1 Z Z' U 0 x
      (hpos x).1.ne' (hpos x).2 (hU_diff x) (hZ x) hc0 hci]
    rw [hSteady.2.2 x]; abel
  have hRes0 : ∀ x : ℝ,
      deriv (fun y ↦ flux 1 (U y)) x - ncMatrixOfConserved (U x) *ᵥ deriv U x -
        topoSource (N := 1) 1 (U x 0) (Z' x) + frictionSource 1 1 (U x) =
      (2 : ℝ) • frictionSource 1 1 (U x) := fun x ↦ by
    rw [hSteady.2.2 x]; module
  have h1_eval :
      (deriv (fun y ↦ flux 1 (U y)) 0 - ncMatrixOfConserved (U 0) *ᵥ deriv U 0 -
        topoSource (N := 1) 1 (U 0 0) (Z' 0) + frictionSource 1 1 (U 0)) 1 = -2 := by
    rw [hRes0 0, Pi.smul_apply, smul_eq_mul]
    dsimp only [U]
    rw [frictionSource_conservedOfPrim 1 1 one_ne_zero, frictionSourcePrim_one, Fin.sum_univ_one]
    norm_num
  have h2_eval :
      (deriv (fun y ↦ flux 1 (U y)) 0 - ncMatrixOfConserved (U 0) *ᵥ deriv U 0 -
        topoSource (N := 1) 1 (U 0 0) (Z' 0) + frictionSource 1 1 (U 0)) 2 = -6 := by
    have hidx : (2 : Fin 3) = (0 : Fin 1).succ.succ := rfl
    rw [hRes0 0, Pi.smul_apply, smul_eq_mul, hidx]
    dsimp only [U]
    rw [frictionSource_conservedOfPrim 1 1 one_ne_zero]
    simp only [frictionSourcePrim_succ_succ, Fin.sum_univ_one, Fin.val_zero, zero_add,
      frictionCoupling_one_one]
    norm_num
  have hnot15 : ¬ printedSteadyEq15 1 1 1 Z' U := fun h ↦ by
    have hz := congrFun (h.2.2 0) 1
    rw [h1_eval, Pi.zero_apply] at hz
    norm_num at hz
  exact ⟨hpos, hZ, hSteady, hSol, hEqM, hnot15, h1_eval, h2_eval⟩

/-- Erratum 2 (path-integral sign): along `(h ≡ 1, u ≡ 1, α_1(s) = s)` on `[0, 1]`, the path
integral `+∫ s in 0..1, 1 * deriv (fun y ↦ 1 * y) s` equals `1` and matches `trapPathQuad`,
whereas the printed negated integral equals `-1 ≠ 1`. -/
theorem erratum2_path_counterexample :
    let U_L : Fin 3 → ℝ := conservedOfPrim 1 1 0
    let U_R : Fin 3 → ℝ := conservedOfPrim 1 1 (fun _ ↦ 1)
    let E_L : Fin 3 → ℝ := eqVars 1 U_L 0 0 0
    let E_R : Fin 3 → ℝ := eqVars 1 U_R 0 0 0
    (∫ s in (0 : ℝ)..1, 1 * deriv (fun y ↦ 1 * y) s) = 1 ∧
      trapPathQuad 1 U_L U_R E_L E_R 2 = 1 ∧
      -(∫ s in (0 : ℝ)..1, 1 * deriv (fun y ↦ 1 * y) s) = -1 ∧
      -(∫ s in (0 : ℝ)..1, 1 * deriv (fun y ↦ 1 * y) s) ≠
        trapPathQuad 1 U_L U_R E_L E_R 2 := by
  intro U_L U_R E_L E_R
  have hint : (∫ s in (0 : ℝ)..1, (1 : ℝ) * deriv (fun y ↦ 1 * y) s) = 1 := by
    have hfun : (fun s : ℝ ↦ (1 : ℝ) * deriv (fun y : ℝ ↦ 1 * y) s) = fun _ ↦ 1 := by
      ext s
      have hd : HasDerivAt (fun y : ℝ ↦ 1 * y) 1 s := by
        simpa using (hasDerivAt_id s).const_mul (1 : ℝ)
      rw [hd.deriv, mul_one]
    rw [hfun, intervalIntegral.integral_const]; norm_num
  have hquad : trapPathQuad 1 U_L U_R E_L E_R 2 = 1 := by
    have hidx : (2 : Fin 3) = (0 : Fin 1).succ.succ := rfl
    rw [hidx]
    dsimp only [U_L, U_R]
    rw [trapPathQuad_succ_succ 1 one_ne_zero one_ne_zero]
    have hEL0 : E_L 0 = 1 := by simp [E_L, U_L]
    have hER0 : E_R 0 = 1 := by simp [E_R, U_R]
    have hEL2 : E_L (0 : Fin 1).succ.succ = 0 := by
      dsimp only [E_L, U_L]
      rw [eqVars_conservedOfPrim 1 one_ne_zero, eqVarsPrim_succ_succ, eqMomentPrim_def]; norm_num
    have hER2 : E_R (0 : Fin 1).succ.succ = 1 := by
      dsimp only [E_R, U_R]
      rw [eqVars_conservedOfPrim 1 one_ne_zero, eqVarsPrim_succ_succ, eqMomentPrim_def]; norm_num
    rw [hEL0, hER0, hEL2, hER2]; norm_num
  refine ⟨hint, hquad, ?_, ?_⟩
  · rw [hint]
  · rw [hint, hquad]; norm_num

/-- Erratum 2 (cell-integral sign): on `[0, 1]` with `N = 1, g = 1, ν = 1 / 10, λ = 1, Z' ≡ 0`,
and `U(t, y) = conservedOfPrim 1 1 (fun _ ↦ y)`, the positive integral
`+∫ x in 0..1, globalSourceIntegrand ... 0 x 2` equals `11 / 20` (matching the exact
`trapPathQuad` quadrature), whereas the printed negated integral equals `-(11 / 20) ≠ 11 / 20`. -/
theorem erratum2_cell_counterexample :
    let U : ℝ → ℝ → Fin 3 → ℝ := fun _ y ↦ conservedOfPrim 1 1 (fun _ ↦ y)
    let U_L : Fin 3 → ℝ := U 0 0
    let U_R : Fin 3 → ℝ := U 0 1
    let E_L : Fin 3 → ℝ := eqVarsProfile 1 (1 / 10) 1 (fun _ ↦ 0) (U 0) 0 0
    let E_R : Fin 3 → ℝ := eqVarsProfile 1 (1 / 10) 1 (fun _ ↦ 0) (U 0) 0 1
    (∫ x in (0 : ℝ)..1,
        globalSourceIntegrand 1 (1 / 10) 1 (fun _ ↦ 0) U 0 x 2) = 11 / 20 ∧
      trapPathQuad 1 U_L U_R E_L E_R 2 = 11 / 20 ∧
      -(∫ x in (0 : ℝ)..1,
          globalSourceIntegrand 1 (1 / 10) 1 (fun _ ↦ 0) U 0 x 2) = -(11 / 20) ∧
      -(∫ x in (0 : ℝ)..1,
          globalSourceIntegrand 1 (1 / 10) 1 (fun _ ↦ 0) U 0 x 2) ≠
        11 / 20 := by
  intro U U_L U_R E_L E_R
  have hU_diff : ∀ x : ℝ, DifferentiableAt ℝ (U 0) x := fun x ↦ by
    rw [differentiableAt_pi]; intro j
    refine Fin.cases ?_ (fun j1 ↦ Fin.cases ?_ (fun i ↦ ?_) j1) j
    · simp [U]
    · rw [Fin.succ_zero_eq_one]; simp [U]
    · simp [U]
  have hidx : (2 : Fin 3) = (0 : Fin 1).succ.succ := rfl
  have hgs : ∀ x : ℝ,
      globalSourceIntegrand 1 (1 / 10) 1 (fun _ ↦ 0) U 0 x 2 = 7 / 10 - (3 / 10 : ℝ) * x :=
    fun x ↦ by
      rw [hidx, globalSourceIntegrand_succ_succ_of_differentiableAt 1 (1 / 10) 1 (fun _ ↦ 0)
        (hU_diff x) 0]
      have hd : deriv (fun y ↦ U 0 y (0 : Fin 1).succ.succ) x = 1 := by
        have heq : (fun y : ℝ ↦ U 0 y (0 : Fin 1).succ.succ) = fun y ↦ y := funext fun y ↦ by
          dsimp only [U]; rw [conservedOfPrim_succ_succ, one_mul]
        rw [heq, deriv_id'']
      have hv : velocityOfConserved (U 0 x) = 1 := by simp [U]
      have hf : frictionSource (1 / 10) 1 (U 0 x) (0 : Fin 1).succ.succ =
          -(3 / 10 : ℝ) * (1 + x) := by
        dsimp only [U]
        rw [frictionSource_conservedOfPrim (1 / 10) 1 one_ne_zero]
        simp only [frictionSourcePrim_succ_succ, Fin.sum_univ_one, Fin.val_zero, zero_add,
          frictionCoupling_one_one]
        ring
      rw [hd, hv, hf]; ring
  have hint :
      (∫ x in (0 : ℝ)..1, globalSourceIntegrand 1 (1 / 10) 1 (fun _ ↦ 0) U 0 x 2) = 11 / 20 := by
    rw [show (fun x ↦ globalSourceIntegrand 1 (1 / 10) 1 (fun _ ↦ 0) U 0 x 2) =
        fun x ↦ 7 / 10 - (3 / 10 : ℝ) * x from funext hgs]
    let F : ℝ → ℝ := fun x ↦ (7 / 10 : ℝ) * x - (3 / 20 : ℝ) * x ^ 2
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (7 / 10 - (3 / 10 : ℝ) * x) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (7 / 10 : ℝ) * y) (7 / 10) x := by
        simpa using (hasDerivAt_id x).const_mul (7 / 10 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ ↦ (3 / 20 : ℝ) * y ^ 2) ((3 / 10 : ℝ) * x) x :=
        (((hasDerivAt_id x).pow 2).const_mul (3 / 20 : ℝ)).congr_deriv (by dsimp; ring)
      exact h1.sub h2
    have hcont : Continuous (fun x : ℝ ↦ 7 / 10 - (3 / 10 : ℝ) * x) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    dsimp only [F]; norm_num
  have hP1 : frictionPotentialMoment (1 / 10) 1 (U 0) 0 1 0 = -(9 / 20 : ℝ) := by
    rw [frictionPotentialMoment_def]
    have hfun : (fun ξ : ℝ ↦ frictionPotentialMomentIntegrand (1 / 10) 1 (U 0) 0 ξ) =
        fun ξ ↦ -(3 / 10 : ℝ) - (3 / 10 : ℝ) * ξ := by
      ext ξ
      dsimp only [frictionPotentialMomentIntegrand_def, U]
      rw [conservedOfPrim_zero, conservedOfPrim_one,
        frictionSource_conservedOfPrim (1 / 10) 1 one_ne_zero]
      simp only [frictionSourcePrim_succ_succ, Fin.sum_univ_one, Fin.val_zero, zero_add,
        frictionCoupling_one_one]
      ring
    rw [hfun]
    let G : ℝ → ℝ := fun ξ ↦ -(3 / 10 : ℝ) * ξ - (3 / 20 : ℝ) * ξ ^ 2
    have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt G (-(3 / 10 : ℝ) - (3 / 10 : ℝ) * ξ) ξ := fun ξ _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ -(3 / 10 : ℝ) * y) (-(3 / 10 : ℝ)) ξ := by
        simpa using (hasDerivAt_id ξ).const_mul (-(3 / 10 : ℝ))
      have h2 : HasDerivAt (fun y : ℝ ↦ (3 / 20 : ℝ) * y ^ 2) ((3 / 10 : ℝ) * ξ) ξ :=
        (((hasDerivAt_id ξ).pow 2).const_mul (3 / 20 : ℝ)).congr_deriv (by dsimp; ring)
      exact h1.sub h2
    have hcont : Continuous (fun ξ : ℝ ↦ -(3 / 10 : ℝ) - (3 / 10 : ℝ) * ξ) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    dsimp only [G]; norm_num
  have hquad : trapPathQuad 1 U_L U_R E_L E_R 2 = 11 / 20 := by
    rw [hidx]
    dsimp only [U_L, U_R, U]
    rw [trapPathQuad_succ_succ 1 one_ne_zero one_ne_zero]
    have hEL0 : E_L 0 = 1 := by simp [E_L, U]
    have hER0 : E_R 0 = 1 := by simp [E_R, U]
    have hEL2 : E_L (0 : Fin 1).succ.succ = 0 := by
      dsimp only [E_L, U]
      rw [eqVarsProfile_succ_succ, conservedOfPrim_zero,
        momentCoeffOfConserved_conservedOfPrim one_ne_zero, frictionPotentialMoment_self,
        eqMomentPrim_def]
      norm_num
    have hER2 : E_R (0 : Fin 1).succ.succ = 29 / 20 := by
      dsimp only [E_R, U]
      rw [eqVarsProfile_succ_succ, conservedOfPrim_zero,
        momentCoeffOfConserved_conservedOfPrim one_ne_zero, hP1, eqMomentPrim_def]
      norm_num
    rw [hEL0, hER0, hEL2, hER2]; norm_num
  refine ⟨hint, hquad, ?_, ?_⟩
  · rw [hint]
  · rw [hint]; norm_num

/-- Printed moment component of the path-conservative trapezoidal quadrature using the erroneous
`-1 / 2` coefficient on `(α_R i + α_L i) * (E_R 0 - E_L 0)` instead of `-1`. -/
noncomputable def printedBComponentBuggy {N : ℕ} (h_L h_R u_L u_R : ℝ)
    (α_L α_R : Fin N → ℝ) (E_L E_R : Fin (N + 2) → ℝ) (i : Fin N) : ℝ :=
  2 * (h_R * u_R) * α_R i - 2 * (h_L * u_L) * α_L i -
    (1 / 2 : ℝ) * (α_R i + α_L i) * (E_R 0 - E_L 0) -
    (1 / 2 : ℝ) * (h_R ^ 2 * u_R + h_L ^ 2 * u_L) * (E_R i.succ.succ - E_L i.succ.succ)

/-- Definitional unfolding lemma for `printedBComponentBuggy`. -/
theorem printedBComponentBuggy_def {N : ℕ} (h_L h_R u_L u_R : ℝ)
    (α_L α_R : Fin N → ℝ) (E_L E_R : Fin (N + 2) → ℝ) (i : Fin N) :
    printedBComponentBuggy h_L h_R u_L u_R α_L α_R E_L E_R i =
      2 * (h_R * u_R) * α_R i - 2 * (h_L * u_L) * α_L i -
        (1 / 2 : ℝ) * (α_R i + α_L i) * (E_R 0 - E_L 0) -
        (1 / 2 : ℝ) * (h_R ^ 2 * u_R + h_L ^ 2 * u_L) *
          (E_R i.succ.succ - E_L i.succ.succ) := rfl

/-- Sharp repair relating `trapPathQuad_succ_succ` to `printedBComponentBuggy`: the exact
quadrature subtracts an additional `(1 / 2) * (α_R i + α_L i) * (E_R 0 - E_L 0)` so that the total
coefficient is `-1`. -/
theorem trapPathQuad_succ_succ_eq_printedBComponentBuggy_sub {N : ℕ} (g : ℝ) {h_L h_R : ℝ}
    (hhL : h_L ≠ 0) (hhR : h_R ≠ 0) (u_L u_R : ℝ) (α_L α_R : Fin N → ℝ)
    (E_L E_R : Fin (N + 2) → ℝ) (i : Fin N) :
    trapPathQuad g (conservedOfPrim h_L u_L α_L) (conservedOfPrim h_R u_R α_R) E_L E_R
        i.succ.succ =
      printedBComponentBuggy h_L h_R u_L u_R α_L α_R E_L E_R i -
        (1 / 2 : ℝ) * (α_R i + α_L i) * (E_R 0 - E_L 0) := by
  rw [trapPathQuad_succ_succ g hhL hhR, printedBComponentBuggy_def]; ring

/-- Counterexample showing that `printedBComponentBuggy` disagrees with `trapPathQuad` (`1 ≠ 0`)
and violates the interface global-flux jump identity `globalFluxPlus_sub_globalFluxMinus` (`1 ≠ 2`)
on `N = 1, g = 1`. -/
theorem erratum3_counterexample :
    let U_L : Fin 3 → ℝ := conservedOfPrim 1 1 (fun _ ↦ 1)
    let U_R : Fin 3 → ℝ := conservedOfPrim 1 2 (fun _ ↦ 1)
    let E_L : Fin 3 → ℝ := eqVars 1 U_L 0 0 0
    let E_R : Fin 3 → ℝ := eqVars 1 U_R 0 0 0
    let UMinus : ℕ → Fin 3 → ℝ := fun _ ↦ U_L
    let UPlus : ℕ → Fin 3 → ℝ := fun _ ↦ U_R
    let EMinus : ℕ → Fin 3 → ℝ := fun _ ↦ E_L
    let EPlus : ℕ → Fin 3 → ℝ := fun _ ↦ E_R
    let bBuggy : ℝ := printedBComponentBuggy 1 1 1 2 (fun _ ↦ 1) (fun _ ↦ 1) E_L E_R 0
    trapPathQuad 1 U_L U_R E_L E_R 2 = 0 ∧
      bBuggy = 1 ∧
      bBuggy ≠ trapPathQuad 1 U_L U_R E_L E_R 2 ∧
      (globalFluxPlus 1 UMinus UPlus EMinus EPlus 0 -
        globalFluxMinus 1 UMinus UPlus EMinus EPlus 0) 2 = 2 ∧
      (flux 1 U_R 2 - flux 1 U_L 2) - bBuggy = 1 ∧
      (flux 1 U_R 2 - flux 1 U_L 2) - bBuggy ≠
        ((1 / 2 : ℝ) • ((eqMatrix (UPlus 0) + eqMatrix (UMinus 0)) *ᵥ
          (EPlus 0 - EMinus 0))) 2 := by
  intro U_L U_R E_L E_R UMinus UPlus EMinus EPlus bBuggy
  have hidx : (2 : Fin 3) = (0 : Fin 1).succ.succ := rfl
  have hEL0 : E_L 0 = 1 := by simp [E_L, U_L]
  have hER0 : E_R 0 = 2 := by simp [E_R, U_R]
  have hEL2 : E_L (0 : Fin 1).succ.succ = 1 := by
    dsimp only [E_L, U_L]
    rw [eqVars_conservedOfPrim 1 one_ne_zero, eqVarsPrim_succ_succ, eqMomentPrim_def]; norm_num
  have hER2 : E_R (0 : Fin 1).succ.succ = 1 := by
    dsimp only [E_R, U_R]
    rw [eqVars_conservedOfPrim 1 one_ne_zero, eqVarsPrim_succ_succ, eqMomentPrim_def]; norm_num
  have hquad : trapPathQuad 1 U_L U_R E_L E_R 2 = 0 := by
    rw [hidx]; dsimp only [U_L, U_R]
    rw [trapPathQuad_succ_succ 1 one_ne_zero one_ne_zero, hEL0, hER0, hEL2, hER2]; norm_num
  have hbug : bBuggy = 1 := by
    dsimp only [bBuggy]; rw [printedBComponentBuggy_def, hEL0, hER0, hEL2, hER2]; norm_num
  have hjump : (globalFluxPlus 1 UMinus UPlus EMinus EPlus 0 -
      globalFluxMinus 1 UMinus UPlus EMinus EPlus 0) 2 = 2 := by
    rw [globalFluxPlus_sub_globalFluxMinus]
    change ((1 / 2 : ℝ) • ((eqMatrix U_R + eqMatrix U_L) *ᵥ (E_R - E_L))) 2 = 2
    rw [Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec, Pi.add_apply, hidx]
    dsimp only [U_L, U_R]
    rw [eqMatrix_mulVec_succ_succ, eqMatrix_mulVec_succ_succ]
    simp only [conservedOfPrim_zero, velocityOfConserved_conservedOfPrim one_ne_zero,
      momentCoeffOfConserved_conservedOfPrim one_ne_zero]
    change (1 / 2 : ℝ) * (2 * 1 * (E_R 0 - E_L 0) + 1 ^ 2 * 2 * (E_R 2 - E_L 2) +
      (2 * 1 * (E_R 0 - E_L 0) + 1 ^ 2 * 1 * (E_R 2 - E_L 2))) = 2
    rw [hidx, hEL0, hER0, hEL2, hER2]; norm_num
  have hrhs_val : ((1 / 2 : ℝ) • ((eqMatrix (UPlus 0) + eqMatrix (UMinus 0)) *ᵥ
      (EPlus 0 - EMinus 0))) 2 = 2 := by
    rw [← globalFluxPlus_sub_globalFluxMinus 1 UMinus UPlus EMinus EPlus 0]; exact hjump
  have hflux_diff : flux 1 U_R 2 - flux 1 U_L 2 = 2 := by
    rw [hidx]; dsimp only [U_R, U_L]
    rw [flux_conservedOfPrim 1 one_ne_zero, flux_conservedOfPrim 1 one_ne_zero,
      fluxPrim_succ_succ, fluxPrim_succ_succ]
    norm_num
  refine ⟨hquad, hbug, by rw [hbug, hquad]; norm_num, hjump, ?_, ?_⟩
  · rw [hflux_diff, hbug]; norm_num
  · rw [hflux_diff, hbug, hrhs_val]; norm_num

/-- Printed moment component of $B_{\Psi, k+1/2}^{(i)}$ using the shifted-index left-sided values
`(hPrev, uPrev, EPrev)` at $k - 1/2$ in place of `(h_L, u_L, E_L)` at $k + 1/2$. -/
noncomputable def printedBPhiPrevIndex {N : ℕ} (hPrev h_L h_R uPrev u_L u_R : ℝ)
    (α_L α_R : Fin N → ℝ) (EPrev E_L E_R : Fin (N + 2) → ℝ) (i : Fin N) : ℝ :=
  2 * (h_R * u_R) * α_R i - 2 * (h_L * u_L) * α_L i -
    (α_R i + α_L i) * (E_R 0 - E_L 0) -
    (1 / 2 : ℝ) * (h_R ^ 2 * u_R + hPrev ^ 2 * uPrev) *
      (E_R i.succ.succ - EPrev i.succ.succ)

/-- Definitional unfolding lemma for `printedBPhiPrevIndex`. -/
theorem printedBPhiPrevIndex_def {N : ℕ} (hPrev h_L h_R uPrev u_L u_R : ℝ)
    (α_L α_R : Fin N → ℝ) (EPrev E_L E_R : Fin (N + 2) → ℝ) (i : Fin N) :
    printedBPhiPrevIndex hPrev h_L h_R uPrev u_L u_R α_L α_R EPrev E_L E_R i =
      2 * (h_R * u_R) * α_R i - 2 * (h_L * u_L) * α_L i -
        (α_R i + α_L i) * (E_R 0 - E_L 0) -
        (1 / 2 : ℝ) * (h_R ^ 2 * u_R + hPrev ^ 2 * uPrev) *
          (E_R i.succ.succ - EPrev i.succ.succ) := rfl

/-- Sharp repair of `printedBPhiPrevIndex`: replacing the `k - 1/2` values `(hPrev, uPrev, EPrev)`
by the interface-left `k + 1/2` values `(h_L, u_L, E_L)` restores exact equality with
`trapPathQuad` whenever `h_L ≠ 0` and `h_R ≠ 0`. -/
theorem printedBPhiPrevIndex_eq_trapPathQuad {N : ℕ} (g : ℝ) {h_L h_R : ℝ} (hhL : h_L ≠ 0)
    (hhR : h_R ≠ 0) (u_L u_R : ℝ) (α_L α_R : Fin N → ℝ) (E_L E_R : Fin (N + 2) → ℝ)
    (i : Fin N) :
    printedBPhiPrevIndex h_L h_L h_R u_L u_L u_R α_L α_R E_L E_L E_R i =
      trapPathQuad g (conservedOfPrim h_L u_L α_L) (conservedOfPrim h_R u_R α_R) E_L E_R
        i.succ.succ := by
  rw [printedBPhiPrevIndex_def, trapPathQuad_succ_succ g hhL hhR]

/-- Counterexample showing that `printedBPhiPrevIndex` disagrees with `trapPathQuad` (`0 ≠ 1`) and
violates the interface global-flux jump identity `globalFluxPlus_sub_globalFluxMinus` (`2 ≠ 1`) on
`N = 1, g = 1` with `h ≡ 1, u ≡ 1`, `αPrev = 0`, `α_L = 1`, `α_R = 2`. -/
theorem erratum4_counterexample :
    let UPrev : Fin 3 → ℝ := conservedOfPrim 1 1 0
    let U_L : Fin 3 → ℝ := conservedOfPrim 1 1 (fun _ ↦ 1)
    let U_R : Fin 3 → ℝ := conservedOfPrim 1 1 (fun _ ↦ 2)
    let EPrev : Fin 3 → ℝ := eqVars 1 UPrev 0 0 0
    let E_L : Fin 3 → ℝ := eqVars 1 U_L 0 0 0
    let E_R : Fin 3 → ℝ := eqVars 1 U_R 0 0 0
    let UMinus : ℕ → Fin 3 → ℝ := fun k ↦ if k = 0 then UPrev else U_L
    let UPlus : ℕ → Fin 3 → ℝ := fun _ ↦ U_R
    let EMinus : ℕ → Fin 3 → ℝ := fun k ↦ if k = 0 then EPrev else E_L
    let EPlus : ℕ → Fin 3 → ℝ := fun _ ↦ E_R
    let bPrev : ℝ := printedBPhiPrevIndex 1 1 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 2) EPrev E_L E_R 0
    trapPathQuad 1 U_L U_R E_L E_R 2 = 1 ∧
      bPrev = 0 ∧
      bPrev ≠ trapPathQuad 1 U_L U_R E_L E_R 2 ∧
      (globalFluxPlus 1 UMinus UPlus EMinus EPlus 1 -
        globalFluxMinus 1 UMinus UPlus EMinus EPlus 1) 2 = 1 ∧
      (flux 1 U_R 2 - flux 1 U_L 2) - bPrev = 2 ∧
      (flux 1 U_R 2 - flux 1 U_L 2) - bPrev ≠
        ((1 / 2 : ℝ) • ((eqMatrix (UPlus 1) + eqMatrix (UMinus 1)) *ᵥ
          (EPlus 1 - EMinus 1))) 2 := by
  intro UPrev U_L U_R EPrev E_L E_R UMinus UPlus EMinus EPlus bPrev
  have hidx : (2 : Fin 3) = (0 : Fin 1).succ.succ := rfl
  have hEL0 : E_L 0 = 1 := by simp [E_L, U_L]
  have hER0 : E_R 0 = 1 := by simp [E_R, U_R]
  have hEPrev2 : EPrev (0 : Fin 1).succ.succ = 0 := by
    dsimp only [EPrev, UPrev]
    rw [eqVars_conservedOfPrim 1 one_ne_zero, eqVarsPrim_succ_succ, eqMomentPrim_def]; norm_num
  have hEL2 : E_L (0 : Fin 1).succ.succ = 1 := by
    dsimp only [E_L, U_L]
    rw [eqVars_conservedOfPrim 1 one_ne_zero, eqVarsPrim_succ_succ, eqMomentPrim_def]; norm_num
  have hER2 : E_R (0 : Fin 1).succ.succ = 2 := by
    dsimp only [E_R, U_R]
    rw [eqVars_conservedOfPrim 1 one_ne_zero, eqVarsPrim_succ_succ, eqMomentPrim_def]; norm_num
  have hquad : trapPathQuad 1 U_L U_R E_L E_R 2 = 1 := by
    rw [hidx]; dsimp only [U_L, U_R]
    rw [trapPathQuad_succ_succ 1 one_ne_zero one_ne_zero, hEL0, hER0, hEL2, hER2]; norm_num
  have hbug : bPrev = 0 := by
    dsimp only [bPrev]
    rw [printedBPhiPrevIndex_def, hEL0, hER0, hEPrev2, hER2]; norm_num
  have hjump : (globalFluxPlus 1 UMinus UPlus EMinus EPlus 1 -
      globalFluxMinus 1 UMinus UPlus EMinus EPlus 1) 2 = 1 := by
    rw [globalFluxPlus_sub_globalFluxMinus]
    change ((1 / 2 : ℝ) • ((eqMatrix U_R + eqMatrix U_L) *ᵥ (E_R - E_L))) 2 = 1
    rw [Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec, Pi.add_apply, hidx]
    dsimp only [U_L, U_R]
    rw [eqMatrix_mulVec_succ_succ, eqMatrix_mulVec_succ_succ]
    simp only [conservedOfPrim_zero, velocityOfConserved_conservedOfPrim one_ne_zero,
      momentCoeffOfConserved_conservedOfPrim one_ne_zero]
    change (1 / 2 : ℝ) * (2 * 2 * (E_R 0 - E_L 0) + 1 ^ 2 * 1 * (E_R 2 - E_L 2) +
      (2 * 1 * (E_R 0 - E_L 0) + 1 ^ 2 * 1 * (E_R 2 - E_L 2))) = 1
    rw [hidx, hEL0, hER0, hEL2, hER2]; norm_num
  have hrhs_val : ((1 / 2 : ℝ) • ((eqMatrix (UPlus 1) + eqMatrix (UMinus 1)) *ᵥ
      (EPlus 1 - EMinus 1))) 2 = 1 := by
    rw [← globalFluxPlus_sub_globalFluxMinus 1 UMinus UPlus EMinus EPlus 1]; exact hjump
  have hflux_diff : flux 1 U_R 2 - flux 1 U_L 2 = 2 := by
    rw [hidx]; dsimp only [U_R, U_L]
    rw [flux_conservedOfPrim 1 one_ne_zero, flux_conservedOfPrim 1 one_ne_zero,
      fluxPrim_succ_succ, fluxPrim_succ_succ]
    norm_num
  refine ⟨hquad, hbug, by rw [hbug, hquad]; norm_num, hjump, ?_, ?_⟩
  · rw [hflux_diff, hbug]; norm_num
  · rw [hflux_diff, hbug, hrhs_val]; norm_num

end ErrataAnalysis

end Papers.arxiv_2505_23144

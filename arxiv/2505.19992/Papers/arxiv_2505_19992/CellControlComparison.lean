module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Giacomo Dimarco, Federica
   Ferrarese, Lorenzo Pareschi, "Robust feedback control of collisional plasma dynamics in
   presence of uncertainties", arXiv:2505.19992 (v2), https://arxiv.org/abs/2505.19992. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.BoxControl
public import Papers.arxiv_2505_19992.InstantaneousControl

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Cell-Wise Feedback Control (Appendix A) and Strategy Comparison

Formalization of Appendix A (`\label{app:old_control}`) and the structural comparison between the
two robust instantaneous control strategies in Albi, Dimarco, Ferrarese, and Pareschi
(`arXiv:2505.19992v2`):

1. **Cell-averaged collisionless control (Method 1,
   `\eqref{eq:continuos_pb}`–`\eqref{eq:terms_in_B}`)**:
   cell averages `cellAvg`, empirical cell cost functional `scaledCellCostFunctional` under
   the scaling `\eqref{eq:scaling}`, exact quadratic reduction to `Dynamics.quadControlObjective`,
   Proposition 2 closed-form projected control `cellFeedbackControl`
   (`\eqref{eq:L2_control_space_velocity}`), multi-cell sum minimization
   `isMinOn_sum_scaledCellCostFunctional_iff` (`\eqref{eq:continuos_pb}`), augmented-Lagrangian
   KKT characterization `IsCellControlKKT`, global uniqueness on `[-M, M]`, and continuous-time
   limit `h → 0` (`tendsto_cellFeedbackControl_zero`, `\eqref{eq:L2_control_continuos}`).
2. **Comparison of Method 1 and Method 2**:
   - Jensen / Cauchy–Schwarz cell-velocity inequality `(cellAvg vx)^2 ≤ cellAvg (vx^2)` (strict
     whenever particle velocities in a cell differ), showing how `cellSx`/`cellSv` under-weights
     cross-particle velocity variance relative to particle-wise control;
   - Exact coincidence when `N_k = 1`, `ν = 0`, and `\hat{v}_y = 0`;
   - Strict sub-optimality of any cell-constant control (including both Method 1
     `\eqref{eq:L2_control_space_velocity}` and cell-averaged Method 2
     `\eqref{eq:L2_control_interp}`) relative to the pointwise particle feedback law when
     particle controls inside a cell are non-constant.

## Main declarations

* `Papers.«arxiv-2505.19992».cellAvg`, `Papers.«arxiv-2505.19992».cellAvg_sq_le_avg_sq`
* `Papers.«arxiv-2505.19992».cellDiscreteCost`,
  `Papers.«arxiv-2505.19992».cellDiscreteCostFunctional`,
  `Papers.«arxiv-2505.19992».scaledCellCostFunctional`
* `Papers.«arxiv-2505.19992».cellRx`, `Papers.«arxiv-2505.19992».cellRv`,
  `Papers.«arxiv-2505.19992».cellSx`, `Papers.«arxiv-2505.19992».cellSv`,
  `Papers.«arxiv-2505.19992».cellFeedbackControl`,
  `Papers.«arxiv-2505.19992».IsCellControlKKT`,
  `Papers.«arxiv-2505.19992».isCellControlKKT_iff`,
  `Papers.«arxiv-2505.19992».isMinOn_scaledCellCostFunctional_iff`,
  `Papers.«arxiv-2505.19992».isMinOn_sum_scaledCellCostFunctional_iff`
* `Papers.«arxiv-2505.19992».continuousCellFeedbackControl`,
  `Papers.«arxiv-2505.19992».tendsto_cellFeedbackControl_zero`
* `Papers.«arxiv-2505.19992».cellFeedbackControl_eq_particleFeedbackControl_of_singleton`,
  `Papers.«arxiv-2505.19992».cellConstControl_suboptimal_strict`

## Source correspondence

* `ADFP.tex` (`arXiv:2505.19992v2`):
  `\label{app:old_control}` (`\eqref{eq:continuos_pb}`–`\eqref{eq:L2_control_continuos}`).
-/

public section

namespace Papers.arxiv_2505_19992

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Cell averages, discrete cost functional, and quadratic expansion -/

section CellAverageAndCost

/-- Empirical arithmetic mean `(1 / N_k) ∑ i, q i` over `N_k` particles in cell `C_k`. -/
noncomputable def cellAvg {Nk : ℕ} (q : Fin Nk → ℝ) : ℝ :=
  (Nk : ℝ)⁻¹ * ∑ i : Fin Nk, q i

lemma cellAvg_def {Nk : ℕ} (q : Fin Nk → ℝ) :
    cellAvg q = (Nk : ℝ)⁻¹ * ∑ i : Fin Nk, q i := by rfl

@[simp]
lemma cellAvg_add {Nk : ℕ} (q₁ q₂ : Fin Nk → ℝ) :
    cellAvg (fun i ↦ q₁ i + q₂ i) = cellAvg q₁ + cellAvg q₂ := by
  simp only [cellAvg_def, Finset.sum_add_distrib, mul_add]

private lemma cellAvg_add_fun {Nk : ℕ} (q₁ q₂ : Fin Nk → ℝ) :
    cellAvg (fun i ↦ q₁ i + q₂ i) = cellAvg q₁ + cellAvg q₂ :=
  cellAvg_add q₁ q₂

@[simp]
lemma cellAvg_sub {Nk : ℕ} (q₁ q₂ : Fin Nk → ℝ) :
    cellAvg (fun i ↦ q₁ i - q₂ i) = cellAvg q₁ - cellAvg q₂ := by
  simp only [cellAvg_def, Finset.sum_sub_distrib, mul_sub]

@[simp]
lemma cellAvg_const_mul {Nk : ℕ} (c : ℝ) (q : Fin Nk → ℝ) :
    cellAvg (fun i ↦ c * q i) = c * cellAvg q := by
  simp only [cellAvg_def, ← Finset.mul_sum]
  ring

@[simp]
lemma cellAvg_mul_const {Nk : ℕ} (q : Fin Nk → ℝ) (c : ℝ) :
    cellAvg (fun i ↦ q i * c) = cellAvg q * c := by
  simp only [cellAvg_def, ← Finset.sum_mul]
  ring

lemma cellAvg_const {Nk : ℕ} (hNk : 0 < Nk) (c : ℝ) :
    cellAvg (fun _ : Fin Nk ↦ c) = c := by
  have hNk_ne : (Nk : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNk.ne'
  simp [cellAvg_def, hNk_ne]

@[simp]
lemma cellAvg_singleton (q : Fin 1 → ℝ) : cellAvg q = q 0 := by
  simp [cellAvg_def]

lemma cellAvg_nonneg {Nk : ℕ} {q : Fin Nk → ℝ} (hq : ∀ i, 0 ≤ q i) : 0 ≤ cellAvg q := by
  rw [cellAvg_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ hq i)

private lemma memLp_cellAvg {Ωz : Type*} [MeasurableSpace Ωz] {μ : Measure Ωz} {Nk : ℕ}
    {p : ℝ≥0∞} {q : Fin Nk → Ωz → ℝ} (hq : ∀ i, MemLp (q i) p μ) :
    MemLp (fun z ↦ cellAvg (fun i ↦ q i z)) p μ := by
  have hsum : MemLp (fun z ↦ ∑ i : Fin Nk, q i z) p μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ hq i
  simpa [cellAvg_def] using hsum.const_mul (Nk : ℝ)⁻¹

/-- **Cauchy–Schwarz / Jensen cell inequality**: `(cellAvg q)^2 ≤ cellAvg (fun i ↦ q i^2)`. -/
theorem cellAvg_sq_le_avg_sq {Nk : ℕ} (q : Fin Nk → ℝ) :
    (cellAvg q) ^ 2 ≤ cellAvg (fun i ↦ q i ^ 2) := by
  rw [cellAvg_def, cellAvg_def, inv_mul_eq_div, inv_mul_eq_div]
  simpa using sum_div_card_sq_le_sum_sq_div_card (s := (Finset.univ : Finset (Fin Nk))) (f := q)

/-- Centered cell variance identity: for `0 < Nk`,
`cellAvg (fun i ↦ (q i - cellAvg q)^2) = cellAvg (fun i ↦ q i^2) - (cellAvg q)^2`. -/
theorem cellAvg_centered_sq {Nk : ℕ} (hNk : 0 < Nk) (q : Fin Nk → ℝ) :
    cellAvg (fun i ↦ (q i - cellAvg q) ^ 2) = cellAvg (fun i ↦ q i ^ 2) - (cellAvg q) ^ 2 := by
  set m := cellAvg q
  have h1 : ∀ i : Fin Nk, (q i - m) ^ 2 = q i ^ 2 - (2 * m) * q i + m ^ 2 := fun i ↦ by ring
  have hsum : cellAvg (fun i ↦ (q i - m) ^ 2) =
      cellAvg (fun i ↦ q i ^ 2 - (2 * m) * q i + m ^ 2) :=
    congrArg cellAvg (funext h1)
  rw [hsum, cellAvg_add_fun, cellAvg_sub, cellAvg_const_mul, cellAvg_const hNk]
  change cellAvg (fun i ↦ q i ^ 2) - 2 * m * m + m ^ 2 = cellAvg (fun i ↦ q i ^ 2) - m ^ 2
  ring

/-- Strict Jensen inequality whenever two particles in cell `C_k` take distinct values. -/
theorem cellAvg_sq_lt_avg_sq_of_ne {Nk : ℕ} (hNk : 0 < Nk) {q : Fin Nk → ℝ}
    (hne : ∃ i₀ i₁ : Fin Nk, q i₀ ≠ q i₁) :
    (cellAvg q) ^ 2 < cellAvg (fun i ↦ q i ^ 2) := by
  obtain ⟨i₀, i₁, hij⟩ := hne
  have hpos_term : ∃ i : Fin Nk, 0 < (q i - cellAvg q) ^ 2 := by
    by_cases h0 : q i₀ = cellAvg q
    · exact ⟨i₁, sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h1 ↦ hij (h0.trans h1.symm)))⟩
    · exact ⟨i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr h0)⟩
  obtain ⟨iStar, hiStar⟩ := hpos_term
  have hNk_pos : (0 : ℝ) < (Nk : ℝ) := Nat.cast_pos.mpr hNk
  have hsum_pos : 0 < ∑ i : Fin Nk, (q i - cellAvg q) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨iStar, Finset.mem_univ _, hiStar⟩
  have hvar_pos : 0 < cellAvg (fun i ↦ (q i - cellAvg q) ^ 2) := by
    rw [cellAvg_def]
    exact mul_pos (inv_pos.mpr hNk_pos) hsum_pos
  rw [cellAvg_centered_sq hNk] at hvar_pos
  linarith

/-- Single-realization cell cost inside `J_k^{N,h}(B_k)` using collisionless modified explicit
updates. -/
noncomputable def cellDiscreteCost {Nk : ℕ} (αx βx αv βv yHat vyHat γ h : ℝ)
    (yOld vx vy Ey : Fin Nk → ℝ) (B : ℝ) : ℝ :=
  let vyNew : Fin Nk → ℝ := fun i ↦ explicitVelY (vx i) (vy i) (Ey i) h B
  let yNew : Fin Nk → ℝ := fun i ↦ explicitPosY (yOld i) h (vyNew i)
  (h * αv / 2) * (cellAvg vyNew - vyHat) ^ 2 +
    (h * βv / 2) * cellAvg (fun i ↦ (vyNew i - cellAvg vy) ^ 2) +
    (h * αx / 2) * (cellAvg yNew - yHat) ^ 2 +
    (h * βx / 2) * cellAvg (fun i ↦ (yNew i - cellAvg yOld) ^ 2) +
    (h * γ / 2) * B ^ 2

lemma cellDiscreteCost_def {Nk : ℕ} (αx βx αv βv yHat vyHat γ h : ℝ)
    (yOld vx vy Ey : Fin Nk → ℝ) (B : ℝ) :
    cellDiscreteCost αx βx αv βv yHat vyHat γ h yOld vx vy Ey B =
      (h * αv / 2) * (cellAvg (fun i ↦ explicitVelY (vx i) (vy i) (Ey i) h B) - vyHat) ^ 2 +
        (h * βv / 2) * cellAvg (fun i ↦
          (explicitVelY (vx i) (vy i) (Ey i) h B - cellAvg vy) ^ 2) +
        (h * αx / 2) * (cellAvg (fun i ↦
          explicitPosY (yOld i) h (explicitVelY (vx i) (vy i) (Ey i) h B)) - yHat) ^ 2 +
        (h * βx / 2) * cellAvg (fun i ↦
          (explicitPosY (yOld i) h (explicitVelY (vx i) (vy i) (Ey i) h B) - cellAvg yOld) ^ 2) +
        (h * γ / 2) * B ^ 2 := by rfl

/-- Discrete robust cell cost functional `J_k^{N,h}(B_k)` under `statOperator μ`. -/
noncomputable def cellDiscreteCostFunctional {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {Nk : ℕ} (αx βx αv βv yHat vyHat γ h : ℝ) (yOld vx vy Ey : Fin Nk → Ωz → ℝ) (B : ℝ) : ℝ :=
  statOperator μ (fun z ↦ cellDiscreteCost αx βx αv βv yHat vyHat γ h
    (fun i ↦ yOld i z) (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z) B)

lemma cellDiscreteCostFunctional_def {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {Nk : ℕ} (αx βx αv βv yHat vyHat γ h : ℝ) (yOld vx vy Ey : Fin Nk → Ωz → ℝ) (B : ℝ) :
    cellDiscreteCostFunctional μ αx βx αv βv yHat vyHat γ h yOld vx vy Ey B =
      statOperator μ (fun z ↦ cellDiscreteCost αx βx αv βv yHat vyHat γ h
        (fun i ↦ yOld i z) (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z) B) := by rfl

/-- Rescaled discrete cell cost functional under `α_x → α_x / h`, `β_x → β_x / h`, `γ → γ * h`. -/
noncomputable def scaledCellCostFunctional {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {Nk : ℕ} (αx βx αv βv yHat vyHat γ h : ℝ) (yOld vx vy Ey : Fin Nk → Ωz → ℝ) (B : ℝ) : ℝ :=
  cellDiscreteCostFunctional μ (αx / h) (βx / h) αv βv yHat vyHat (γ * h) h yOld vx vy Ey B

lemma scaledCellCostFunctional_def {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {Nk : ℕ} (αx βx αv βv yHat vyHat γ h : ℝ) (yOld vx vy Ey : Fin Nk → Ωz → ℝ) (B : ℝ) :
    scaledCellCostFunctional μ αx βx αv βv yHat vyHat γ h yOld vx vy Ey B =
      cellDiscreteCostFunctional μ (αx / h) (βx / h) αv βv yHat vyHat (γ * h) h
        yOld vx vy Ey B := by rfl

/-- Velocity linear numerator `R_{v,k}^{N,n}(z)`. -/
noncomputable def cellRv {Nk : ℕ} (αv βv vyHat h : ℝ) (vx vy Ey : Fin Nk → ℝ) : ℝ :=
  αv * (cellAvg vy + h * cellAvg Ey - vyHat) * cellAvg vx +
    βv * cellAvg (fun i ↦ (vy i + h * Ey i - cellAvg vy) * vx i)

/-- Position linear numerator `R_{x,k}^{N,n}(z)`. -/
noncomputable def cellRx {Nk : ℕ} (αx βx yHat h : ℝ) (yOld vx vy Ey : Fin Nk → ℝ) : ℝ :=
  αx * (cellAvg yOld + h * (cellAvg vy + h * cellAvg Ey) - yHat) * cellAvg vx +
    βx * cellAvg (fun i ↦ (yOld i + h * (vy i + h * Ey i) - cellAvg yOld) * vx i)

/-- Velocity quadratic denominator term `S_{v,k}^{N,n}(z)`. -/
noncomputable def cellSv {Nk : ℕ} (αv βv h : ℝ) (vx : Fin Nk → ℝ) : ℝ :=
  h * (αv * (cellAvg vx) ^ 2 + βv * cellAvg (fun i ↦ vx i ^ 2))

/-- Position quadratic denominator term `S_{x,k}^{N,n}(z)`. -/
noncomputable def cellSx {Nk : ℕ} (αx βx h : ℝ) (vx : Fin Nk → ℝ) : ℝ :=
  h ^ 2 * (αx * (cellAvg vx) ^ 2 + βx * cellAvg (fun i ↦ vx i ^ 2))

lemma cellRv_def {Nk : ℕ} (αv βv vyHat h : ℝ) (vx vy Ey : Fin Nk → ℝ) :
    cellRv αv βv vyHat h vx vy Ey =
      αv * (cellAvg vy + h * cellAvg Ey - vyHat) * cellAvg vx +
        βv * cellAvg (fun i ↦ (vy i + h * Ey i - cellAvg vy) * vx i) := by rfl

lemma cellRx_def {Nk : ℕ} (αx βx yHat h : ℝ) (yOld vx vy Ey : Fin Nk → ℝ) :
    cellRx αx βx yHat h yOld vx vy Ey =
      αx * (cellAvg yOld + h * (cellAvg vy + h * cellAvg Ey) - yHat) * cellAvg vx +
        βx * cellAvg (fun i ↦ (yOld i + h * (vy i + h * Ey i) - cellAvg yOld) * vx i) := by rfl

lemma cellSv_def {Nk : ℕ} (αv βv h : ℝ) (vx : Fin Nk → ℝ) :
    cellSv αv βv h vx = h * (αv * (cellAvg vx) ^ 2 + βv * cellAvg (fun i ↦ vx i ^ 2)) := by rfl

lemma cellSx_def {Nk : ℕ} (αx βx h : ℝ) (vx : Fin Nk → ℝ) :
    cellSx αx βx h vx = h ^ 2 * (αx * (cellAvg vx) ^ 2 + βx * cellAvg (fun i ↦ vx i ^ 2)) := by
  rfl

lemma cellSv_nonneg {Nk : ℕ} {αv βv h : ℝ} (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hh : 0 ≤ h)
    (vx : Fin Nk → ℝ) : 0 ≤ cellSv αv βv h vx := by
  rw [cellSv_def]
  exact mul_nonneg hh (add_nonneg (mul_nonneg hαv (sq_nonneg _))
    (mul_nonneg hβv (cellAvg_nonneg fun _ ↦ sq_nonneg _)))

lemma cellSx_nonneg {Nk : ℕ} {αx βx : ℝ} (hαx : 0 ≤ αx) (hβx : 0 ≤ βx) (h : ℝ)
    (vx : Fin Nk → ℝ) : 0 ≤ cellSx αx βx h vx := by
  rw [cellSx_def]
  exact mul_nonneg (sq_nonneg h) (add_nonneg (mul_nonneg hαx (sq_nonneg _))
    (mul_nonneg hβx (cellAvg_nonneg fun _ ↦ sq_nonneg _)))

/-- Control-independent constant term in the rescaled cell cost functional (`h ≠ 0`). -/
noncomputable def cellConstTerm {Nk : ℕ} (αx βx αv βv yHat vyHat h : ℝ)
    (yOld vy Ey : Fin Nk → ℝ) : ℝ :=
  (h * αv / 2) * (cellAvg vy + h * cellAvg Ey - vyHat) ^ 2 +
    (h * βv / 2) * cellAvg (fun i ↦ (vy i + h * Ey i - cellAvg vy) ^ 2) +
    (αx / 2) * (cellAvg yOld + h * (cellAvg vy + h * cellAvg Ey) - yHat) ^ 2 +
    (βx / 2) * cellAvg (fun i ↦ (yOld i + h * (vy i + h * Ey i) - cellAvg yOld) ^ 2)

lemma cellConstTerm_def {Nk : ℕ} (αx βx αv βv yHat vyHat h : ℝ)
    (yOld vy Ey : Fin Nk → ℝ) :
    cellConstTerm αx βx αv βv yHat vyHat h yOld vy Ey =
      (h * αv / 2) * (cellAvg vy + h * cellAvg Ey - vyHat) ^ 2 +
        (h * βv / 2) * cellAvg (fun i ↦ (vy i + h * Ey i - cellAvg vy) ^ 2) +
        (αx / 2) * (cellAvg yOld + h * (cellAvg vy + h * cellAvg Ey) - yHat) ^ 2 +
        (βx / 2) * cellAvg (fun i ↦ (yOld i + h * (vy i + h * Ey i) - cellAvg yOld) ^ 2) := by rfl

/-- Exact quadratic expansion of `cellDiscreteCost` under `(α_x, β_x, γ) ↦
(α_x / h, β_x / h, γ * h)` when `h ≠ 0`. -/
theorem scaled_cell_cost_eq_quad {Nk : ℕ} (αx βx αv βv yHat vyHat γ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (yOld vx vy Ey : Fin Nk → ℝ) (B : ℝ) :
    cellDiscreteCost (αx / h) (βx / h) αv βv yHat vyHat (γ * h) h yOld vx vy Ey B =
      ((h ^ 2 / 2) * (γ + cellSx αx βx h vx + cellSv αv βv h vx) * B ^ 2 -
          h ^ 2 * (cellRx αx βx yHat h yOld vx vy Ey + cellRv αv βv vyHat h vx vy Ey) * B) +
        cellConstTerm αx βx αv βv yHat vyHat h yOld vy Ey := by
  have hvy_avg : cellAvg (fun i ↦ explicitVelY (vx i) (vy i) (Ey i) h B) =
      (cellAvg vy + h * cellAvg Ey) - (h * B) * cellAvg vx := by
    have hfun : (fun i ↦ explicitVelY (vx i) (vy i) (Ey i) h B) =
        fun i ↦ (vy i + h * Ey i) - (h * B) * vx i := by
      funext i; rw [explicitVelY_def]; ring
    rw [hfun, cellAvg_sub, cellAvg_add_fun, cellAvg_const_mul, cellAvg_const_mul]
  have hy_avg : cellAvg (fun i ↦
      explicitPosY (yOld i) h (explicitVelY (vx i) (vy i) (Ey i) h B)) =
      (cellAvg yOld + h * (cellAvg vy + h * cellAvg Ey)) - (h ^ 2 * B) * cellAvg vx := by
    have hfun : (fun i ↦ explicitPosY (yOld i) h (explicitVelY (vx i) (vy i) (Ey i) h B)) =
        fun i ↦ (yOld i + h * (vy i + h * Ey i)) - (h ^ 2 * B) * vx i := by
      funext i; rw [explicitPosY_def, explicitVelY_def]; ring
    rw [hfun, cellAvg_sub, cellAvg_add_fun, cellAvg_const_mul, cellAvg_add_fun, cellAvg_const_mul,
      cellAvg_const_mul]
  have hvy_var : cellAvg (fun i ↦ (explicitVelY (vx i) (vy i) (Ey i) h B - cellAvg vy) ^ 2) =
      cellAvg (fun i ↦ (vy i + h * Ey i - cellAvg vy) ^ 2) -
        (2 * h * B) * cellAvg (fun i ↦ (vy i + h * Ey i - cellAvg vy) * vx i) +
        (h ^ 2 * B ^ 2) * cellAvg (fun i ↦ vx i ^ 2) := by
    have hfun : (fun i ↦ (explicitVelY (vx i) (vy i) (Ey i) h B - cellAvg vy) ^ 2) =
        fun i ↦ ((vy i + h * Ey i - cellAvg vy) ^ 2 -
          (2 * h * B) * ((vy i + h * Ey i - cellAvg vy) * vx i)) +
          (h ^ 2 * B ^ 2) * vx i ^ 2 := by
      funext i; rw [explicitVelY_def]; ring
    rw [hfun, cellAvg_add_fun, cellAvg_sub, cellAvg_const_mul, cellAvg_const_mul]
  have hy_var : cellAvg (fun i ↦ (explicitPosY (yOld i) h
      (explicitVelY (vx i) (vy i) (Ey i) h B) - cellAvg yOld) ^ 2) =
      cellAvg (fun i ↦ (yOld i + h * (vy i + h * Ey i) - cellAvg yOld) ^ 2) -
        (2 * h ^ 2 * B) * cellAvg (fun i ↦ (yOld i + h * (vy i + h * Ey i) - cellAvg yOld) *
          vx i) +
        (h ^ 4 * B ^ 2) * cellAvg (fun i ↦ vx i ^ 2) := by
    have hfun : (fun i ↦ (explicitPosY (yOld i) h
        (explicitVelY (vx i) (vy i) (Ey i) h B) - cellAvg yOld) ^ 2) =
        fun i ↦ ((yOld i + h * (vy i + h * Ey i) - cellAvg yOld) ^ 2 -
          (2 * h ^ 2 * B) * ((yOld i + h * (vy i + h * Ey i) - cellAvg yOld) * vx i)) +
          (h ^ 4 * B ^ 2) * vx i ^ 2 := by
      funext i; rw [explicitPosY_def, explicitVelY_def]; ring
    rw [hfun, cellAvg_add_fun, cellAvg_sub, cellAvg_const_mul, cellAvg_const_mul]
  rw [cellDiscreteCost_def, hvy_avg, hy_avg, hvy_var, hy_var, cellSx_def, cellSv_def,
    cellRx_def, cellRv_def, cellConstTerm_def]
  field_simp [hh]
  ring

end CellAverageAndCost

/-! ### 2. Cell-wise feedback control and continuous-time limit -/

section Method1CellControl

/-- Cell denominator `γ + P[S_{x,k}^{N,n} + S_{v,k}^{N,n}]`. -/
noncomputable def cellDenominator {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {Nk : ℕ} (γ αx βx αv βv h : ℝ) (vx : Fin Nk → Ωz → ℝ) : ℝ :=
  γ + statOperator μ (fun z ↦
    cellSx αx βx h (fun i ↦ vx i z) + cellSv αv βv h (fun i ↦ vx i z))

lemma cellDenominator_def {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {Nk : ℕ} (γ αx βx αv βv h : ℝ) (vx : Fin Nk → Ωz → ℝ) :
    cellDenominator μ γ αx βx αv βv h vx =
      γ + statOperator μ (fun z ↦
        cellSx αx βx h (fun i ↦ vx i z) + cellSv αv βv h (fun i ↦ vx i z)) := by rfl

/-- Strict positivity of `cellDenominator` for `0 < γ` and nonnegative weights/timestep. -/
theorem cellDenominator_pos {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {Nk : ℕ} {γ αx βx αv βv h : ℝ} (hγ : 0 < γ) (hαx : 0 ≤ αx) (hβx : 0 ≤ βx)
    (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hh : 0 ≤ h) (vx : Fin Nk → Ωz → ℝ) :
    0 < cellDenominator μ γ αx βx αv βv h vx := by
  rw [cellDenominator_def]
  have hS : 0 ≤ statOperator μ
      (fun z ↦ cellSx αx βx h (fun i ↦ vx i z) + cellSv αv βv h (fun i ↦ vx i z)) :=
    statOperator_nonneg μ fun z ↦
      add_nonneg (cellSx_nonneg hαx hβx h _) (cellSv_nonneg hαv hβv hh _)
  linarith

/-- Closed-form cell-wise feedback control `B_k` projected onto `[-M, M]`. -/
noncomputable def cellFeedbackControl {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {Nk : ℕ} (M : ℝ) (hM : 0 ≤ M) (γ αx βx αv βv yHat vyHat h : ℝ)
    (yOld vx vy Ey : Fin Nk → Ωz → ℝ) : ℝ :=
  let num := statOperator μ (fun z ↦
    cellRx αx βx yHat h (fun i ↦ yOld i z) (fun i ↦ vx i z)
        (fun i ↦ vy i z) (fun i ↦ Ey i z) +
      cellRv αv βv vyHat h (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z))
  let den := cellDenominator μ γ αx βx αv βv h vx
  (Set.projIcc (-M) M (by linarith) (num / den) : ℝ)

lemma cellFeedbackControl_def {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {Nk : ℕ} (M : ℝ) (hM : 0 ≤ M) (γ αx βx αv βv yHat vyHat h : ℝ)
    (yOld vx vy Ey : Fin Nk → Ωz → ℝ) :
    cellFeedbackControl μ M hM γ αx βx αv βv yHat vyHat h yOld vx vy Ey =
      (Set.projIcc (-M) M (by linarith)
        (statOperator μ (fun z ↦
          cellRx αx βx yHat h (fun i ↦ yOld i z) (fun i ↦ vx i z)
              (fun i ↦ vy i z) (fun i ↦ Ey i z) +
            cellRv αv βv vyHat h (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z)) /
          cellDenominator μ γ αx βx αv βv h vx) : ℝ) := by rfl

/-- Admissibility of `cellFeedbackControl` in `[-M, M]`. -/
theorem cellFeedbackControl_mem_Icc {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {Nk : ℕ} (M : ℝ) (hM : 0 ≤ M) (γ αx βx αv βv yHat vyHat h : ℝ)
    (yOld vx vy Ey : Fin Nk → Ωz → ℝ) :
    cellFeedbackControl μ M hM γ αx βx αv βv yHat vyHat h yOld vx vy Ey ∈ Icc (-M) M :=
  (Set.projIcc (-M) M (by linarith) _).property

/-- Exact bridge between `cellFeedbackControl` and `Dynamics.quadControlMinimizer`. -/
theorem cellFeedbackControl_eq_quadControlMinimizer {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) {Nk : ℕ} (M : ℝ) (hM : 0 ≤ M) (γ αx βx αv βv yHat vyHat : ℝ)
    {h : ℝ} (hh : h ≠ 0) (yOld vx vy Ey : Fin Nk → Ωz → ℝ) :
    cellFeedbackControl μ M hM γ αx βx αv βv yHat vyHat h yOld vx vy Ey =
      Dynamics.quadControlMinimizer (l := -M) (u := M) (by linarith)
        ((h ^ 2 / 2) * cellDenominator μ γ αx βx αv βv h vx)
        (h ^ 2 * statOperator μ (fun z ↦
          cellRx αx βx yHat h (fun i ↦ yOld i z) (fun i ↦ vx i z)
              (fun i ↦ vy i z) (fun i ↦ Ey i z) +
            cellRv αv βv vyHat h (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z))) := by
  rw [cellFeedbackControl_def, Dynamics.quadControlMinimizer_apply]
  congr 2
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  field_simp [hh2]

private lemma integrable_cellAvg_fun {Ωz : Type*} [MeasurableSpace Ωz] {μ : Measure Ωz} {Nk : ℕ}
    {q : Fin Nk → Ωz → ℝ} (hq : ∀ i, Integrable (q i) μ) :
    Integrable (fun z ↦ cellAvg (fun i ↦ q i z)) μ :=
  memLp_one_iff_integrable.mp (memLp_cellAvg fun i ↦ memLp_one_iff_integrable.mpr (hq i))

private lemma integrable_cellSx_add_Sv {Ωz : Type*} [MeasurableSpace Ωz] {μ : Measure Ωz}
    {Nk : ℕ} (αx βx αv βv h : ℝ) {vx : Fin Nk → Ωz → ℝ} (hvx : ∀ i, MemLp (vx i) 2 μ) :
    Integrable (fun z ↦
      cellSx αx βx h (fun i ↦ vx i z) + cellSv αv βv h (fun i ↦ vx i z)) μ := by
  have havg_sq : Integrable (fun z ↦ (cellAvg (fun i ↦ vx i z)) ^ 2) μ :=
    (memLp_cellAvg hvx).integrable_sq
  have hsq_avg : Integrable (fun z ↦ cellAvg (fun i ↦ vx i z ^ 2)) μ :=
    integrable_cellAvg_fun fun i ↦ (hvx i).integrable_sq
  refine ((havg_sq.const_mul (h ^ 2 * αx + h * αv)).add
      (hsq_avg.const_mul (h ^ 2 * βx + h * βv))).congr (ae_of_all _ fun z ↦ ?_)
  simp only [Pi.add_apply, cellSx_def, cellSv_def]
  ring

private lemma integrable_cellRx_add_Rv {Ωz : Type*} [MeasurableSpace Ωz] {μ : Measure Ωz}
    [IsFiniteMeasure μ] {Nk : ℕ} (αx βx αv βv yHat vyHat h : ℝ)
    {yOld vx vy Ey : Fin Nk → Ωz → ℝ}
    (hyOld : ∀ i, MemLp (yOld i) 2 μ) (hvx : ∀ i, MemLp (vx i) 2 μ)
    (hvy : ∀ i, MemLp (vy i) 2 μ) (hEy : ∀ i, MemLp (Ey i) 2 μ) :
    Integrable (fun z ↦
      cellRx αx βx yHat h (fun i ↦ yOld i z) (fun i ↦ vx i z)
          (fun i ↦ vy i z) (fun i ↦ Ey i z) +
        cellRv αv βv vyHat h (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z)) μ := by
  have hyBar := memLp_cellAvg hyOld
  have hvxBar := memLp_cellAvg hvx
  have hvyBar := memLp_cellAvg hvy
  have hEyBar := memLp_cellAvg hEy
  have hvBarStep : MemLp (fun z ↦ cellAvg (fun i ↦ vy i z) + h * cellAvg (fun i ↦ Ey i z)) 2 μ :=
    hvyBar.add (hEyBar.const_mul h)
  have hyBarStep : MemLp (fun z ↦
      cellAvg (fun i ↦ yOld i z) +
        h * (cellAvg (fun i ↦ vy i z) + h * cellAvg (fun i ↦ Ey i z))) 2 μ :=
    hyBar.add (hvBarStep.const_mul h)
  have hRx1 : Integrable (fun z ↦
      αx * (cellAvg (fun i ↦ yOld i z) +
        h * (cellAvg (fun i ↦ vy i z) + h * cellAvg (fun i ↦ Ey i z)) - yHat) *
        cellAvg (fun i ↦ vx i z)) μ := by
    refine (((hyBarStep.sub (memLp_const yHat)).const_mul αx).integrable_mul hvxBar).congr
      (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.mul_apply, Pi.sub_apply, mul_assoc]
  have hRx2 : Integrable (fun z ↦
      βx * cellAvg (fun i ↦
        (yOld i z + h * (vy i z + h * Ey i z) - cellAvg (fun j ↦ yOld j z)) * vx i z)) μ := by
    refine (integrable_cellAvg_fun fun i ↦ ?_).const_mul βx
    have hvStep := (hvy i).add ((hEy i).const_mul h)
    have hyStep := (hyOld i).add (hvStep.const_mul h)
    exact ((hyStep.sub hyBar).integrable_mul (hvx i)).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply])
  have hRv1 : Integrable (fun z ↦
      αv * (cellAvg (fun i ↦ vy i z) + h * cellAvg (fun i ↦ Ey i z) - vyHat) *
        cellAvg (fun i ↦ vx i z)) μ := by
    refine (((hvBarStep.sub (memLp_const vyHat)).const_mul αv).integrable_mul hvxBar).congr
      (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.mul_apply, Pi.sub_apply, mul_assoc]
  have hRv2 : Integrable (fun z ↦
      βv * cellAvg (fun i ↦
        (vy i z + h * Ey i z - cellAvg (fun j ↦ vy j z)) * vx i z)) μ := by
    refine (integrable_cellAvg_fun fun i ↦ ?_).const_mul βv
    have hvStep := (hvy i).add ((hEy i).const_mul h)
    exact ((hvStep.sub hvyBar).integrable_mul (hvx i)).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply])
  refine ((hRx1.add hRx2).add (hRv1.add hRv2)).congr (ae_of_all _ fun z ↦ ?_)
  simp only [Pi.add_apply, cellRx_def, cellRv_def]

private lemma integrable_cellConstTerm {Ωz : Type*} [MeasurableSpace Ωz] {μ : Measure Ωz}
    [IsFiniteMeasure μ] {Nk : ℕ} (αx βx αv βv yHat vyHat h : ℝ)
    {yOld vy Ey : Fin Nk → Ωz → ℝ}
    (hyOld : ∀ i, MemLp (yOld i) 2 μ) (hvy : ∀ i, MemLp (vy i) 2 μ)
    (hEy : ∀ i, MemLp (Ey i) 2 μ) :
    Integrable (fun z ↦
      cellConstTerm αx βx αv βv yHat vyHat h
        (fun i ↦ yOld i z) (fun i ↦ vy i z) (fun i ↦ Ey i z)) μ := by
  have hyBar := memLp_cellAvg hyOld
  have hvyBar := memLp_cellAvg hvy
  have hEyBar := memLp_cellAvg hEy
  have hvBarStep : MemLp (fun z ↦ cellAvg (fun i ↦ vy i z) + h * cellAvg (fun i ↦ Ey i z)) 2 μ :=
    hvyBar.add (hEyBar.const_mul h)
  have hyBarStep : MemLp (fun z ↦
      cellAvg (fun i ↦ yOld i z) +
        h * (cellAvg (fun i ↦ vy i z) + h * cellAvg (fun i ↦ Ey i z))) 2 μ :=
    hyBar.add (hvBarStep.const_mul h)
  have h1 : Integrable (fun z ↦
      (h * αv / 2) * (cellAvg (fun i ↦ vy i z) + h * cellAvg (fun i ↦ Ey i z) - vyHat) ^ 2) μ :=
    (hvBarStep.sub (memLp_const vyHat)).integrable_sq.const_mul (h * αv / 2)
  have h2 : Integrable (fun z ↦
      (h * βv / 2) * cellAvg (fun i ↦
        (vy i z + h * Ey i z - cellAvg (fun j ↦ vy j z)) ^ 2)) μ := by
    refine (integrable_cellAvg_fun fun i ↦ ?_).const_mul (h * βv / 2)
    exact ((((hvy i).add ((hEy i).const_mul h)).sub hvyBar).integrable_sq).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply, Pi.add_apply])
  have h3 : Integrable (fun z ↦
      (αx / 2) * (cellAvg (fun i ↦ yOld i z) +
        h * (cellAvg (fun i ↦ vy i z) + h * cellAvg (fun i ↦ Ey i z)) - yHat) ^ 2) μ :=
    ((hyBarStep.sub (memLp_const yHat)).integrable_sq.const_mul (αx / 2)).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply])
  have h4 : Integrable (fun z ↦
      (βx / 2) * cellAvg (fun i ↦
        (yOld i z + h * (vy i z + h * Ey i z) - cellAvg (fun j ↦ yOld j z)) ^ 2)) μ := by
    refine (integrable_cellAvg_fun fun i ↦ ?_).const_mul (βx / 2)
    have hvStep := (hvy i).add ((hEy i).const_mul h)
    exact ((((hyOld i).add (hvStep.const_mul h)).sub hyBar).integrable_sq).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply, Pi.add_apply])
  refine (h1.add (h2.add (h3.add h4))).congr (ae_of_all _ fun z ↦ ?_)
  simp only [Pi.add_apply, cellConstTerm_def, add_assoc]

/-- Exact reduction of `scaledCellCostFunctional` to `Dynamics.quadControlObjective` for `L²(μ)`
random cell trajectories when `μ` is a probability measure and `h ≠ 0`. -/
theorem scaledCellCostFunctional_eq_quadControlObjective {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) [IsProbabilityMeasure μ] {Nk : ℕ}
    (αx βx αv βv yHat vyHat γ : ℝ) {h : ℝ} (hh : h ≠ 0)
    {yOld vx vy Ey : Fin Nk → Ωz → ℝ}
    (hyOld : ∀ i, MemLp (yOld i) 2 μ) (hvx : ∀ i, MemLp (vx i) 2 μ)
    (hvy : ∀ i, MemLp (vy i) 2 μ) (hEy : ∀ i, MemLp (Ey i) 2 μ)
    (B : ℝ) :
    scaledCellCostFunctional μ αx βx αv βv yHat vyHat γ h yOld vx vy Ey B =
      Dynamics.quadControlObjective
        ((h ^ 2 / 2) * cellDenominator μ γ αx βx αv βv h vx)
        (h ^ 2 * statOperator μ (fun z ↦
          cellRx αx βx yHat h (fun i ↦ yOld i z) (fun i ↦ vx i z)
              (fun i ↦ vy i z) (fun i ↦ Ey i z) +
            cellRv αv βv vyHat h (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z)))
        (statOperator μ (fun z ↦
          cellConstTerm αx βx αv βv yHat vyHat h
            (fun i ↦ yOld i z) (fun i ↦ vy i z) (fun i ↦ Ey i z)))
        B := by
  let S_f : Ωz → ℝ := fun z ↦
    cellSx αx βx h (fun i ↦ vx i z) + cellSv αv βv h (fun i ↦ vx i z)
  let R_f : Ωz → ℝ := fun z ↦
    cellRx αx βx yHat h (fun i ↦ yOld i z) (fun i ↦ vx i z)
        (fun i ↦ vy i z) (fun i ↦ Ey i z) +
      cellRv αv βv vyHat h (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z)
  let C_f : Ωz → ℝ := fun z ↦
    cellConstTerm αx βx αv βv yHat vyHat h
      (fun i ↦ yOld i z) (fun i ↦ vy i z) (fun i ↦ Ey i z)
  have hS : Integrable S_f μ := integrable_cellSx_add_Sv αx βx αv βv h hvx
  have hR : Integrable R_f μ := integrable_cellRx_add_Rv αx βx αv βv yHat vyHat h hyOld hvx hvy hEy
  have hC : Integrable C_f μ := integrable_cellConstTerm αx βx αv βv yHat vyHat h hyOld hvy hEy
  have heq : (fun z ↦ cellDiscreteCost (αx / h) (βx / h) αv βv yHat vyHat (γ * h) h
      (fun i ↦ yOld i z) (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z) B) =
      fun z ↦ ((h ^ 2 / 2 * B ^ 2) * γ + (h ^ 2 / 2 * B ^ 2) * S_f z -
        (h ^ 2 * B) * R_f z) + C_f z := by
    funext z
    rw [scaled_cell_cost_eq_quad αx βx αv βv yHat vyHat γ hh]
    dsimp only [S_f, R_f, C_f]; ring
  have h_add : Integrable (fun z ↦ (h ^ 2 / 2 * B ^ 2) * γ +
      (h ^ 2 / 2 * B ^ 2) * S_f z) μ := (integrable_const _).add (hS.const_mul _)
  have h_sub : Integrable (fun z ↦ ((h ^ 2 / 2 * B ^ 2) * γ +
      (h ^ 2 / 2 * B ^ 2) * S_f z) - (h ^ 2 * B) * R_f z) μ := h_add.sub (hR.const_mul _)
  rw [scaledCellCostFunctional_def, cellDiscreteCostFunctional_def, statOperator_def, heq,
    integral_add h_sub hC, integral_sub h_add (hR.const_mul _),
    integral_add (integrable_const _) (hS.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    cellDenominator_def, ← statOperator_def, ← statOperator_def, ← statOperator_def,
    Dynamics.quadControlObjective_apply]
  dsimp only [S_f, R_f, C_f]; ring

/-- **Global optimality and uniqueness of cell-wise feedback control**: for `0 < γ`, `0 < h`,
`0 ≤ M`, `αx, βx, αv, βv ≥ 0`, any probability measure `μ`, and `L²(μ)` random cell trajectories,
the unique global minimizer of `scaledCellCostFunctional` on `[-M, M]` is `cellFeedbackControl`. -/
theorem isMinOn_scaledCellCostFunctional_iff {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) [IsProbabilityMeasure μ] {Nk : ℕ}
    {M γ αx βx αv βv yHat vyHat h : ℝ} (hM : 0 ≤ M) (hγ : 0 < γ)
    (hαx : 0 ≤ αx) (hβx : 0 ≤ βx) (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hh : 0 < h)
    {yOld vx vy Ey : Fin Nk → Ωz → ℝ}
    (hyOld : ∀ i, MemLp (yOld i) 2 μ) (hvx : ∀ i, MemLp (vx i) 2 μ)
    (hvy : ∀ i, MemLp (vy i) 2 μ) (hEy : ∀ i, MemLp (Ey i) 2 μ)
    {B : ℝ} (hB_adm : B ∈ Icc (-M) M) :
    IsMinOn (scaledCellCostFunctional μ αx βx αv βv yHat vyHat γ h yOld vx vy Ey) (Icc (-M) M) B ↔
      B = cellFeedbackControl μ M hM γ αx βx αv βv yHat vyHat h yOld vx vy Ey := by
  have hfun : scaledCellCostFunctional μ αx βx αv βv yHat vyHat γ h yOld vx vy Ey =
      Dynamics.quadControlObjective
        ((h ^ 2 / 2) * cellDenominator μ γ αx βx αv βv h vx)
        (h ^ 2 * statOperator μ (fun z ↦
          cellRx αx βx yHat h (fun i ↦ yOld i z) (fun i ↦ vx i z)
              (fun i ↦ vy i z) (fun i ↦ Ey i z) +
            cellRv αv βv vyHat h (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z)))
        (statOperator μ (fun z ↦
          cellConstTerm αx βx αv βv yHat vyHat h
            (fun i ↦ yOld i z) (fun i ↦ vy i z) (fun i ↦ Ey i z))) :=
    funext fun w ↦ scaledCellCostFunctional_eq_quadControlObjective μ αx βx αv βv yHat vyHat γ
      hh.ne' hyOld hvx hvy hEy w
  have hpos : 0 < (h ^ 2 / 2) * cellDenominator μ γ αx βx αv βv h vx :=
    mul_pos (div_pos (pow_pos hh 2) zero_lt_two)
      (cellDenominator_pos μ hγ hαx hβx hαv hβv hh.le vx)
  rw [hfun, cellFeedbackControl_eq_quadControlMinimizer μ M hM γ αx βx αv βv yHat vyHat hh.ne'
    yOld vx vy Ey]
  exact Dynamics.isMinOn_quadControlObjective_iff (l := -M) (u := M) (by linarith) hpos hB_adm

/-- **Multi-cell sum optimality**: minimizing `∑ k, scaledCellCostFunctional ... (B k)` over
`[-M, M]^{N_c}` characterizes the vector of cell-wise controls `fun k ↦ cellFeedbackControl ...`. -/
theorem isMinOn_sum_scaledCellCostFunctional_iff {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) [IsProbabilityMeasure μ] {Nc : ℕ} {Nk : Fin Nc → ℕ}
    {M γ αx βx αv βv h : ℝ} (hM : 0 ≤ M) (hγ : 0 < γ)
    (hαx : 0 ≤ αx) (hβx : 0 ≤ βx) (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hh : 0 < h)
    (yHat vyHat : Fin Nc → ℝ)
    {yOld vx vy Ey : (k : Fin Nc) → Fin (Nk k) → Ωz → ℝ}
    (hyOld : ∀ k i, MemLp (yOld k i) 2 μ) (hvx : ∀ k i, MemLp (vx k i) 2 μ)
    (hvy : ∀ k i, MemLp (vy k i) 2 μ) (hEy : ∀ k i, MemLp (Ey k i) 2 μ)
    {B : Fin Nc → ℝ} (hB_adm : B ∈ {w : Fin Nc → ℝ | ∀ k, w k ∈ Icc (-M) M}) :
    IsMinOn (fun w : Fin Nc → ℝ ↦ ∑ k : Fin Nc,
        scaledCellCostFunctional μ αx βx αv βv (yHat k) (vyHat k) γ h
          (yOld k) (vx k) (vy k) (Ey k) (w k))
        {w : Fin Nc → ℝ | ∀ k, w k ∈ Icc (-M) M} B ↔
      B = fun k ↦ cellFeedbackControl μ M hM γ αx βx αv βv (yHat k) (vyHat k) h
        (yOld k) (vx k) (vy k) (Ey k) := by
  let BStar : Fin Nc → ℝ := fun k ↦ cellFeedbackControl μ M hM γ αx βx αv βv (yHat k) (vyHat k) h
    (yOld k) (vx k) (vy k) (Ey k)
  have hStar_min : ∀ k : Fin Nc, IsMinOn
      (scaledCellCostFunctional μ αx βx αv βv (yHat k) (vyHat k) γ h
        (yOld k) (vx k) (vy k) (Ey k)) (Icc (-M) M) (BStar k) :=
    fun k ↦ (isMinOn_scaledCellCostFunctional_iff μ hM hγ hαx hβx hαv hβv hh
      (hyOld k) (hvx k) (hvy k) (hEy k)
      (cellFeedbackControl_mem_Icc μ M hM γ αx βx αv βv (yHat k) (vyHat k) h
        (yOld k) (vx k) (vy k) (Ey k))).mpr rfl
  constructor
  · intro hmin
    have hsum_le : (∑ k : Fin Nc,
        scaledCellCostFunctional μ αx βx αv βv (yHat k) (vyHat k) γ h
          (yOld k) (vx k) (vy k) (Ey k) (B k)) ≤
        ∑ k : Fin Nc, scaledCellCostFunctional μ αx βx αv βv (yHat k) (vyHat k) γ h
          (yOld k) (vx k) (vy k) (Ey k) (BStar k) :=
      isMinOn_iff.mp hmin BStar fun k ↦ cellFeedbackControl_mem_Icc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hterm_ge : ∀ k : Fin Nc,
        scaledCellCostFunctional μ αx βx αv βv (yHat k) (vyHat k) γ h
          (yOld k) (vx k) (vy k) (Ey k) (BStar k) ≤
        scaledCellCostFunctional μ αx βx αv βv (yHat k) (vyHat k) γ h
          (yOld k) (vx k) (vy k) (Ey k) (B k) :=
      fun k ↦ isMinOn_iff.mp (hStar_min k) (B k) (hB_adm k)
    have hterm_eq : ∀ k ∈ (Finset.univ : Finset (Fin Nc)),
        scaledCellCostFunctional μ αx βx αv βv (yHat k) (vyHat k) γ h
          (yOld k) (vx k) (vy k) (Ey k) (BStar k) =
        scaledCellCostFunctional μ αx βx αv βv (yHat k) (vyHat k) γ h
          (yOld k) (vx k) (vy k) (Ey k) (B k) :=
      (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hterm_ge k).mp
        (le_antisymm (Finset.sum_le_sum fun k _ ↦ hterm_ge k) hsum_le)
    funext k
    have hk_min : IsMinOn
        (scaledCellCostFunctional μ αx βx αv βv (yHat k) (vyHat k) γ h
          (yOld k) (vx k) (vy k) (Ey k)) (Icc (-M) M) (B k) := by
      rw [isMinOn_iff]
      intro v hv
      rw [← hterm_eq k (Finset.mem_univ k)]
      exact isMinOn_iff.mp (hStar_min k) v hv
    exact (isMinOn_scaledCellCostFunctional_iff μ hM hγ hαx hβx hαv hβv hh
      (hyOld k) (hvx k) (hvy k) (hEy k) (hB_adm k)).mp hk_min
  · rintro rfl
    rw [isMinOn_iff]
    intro w hw
    exact Finset.sum_le_sum fun k _ ↦ isMinOn_iff.mp (hStar_min k) (w k) (hw k)

/-- Derivative of `scaledCellCostFunctional` with respect to the scalar cell control `B`. -/
theorem hasDerivAt_scaledCellCostFunctional {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) [IsProbabilityMeasure μ] {Nk : ℕ} (αx βx αv βv yHat vyHat γ : ℝ)
    {h : ℝ} (hh : h ≠ 0) {yOld vx vy Ey : Fin Nk → Ωz → ℝ}
    (hyOld : ∀ i, MemLp (yOld i) 2 μ) (hvx : ∀ i, MemLp (vx i) 2 μ)
    (hvy : ∀ i, MemLp (vy i) 2 μ) (hEy : ∀ i, MemLp (Ey i) 2 μ)
    (B : ℝ) :
    HasDerivAt (scaledCellCostFunctional μ αx βx αv βv yHat vyHat γ h yOld vx vy Ey)
      (h ^ 2 * (cellDenominator μ γ αx βx αv βv h vx * B -
        statOperator μ (fun z ↦
          cellRx αx βx yHat h (fun i ↦ yOld i z) (fun i ↦ vx i z)
              (fun i ↦ vy i z) (fun i ↦ Ey i z) +
            cellRv αv βv vyHat h (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z)))) B := by
  let qB := (h ^ 2 / 2) * cellDenominator μ γ αx βx αv βv h vx
  let qA := h ^ 2 * statOperator μ (fun z ↦
    cellRx αx βx yHat h (fun i ↦ yOld i z) (fun i ↦ vx i z)
        (fun i ↦ vy i z) (fun i ↦ Ey i z) +
      cellRv αv βv vyHat h (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z))
  let qC := statOperator μ (fun z ↦
    cellConstTerm αx βx αv βv yHat vyHat h
      (fun i ↦ yOld i z) (fun i ↦ vy i z) (fun i ↦ Ey i z))
  have hfun : scaledCellCostFunctional μ αx βx αv βv yHat vyHat γ h yOld vx vy Ey =
      Dynamics.quadControlObjective qB qA qC :=
    funext fun w ↦ scaledCellCostFunctional_eq_quadControlObjective μ αx βx αv βv yHat vyHat γ
      hh hyOld hvx hvy hEy w
  rw [hfun]
  convert Dynamics.hasDerivAt_quadControlObjective qB qA qC B using 1
  simp only [qB, qA]; ring

/-- Augmented-Lagrangian KKT system for cell-wise feedback control. -/
def IsCellControlKKT {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {Nk : ℕ} (M γ αx βx αv βv yHat vyHat h : ℝ)
    (yOld vx vy Ey : Fin Nk → Ωz → ℝ) (B : ℝ) : Prop :=
  B ∈ Icc (-M) M ∧ ∃ lam : ℝ, 0 ≤ lam ∧
    let d := h ^ 2 * (cellDenominator μ γ αx βx αv βv h vx * B -
      statOperator μ (fun z ↦
        cellRx αx βx yHat h (fun i ↦ yOld i z) (fun i ↦ vx i z)
            (fun i ↦ vy i z) (fun i ↦ Ey i z) +
          cellRv αv βv vyHat h (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z)))
    ((B = -M ∧ d - lam = 0) ∨ (B ∈ Ioo (-M) M ∧ lam = 0 ∧ d = 0) ∨
      (B = M ∧ d + lam = 0))

lemma isCellControlKKT_def {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {Nk : ℕ} (M γ αx βx αv βv yHat vyHat h : ℝ)
    (yOld vx vy Ey : Fin Nk → Ωz → ℝ) (B : ℝ) :
    IsCellControlKKT μ M γ αx βx αv βv yHat vyHat h yOld vx vy Ey B =
      (B ∈ Icc (-M) M ∧ ∃ lam : ℝ, 0 ≤ lam ∧
        let d := h ^ 2 * (cellDenominator μ γ αx βx αv βv h vx * B -
          statOperator μ (fun z ↦
            cellRx αx βx yHat h (fun i ↦ yOld i z) (fun i ↦ vx i z)
                (fun i ↦ vy i z) (fun i ↦ Ey i z) +
              cellRv αv βv vyHat h (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z)))
        ((B = -M ∧ d - lam = 0) ∨ (B ∈ Ioo (-M) M ∧ lam = 0 ∧ d = 0) ∨
          (B = M ∧ d + lam = 0))) := by rfl

/-- Unique characterization of cell-wise KKT points by `cellFeedbackControl`. -/
theorem isCellControlKKT_iff {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {Nk : ℕ} {M γ αx βx αv βv yHat vyHat h : ℝ} (hM : 0 < M) (hγ : 0 < γ)
    (hαx : 0 ≤ αx) (hβx : 0 ≤ βx) (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hh : 0 < h)
    (yOld vx vy Ey : Fin Nk → Ωz → ℝ) (B : ℝ) :
    IsCellControlKKT μ M γ αx βx αv βv yHat vyHat h yOld vx vy Ey B ↔
      B = cellFeedbackControl μ M hM.le γ αx βx αv βv yHat vyHat h yOld vx vy Ey := by
  have hh2 : 0 < h ^ 2 := pow_pos hh 2
  set den := cellDenominator μ γ αx βx αv βv h vx
  set num := statOperator μ (fun z ↦
    cellRx αx βx yHat h (fun i ↦ yOld i z) (fun i ↦ vx i z)
        (fun i ↦ vy i z) (fun i ↦ Ey i z) +
      cellRv αv βv vyHat h (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z))
  have hden : 0 < den := cellDenominator_pos μ hγ hαx hβx hαv hβv hh.le vx
  constructor
  · rintro ⟨_, lam, hlam, hcases⟩
    rw [cellFeedbackControl_def]
    change B = (Set.projIcc (-M) M (by linarith) (num / den) : ℝ)
    rcases hcases with ⟨hB, hd⟩ | ⟨hIoo, _, hd⟩ | ⟨hB, hd⟩
    · have hle : num / den ≤ -M := by
        have hd' : 0 ≤ h ^ 2 * (den * (-M) - num) := by
          rw [hB] at hd; change h ^ 2 * (den * (-M) - num) - lam = 0 at hd; linarith
        exact (div_le_iff₀ hden).mpr (by linarith [(mul_nonneg_iff_of_pos_left hh2).mp hd'])
      rw [hB, Set.projIcc_of_le_left (by linarith) hle]
    · have hd0 : den * B - num = 0 := (mul_eq_zero.mp hd).resolve_left hh2.ne'
      have hB : B = num / den := by field_simp [hden.ne']; linarith
      rw [hB, Set.projIcc_of_mem (by linarith) (hB ▸ Set.Ioo_subset_Icc_self hIoo)]
    · have hge : M ≤ num / den := by
        have hd' : h ^ 2 * (den * M - num) ≤ 0 := by
          rw [hB] at hd; change h ^ 2 * (den * M - num) + lam = 0 at hd; linarith
        have h1 : den * M - num ≤ 0 := by
          by_contra hlt; push Not at hlt; linarith [mul_pos hh2 hlt]
        exact (le_div_iff₀ hden).mpr (by linarith)
      rw [hB, Set.projIcc_of_right_le (by linarith) hge]
  · rintro rfl
    refine ⟨cellFeedbackControl_mem_Icc μ M hM.le γ αx βx αv βv yHat vyHat h yOld vx vy Ey, ?_⟩
    rw [cellFeedbackControl_def]
    change ∃ lam : ℝ, 0 ≤ lam ∧
      let d := h ^ 2 * (den * (Set.projIcc (-M) M (by linarith) (num / den) : ℝ) - num)
      (((Set.projIcc (-M) M (by linarith) (num / den) : ℝ) = -M ∧ d - lam = 0) ∨
        ((Set.projIcc (-M) M (by linarith) (num / den) : ℝ) ∈ Ioo (-M) M ∧ lam = 0 ∧ d = 0) ∨
        ((Set.projIcc (-M) M (by linarith) (num / den) : ℝ) = M ∧ d + lam = 0))
    by_cases hle : num / den ≤ -M
    · rw [Set.projIcc_of_le_left (by linarith) hle]
      have hnum : 0 ≤ den * (-M) - num := by linarith [(div_le_iff₀ hden).mp hle]
      exact ⟨h ^ 2 * (den * (-M) - num), mul_nonneg hh2.le hnum, Or.inl ⟨rfl, by ring⟩⟩
    · by_cases hge : M ≤ num / den
      · rw [Set.projIcc_of_right_le (by linarith) hge]
        have hnum : 0 ≤ num - den * M := by linarith [(le_div_iff₀ hden).mp hge]
        exact ⟨h ^ 2 * (num - den * M), mul_nonneg hh2.le hnum, Or.inr (Or.inr ⟨rfl, by ring⟩)⟩
      · have hIoo : num / den ∈ Ioo (-M) M := ⟨not_le.mp hle, not_le.mp hge⟩
        rw [Set.projIcc_of_mem (by linarith) (Set.Ioo_subset_Icc_self hIoo)]
        exact ⟨0, le_rfl, Or.inr (Or.inl ⟨hIoo, rfl, by field_simp [hden.ne']; ring⟩)⟩

/-- Continuous-time `h → 0` cell velocity numerator `R_{v,k}^n(t, z)`. -/
noncomputable def continuousCellRv {Nk : ℕ} (αv βv vyHat : ℝ) (vx vy : Fin Nk → ℝ) : ℝ :=
  αv * (cellAvg vy - vyHat) * cellAvg vx +
    βv * cellAvg (fun i ↦ (vy i - cellAvg vy) * vx i)

/-- Continuous-time `h → 0` cell position numerator `R_{x,k}^n(t, z)`. -/
noncomputable def continuousCellRx {Nk : ℕ} (αx βx yHat : ℝ) (yOld vx : Fin Nk → ℝ) : ℝ :=
  αx * (cellAvg yOld - yHat) * cellAvg vx +
    βx * cellAvg (fun i ↦ (yOld i - cellAvg yOld) * vx i)

lemma continuousCellRv_def {Nk : ℕ} (αv βv vyHat : ℝ) (vx vy : Fin Nk → ℝ) :
    continuousCellRv αv βv vyHat vx vy =
      αv * (cellAvg vy - vyHat) * cellAvg vx +
        βv * cellAvg (fun i ↦ (vy i - cellAvg vy) * vx i) := by rfl

lemma continuousCellRx_def {Nk : ℕ} (αx βx yHat : ℝ) (yOld vx : Fin Nk → ℝ) :
    continuousCellRx αx βx yHat yOld vx =
      αx * (cellAvg yOld - yHat) * cellAvg vx +
        βx * cellAvg (fun i ↦ (yOld i - cellAvg yOld) * vx i) := by rfl

/-- Continuous-time cell-wise feedback control `B_k(t)` obtained as `h → 0`. -/
noncomputable def continuousCellFeedbackControl {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) {Nk : ℕ} (M : ℝ) (hM : 0 ≤ M) (γ αx βx αv βv yHat vyHat : ℝ)
    (yOld vx vy : Fin Nk → Ωz → ℝ) : ℝ :=
  (Set.projIcc (-M) M (by linarith)
    (γ⁻¹ * statOperator μ (fun z ↦
      continuousCellRx αx βx yHat (fun i ↦ yOld i z) (fun i ↦ vx i z) +
        continuousCellRv αv βv vyHat (fun i ↦ vx i z) (fun i ↦ vy i z))) : ℝ)

lemma continuousCellFeedbackControl_def {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) {Nk : ℕ} (M : ℝ) (hM : 0 ≤ M) (γ αx βx αv βv yHat vyHat : ℝ)
    (yOld vx vy : Fin Nk → Ωz → ℝ) :
    continuousCellFeedbackControl μ M hM γ αx βx αv βv yHat vyHat yOld vx vy =
      (Set.projIcc (-M) M (by linarith)
        (γ⁻¹ * statOperator μ (fun z ↦
          continuousCellRx αx βx yHat (fun i ↦ yOld i z) (fun i ↦ vx i z) +
            continuousCellRv αv βv vyHat (fun i ↦ vx i z) (fun i ↦ vy i z))) : ℝ) := by rfl

private lemma cellRx_add_Rv_poly_h {Nk : ℕ} (αx βx αv βv yHat vyHat h : ℝ)
    (yOld vx vy Ey : Fin Nk → ℝ) :
    cellRx αx βx yHat h yOld vx vy Ey + cellRv αv βv vyHat h vx vy Ey =
      (continuousCellRx αx βx yHat yOld vx + continuousCellRv αv βv vyHat vx vy) +
        h * ((αx * cellAvg vy * cellAvg vx + βx * cellAvg (fun i ↦ vy i * vx i)) +
          (αv * cellAvg Ey * cellAvg vx + βv * cellAvg (fun i ↦ Ey i * vx i))) +
        h ^ 2 * (αx * cellAvg Ey * cellAvg vx + βx * cellAvg (fun i ↦ Ey i * vx i)) := by
  have h1 : cellAvg (fun i ↦ (yOld i + h * (vy i + h * Ey i) - cellAvg yOld) * vx i) =
      cellAvg (fun i ↦ (yOld i - cellAvg yOld) * vx i) +
        h * cellAvg (fun i ↦ vy i * vx i) + h ^ 2 * cellAvg (fun i ↦ Ey i * vx i) := by
    have heq : (fun i ↦ (yOld i + h * (vy i + h * Ey i) - cellAvg yOld) * vx i) =
        fun i ↦ ((yOld i - cellAvg yOld) * vx i + h * (vy i * vx i)) +
          h ^ 2 * (Ey i * vx i) := by funext i; ring
    rw [heq, cellAvg_add_fun, cellAvg_add_fun, cellAvg_const_mul, cellAvg_const_mul]
  have h2 : cellAvg (fun i ↦ (vy i + h * Ey i - cellAvg vy) * vx i) =
      cellAvg (fun i ↦ (vy i - cellAvg vy) * vx i) + h * cellAvg (fun i ↦ Ey i * vx i) := by
    have heq : (fun i ↦ (vy i + h * Ey i - cellAvg vy) * vx i) =
        fun i ↦ (vy i - cellAvg vy) * vx i + h * (Ey i * vx i) := by funext i; ring
    rw [heq, cellAvg_add_fun, cellAvg_const_mul]
  rw [cellRx_def, cellRv_def, continuousCellRx_def, continuousCellRv_def, h1, h2]
  ring

private lemma cellSx_add_Sv_poly_h {Nk : ℕ} (αx βx αv βv h : ℝ) (vx : Fin Nk → ℝ) :
    cellSx αx βx h vx + cellSv αv βv h vx =
      h * (αv * (cellAvg vx) ^ 2 + βv * cellAvg (fun i ↦ vx i ^ 2)) +
        h ^ 2 * (αx * (cellAvg vx) ^ 2 + βx * cellAvg (fun i ↦ vx i ^ 2)) := by
  rw [cellSx_def, cellSv_def]
  ring

/-- **Continuous-time limit `h → 0` for cell-wise feedback control**: for `0 < γ`, any probability
measure `μ`, and `L²(μ)` random cell trajectories, `cellFeedbackControl` converges to
`continuousCellFeedbackControl` as `h → 0`. -/
theorem tendsto_cellFeedbackControl_zero {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) [IsProbabilityMeasure μ] {Nk : ℕ} (M : ℝ) (hM : 0 ≤ M) {γ : ℝ} (hγ : 0 < γ)
    (αx βx αv βv yHat vyHat : ℝ) {yOld vx vy Ey : Fin Nk → Ωz → ℝ}
    (hyOld : ∀ i, MemLp (yOld i) 2 μ) (hvx : ∀ i, MemLp (vx i) 2 μ)
    (hvy : ∀ i, MemLp (vy i) 2 μ) (hEy : ∀ i, MemLp (Ey i) 2 μ) :
    Tendsto (fun h : ℝ ↦
        cellFeedbackControl μ M hM γ αx βx αv βv yHat vyHat h yOld vx vy Ey)
      (𝓝 0)
      (𝓝 (continuousCellFeedbackControl μ M hM γ αx βx αv βv yHat vyHat yOld vx vy)) := by
  let f0 : Ωz → ℝ := fun z ↦
    continuousCellRx αx βx yHat (fun i ↦ yOld i z) (fun i ↦ vx i z) +
      continuousCellRv αv βv vyHat (fun i ↦ vx i z) (fun i ↦ vy i z)
  let f1 : Ωz → ℝ := fun z ↦
    (αx * cellAvg (fun i ↦ vy i z) * cellAvg (fun i ↦ vx i z) +
      βx * cellAvg (fun i ↦ vy i z * vx i z)) +
    (αv * cellAvg (fun i ↦ Ey i z) * cellAvg (fun i ↦ vx i z) +
      βv * cellAvg (fun i ↦ Ey i z * vx i z))
  let f2 : Ωz → ℝ := fun z ↦
    αx * cellAvg (fun i ↦ Ey i z) * cellAvg (fun i ↦ vx i z) +
      βx * cellAvg (fun i ↦ Ey i z * vx i z)
  let g1 : Ωz → ℝ := fun z ↦
    αv * (cellAvg (fun i ↦ vx i z)) ^ 2 + βv * cellAvg (fun i ↦ vx i z ^ 2)
  let g2 : Ωz → ℝ := fun z ↦
    αx * (cellAvg (fun i ↦ vx i z)) ^ 2 + βx * cellAvg (fun i ↦ vx i z ^ 2)
  have hyBar := memLp_cellAvg hyOld
  have hvxBar := memLp_cellAvg hvx
  have hvyBar := memLp_cellAvg hvy
  have hEyBar := memLp_cellAvg hEy
  have hf0 : Integrable f0 μ := by
    have hRx1 : Integrable (fun z ↦
        αx * (cellAvg (fun i ↦ yOld i z) - yHat) * cellAvg (fun i ↦ vx i z)) μ := by
      refine (((hyBar.sub (memLp_const yHat)).const_mul αx).integrable_mul hvxBar).congr
        (ae_of_all _ fun z ↦ ?_)
      simp only [Pi.mul_apply, Pi.sub_apply, mul_assoc]
    have hRx2 : Integrable (fun z ↦
        βx * cellAvg (fun i ↦ (yOld i z - cellAvg (fun j ↦ yOld j z)) * vx i z)) μ :=
      (integrable_cellAvg_fun fun i ↦ (((hyOld i).sub hyBar).integrable_mul (hvx i)).congr
        (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply, Pi.sub_apply])).const_mul βx
    have hRv1 : Integrable (fun z ↦
        αv * (cellAvg (fun i ↦ vy i z) - vyHat) * cellAvg (fun i ↦ vx i z)) μ := by
      refine (((hvyBar.sub (memLp_const vyHat)).const_mul αv).integrable_mul hvxBar).congr
        (ae_of_all _ fun z ↦ ?_)
      simp only [Pi.mul_apply, Pi.sub_apply, mul_assoc]
    have hRv2 : Integrable (fun z ↦
        βv * cellAvg (fun i ↦ (vy i z - cellAvg (fun j ↦ vy j z)) * vx i z)) μ :=
      (integrable_cellAvg_fun fun i ↦ (((hvy i).sub hvyBar).integrable_mul (hvx i)).congr
        (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply, Pi.sub_apply])).const_mul βv
    refine ((hRx1.add hRx2).add (hRv1.add hRv2)).congr (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.add_apply, f0, continuousCellRx_def, continuousCellRv_def]
  have hvx_vy : Integrable (fun z ↦ cellAvg (fun i ↦ vy i z) * cellAvg (fun i ↦ vx i z)) μ :=
    (hvyBar.integrable_mul hvxBar).congr (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply])
  have hvx_Ey : Integrable (fun z ↦ cellAvg (fun i ↦ Ey i z) * cellAvg (fun i ↦ vx i z)) μ :=
    (hEyBar.integrable_mul hvxBar).congr (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply])
  have havg_vyvx : Integrable (fun z ↦ cellAvg (fun i ↦ vy i z * vx i z)) μ :=
    integrable_cellAvg_fun fun i ↦
      ((hvy i).integrable_mul (hvx i)).congr (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply])
  have havg_Eyvx : Integrable (fun z ↦ cellAvg (fun i ↦ Ey i z * vx i z)) μ :=
    integrable_cellAvg_fun fun i ↦
      ((hEy i).integrable_mul (hvx i)).congr (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply])
  have hf1 : Integrable f1 μ := by
    have ha := (hvx_vy.const_mul αx).add (havg_vyvx.const_mul βx)
    have hb := (hvx_Ey.const_mul αv).add (havg_Eyvx.const_mul βv)
    refine (ha.add hb).congr (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.add_apply, f1, mul_assoc]
  have hf2 : Integrable f2 μ := by
    refine ((hvx_Ey.const_mul αx).add (havg_Eyvx.const_mul βx)).congr (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.add_apply, f2, mul_assoc]
  have hg1 : Integrable g1 μ := by
    refine (((hvxBar.integrable_sq).const_mul αv).add
        ((integrable_cellAvg_fun fun i ↦ (hvx i).integrable_sq).const_mul βv)).congr
      (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.add_apply, g1]
  have hg2 : Integrable g2 μ := by
    refine (((hvxBar.integrable_sq).const_mul αx).add
        ((integrable_cellAvg_fun fun i ↦ (hvx i).integrable_sq).const_mul βx)).congr
      (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.add_apply, g2]
  let c0 := statOperator μ f0
  let c1 := statOperator μ f1
  let c2 := statOperator μ f2
  let d1 := statOperator μ g1
  let d2 := statOperator μ g2
  have hnum_eq : ∀ h : ℝ,
      statOperator μ (fun z ↦
        cellRx αx βx yHat h (fun i ↦ yOld i z) (fun i ↦ vx i z)
            (fun i ↦ vy i z) (fun i ↦ Ey i z) +
          cellRv αv βv vyHat h (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z)) =
      c0 + h * c1 + h ^ 2 * c2 := by
    intro h
    have hfun : (fun z ↦
        cellRx αx βx yHat h (fun i ↦ yOld i z) (fun i ↦ vx i z)
            (fun i ↦ vy i z) (fun i ↦ Ey i z) +
          cellRv αv βv vyHat h (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z)) =
        fun z ↦ (f0 z + h * f1 z) + h ^ 2 * f2 z := by
      funext z; dsimp only [f0, f1, f2]; rw [cellRx_add_Rv_poly_h]
    have hf01 : Integrable (fun z ↦ f0 z + h * f1 z) μ := hf0.add (hf1.const_mul h)
    rw [statOperator_def, hfun, integral_add hf01 (hf2.const_mul _),
      integral_add hf0 (hf1.const_mul h), integral_const_mul, integral_const_mul]
    simp only [c0, c1, c2, statOperator_def]
  have hden_eq : ∀ h : ℝ,
      cellDenominator μ γ αx βx αv βv h vx = γ + h * d1 + h ^ 2 * d2 := by
    intro h
    have hfun : (fun z ↦ cellSx αx βx h (fun i ↦ vx i z) + cellSv αv βv h (fun i ↦ vx i z)) =
        fun z ↦ h * g1 z + h ^ 2 * g2 z := by
      funext z; dsimp only [g1, g2]; rw [cellSx_add_Sv_poly_h]
    rw [cellDenominator_def, statOperator_def, hfun,
      integral_add (hg1.const_mul h) (hg2.const_mul (h ^ 2)),
      integral_const_mul, integral_const_mul]
    simp only [d1, d2, statOperator_def]
    ring
  have hfn : (fun h : ℝ ↦
      cellFeedbackControl μ M hM γ αx βx αv βv yHat vyHat h yOld vx vy Ey) =
      fun h ↦ (Set.projIcc (-M) M (by linarith)
        ((c0 + h * c1 + h ^ 2 * c2) / (γ + h * d1 + h ^ 2 * d2)) : ℝ) := by
    funext h
    rw [cellFeedbackControl_def, hnum_eq h, hden_eq h]
  rw [hfn, continuousCellFeedbackControl_def]
  have ht_ratio : Tendsto (fun h : ℝ ↦ (c0 + h * c1 + h ^ 2 * c2) / (γ + h * d1 + h ^ 2 * d2))
      (𝓝 0) (𝓝 (γ⁻¹ * c0)) := by
    have hcont_n : Continuous (fun h : ℝ ↦ c0 + h * c1 + h ^ 2 * c2) := by fun_prop
    have hcont_d : Continuous (fun h : ℝ ↦ γ + h * d1 + h ^ 2 * d2) := by fun_prop
    have hlim : Tendsto (fun h : ℝ ↦ (c0 + h * c1 + h ^ 2 * c2) / (γ + h * d1 + h ^ 2 * d2))
        (𝓝 0) (𝓝 ((c0 + 0 * c1 + (0 : ℝ) ^ 2 * c2) / (γ + 0 * d1 + (0 : ℝ) ^ 2 * d2))) :=
      Tendsto.div hcont_n.continuousAt.tendsto hcont_d.continuousAt.tendsto (by simpa using hγ.ne')
    have hlim_val : (c0 + 0 * c1 + (0 : ℝ) ^ 2 * c2) / (γ + 0 * d1 + (0 : ℝ) ^ 2 * d2) =
        γ⁻¹ * c0 := by ring
    exact hlim_val ▸ hlim
  have hproj : Continuous (fun t : ℝ ↦ (Set.projIcc (-M) M (by linarith) t : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  exact (hproj.continuousAt.tendsto).comp ht_ratio

end Method1CellControl

/-! ### 3. Structural comparison between cell-wise and particle-wise strategies -/

section MethodComparison

/-- **Quadratic denominator gap**: in any cell `C_k`, the cell-wise denominator weight
`cellSx + cellSv` is at most the uniform cell average of the particle weights
`particleSx + particleSv`. -/
theorem cellSx_add_Sv_le_particle_avg {Nk : ℕ} {αx αv h : ℝ} (βx βv : ℝ)
    (hαx : 0 ≤ αx) (hαv : 0 ≤ αv) (hh : 0 ≤ h) (vx : Fin Nk → ℝ) :
    cellSx αx βx h vx + cellSv αv βv h vx ≤
      cellAvg (fun i ↦ particleSx αx βx h (vx i) + particleSv αv βv h (vx i)) := by
  have hcs := cellAvg_sq_le_avg_sq vx
  have hfun : (fun i ↦ particleSx αx βx h (vx i) + particleSv αv βv h (vx i)) =
      fun i ↦ (h ^ 2 * (αx + βx) + h * (αv + βv)) * vx i ^ 2 := by
    funext i; rw [particleSx_def, particleSv_def]; ring
  rw [hfun, cellAvg_const_mul, cellSx_def, cellSv_def]
  have h1 : αx * cellAvg vx ^ 2 ≤ αx * cellAvg (fun i ↦ vx i ^ 2) :=
    mul_le_mul_of_nonneg_left hcs hαx
  have h2 : αv * cellAvg vx ^ 2 ≤ αv * cellAvg (fun i ↦ vx i ^ 2) :=
    mul_le_mul_of_nonneg_left hcs hαv
  nlinarith [sq_nonneg h]

/-- **Strict quadratic denominator gap**: when two particles in cell `C_k` have distinct
`x`-velocities and `0 < h^2 * αx + h * αv`, `cellSx + cellSv` is strictly smaller than the
uniform cell average of `particleSx + particleSv`. -/
theorem cellSx_add_Sv_lt_particle_avg_of_ne {Nk : ℕ} (hNk : 0 < Nk) {αx αv h : ℝ} (βx βv : ℝ)
    (hpos : 0 < h ^ 2 * αx + h * αv) {vx : Fin Nk → ℝ} (hne : ∃ i₀ i₁ : Fin Nk, vx i₀ ≠ vx i₁) :
    cellSx αx βx h vx + cellSv αv βv h vx <
      cellAvg (fun i ↦ particleSx αx βx h (vx i) + particleSv αv βv h (vx i)) := by
  have hlt := cellAvg_sq_lt_avg_sq_of_ne hNk hne
  have hfun : (fun i ↦ particleSx αx βx h (vx i) + particleSv αv βv h (vx i)) =
      fun i ↦ (h ^ 2 * (αx + βx) + h * (αv + βv)) * vx i ^ 2 := by
    funext i; rw [particleSx_def, particleSv_def]; ring
  rw [hfun, cellAvg_const_mul, cellSx_def, cellSv_def]
  have hmul := mul_lt_mul_of_pos_left hlt hpos
  linarith

/-- **Singleton-cell coincidence (`N_k = 1`, `vyHat = 0`)**: on a single-particle cell with
collisionless pre-transport velocities `(vx, vy)` and `yBar = yOld 0`, `vyBar = vy 0`, the
cell-wise and particle-wise discrete feedback controls coincide. -/
theorem cellFeedbackControl_eq_particleFeedbackControl_of_singleton {Ωz : Type*}
    [MeasurableSpace Ωz] (μ : Measure Ωz) (M : ℝ) (hM : 0 ≤ M)
    (γ αx βx αv βv yHat h : ℝ) (yOld vx vy Ey : Fin 1 → Ωz → ℝ) :
    cellFeedbackControl μ M hM γ αx βx αv βv yHat 0 h yOld vx vy Ey =
      particleFeedbackControl μ M hM γ αx βx αv βv h yOld vx vy Ey
        (fun _ ↦ yHat) (fun z ↦ yOld 0 z) (fun z ↦ vy 0 z) 0 := by
  rw [cellFeedbackControl_def, particleFeedbackControl_def]
  have hnum : (fun z ↦
      cellRx αx βx yHat h (fun i ↦ yOld i z) (fun i ↦ vx i z)
          (fun i ↦ vy i z) (fun i ↦ Ey i z) +
        cellRv αv βv 0 h (fun i ↦ vx i z) (fun i ↦ vy i z) (fun i ↦ Ey i z)) =
      fun z ↦ particleRx αx βx yHat (yOld 0 z) h (yOld 0 z) (vx 0 z) (vy 0 z) (Ey 0 z) +
        particleRv αv βv (vy 0 z) h (vx 0 z) (vy 0 z) (Ey 0 z) := by
    funext z
    simp [cellRx_def, cellRv_def, particleRx_def, particleRv_def]
    ring
  have hden : cellDenominator μ γ αx βx αv βv h vx =
      particleDenominator μ γ αx βx αv βv h vx 0 := by
    rw [cellDenominator_def, particleDenominator_def]
    congr 2
    funext z
    simp [cellSx_def, cellSv_def, particleSx_def, particleSv_def]
    ring
  rw [hnum, hden]

/-- **Continuous-time singleton coincidence (`h → 0`, `N_k = 1`, `vyHat = 0`)**. -/
theorem continuousCellFeedbackControl_eq_continuousParticle_of_singleton {Ωz : Type*}
    [MeasurableSpace Ωz] (μ : Measure Ωz) (M : ℝ) (hM : 0 ≤ M)
    (γ αx βx αv βv yHat : ℝ) (yOld vx vy : Fin 1 → Ωz → ℝ) :
    continuousCellFeedbackControl μ M hM γ αx βx αv βv yHat 0 yOld vx vy =
      continuousParticleFeedbackControl μ M hM γ αx βx αv βv yOld vx vy
        (fun _ ↦ yHat) (fun z ↦ yOld 0 z) (fun z ↦ vy 0 z) 0 := by
  rw [continuousCellFeedbackControl_def, continuousParticleFeedbackControl_def]
  have hnum : (fun z ↦
      continuousCellRx αx βx yHat (fun i ↦ yOld i z) (fun i ↦ vx i z) +
        continuousCellRv αv βv 0 (fun i ↦ vx i z) (fun i ↦ vy i z)) =
      fun z ↦ continuousParticleRx αx βx yHat (yOld 0 z) (yOld 0 z) (vx 0 z) +
        continuousParticleRv αv βv (vy 0 z) (vx 0 z) (vy 0 z) := by
    funext z
    simp [continuousCellRx_def, continuousCellRv_def, continuousParticleRx_def,
      continuousParticleRv_def]
  rw [hnum]

/-- **Strict sub-optimality of cell-constant controls when particle feedback varies**: whenever
`0 < γ`, `0 < h`, `αx, βx, αv, βv ≥ 0`, `L²(μ)` random particle states hold, and two particles
`m₁, m₂` receive distinct optimal feedback values `B* m₁ ≠ B* m₂`, no admissible spatially
constant cell control `fun _ ↦ B_cell` can attain the minimum cost of `particleFeedbackControl`. -/
theorem cellConstControl_suboptimal_strict {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) [IsProbabilityMeasure μ] {N : ℕ} {M γ αx βx αv βv h : ℝ}
    (hM : 0 ≤ M) (hγ : 0 < γ) (hαx : 0 ≤ αx) (hβx : 0 ≤ βx) (hαv : 0 ≤ αv) (hβv : 0 ≤ βv)
    (hh : 0 < h) {yOld vxStar vyStar Ey : Fin N → Ωz → ℝ} {yHat yBar vyBar : Ωz → ℝ}
    (hyOld : ∀ m, MemLp (yOld m) 2 μ) (hvx : ∀ m, MemLp (vxStar m) 2 μ)
    (hvy : ∀ m, MemLp (vyStar m) 2 μ) (hEy : ∀ m, MemLp (Ey m) 2 μ)
    (hyHat : MemLp yHat 2 μ) (hyBar : MemLp yBar 2 μ) (hvyBar : MemLp vyBar 2 μ)
    (hne : ∃ m₁ m₂ : Fin N,
      particleFeedbackControl μ M hM γ αx βx αv βv h yOld vxStar vyStar Ey yHat yBar vyBar m₁ ≠
      particleFeedbackControl μ M hM γ αx βx αv βv h yOld vxStar vyStar Ey yHat yBar vyBar m₂)
    {B_cell : ℝ} (hB_adm : B_cell ∈ Icc (-M) M) :
    scaledDiscreteCostFunctional μ αx βx αv βv γ h yOld vxStar vyStar Ey yHat yBar vyBar
        (particleFeedbackControl μ M hM γ αx βx αv βv h yOld vxStar vyStar Ey yHat yBar vyBar) <
      scaledDiscreteCostFunctional μ αx βx αv βv γ h yOld vxStar vyStar Ey yHat yBar vyBar
        (fun _ ↦ B_cell) := by
  let BStar := particleFeedbackControl μ M hM γ αx βx αv βv h
    yOld vxStar vyStar Ey yHat yBar vyBar
  have hmin := (isMinOn_scaledDiscreteCostFunctional_iff μ hM hγ hαx hβx hαv hβv hh
    hyOld hvx hvy hEy hyHat hyBar hvyBar
    (fun m ↦ particleFeedbackControl_mem_Icc μ M hM γ αx βx αv βv h
      yOld vxStar vyStar Ey yHat yBar vyBar m)).mpr rfl
  have hle : scaledDiscreteCostFunctional μ αx βx αv βv γ h yOld vxStar vyStar Ey
      yHat yBar vyBar BStar ≤
      scaledDiscreteCostFunctional μ αx βx αv βv γ h yOld vxStar vyStar Ey
        yHat yBar vyBar (fun _ ↦ B_cell) :=
    isMinOn_iff.mp hmin (fun _ ↦ B_cell) (fun _ ↦ hB_adm)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmin_const : IsMinOn
      (scaledDiscreteCostFunctional μ αx βx αv βv γ h yOld vxStar vyStar Ey yHat yBar vyBar)
      {w : Fin N → ℝ | ∀ m, w m ∈ Icc (-M) M} (fun _ ↦ B_cell) := by
    rw [isMinOn_iff]
    intro w hw
    calc scaledDiscreteCostFunctional μ αx βx αv βv γ h yOld vxStar vyStar Ey
            yHat yBar vyBar (fun _ ↦ B_cell)
        = scaledDiscreteCostFunctional μ αx βx αv βv γ h yOld vxStar vyStar Ey
            yHat yBar vyBar BStar := heq.symm
      _ ≤ scaledDiscreteCostFunctional μ αx βx αv βv γ h yOld vxStar vyStar Ey
            yHat yBar vyBar w := isMinOn_iff.mp hmin w hw
  have hEqB := (isMinOn_scaledDiscreteCostFunctional_iff μ hM hγ hαx hβx hαv hβv hh
    hyOld hvx hvy hEy hyHat hyBar hvyBar (fun _ ↦ hB_adm)).mp hmin_const
  obtain ⟨m₁, m₂, hm₁₂⟩ := hne
  have h1 := congrFun hEqB m₁
  have h2 := congrFun hEqB m₂
  exact hm₁₂ (h1.symm.trans h2)

end MethodComparison

end Papers.arxiv_2505_19992

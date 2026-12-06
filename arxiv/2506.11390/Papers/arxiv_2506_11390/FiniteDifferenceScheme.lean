module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fadil Santosa, Tong Shi, "Analysis and
   Simulation of Plasmons in Graphene with Time- and Space-dependent Drude Weight",
   arXiv:2506.11390 (v1), https://arxiv.org/abs/2506.11390v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11390.BackgroundPlasmon
public import Papers.arxiv_2506_11390.LightConeInversion
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Trapezoidal Grid, Explicit Time-Marching Scheme, and Light-Cone Quadrature

This module formalizes Sections 4.1 and 4.2 of Fadil Santosa and Tong Shi, *Analysis and
Simulation of Plasmons in Graphene with Time- and Space-dependent Drude Weight*,
`arXiv:2506.11390v1`, under standard Lean axioms.

## Main declarations

* **Trapezoidal computational grid and explicit time-marching scheme**:
  `Papers.arxiv_2506_11390.inTrapezoidGrid`,
  `Papers.arxiv_2506_11390.inTrapezoidGrid_causal_closure`,
  `Papers.arxiv_2506_11390.fdCoeffA`, `Papers.arxiv_2506_11390.fdCoeffB`,
  `Papers.arxiv_2506_11390.fdCoeffAPlus`, `Papers.arxiv_2506_11390.fdCoeffAMinus`,
  `Papers.arxiv_2506_11390.fdCentralScheme_iff_explicitUpdate`,
  `Papers.arxiv_2506_11390.fdGhostLayer_system_iff`,
  `Papers.arxiv_2506_11390.fdGhostLayer_elimination`.
* **Discrete difference operators, light-cone quadrature, and executable solver**:
  `Papers.arxiv_2506_11390.fwdDiffT`, `Papers.arxiv_2506_11390.bwdDiffT`,
  `Papers.arxiv_2506_11390.centralDiffT`, `Papers.arxiv_2506_11390.centralDiffTT`,
  `Papers.arxiv_2506_11390.centralDiffXX`, `Papers.arxiv_2506_11390.gridDiffXX`,
  `Papers.arxiv_2506_11390.quadratureTermP`, `Papers.arxiv_2506_11390.tendsto_coneTip_slice`,
  `Papers.arxiv_2506_11390.sliceQuadratureG`,
  `Papers.arxiv_2506_11390.outerTrapezoidalF`,
  `Papers.arxiv_2506_11390.fdIntegralApproxFromVxx`,
  `Papers.arxiv_2506_11390.outerTrapezoidalF_eq_fdIntegralApproxFromVxx`,
  `Papers.arxiv_2506_11390.fdIntegralApprox`,
  `Papers.arxiv_2506_11390.gridIntegralApprox`,
  `Papers.arxiv_2506_11390.fdGridSolution`,
  `Papers.arxiv_2506_11390.fdGridSolution_congr_inTrapezoidGrid`,
  `Papers.arxiv_2506_11390.fdGridSolution_congr_top`.

## Source correspondence

* Section 4.1 (`\label{C4 FDM Grid}`, lines 719–880):
  trapezoidal padded grid geometry, causal closure, central-difference coefficients, explicit
  update equivalence, and ghost-layer elimination.
* Section 4.2 (`\label{Peqn}`, lines 884–943): cone-tip removable-limit
  evaluation, ray-boundary vanishing, composite trapezoidal light-cone quadrature, and recursive
  time-marching solver.

## Formalization Notes

None in Sections 4.1–4.2. (Notice a minor subscript print slip `v_{k, l}` in a commented line and
`k = 1` vs `1 \le k'` summation index remark in Section 4.2; the compiled scheme is completely
sound and formalized verbatim.)
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff Interval

namespace Papers.arxiv_2506_11390

/-! ### 1. Trapezoidal Grid Geometry, Coefficients & Explicit Time-Marching Scheme -/

/-- Padded trapezoidal space-time grid domain
$\{(l, k) \in \mathbb{Z} \times \mathbb{N} \mid k \le N \text{ and } |l| \le M_1 + N - k\}$
with base $[-(M_1 + N), M_1 + N]$ at $k = 0$ and target interval $[-M_1, M_1]$ at $k = N$. -/
def inTrapezoidGrid (M₁ N : ℕ) (l : ℤ) (k : ℕ) : Prop :=
  k ≤ N ∧ |l| ≤ (M₁ + N - k : ℤ)

/-- Definitional unfolding of `inTrapezoidGrid`. -/
theorem inTrapezoidGrid_def (M₁ N : ℕ) (l : ℤ) (k : ℕ) :
    inTrapezoidGrid M₁ N l k ↔ k ≤ N ∧ |l| ≤ (M₁ + N - k : ℤ) := Iff.rfl

/-- Base characterization of `inTrapezoidGrid` at initial time layer $k = 0$. -/
@[simp, grind =]
theorem inTrapezoidGrid_zero_iff (M₁ N : ℕ) (l : ℤ) :
    inTrapezoidGrid M₁ N l 0 ↔ |l| ≤ (M₁ + N : ℤ) := by
  simp [inTrapezoidGrid_def]

/-- Top characterization of `inTrapezoidGrid` at final time layer $k = N$. -/
@[simp, grind =]
theorem inTrapezoidGrid_top_iff (M₁ N : ℕ) (l : ℤ) :
    inTrapezoidGrid M₁ N l N ↔ |l| ≤ (M₁ : ℤ) := by
  simp [inTrapezoidGrid_def]

/-- Downward vertical step inside `inTrapezoidGrid`. -/
theorem inTrapezoidGrid_of_succ {M₁ N : ℕ} {l : ℤ} {k : ℕ}
    (h : inTrapezoidGrid M₁ N l (k + 1)) :
    inTrapezoidGrid M₁ N l k := by
  rw [inTrapezoidGrid_def] at h ⊢
  refine ⟨by omega, ?_⟩
  push_cast at h
  omega

/-- Two-step downward vertical membership inside `inTrapezoidGrid` when $1 \le k$. -/
theorem inTrapezoidGrid_pred_of_succ {M₁ N : ℕ} {l : ℤ} {k : ℕ}
    (h : inTrapezoidGrid M₁ N l (k + 1)) (_hk : 1 ≤ k) :
    inTrapezoidGrid M₁ N l (k - 1) := by
  rw [inTrapezoidGrid_def] at h ⊢
  refine ⟨by omega, ?_⟩
  have hcast : ((k - 1 : ℕ) : ℤ) ≤ (k : ℤ) := by omega
  push_cast at h
  omega

/-- Three-point spatial stencil membership at layer $k$ from `(l, k + 1)` in `inTrapezoidGrid`. -/
theorem inTrapezoidGrid_shift_of_succ {M₁ N : ℕ} {l δ : ℤ} {k : ℕ}
    (h : inTrapezoidGrid M₁ N l (k + 1)) (hδ : |δ| ≤ 1) :
    inTrapezoidGrid M₁ N (l + δ) k := by
  rw [inTrapezoidGrid_def] at h ⊢
  refine ⟨by omega, ?_⟩
  have habs : |l + δ| ≤ |l| + |δ| := abs_add_le l δ
  push_cast at h
  omega

/-- Backwards-light-cone spatial-stencil closure inside `inTrapezoidGrid`: every interior cone
node $(l - l' + \delta, k - k')$ with $1 \le k' \le k - 1$, $-k' + 1 \le l' \le k' - 1$, and
$\delta \in \{-1, 0, 1\}$ belongs to `inTrapezoidGrid M₁ N` whenever `(l, k + 1)` does. -/
theorem inTrapezoidGrid_lightCone_of_succ {M₁ N : ℕ} {l l' δ : ℤ} {k k' : ℕ}
    (h : inTrapezoidGrid M₁ N l (k + 1))
    (hk' : k' ∈ Finset.Icc (1 : ℕ) (k - 1))
    (hl' : l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1))
    (hδ : δ ∈ ({-1, 0, 1} : Finset ℤ)) :
    inTrapezoidGrid M₁ N (l - l' + δ) (k - k') := by
  rw [inTrapezoidGrid_def] at h ⊢
  rw [Finset.mem_Icc] at hk' hl'
  have hk_ge : k' ≤ k := by omega
  have hδ_abs : |δ| ≤ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hδ
    rcases hδ with rfl | rfl | rfl <;> norm_num
  have hl'_abs : |l'| ≤ (k' : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩
  have habs1 : |l - l' + δ| ≤ |l - l'| + |δ| := abs_add_le (l - l') δ
  have habs2 : |l - l'| ≤ |l| + |l'| := abs_sub l l'
  have hsub_cast : ((k - k' : ℕ) : ℤ) = (k : ℤ) - (k' : ℤ) := Nat.cast_sub hk_ge
  push_cast at h
  refine ⟨by omega, ?_⟩
  rw [hsub_cast]
  omega

/-- Complete causal domain-closure property of `inTrapezoidGrid`: advancing to `(l, k + 1)`
accesses only points of `inTrapezoidGrid M₁ N` across the previous two time layers, the cone-tip
three-point stencil at layer $k$, and all three-point stencils strictly inside the backwards
light cone at layers $k - k'$. -/
theorem inTrapezoidGrid_causal_closure {M₁ N : ℕ} {l : ℤ} {k : ℕ}
    (h : inTrapezoidGrid M₁ N l (k + 1)) :
    (inTrapezoidGrid M₁ N l k ∧ (1 ≤ k → inTrapezoidGrid M₁ N l (k - 1))) ∧
      (inTrapezoidGrid M₁ N (l - 1) k ∧
        inTrapezoidGrid M₁ N l k ∧
        inTrapezoidGrid M₁ N (l + 1) k) ∧
      (∀ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
        ∀ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
          ∀ δ ∈ ({-1, 0, 1} : Finset ℤ),
            inTrapezoidGrid M₁ N (l - l' + δ) (k - k')) := by
  refine ⟨⟨inTrapezoidGrid_of_succ h, inTrapezoidGrid_pred_of_succ h⟩, ?_, ?_⟩
  · refine ⟨?_, inTrapezoidGrid_of_succ h, inTrapezoidGrid_shift_of_succ h (by norm_num)⟩
    simpa [sub_eq_add_neg] using inTrapezoidGrid_shift_of_succ h (δ := -1) (by norm_num)
  · intro k' hk' l' hl' δ hδ
    exact inTrapezoidGrid_lightCone_of_succ h hk' hl' hδ

/-- First-derivative damping-and-Drude finite-difference coefficient
$A_{l, k} = \tau^{-1} + \frac{1}{2} D(l \Delta x, k \Delta t)$. -/
def fdCoeffA (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) : ℝ :=
  dampingRate τ + (1 / 2) * D (l * Δx) (k * Δt)

/-- Definitional unfolding of `fdCoeffA`. -/
theorem fdCoeffA_def (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) :
    fdCoeffA τ D Δx Δt l k = dampingRate τ + (1 / 2) * D (l * Δx) (k * Δt) := rfl

/-- Nonlocal light-cone finite-difference coefficient
$B_{l, k} = -\frac{1}{2\pi} D(l \Delta x, k \Delta t)$. -/
def fdCoeffB (D : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) : ℝ :=
  -(1 / (2 * Real.pi)) * D (l * Δx) (k * Δt)

/-- Definitional unfolding of `fdCoeffB`. -/
theorem fdCoeffB_def (D : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) :
    fdCoeffB D Δx Δt l k = -(1 / (2 * Real.pi)) * D (l * Δx) (k * Δt) := rfl

/-- Upper time-layer finite-difference weight
$A_{l, k}^+ = \frac{A_{l, k}}{2 \Delta t} + \frac{1}{\Delta t^2}$. -/
def fdCoeffAPlus (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) : ℝ :=
  fdCoeffA τ D Δx Δt l k / (2 * Δt) + 1 / Δt ^ 2

/-- Definitional unfolding of `fdCoeffAPlus`. -/
theorem fdCoeffAPlus_def (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) :
    fdCoeffAPlus τ D Δx Δt l k = fdCoeffA τ D Δx Δt l k / (2 * Δt) + 1 / Δt ^ 2 := rfl

/-- Lower time-layer finite-difference weight
$A_{l, k}^- = \frac{A_{l, k}}{2 \Delta t} - \frac{1}{\Delta t^2}$. -/
def fdCoeffAMinus (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) : ℝ :=
  fdCoeffA τ D Δx Δt l k / (2 * Δt) - 1 / Δt ^ 2

/-- Definitional unfolding of `fdCoeffAMinus`. -/
theorem fdCoeffAMinus_def (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) :
    fdCoeffAMinus τ D Δx Δt l k = fdCoeffA τ D Δx Δt l k / (2 * Δt) - 1 / Δt ^ 2 := rfl

/-- Nonnegativity of `fdCoeffA` whenever $D(l \Delta x, k \Delta t) \ge 0$. -/
theorem fdCoeffA_nonneg (τ : ℝ≥0∞) {D : ℝ → ℝ → ℝ} {Δx Δt : ℝ} {l : ℤ} {k : ℕ}
    (hD : 0 ≤ D (l * Δx) (k * Δt)) :
    0 ≤ fdCoeffA τ D Δx Δt l k := by
  rw [fdCoeffA_def]
  have hτ : 0 ≤ dampingRate τ := dampingRate_nonneg τ
  linarith

/-- Strict positivity of `fdCoeffAPlus` whenever $\Delta t > 0$ and
$D(l \Delta x, k \Delta t) \ge 0$, guaranteeing nonsingularity of the explicit update step. -/
theorem fdCoeffAPlus_pos (τ : ℝ≥0∞) {D : ℝ → ℝ → ℝ} {Δx Δt : ℝ} {l : ℤ} {k : ℕ}
    (hΔt : 0 < Δt) (hD : 0 ≤ D (l * Δx) (k * Δt)) :
    0 < fdCoeffAPlus τ D Δx Δt l k := by
  rw [fdCoeffAPlus_def]
  have hA : 0 ≤ fdCoeffA τ D Δx Δt l k := fdCoeffA_nonneg τ hD
  have h1 : 0 ≤ fdCoeffA τ D Δx Δt l k / (2 * Δt) := div_nonneg hA (by positivity)
  have h2 : 0 < 1 / Δt ^ 2 := by positivity
  linarith

/-- Exact difference identity $A_{l, k}^+ - A_{l, k}^- = 2 / \Delta t^2$. -/
@[simp, grind =]
theorem fdCoeffAPlus_sub_fdCoeffAMinus (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) :
    fdCoeffAPlus τ D Δx Δt l k - fdCoeffAMinus τ D Δx Δt l k = 2 / Δt ^ 2 := by
  rw [fdCoeffAPlus_def, fdCoeffAMinus_def]
  ring

/-- Reciprocal identity $1 / (A_{l, k}^+ - A_{l, k}^-) = \Delta t^2 / 2$ for $\Delta t > 0$. -/
theorem one_div_fdCoeffAPlus_sub_fdCoeffAMinus (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ) (Δx : ℝ)
    {Δt : ℝ} (hΔt : 0 < Δt) (l : ℤ) (k : ℕ) :
    1 / (fdCoeffAPlus τ D Δx Δt l k - fdCoeffAMinus τ D Δx Δt l k) = Δt ^ 2 / 2 := by
  rw [fdCoeffAPlus_sub_fdCoeffAMinus]
  have hne : Δt ≠ 0 := hΔt.ne'
  field_simp [hne]

/-- Exact algebraic equivalence between the central-difference equation and the explicit
time-marching update formula whenever $A_{l, k}^+ \ne 0$ and $\Delta t \ne 0$. -/
theorem fdCentralScheme_iff_explicitUpdate {τ : ℝ≥0∞} {D : ℝ → ℝ → ℝ} {Δx Δt : ℝ}
    {l : ℤ} {k : ℕ} (hAPlus : fdCoeffAPlus τ D Δx Δt l k ≠ 0) (hΔt : Δt ≠ 0)
    (vPrev vCurr vNext Flk Rlk : ℝ) :
    (vNext + vPrev - 2 * vCurr) / Δt ^ 2 +
        fdCoeffA τ D Δx Δt l k * ((vNext - vPrev) / (2 * Δt)) +
        fdCoeffB D Δx Δt l k * Flk = Rlk ↔
      vNext = (1 / fdCoeffAPlus τ D Δx Δt l k) *
        (Rlk - fdCoeffB D Δx Δt l k * Flk + (2 / Δt ^ 2) * vCurr +
          fdCoeffAMinus τ D Δx Δt l k * vPrev) := by
  have hlin :
      (vNext + vPrev - 2 * vCurr) / Δt ^ 2 +
          fdCoeffA τ D Δx Δt l k * ((vNext - vPrev) / (2 * Δt)) +
          fdCoeffB D Δx Δt l k * Flk =
        fdCoeffAPlus τ D Δx Δt l k * vNext -
          (fdCoeffAMinus τ D Δx Δt l k * vPrev + (2 / Δt ^ 2) * vCurr -
            fdCoeffB D Δx Δt l k * Flk) := by
    rw [fdCoeffAPlus_def, fdCoeffAMinus_def]
    field_simp [hΔt]
    ring
  rw [hlin]
  constructor
  · intro h
    have hmul : fdCoeffAPlus τ D Δx Δt l k * vNext =
        Rlk - fdCoeffB D Δx Δt l k * Flk + (2 / Δt ^ 2) * vCurr +
          fdCoeffAMinus τ D Δx Δt l k * vPrev := by linarith
    calc
      vNext = (1 / fdCoeffAPlus τ D Δx Δt l k) * (fdCoeffAPlus τ D Δx Δt l k * vNext) := by
        field_simp [hAPlus]
      _ = _ := by rw [hmul]
  · intro h
    have hmul : fdCoeffAPlus τ D Δx Δt l k * vNext =
        Rlk - fdCoeffB D Δx Δt l k * Flk + (2 / Δt ^ 2) * vCurr +
          fdCoeffAMinus τ D Δx Δt l k * vPrev := by
      rw [h]
      field_simp [hAPlus]
    linarith

/-- Ghost-layer $v_{l, -1}$ linear system equivalence at $k = 0$: for $\Delta t > 0$ and
$A_{l, 0}^+ \ne 0$, the coupled system of the $k = 0$ update equation and the initial-velocity
central difference is equivalent to the explicit first-layer formula for $v_{l, 1}$ together
with $v_{l, -1} = v_{l, 1} - 2 \Delta t Q_l$. -/
theorem fdGhostLayer_system_iff {τ : ℝ≥0∞} {D : ℝ → ℝ → ℝ} {Δx Δt : ℝ} {l : ℤ}
    (hΔt : 0 < Δt) (hAPlus : fdCoeffAPlus τ D Δx Δt l 0 ≠ 0) (v₁ vm1 R₀ Ql : ℝ) :
    (v₁ = (1 / fdCoeffAPlus τ D Δx Δt l 0) *
          (R₀ + fdCoeffAMinus τ D Δx Δt l 0 * vm1) ∧
        (v₁ - vm1) / (2 * Δt) = Ql) ↔
      (v₁ = (Δt ^ 2 / 2) * (R₀ - 2 * Δt * fdCoeffAMinus τ D Δx Δt l 0 * Ql) ∧
        vm1 = v₁ - 2 * Δt * Ql) := by
  have hΔt_ne : Δt ≠ 0 := hΔt.ne'
  have hdiff := fdCoeffAPlus_sub_fdCoeffAMinus τ D Δx Δt l 0
  constructor
  · rintro ⟨h1, h2⟩
    have hvm1 : vm1 = v₁ - 2 * Δt * Ql := by
      have h2' : v₁ - vm1 = 2 * Δt * Ql := by
        field_simp [hΔt_ne] at h2
        linarith
      linarith
    have hmul : fdCoeffAPlus τ D Δx Δt l 0 * v₁ =
        R₀ + fdCoeffAMinus τ D Δx Δt l 0 * vm1 := by
      rw [h1]
      field_simp [hAPlus]
    rw [hvm1] at hmul
    have hsub : (fdCoeffAPlus τ D Δx Δt l 0 - fdCoeffAMinus τ D Δx Δt l 0) * v₁ =
        R₀ - 2 * Δt * fdCoeffAMinus τ D Δx Δt l 0 * Ql := by linarith
    rw [hdiff] at hsub
    have hv₁ : v₁ = (Δt ^ 2 / 2) * (R₀ - 2 * Δt * fdCoeffAMinus τ D Δx Δt l 0 * Ql) := by
      field_simp [hΔt_ne] at hsub ⊢
      linarith
    exact ⟨hv₁, hvm1⟩
  · rintro ⟨hv₁, hvm1⟩
    refine ⟨?_, ?_⟩
    · rw [hvm1]
      have hsub : (2 / Δt ^ 2) * v₁ = R₀ - 2 * Δt * fdCoeffAMinus τ D Δx Δt l 0 * Ql := by
        rw [hv₁]
        field_simp [hΔt_ne]
      have hsub' : (fdCoeffAPlus τ D Δx Δt l 0 - fdCoeffAMinus τ D Δx Δt l 0) * v₁ =
          R₀ - 2 * Δt * fdCoeffAMinus τ D Δx Δt l 0 * Ql := by
        rwa [hdiff]
      have hmul : fdCoeffAPlus τ D Δx Δt l 0 * v₁ =
          R₀ + fdCoeffAMinus τ D Δx Δt l 0 * (v₁ - 2 * Δt * Ql) := by linarith
      calc
        v₁ = (1 / fdCoeffAPlus τ D Δx Δt l 0) * (fdCoeffAPlus τ D Δx Δt l 0 * v₁) := by
          field_simp [hAPlus]
        _ = _ := by rw [hmul]
    · rw [hvm1]
      field_simp [hΔt_ne]
      ring

/-- Explicit ghost-layer elimination giving both closed forms of $v_{l, 1}$. -/
theorem fdGhostLayer_elimination {τ : ℝ≥0∞} {D : ℝ → ℝ → ℝ} {Δx Δt : ℝ} {l : ℤ}
    (hΔt : 0 < Δt) (hAPlus : fdCoeffAPlus τ D Δx Δt l 0 ≠ 0) {v₁ vm1 R₀ Ql : ℝ}
    (h1 : v₁ = (1 / fdCoeffAPlus τ D Δx Δt l 0) * (R₀ + fdCoeffAMinus τ D Δx Δt l 0 * vm1))
    (h2 : (v₁ - vm1) / (2 * Δt) = Ql) :
    v₁ = (1 / (fdCoeffAPlus τ D Δx Δt l 0 - fdCoeffAMinus τ D Δx Δt l 0)) *
        (R₀ - 2 * Δt * fdCoeffAMinus τ D Δx Δt l 0 * Ql) ∧
      v₁ = (Δt ^ 2 / 2) * (R₀ - 2 * Δt * fdCoeffAMinus τ D Δx Δt l 0 * Ql) := by
  have hv₁ := ((fdGhostLayer_system_iff hΔt hAPlus v₁ vm1 R₀ Ql).mp ⟨h1, h2⟩).1
  refine ⟨?_, hv₁⟩
  rw [one_div_fdCoeffAPlus_sub_fdCoeffAMinus τ D Δx hΔt l 0]
  exact hv₁

/-! ### 2. Difference Operators, Light-Cone Quadrature `F_{l,k}` & Executable Solver -/

/-- Forward temporal finite difference
$d_t^+ v(x, t) = \frac{v(x, t + \Delta t) - v(x, t)}{\Delta t}$. -/
def fwdDiffT (v : ℝ → ℝ → ℝ) (Δt x t : ℝ) : ℝ :=
  (v x (t + Δt) - v x t) / Δt

/-- Definitional unfolding of `fwdDiffT`. -/
theorem fwdDiffT_def (v : ℝ → ℝ → ℝ) (Δt x t : ℝ) :
    fwdDiffT v Δt x t = (v x (t + Δt) - v x t) / Δt := rfl

/-- Backward temporal finite difference
$d_t^- v(x, t) = \frac{v(x, t) - v(x, t - \Delta t)}{\Delta t}$. -/
def bwdDiffT (v : ℝ → ℝ → ℝ) (Δt x t : ℝ) : ℝ :=
  (v x t - v x (t - Δt)) / Δt

/-- Definitional unfolding of `bwdDiffT`. -/
theorem bwdDiffT_def (v : ℝ → ℝ → ℝ) (Δt x t : ℝ) :
    bwdDiffT v Δt x t = (v x t - v x (t - Δt)) / Δt := rfl

/-- Central first temporal finite difference
$d_t^0 v(x, t) = \frac{v(x, t + \Delta t) - v(x, t - \Delta t)}{2 \Delta t}$. -/
def centralDiffT (v : ℝ → ℝ → ℝ) (Δt x t : ℝ) : ℝ :=
  (v x (t + Δt) - v x (t - Δt)) / (2 * Δt)

/-- Definitional unfolding of `centralDiffT`. -/
theorem centralDiffT_def (v : ℝ → ℝ → ℝ) (Δt x t : ℝ) :
    centralDiffT v Δt x t = (v x (t + Δt) - v x (t - Δt)) / (2 * Δt) := rfl

/-- Central second temporal finite difference
$\frac{v(x, t + \Delta t) + v(x, t - \Delta t) - 2 v(x, t)}{\Delta t^2}$. -/
def centralDiffTT (v : ℝ → ℝ → ℝ) (Δt x t : ℝ) : ℝ :=
  (v x (t + Δt) + v x (t - Δt) - 2 * v x t) / Δt ^ 2

/-- Definitional unfolding of `centralDiffTT`. -/
theorem centralDiffTT_def (v : ℝ → ℝ → ℝ) (Δt x t : ℝ) :
    centralDiffTT v Δt x t = (v x (t + Δt) + v x (t - Δt) - 2 * v x t) / Δt ^ 2 := rfl

/-- Composition identity $(d_t^+ d_t^-) v(x, t) = \text{`centralDiffTT` } v\,\Delta t\,x\,t$. -/
@[simp, grind =]
theorem fwdDiffT_bwdDiffT_eq_centralDiffTT (v : ℝ → ℝ → ℝ) (Δt x t : ℝ) :
    fwdDiffT (fun x' t' ↦ bwdDiffT v Δt x' t') Δt x t = centralDiffTT v Δt x t := by
  rw [fwdDiffT_def, bwdDiffT_def, bwdDiffT_def, centralDiffTT_def, add_sub_cancel_right]
  ring

/-- Average identity $\frac{1}{2}(d_t^+ v + d_t^- v) = d_t^0 v$. -/
@[simp, grind =]
theorem avg_fwdDiffT_bwdDiffT_eq_centralDiffT (v : ℝ → ℝ → ℝ) (Δt x t : ℝ) :
    (fwdDiffT v Δt x t + bwdDiffT v Δt x t) / 2 = centralDiffT v Δt x t := by
  rw [fwdDiffT_def, bwdDiffT_def, centralDiffT_def]
  ring

/-- Central second spatial finite difference
$\frac{v(x + \Delta x, t) + v(x - \Delta x, t) - 2 v(x, t)}{\Delta x^2}$. -/
def centralDiffXX (v : ℝ → ℝ → ℝ) (Δx x t : ℝ) : ℝ :=
  (v (x + Δx) t + v (x - Δx) t - 2 * v x t) / Δx ^ 2

/-- Definitional unfolding of `centralDiffXX`. -/
theorem centralDiffXX_def (v : ℝ → ℝ → ℝ) (Δx x t : ℝ) :
    centralDiffXX v Δx x t = (v (x + Δx) t + v (x - Δx) t - 2 * v x t) / Δx ^ 2 := rfl

/-- Discrete spatial second-difference operator on a single time layer
$V : \mathbb{Z} \to \mathbb{R}$: $\frac{V_{l + 1} + V_{l - 1} - 2 V_l}{\Delta x^2}$. -/
def gridDiffXX (V : ℤ → ℝ) (Δx : ℝ) (l : ℤ) : ℝ :=
  (V (l + 1) + V (l - 1) - 2 * V l) / Δx ^ 2

/-- Definitional unfolding of `gridDiffXX`. -/
theorem gridDiffXX_def (V : ℤ → ℝ) (Δx : ℝ) (l : ℤ) :
    gridDiffXX V Δx l = (V (l + 1) + V (l - 1) - 2 * V l) / Δx ^ 2 := rfl

/-- Bridge from `gridDiffXX` on sampled values $j \mapsto v(j \Delta x, t)$ to `centralDiffXX`. -/
@[simp]
theorem gridDiffXX_sample_eq_centralDiffXX (v : ℝ → ℝ → ℝ) (Δx t : ℝ) (l : ℤ) :
    gridDiffXX (fun j : ℤ ↦ v ((j : ℝ) * Δx) t) Δx l = centralDiffXX v Δx ((l : ℝ) * Δx) t := by
  rw [gridDiffXX_def, centralDiffXX_def]
  have h1 : ((l + 1 : ℤ) : ℝ) * Δx = (l : ℝ) * Δx + Δx := by push_cast; ring
  have h2 : ((l - 1 : ℤ) : ℝ) * Δx = (l : ℝ) * Δx - Δx := by push_cast; ring
  rw [h1, h2]

/-- Weighted backwards-light-cone quadrature integrand sample
$P(l, l', k, k') = \sqrt{k'^2 \Delta t^2 - l'^2 \Delta x^2}\,
v_{xx}((l - l') \Delta x, (k - k') \Delta t)$. -/
def quadratureTermP (vxx : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l l' : ℤ) (k k' : ℕ) : ℝ :=
  Real.sqrt ((k' : ℝ) ^ 2 * Δt ^ 2 - (l' : ℝ) ^ 2 * Δx ^ 2) *
    vxx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt)

/-- Definitional unfolding of `quadratureTermP`. -/
theorem quadratureTermP_def (vxx : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l l' : ℤ) (k k' : ℕ) :
    quadratureTermP vxx Δx Δt l l' k k' =
      Real.sqrt ((k' : ℝ) ^ 2 * Δt ^ 2 - (l' : ℝ) ^ 2 * Δx ^ 2) *
        vxx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt) := rfl

/-- Vanishing of `quadratureTermP` on the right light-cone boundary $l' = k'$ when
$\Delta t = \Delta x$. -/
@[simp, grind =]
theorem quadratureTermP_right_ray (vxx : ℝ → ℝ → ℝ) {Δx Δt : ℝ} (h : Δt = Δx)
    (l : ℤ) (k k' : ℕ) :
    quadratureTermP vxx Δx Δt l (k' : ℤ) k k' = 0 := by
  rw [quadratureTermP_def, h]
  simp

/-- Vanishing of `quadratureTermP` on the left light-cone boundary $l' = -k'$ when
$\Delta t = \Delta x$. -/
@[simp, grind =]
theorem quadratureTermP_left_ray (vxx : ℝ → ℝ → ℝ) {Δx Δt : ℝ} (h : Δt = Δx)
    (l : ℤ) (k k' : ℕ) :
    quadratureTermP vxx Δx Δt l (-(k' : ℤ)) k k' = 0 := by
  rw [quadratureTermP_def, h]
  simp

/-- Rescaled unit-interval form of the backwards-light-cone slice integral for $t' > 0$:
$\frac{1}{t'^2} \int_{-t'}^{t'} \sqrt{t'^2 - x'^2}\,v_{xx}(x_0 - x', t_0 - t')\,dx' =
\int_{-1}^1 \sqrt{1 - s^2}\,v_{xx}(x_0 - t' s, t_0 - t')\,ds$. -/
theorem coneSliceIntegral_eq_unit_interval (vxx : ℝ → ℝ → ℝ) (x₀ t₀ : ℝ) {t' : ℝ}
    (ht' : 0 < t') :
    (1 / t' ^ 2) *
        (∫ x' in (-t')..t', Real.sqrt (t' ^ 2 - x' ^ 2) * vxx (x₀ - x') (t₀ - t')) =
      ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) * vxx (x₀ - t' * s) (t₀ - t') := by
  have ht'_ne : t' ≠ 0 := ht'.ne'
  have hsub := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
    (fun x' : ℝ ↦ Real.sqrt (t' ^ 2 - x' ^ 2) * vxx (x₀ - x') (t₀ - t')) ht'_ne
  rw [mul_neg_one, mul_one, smul_eq_mul] at hsub
  have hmul := congrArg (t' * ·) hsub
  rw [mul_inv_cancel_left₀ ht'_ne] at hmul
  rw [← hmul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hsq : t' ^ 2 - (t' * s) ^ 2 = t' ^ 2 * (1 - s ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg t'), Real.sqrt_sq ht'.le]
  field_simp [ht'_ne]

/-- Cone-tip removable-singularity limit: for jointly continuous $v_{xx} : \mathbb{R} \to
\mathbb{R} \to \mathbb{R}$,
$\lim_{t' \to 0^+} \frac{1}{t'^2} \int_{-t'}^{t'} \sqrt{t'^2 - x'^2}\,
v_{xx}(x_0 - x', t_0 - t')\,dx' = \frac{\pi}{2}\,v_{xx}(x_0, t_0)$. -/
theorem tendsto_coneTip_slice {vxx : ℝ → ℝ → ℝ} (hvxx : Continuous (Function.uncurry vxx))
    (x₀ t₀ : ℝ) :
    Tendsto
      (fun t' : ℝ ↦ (1 / t' ^ 2) *
        ∫ x' in (-t')..t', Real.sqrt (t' ^ 2 - x' ^ 2) * vxx (x₀ - x') (t₀ - t'))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 ((Real.pi / 2) * vxx x₀ t₀)) := by
  let ψ : ℝ → ℝ := fun t' ↦
    ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) * vxx (x₀ - t' * s) (t₀ - t')
  let K : Set (ℝ × ℝ) := Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc (t₀ - 1) (t₀ + 1)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc (s := Icc (x₀ - 1) (x₀ + 1))
    (t := Icc (t₀ - 1) (t₀ + 1))).exists_bound_of_continuousOn hvxx.continuousOn
  have hψ_cont : ContinuousAt ψ 0 := by
    refine intervalIntegral.continuousAt_of_dominated_interval
      (F := fun t' s ↦ Real.sqrt (1 - s ^ 2) * vxx (x₀ - t' * s) (t₀ - t'))
      (bound := fun _ ↦ max M 0) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun t' ↦ Continuous.aestronglyMeasurable ?_
      have hc : Continuous (fun s : ℝ ↦ vxx (x₀ - t' * s) (t₀ - t')) :=
        hvxx.comp ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk
          continuous_const)
      exact (by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)).mul hc
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t' ht'
      refine Eventually.of_forall fun s hs ↦ ?_
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht'
      have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2⟩
      have hts : |t' * s| ≤ 1 := by
        rw [abs_mul]
        calc |t'| * |s| ≤ 1 * 1 := by
              gcongr
              · exact (abs_lt.mpr ht').le
          _ = 1 := mul_one 1
      rw [abs_le] at hts
      have hmem : (x₀ - t' * s, t₀ - t') ∈ K :=
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith [ht'.1, ht'.2], by linarith [ht'.1, ht'.2]⟩⟩
      have hrt : Real.sqrt (1 - s ^ 2) ≤ 1 :=
        Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg s])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.norm_eq_abs]
      calc Real.sqrt (1 - s ^ 2) * ‖Function.uncurry vxx (x₀ - t' * s, t₀ - t')‖
          ≤ 1 * max M 0 := mul_le_mul hrt ((hM _ hmem).trans (le_max_left M 0))
              (norm_nonneg _) zero_le_one
        _ = max M 0 := one_mul _
    · refine Eventually.of_forall fun s _ ↦ ?_
      have hc : Continuous (fun t' : ℝ ↦ vxx (x₀ - t' * s) (t₀ - t')) :=
        hvxx.comp ((continuous_const.sub (continuous_id.mul continuous_const)).prodMk
          (continuous_const.sub continuous_id))
      exact continuous_const.continuousAt.mul hc.continuousAt
  have hψ0 : ψ 0 = (Real.pi / 2) * vxx x₀ t₀ := by
    dsimp [ψ]
    simp only [zero_mul, sub_zero, intervalIntegral.integral_mul_const, integral_sqrt_one_sub_sq]
  have htend : Tendsto ψ (nhdsWithin 0 (Ioi 0)) (𝓝 ((Real.pi / 2) * vxx x₀ t₀)) := by
    rw [← hψ0]
    exact hψ_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t' (ht' : 0 < t')
  exact (coneSliceIntegral_eq_unit_interval vxx x₀ t₀ ht').symm

/-- Inner trapezoidal slice approximation $G(l, k, k')$ of the horizontal cone integral, using
the exact cone-tip limit $\frac{\pi}{2} v_{xx}(l \Delta x, k \Delta t)$ at $k' = 0$ and the
composite trapezoidal rule on $[-k' \Delta x, k' \Delta x]$ for $k' \ge 1$. -/
def sliceQuadratureG (vxx : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k k' : ℕ) : ℝ :=
  if k' = 0 then
    (Real.pi / 2) * vxx (l * Δx) (k * Δt)
  else
    (Δx / ((k' : ℝ) ^ 2 * Δt ^ 2)) *
      (quadratureTermP vxx Δx Δt l (k' : ℤ) k k' / 2 +
        quadratureTermP vxx Δx Δt l (-(k' : ℤ)) k k' / 2 +
        ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
          quadratureTermP vxx Δx Δt l l' k k')

/-- Definitional unfolding of `sliceQuadratureG`. -/
theorem sliceQuadratureG_def (vxx : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k k' : ℕ) :
    sliceQuadratureG vxx Δx Δt l k k' =
      if k' = 0 then
        (Real.pi / 2) * vxx (l * Δx) (k * Δt)
      else
        (Δx / ((k' : ℝ) ^ 2 * Δt ^ 2)) *
          (quadratureTermP vxx Δx Δt l (k' : ℤ) k k' / 2 +
            quadratureTermP vxx Δx Δt l (-(k' : ℤ)) k k' / 2 +
            ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
              quadratureTermP vxx Δx Δt l l' k k') := rfl

/-- Outer composite trapezoidal approximation
$\Delta t \left(\frac{G(l, k, 0)}{2} + \frac{G(l, k, k)}{2} +
\sum_{k' = 1}^{k - 1} G(l, k, k')\right)$ of the light-cone integral operator. -/
def outerTrapezoidalF (vxx : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) : ℝ :=
  Δt * (sliceQuadratureG vxx Δx Δt l k 0 / 2 +
    sliceQuadratureG vxx Δx Δt l k k / 2 +
    ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), sliceQuadratureG vxx Δx Δt l k k')

/-- Definitional unfolding of `outerTrapezoidalF`. -/
theorem outerTrapezoidalF_def (vxx : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) :
    outerTrapezoidalF vxx Δx Δt l k =
      Δt * (sliceQuadratureG vxx Δx Δt l k 0 / 2 +
        sliceQuadratureG vxx Δx Δt l k k / 2 +
        ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), sliceQuadratureG vxx Δx Δt l k k') := rfl

/-- Simplified light-cone quadrature formula $F_{l, k}$ from a given spatial second-derivative
field $v_{xx}$:
$\frac{\pi \Delta t}{4} v_{xx}(l \Delta x, k \Delta t) + \Delta x \sum_{k' = 1}^{k - 1}
\frac{1}{k'^2} \sum_{l' = -k' + 1}^{k' - 1} \sqrt{k'^2 - l'^2}\,
v_{xx}((l - l') \Delta x, (k - k') \Delta t)$. -/
def fdIntegralApproxFromVxx (vxx : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) : ℝ :=
  (Real.pi * Δt / 4) * vxx (l * Δx) (k * Δt) +
    Δx * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), (1 / (k' : ℝ) ^ 2) *
      ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
        Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
          vxx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt)

/-- Definitional unfolding of `fdIntegralApproxFromVxx`. -/
theorem fdIntegralApproxFromVxx_def (vxx : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) :
    fdIntegralApproxFromVxx vxx Δx Δt l k =
      (Real.pi * Δt / 4) * vxx (l * Δx) (k * Δt) +
        Δx * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), (1 / (k' : ℝ) ^ 2) *
          ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
              vxx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt) := rfl

/-- Vanishing of `fdIntegralApproxFromVxx` at $k = 0$ when $v_{xx}(\cdot, 0) = 0$. -/
@[simp, grind =]
theorem fdIntegralApproxFromVxx_zero {vxx : ℝ → ℝ → ℝ} (h0 : ∀ x, vxx x 0 = 0)
    (Δx Δt : ℝ) (l : ℤ) :
    fdIntegralApproxFromVxx vxx Δx Δt l 0 = 0 := by
  simp [fdIntegralApproxFromVxx_def, h0]

/-- Reduction of `outerTrapezoidalF` to `fdIntegralApproxFromVxx` whenever $1 \le k$,
$\Delta t = \Delta x > 0$, and $v_{xx}(\cdot, 0) = 0$. -/
theorem outerTrapezoidalF_eq_fdIntegralApproxFromVxx {vxx : ℝ → ℝ → ℝ} {Δx Δt : ℝ}
    {l : ℤ} {k : ℕ} (hk : 1 ≤ k) (hstep : Δt = Δx) (hΔx : 0 < Δx)
    (h0 : ∀ x, vxx x 0 = 0) :
    outerTrapezoidalF vxx Δx Δt l k = fdIntegralApproxFromVxx vxx Δx Δt l k := by
  have hk_ne : k ≠ 0 := by omega
  have hΔx_ne : Δx ≠ 0 := hΔx.ne'
  rw [outerTrapezoidalF_def, fdIntegralApproxFromVxx_def, hstep]
  have hG0 : sliceQuadratureG vxx Δx Δx l k 0 = (Real.pi / 2) * vxx (l * Δx) (k * Δx) := by
    simp [sliceQuadratureG_def]
  have hGk : sliceQuadratureG vxx Δx Δx l k k = 0 := by
    simp [sliceQuadratureG_def, hk_ne, quadratureTermP_def, h0]
  rw [hG0, hGk, zero_div, add_zero, mul_add]
  congr 1
  · ring
  · congr 1
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hk'_ne : k' ≠ 0 := by
      rw [Finset.mem_Icc] at hk'
      omega
    rw [sliceQuadratureG_def]
    split_ifs with hzero
    · exact absurd hzero hk'_ne
    rw [quadratureTermP_right_ray vxx rfl, quadratureTermP_left_ray vxx rfl]
    simp only [zero_div, add_zero, zero_add]
    have hsum :
        ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            quadratureTermP vxx Δx Δx l l' k k' =
          Δx * ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
              vxx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δx) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [quadratureTermP_def]
      have hsq : (k' : ℝ) ^ 2 * Δx ^ 2 - (l' : ℝ) ^ 2 * Δx ^ 2 =
          Δx ^ 2 * ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) := by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg Δx), Real.sqrt_sq hΔx.le]
      ring
    rw [hsum]
    field_simp [hΔx_ne]

/-- Full finite-difference approximation $F_{l, k}$ of the nondimensional light-cone operator
$\Phi[v](l \Delta x, k \Delta t)$ obtained by substituting discrete central spatial differences
`centralDiffXX v Δx` into `fdIntegralApproxFromVxx`. -/
def fdIntegralApprox (v : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) : ℝ :=
  fdIntegralApproxFromVxx (centralDiffXX v Δx) Δx Δt l k

/-- Definitional unfolding of `fdIntegralApprox`. -/
theorem fdIntegralApprox_def (v : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) :
    fdIntegralApprox v Δx Δt l k = fdIntegralApproxFromVxx (centralDiffXX v Δx) Δx Δt l k := rfl

/-- Discrete grid version of $F_{l, k}$ acting directly on a grid history
$V : \mathbb{N} \to \mathbb{Z} \to \mathbb{R}$. -/
def gridIntegralApprox (V : ℕ → ℤ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) : ℝ :=
  (Real.pi * Δt / 4) * gridDiffXX (V k) Δx l +
    Δx * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), (1 / (k' : ℝ) ^ 2) *
      ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
        Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) * gridDiffXX (V (k - k')) Δx (l - l')

/-- Definitional unfolding of `gridIntegralApprox`. -/
theorem gridIntegralApprox_def (V : ℕ → ℤ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) :
    gridIntegralApprox V Δx Δt l k =
      (Real.pi * Δt / 4) * gridDiffXX (V k) Δx l +
        Δx * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), (1 / (k' : ℝ) ^ 2) *
          ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
              gridDiffXX (V (k - k')) Δx (l - l') := rfl

/-- Exact agreement between `gridIntegralApprox` on sampled grid values and `fdIntegralApprox`. -/
@[simp]
theorem gridIntegralApprox_sample_eq_fdIntegralApprox (v : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ)
    (k : ℕ) :
    gridIntegralApprox (fun m j ↦ v ((j : ℝ) * Δx) ((m : ℝ) * Δt)) Δx Δt l k =
      fdIntegralApprox v Δx Δt l k := by
  rw [gridIntegralApprox_def, fdIntegralApprox_def, fdIntegralApproxFromVxx_def,
    gridDiffXX_sample_eq_centralDiffXX]
  congr 2
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  rw [Finset.mem_Icc] at hk'
  have hk_ge : k' ≤ k := by omega
  congr 1
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [gridDiffXX_sample_eq_centralDiffXX]
  have ht : ((k - k' : ℕ) : ℝ) * Δt = ((k - k' : ℤ) : ℝ) * Δt := by
    rw [Nat.cast_sub hk_ge]
    push_cast
    rfl
  rw [ht]

/-- Executable recursive finite-difference solver for the reduced initial-value problem:
$v_{l, 0} = 0$, $v_{l, 1}$ is initialized by ghost-layer elimination from
$Q_l = j_0(l \Delta x, 0)$, and $v_{l, k + 2}$ marches forward explicitly using `gridDiffXX`
over the backwards light cone. -/
def fdGridSolution (τ : ℝ≥0∞) (D R : ℝ → ℝ → ℝ) (Q : ℝ → ℝ) (Δx Δt : ℝ) : ℕ → ℤ → ℝ
  | 0, _ => 0
  | 1, l =>
      (Δt ^ 2 / 2) * (R (l * Δx) 0 - 2 * Δt * fdCoeffAMinus τ D Δx Δt l 0 * Q (l * Δx))
  | k + 2, l =>
      let m := k + 1
      let vCurr : ℤ → ℝ := fun j ↦ fdGridSolution τ D R Q Δx Δt m j
      let vPrev : ℝ := fdGridSolution τ D R Q Δx Δt k l
      let Flm : ℝ :=
        (Real.pi * Δt / 4) * gridDiffXX vCurr Δx l +
          Δx * ∑ k' ∈ (Finset.Icc (1 : ℕ) k).attach, (1 / (k'.1 : ℝ) ^ 2) *
            ∑ l' ∈ Finset.Icc (-(k'.1 : ℤ) + 1) ((k'.1 : ℤ) - 1),
              Real.sqrt ((k'.1 : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                gridDiffXX (fun j ↦ fdGridSolution τ D R Q Δx Δt (m - k'.1) j) Δx (l - l')
      (1 / fdCoeffAPlus τ D Δx Δt l m) *
        (R (l * Δx) (m * Δt) - fdCoeffB D Δx Δt l m * Flm +
          (2 / Δt ^ 2) * vCurr l + fdCoeffAMinus τ D Δx Δt l m * vPrev)
termination_by k _ => k
decreasing_by
  · omega
  · omega
  · have hk' := Finset.mem_Icc.mp k'.2
    omega

/-- Initial-layer vanishing $v_{l, 0} = 0$ of `fdGridSolution`. -/
@[simp, grind =]
theorem fdGridSolution_zero (τ : ℝ≥0∞) (D R : ℝ → ℝ → ℝ) (Q : ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) :
    fdGridSolution τ D R Q Δx Δt 0 l = 0 := by
  simp [fdGridSolution]

/-- First-layer initialization formula of `fdGridSolution` at $k = 1$. -/
@[simp, grind =]
theorem fdGridSolution_one (τ : ℝ≥0∞) (D R : ℝ → ℝ → ℝ) (Q : ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) :
    fdGridSolution τ D R Q Δx Δt 1 l =
      (Δt ^ 2 / 2) * (R (l * Δx) 0 - 2 * Δt * fdCoeffAMinus τ D Δx Δt l 0 * Q (l * Δx)) := by
  simp [fdGridSolution]

/-- Explicit time-marching recurrence of `fdGridSolution` at layer $k + 2$ in terms of
`gridIntegralApprox`. -/
theorem fdGridSolution_add_two (τ : ℝ≥0∞) (D R : ℝ → ℝ → ℝ) (Q : ℝ → ℝ) (Δx Δt : ℝ)
    (k : ℕ) (l : ℤ) :
    fdGridSolution τ D R Q Δx Δt (k + 2) l =
      (1 / fdCoeffAPlus τ D Δx Δt l (k + 1)) *
        (R (l * Δx) (((k + 1 : ℕ) : ℝ) * Δt) -
          fdCoeffB D Δx Δt l (k + 1) *
            gridIntegralApprox (fdGridSolution τ D R Q Δx Δt) Δx Δt l (k + 1) +
          (2 / Δt ^ 2) * fdGridSolution τ D R Q Δx Δt (k + 1) l +
          fdCoeffAMinus τ D Δx Δt l (k + 1) * fdGridSolution τ D R Q Δx Δt k l) := by
  conv_lhs => rw [fdGridSolution]
  dsimp only
  rw [gridIntegralApprox_def, Nat.add_sub_cancel]
  have hsum :
      (∑ k' ∈ (Finset.Icc (1 : ℕ) k).attach, (1 / (k'.1 : ℝ) ^ 2) *
          ∑ l' ∈ Finset.Icc (-(k'.1 : ℤ) + 1) ((k'.1 : ℤ) - 1),
            Real.sqrt ((k'.1 : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
              gridDiffXX (fun j ↦ fdGridSolution τ D R Q Δx Δt (k + 1 - k'.1) j) Δx (l - l')) =
        ∑ k' ∈ Finset.Icc (1 : ℕ) k, (1 / (k' : ℝ) ^ 2) *
          ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
              gridDiffXX (fdGridSolution τ D R Q Δx Δt (k + 1 - k')) Δx (l - l') :=
    Finset.sum_attach (Finset.Icc (1 : ℕ) k) fun k' ↦ (1 / (k' : ℝ) ^ 2) *
      ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
        Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
          gridDiffXX (fdGridSolution τ D R Q Δx Δt (k + 1 - k')) Δx (l - l')
  rw [hsum]

/-- Causal trapezoidal locality of `fdGridSolution`: if two coefficient/source/initial-velocity
triples $(D_1, R_1, Q_1)$ and $(D_2, R_2, Q_2)$ agree at all grid nodes of `inTrapezoidGrid M₁ N`,
then `fdGridSolution` produces identical values at every $(l, k)$ in `inTrapezoidGrid M₁ N`
without requiring artificial boundary conditions at $|x| = M_1 \Delta x$. -/
theorem fdGridSolution_congr_inTrapezoidGrid (τ : ℝ≥0∞)
    {D₁ D₂ R₁ R₂ : ℝ → ℝ → ℝ} {Q₁ Q₂ : ℝ → ℝ} {Δx Δt : ℝ} {M₁ N : ℕ}
    (hD : ∀ l k, inTrapezoidGrid M₁ N l k → D₁ (l * Δx) (k * Δt) = D₂ (l * Δx) (k * Δt))
    (hR : ∀ l k, inTrapezoidGrid M₁ N l k → R₁ (l * Δx) (k * Δt) = R₂ (l * Δx) (k * Δt))
    (hQ : ∀ l, inTrapezoidGrid M₁ N l 0 → Q₁ (l * Δx) = Q₂ (l * Δx)) :
    ∀ k l, inTrapezoidGrid M₁ N l k →
      fdGridSolution τ D₁ R₁ Q₁ Δx Δt k l = fdGridSolution τ D₂ R₂ Q₂ Δx Δt k l := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · intro l _; simp
    · intro l hl1
      have hl0 : inTrapezoidGrid M₁ N l 0 := inTrapezoidGrid_of_succ hl1
      have hR0 : R₁ (l * Δx) 0 = R₂ (l * Δx) 0 := by simpa using hR l 0 hl0
      have hD0 : D₁ (l * Δx) 0 = D₂ (l * Δx) 0 := by simpa using hD l 0 hl0
      have hAM : fdCoeffAMinus τ D₁ Δx Δt l 0 = fdCoeffAMinus τ D₂ Δx Δt l 0 := by
        simp [fdCoeffAMinus_def, fdCoeffA_def, hD0]
      rw [fdGridSolution_one, fdGridSolution_one, hR0, hAM, hQ l hl0]
    · intro l hlk2
      obtain ⟨⟨hlk1, hlk0_imp⟩, ⟨hlm1, _, hlp1⟩, hcone⟩ := inTrapezoidGrid_causal_closure hlk2
      have hlk0 : inTrapezoidGrid M₁ N l k := by
        simpa using hlk0_imp (Nat.succ_le_succ (Nat.zero_le k))
      have hD1 := hD l (k + 1) hlk1
      have hR1 := hR l (k + 1) hlk1
      have hAP : fdCoeffAPlus τ D₁ Δx Δt l (k + 1) = fdCoeffAPlus τ D₂ Δx Δt l (k + 1) := by
        rw [fdCoeffAPlus_def, fdCoeffAPlus_def, fdCoeffA_def, fdCoeffA_def, hD1]
      have hAM : fdCoeffAMinus τ D₁ Δx Δt l (k + 1) = fdCoeffAMinus τ D₂ Δx Δt l (k + 1) := by
        rw [fdCoeffAMinus_def, fdCoeffAMinus_def, fdCoeffA_def, fdCoeffA_def, hD1]
      have hB : fdCoeffB D₁ Δx Δt l (k + 1) = fdCoeffB D₂ Δx Δt l (k + 1) := by
        rw [fdCoeffB_def, fdCoeffB_def, hD1]
      have hv_curr : fdGridSolution τ D₁ R₁ Q₁ Δx Δt (k + 1) l =
          fdGridSolution τ D₂ R₂ Q₂ Δx Δt (k + 1) l := ih (k + 1) (by omega) l hlk1
      have hv_prev : fdGridSolution τ D₁ R₁ Q₁ Δx Δt k l =
          fdGridSolution τ D₂ R₂ Q₂ Δx Δt k l := ih k (by omega) l hlk0
      have hdiff_tip :
          gridDiffXX (fdGridSolution τ D₁ R₁ Q₁ Δx Δt (k + 1)) Δx l =
            gridDiffXX (fdGridSolution τ D₂ R₂ Q₂ Δx Δt (k + 1)) Δx l := by
        rw [gridDiffXX_def, gridDiffXX_def,
          ih (k + 1) (by omega) (l + 1) hlp1,
          ih (k + 1) (by omega) (l - 1) hlm1,
          hv_curr]
      have hF :
          gridIntegralApprox (fdGridSolution τ D₁ R₁ Q₁ Δx Δt) Δx Δt l (k + 1) =
            gridIntegralApprox (fdGridSolution τ D₂ R₂ Q₂ Δx Δt) Δx Δt l (k + 1) := by
        rw [gridIntegralApprox_def, gridIntegralApprox_def, hdiff_tip]
        congr 2
        refine Finset.sum_congr rfl fun k' hk' ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun l' hl' ↦ ?_
        congr 1
        have hk'_lt : k + 1 - k' < k + 2 := by
          have := (Finset.mem_Icc.mp hk').1
          omega
        have hp1 : inTrapezoidGrid M₁ N (l - l' + 1) (k + 1 - k') :=
          hcone k' hk' l' hl' 1 (by simp)
        have hm1 : inTrapezoidGrid M₁ N (l - l' - 1) (k + 1 - k') := by
          simpa [sub_eq_add_neg] using hcone k' hk' l' hl' (-1) (by simp)
        have h0 : inTrapezoidGrid M₁ N (l - l') (k + 1 - k') := by
          simpa using hcone k' hk' l' hl' 0 (by simp)
        rw [gridDiffXX_def, gridDiffXX_def,
          ih _ hk'_lt _ hp1, ih _ hk'_lt _ hm1, ih _ hk'_lt _ h0]
      rw [fdGridSolution_add_two, fdGridSolution_add_two, hAP, hR1, hB, hF, hv_curr, hAM, hv_prev]

/-- Target-interval locality at final time $k = N$: agreeing data on `inTrapezoidGrid M₁ N`
determine $v_{l, N}$ identically for all $|l| \le M_1$. -/
theorem fdGridSolution_congr_top (τ : ℝ≥0∞)
    {D₁ D₂ R₁ R₂ : ℝ → ℝ → ℝ} {Q₁ Q₂ : ℝ → ℝ} {Δx Δt : ℝ} {M₁ N : ℕ}
    (hD : ∀ l k, inTrapezoidGrid M₁ N l k → D₁ (l * Δx) (k * Δt) = D₂ (l * Δx) (k * Δt))
    (hR : ∀ l k, inTrapezoidGrid M₁ N l k → R₁ (l * Δx) (k * Δt) = R₂ (l * Δx) (k * Δt))
    (hQ : ∀ l, inTrapezoidGrid M₁ N l 0 → Q₁ (l * Δx) = Q₂ (l * Δx))
    {l : ℤ} (hl : |l| ≤ (M₁ : ℤ)) :
    fdGridSolution τ D₁ R₁ Q₁ Δx Δt N l = fdGridSolution τ D₂ R₂ Q₂ Δx Δt N l :=
  fdGridSolution_congr_inTrapezoidGrid τ hD hR hQ N l ((inTrapezoidGrid_top_iff M₁ N l).mpr hl)

end Papers.arxiv_2506_11390

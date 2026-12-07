module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, Le Xuan Dong, Vu Trong
   Luong, Nguyen Duong Toan, "Traveling waves in nonclassical diffusion equations",
   arXiv:2510.22349, https://arxiv.org/abs/2510.22349. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22349.Applications
public import Papers.arxiv_2510_22349.DelayedCharacteristic
public import Papers.arxiv_2510_22349.Errata.GreenCounterexample
public import Papers.arxiv_2510_22349.Errata.PiecewiseJump
public import Papers.arxiv_2510_22349.UpperLowerSolutions

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Source Discrepancies and Sharp Counterexamples

This module formalizes concrete mathematical counterexamples for each discrepancy in Barker,
Dong, Luong, and Toan, "Traveling waves in nonclassical diffusion equations" (`arXiv:2510.22349`),
using the genuine spaces and operators from Sections 2–4:

1. **Quasi-monotonicity order in `(C2)` and `(C1)` in Lemma 3.1** (lines 593–600, 620–624):
   `CondC2CompiledOrder` captures the printed order `0 ≤ φ(s) ≤ ψ(s) ≤ K` in Eq. (3.5) and
   is shown incompatible with `(C1)` when `β > 0`
   (`erratum_condC2_compiled_order_contradicts_condC1`), while omitting `(C1)` violates the
   upper bound `H(ϕ) ≤ β K` of Lemma 3.1(i) (`erratum_lemma_3_1_without_condC1`).
2. **Sign of `-G` and differential-inequality converse in Lemma 3.5**
   (lines 768–793): for `(c, D, β) = (2, 1, 6)` (whose characteristic polynomial has real root
   `3 / 2` and complex conjugate roots `-1 ± I`), the Green kernel changes sign and an upper
   solution `ϕ ∈ BC^3(ℝ, [0, 1])` can satisfy `ϕ 0 < F(ϕ)(0)`
   (`erratum_upperSolution_without_green_sign`, in `Errata.GreenCounterexample`), while even when
   `-G > 0` the differential inequality converse fails (`erratum_upperSolution_converse_fails`,
   `erratum_lowerSolution_converse_fails`).
3. **Non-closedness of `Γ` in `B_μ(ℝ, ℝ)` for `μ > 0`** (Lemma 3.7(2), lines 993–1001):
   translated ramps `ϕ_n(ξ) = max 0 (min K (K (ξ - n)))` belong to `Γ` and converge to `0` in
   `B_μ(ℝ, ℝ)`, whereas `0 ∉ Γ` (`erratum_gamma_not_closed_in_weighted_space`).
4. **Piecewise integration-by-parts jump sign, cornered supersolutions, and `ϕ''` jump sign**
   (Lemma 3.14, lines 1444–1546, and Theorem 3.15–Lemma 3.18, lines 1550–1707):
   the boundary jump at a corner `t₁ = 0` carries `+D G(t - t₁)` rather than `-D G(t - t₁)` (and
   the integral equals `+ϕ(t)` plus the jump term rather than `-ϕ(t)` plus the jump term,
   `erratum_piecewise_jump_sign` in `Errata.PiecewiseJump`), allowing a cornered supersolution
   `overline_ϕ` with `overline_ϕ'(0^+) < overline_ϕ'(0^-)` to satisfy
   `overline_ϕ(7 / 2) < F(overline_ϕ)(7 / 2)` (`erratum_cornered_supersolution_exceeds_F`
   in `Errata.PiecewiseJump`), and allowing even a monotone `BC^1` quasi lower solution
   `underline_ϕ ∈ Γ` with `underline_ϕ''(0^+) < underline_ϕ''(0^-)` to satisfy
   `F(underline_ϕ)(0) < underline_ϕ(0)` (`erratum_quasiLower_without_dd_jump_violates_F`).
5. **Non-delayed characteristic roots** (Lemma 4.1, lines 1782–1791):
   for `(c, D) = (1, 1)`, `Δ₀(λ) ≥ 22 / 27` for all `λ ≥ 0`, so no positive real root exists
   (`erratum_nondelay_root_counterexample`).
6. **Multiple negative roots for positive delay** (Lemma 4.2, lines 1810–1813):
   for `(c, D, r) = (4, 1, 1 / 100)`, `Δ_r` has at least two distinct negative real roots
   (`erratum_delay_multiple_negative_roots`).
7. **Global Lipschitz failure in `(C2)` for the delayed logistic reaction** (lines 1828–1839):
   `delayedLogisticReaction` is Lipschitz only on `[0, 1]`-valued histories and fails global
   Lipschitzness on `HistorySpace τ = C([-τ, 0], ℝ)`
   (`erratum_delayedLogistic_not_globally_lipschitz`), repaired by `[0, 1]`-clamping
   (`delayedLogisticReactionClamped` in `Applications`).

## Main declarations

* `Papers.arxiv_2510_22349.CondC2CompiledOrder`,
  `Papers.arxiv_2510_22349.erratum_condC2_compiled_order_contradicts_condC1`,
  `Papers.arxiv_2510_22349.erratum_lemma_3_1_without_condC1`.
* `Papers.arxiv_2510_22349.erratum_upperSolution_without_green_sign`,
  `Papers.arxiv_2510_22349.erratum_upperSolution_converse_fails`,
  `Papers.arxiv_2510_22349.erratum_lowerSolution_converse_fails`.
* `Papers.arxiv_2510_22349.erratum_gamma_not_closed_in_weighted_space`.
* `Papers.arxiv_2510_22349.erratum_piecewise_jump_sign`,
  `Papers.arxiv_2510_22349.erratum_cornered_supersolution_exceeds_F`,
  `Papers.arxiv_2510_22349.erratum_quasiLower_without_dd_jump_violates_F`.
* `Papers.arxiv_2510_22349.erratum_nondelay_root_counterexample`,
  `Papers.arxiv_2510_22349.erratum_delay_multiple_negative_roots`.
* `Papers.arxiv_2510_22349.erratum_delayedLogistic_not_globally_lipschitz`.

## Source correspondence

* Section 3 (*Main Results*, lines 593–624, 768–793, 993–1001, 1444–1707) and Section 4
  (*Applications*, lines 1782–1839) of `Traveling_waves_in_nonclassical_diffusion_equations.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_22349

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Interval Topology

/-! ### Erratum 1: Order Reversal in `(C2)` and `(C1)` Hypothesis in Lemma 3.1 -/

section Erratum1

/-- Literal printed inequality from Eq. (3.5) (lines 620–624), ordering `0 ≤ φ s ≤ ψ s ≤ K`. -/
@[expose] def CondC2CompiledOrder (c : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (K β : ℝ) (f : HistorySpace τ → ℝ) : Prop :=
  ∀ φ ψ : HistorySpace (c * τ), (∀ s, 0 ≤ φ s ∧ φ s ≤ ψ s ∧ ψ s ≤ K) →
    0 ≤ scaledReaction c hc hτ f φ - scaledReaction c hc hτ f ψ +
      β * (φ ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩ -
        ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩)

/-- Definitional expansion of `CondC2CompiledOrder`. -/
theorem condC2CompiledOrder_def (c : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (K β : ℝ) (f : HistorySpace τ → ℝ) :
    CondC2CompiledOrder c hc hτ K β f =
      (∀ φ ψ : HistorySpace (c * τ), (∀ s, 0 ≤ φ s ∧ φ s ≤ ψ s ∧ ψ s ≤ K) →
        0 ≤ scaledReaction c hc hτ f φ - scaledReaction c hc hτ f ψ +
          β * (φ ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩ -
            ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩)) :=
  rfl

/-- Characterization of `CondC2CompiledOrder`. -/
@[simp, grind =]
theorem condC2CompiledOrder_iff (c : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (K β : ℝ) (f : HistorySpace τ → ℝ) :
    CondC2CompiledOrder c hc hτ K β f ↔
      ∀ φ ψ : HistorySpace (c * τ), (∀ s, 0 ≤ φ s ∧ φ s ≤ ψ s ∧ ψ s ≤ K) →
        0 ≤ scaledReaction c hc hτ f φ - scaledReaction c hc hτ f ψ +
          β * (φ ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩ -
            ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩) :=
  Iff.rfl

/-- The literal order `0 ≤ φ s ≤ ψ s ≤ K` in Eq. (3.5) contradicts `(C1)` for any `β > 0`. -/
theorem erratum_condC2_compiled_order_contradicts_condC1
    {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ)
    {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC1 : CondC1 hτ K f) (hC2 : CondC2CompiledOrder c hc hτ K β f) : False := by
  let z₀ : Set.Icc (-(c * τ)) 0 := ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩
  let φ : HistorySpace (c * τ) := ContinuousMap.const _ 0
  let ψ : HistorySpace (c * τ) := ContinuousMap.const _ (K / 2)
  have hK : 0 < K := hC1.1
  have hord : ∀ s : Set.Icc (-(c * τ)) 0, 0 ≤ φ s ∧ φ s ≤ ψ s ∧ ψ s ≤ K := fun _ ↦
    ⟨le_rfl, (half_pos hK).le, (half_lt_self hK).le⟩
  have hineq := hC2 φ ψ hord
  rw [scaledReaction_const, scaledReaction_const, hC1.2.1] at hineq
  have hfpos : 0 < f (ContinuousMap.const _ (K / 2)) :=
    hC1.2.2.2 (K / 2) (half_pos hK) (half_lt_self hK)
  have hval : φ z₀ - ψ z₀ = -(K / 2) := by simp [φ, ψ]
  rw [hval] at hineq
  have hneg : β * -(K / 2) < 0 := mul_neg_of_pos_of_neg hβ (neg_neg_of_pos (half_pos hK))
  linarith

private noncomputable def stdLogisticProfile (ξ : ℝ) : ℝ :=
  (1 + Real.exp (-ξ))⁻¹

private lemma stdLogisticProfile_mem_gamma : stdLogisticProfile ∈ Gamma 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Continuous.inv₀ (continuous_const.add (Real.continuous_exp.comp continuous_neg)) ?_
    intro ξ
    positivity
  · intro x y hxy
    have hpos : 0 < 1 + Real.exp (-y) := by positivity
    have hle : 1 + Real.exp (-y) ≤ 1 + Real.exp (-x) :=
      add_le_add_right (Real.exp_le_exp.mpr (neg_le_neg hxy)) 1
    exact inv_anti₀ hpos hle
  · have h1 : Filter.Tendsto (fun ξ : ℝ ↦ 1 + Real.exp (-ξ)) Filter.atBot Filter.atTop :=
      tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
    exact tendsto_inv_atTop_zero.comp h1
  · have h1 : Filter.Tendsto (fun ξ : ℝ ↦ 1 + Real.exp (-ξ)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    have hinv := h1.inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simp only [add_zero, inv_one] at hinv
    exact hinv

/-- Without `(C1)`, `(C2)` alone does not imply `H(ϕ)(ξ) ≤ β K` for `ϕ ∈ Γ`: for `f ≡ 1` and
`K = β = 1`, `(C2)` holds while `H(ϕ)(ξ) = ϕ(ξ) + 1 > 1` whenever `ϕ(ξ) > 0`. -/
theorem erratum_lemma_3_1_without_condC1_at
    {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ) :
    CondC2 c hc hτ 1 1 (fun _ ↦ (1 : ℝ)) ∧
    ∀ (ϕ : ℝ → ℝ) (hϕ : ϕ ∈ Gamma 1) (ξ : ℝ),
      0 < ϕ ξ → 1 * 1 < H_op c 1 hc hτ (fun _ ↦ (1 : ℝ)) ϕ hϕ.1 ξ := by
  refine ⟨⟨⟨1, one_pos, LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp⟩, one_pos, ?_⟩, ?_⟩
  · intro φ ψ hord
    let z₀ : Set.Icc (-(c * τ)) 0 := ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩
    have hle : ψ z₀ ≤ φ z₀ := (hord z₀).2.1
    simp only [scaledReaction_apply, sub_self, zero_add, one_mul]
    linarith
  · intro ϕ hϕ ξ hpos
    rw [H_op_apply, scaledReaction_apply]
    linarith

/-- Existential witness showing Lemma 3.1(i) fails without `(C1)`. -/
theorem erratum_lemma_3_1_without_condC1 :
    ∃ (c : ℝ) (hc : 0 < c) (τ : ℝ) (hτ : 0 ≤ τ) (K β : ℝ)
      (f : HistorySpace τ → ℝ),
      0 < K ∧ CondC2 c hc hτ K β f ∧
      ∃ (ϕ : ℝ → ℝ) (hϕ : ϕ ∈ Gamma K) (ξ : ℝ),
        β * K < H_op c β hc hτ f ϕ hϕ.1 ξ := by
  obtain ⟨hC2, hgt⟩ := erratum_lemma_3_1_without_condC1_at zero_lt_one le_rfl
  refine ⟨1, zero_lt_one, 0, le_rfl, 1, 1, fun _ ↦ 1, one_pos, hC2,
    stdLogisticProfile, stdLogisticProfile_mem_gamma, 0, hgt _ stdLogisticProfile_mem_gamma 0 ?_⟩
  norm_num [stdLogisticProfile]

end Erratum1

/-! ### Erratum 2b: Converse Failure in Lemma 3.5 -/

section Erratum2

/-- Converse failure for upper solutions in Lemma 3.5 even when
`charPoly c D β` has three distinct real roots `λ₁ < λ₂ < 0 < λ₃` (so `-G > 0`). -/
theorem erratum_upperSolution_converse_fails :
    ∃ (c D β τ K : ℝ) (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) (hτ : 0 ≤ τ)
      (f : HistorySpace τ → ℝ) (_hC1 : CondC1 hτ K f) (_hC2 : CondC2 c hc hτ K β f)
      (hC3 : CondC3 c hc hτ K β f) (lam₁ lam₂ lam₃ : ℝ),
      lam₁ < lam₂ ∧ lam₂ < 0 ∧ 0 < lam₃ ∧
      charPoly c D β (lam₁ : ℂ) = 0 ∧
      charPoly c D β (lam₂ : ℂ) = 0 ∧
      charPoly c D β (lam₃ : ℂ) = 0 ∧
      ∃ (ϕ : ℝ → ℝ) (hmem : MemBCk 3 ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K),
        (∀ t : ℝ, F_op c D β hc hD hβ hτ K f hC3 ϕ hmem.1.continuous hbound t ≤ ϕ t) ∧
        ¬ IsUpperSolution c D hc hτ f ϕ :=
  not_upperSolution_of_F_le_counterexample

/-- Converse failure for lower solutions in Lemma 3.5 even when
`charPoly c D β` has three distinct real roots `λ₁ < λ₂ < 0 < λ₃` (so `-G > 0`). -/
theorem erratum_lowerSolution_converse_fails :
    ∃ (c D β τ K : ℝ) (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) (hτ : 0 ≤ τ)
      (f : HistorySpace τ → ℝ) (_hC1 : CondC1 hτ K f) (_hC2 : CondC2 c hc hτ K β f)
      (hC3 : CondC3 c hc hτ K β f) (lam₁ lam₂ lam₃ : ℝ),
      lam₁ < lam₂ ∧ lam₂ < 0 ∧ 0 < lam₃ ∧
      charPoly c D β (lam₁ : ℂ) = 0 ∧
      charPoly c D β (lam₂ : ℂ) = 0 ∧
      charPoly c D β (lam₃ : ℂ) = 0 ∧
      ∃ (ϕ : ℝ → ℝ) (hmem : MemBCk 3 ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K),
        (∀ t : ℝ, ϕ t ≤ F_op c D β hc hD hβ hτ K f hC3 ϕ hmem.1.continuous hbound t) ∧
        ¬ IsLowerSolution c D hc hτ f ϕ :=
  not_lowerSolution_of_le_F_counterexample

end Erratum2

/-! ### Erratum 3: Non-Closedness of `Γ` in `B_μ(ℝ, ℝ)` for `μ > 0` -/

section Erratum3

/-- Lemma 3.7(2) fails in `B_μ(ℝ, ℝ)` for every `μ > 0` and `K > 0`:
the shifted ramp sequence `ϕ_n(ξ) = max 0 (min K (K (ξ - n)))` lies in `Γ` for every `n`,
converges to `0` in `B_μ(ℝ, ℝ)`, while `0 ∉ Γ`. -/
theorem erratum_gamma_not_closed_in_weighted_space {μ K : ℝ} (hμ : 0 < μ) (hK : 0 < K) :
    ∃ ϕ : ℕ → B_mu μ,
      (∀ n : ℕ, (ϕ n : ℝ → ℝ) = fun ξ ↦ max 0 (min K (K * (ξ - (n : ℝ))))) ∧
      (∀ n : ℕ, (ϕ n : ℝ → ℝ) ∈ Gamma K) ∧
      Filter.Tendsto ϕ Filter.atTop (nhds (0 : B_mu μ)) ∧
      ((0 : B_mu μ) : ℝ → ℝ) ∉ Gamma K ∧
      ¬ IsClosed {u : B_mu μ | (u : ℝ → ℝ) ∈ Gamma K} := by
  let fn : ℕ → ℝ → ℝ := fun n ξ ↦ max 0 (min K (K * (ξ - (n : ℝ))))
  have hcont : ∀ n : ℕ, Continuous (fn n) := fun n ↦
    continuous_const.max (continuous_const.min (continuous_const.mul
      (continuous_id.sub continuous_const)))
  have hbounds : ∀ (n : ℕ) (ξ : ℝ), 0 ≤ fn n ξ ∧ fn n ξ ≤ K := fun n ξ ↦
    ⟨le_max_left 0 _, max_le hK.le (min_le_left K _)⟩
  let ϕ : ℕ → B_mu μ := fun n ↦
    Dynamics.ExpWeightedMap.mkOfBound (fn n) (hcont n) K fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbounds n ξ).1]
      have hexp : Real.exp (-μ * |ξ|) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg ξ])
      exact (mul_le_mul_of_nonneg_left (hbounds n ξ).2 (Real.exp_pos _).le).trans
        (mul_le_of_le_one_left hK.le hexp)
  have hmem : ∀ n : ℕ, (ϕ n : ℝ → ℝ) ∈ Gamma K := by
    intro n
    rw [mem_gamma_iff]
    refine ⟨hcont n, ?_, ?_, ?_⟩
    · intro x y hxy
      exact max_le_max_left 0 (min_le_min_left K (mul_le_mul_of_nonneg_left (by linarith) hK.le))
    · have hev : fn n =ᶠ[Filter.atBot] fun _ ↦ (0 : ℝ) := by
        filter_upwards [eventually_le_atBot (n : ℝ)] with ξ hξ
        have hmul : K * (ξ - (n : ℝ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK.le (by linarith)
        dsimp [fn]
        rw [min_eq_right (hmul.trans hK.le), max_eq_left hmul]
      exact tendsto_const_nhds.congr' hev.symm
    · have hev : fn n =ᶠ[Filter.atTop] fun _ ↦ K := by
        filter_upwards [eventually_ge_atTop ((n : ℝ) + 1)] with ξ hξ
        have hmul : K ≤ K * (ξ - (n : ℝ)) := by nlinarith
        dsimp [fn]
        rw [min_eq_left hmul, max_eq_right hK.le]
      exact tendsto_const_nhds.congr' hev.symm
  have htend : Filter.Tendsto ϕ Filter.atTop (nhds (0 : B_mu μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le : ∀ n : ℕ, ‖ϕ n - 0‖ ≤ K * Real.exp (-μ * (n : ℝ)) := by
      intro n
      rw [sub_zero, Dynamics.ExpWeightedMap.norm_le]
      intro ξ
      change Real.exp (-μ * |ξ|) * |fn n ξ| ≤ K * Real.exp (-μ * (n : ℝ))
      rcases le_total ξ (n : ℝ) with hξ | hξ
      · have hmul : K * (ξ - (n : ℝ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK.le (by linarith)
        have hfn0 : fn n ξ = 0 := by
          dsimp [fn]
          rw [min_eq_right (hmul.trans hK.le), max_eq_left hmul]
        rw [hfn0, abs_zero, mul_zero]
        positivity
      · have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have habs : |ξ| = ξ := abs_of_nonneg (hn0.trans hξ)
        have hexp : Real.exp (-μ * |ξ|) ≤ Real.exp (-μ * (n : ℝ)) := by
          rw [habs]
          exact Real.exp_le_exp.2 (by nlinarith)
        have hfn_abs : |fn n ξ| ≤ K := by
          rw [abs_of_nonneg (hbounds n ξ).1]
          exact (hbounds n ξ).2
        rw [mul_comm K]
        exact mul_le_mul hexp hfn_abs (abs_nonneg _) (Real.exp_pos _).le
    have hlim : Filter.Tendsto (fun n : ℕ ↦ K * Real.exp (-μ * (n : ℝ))) Filter.atTop (nhds 0) := by
      have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-μ * (n : ℝ))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos hμ))
      simpa using hexp.const_mul K
    exact squeeze_zero (fun n ↦ norm_nonneg _) hnorm_le hlim
  have hnotmem : ((0 : B_mu μ) : ℝ → ℝ) ∉ Gamma K := by
    intro h0
    rw [mem_gamma_iff] at h0
    have h0_coe : ((0 : B_mu μ) : ℝ → ℝ) = fun _ ↦ (0 : ℝ) := rfl
    rw [h0_coe] at h0
    have hK0 : (0 : ℝ) = K := tendsto_nhds_unique tendsto_const_nhds h0.2.2.2
    linarith
  refine ⟨ϕ, fun _ ↦ rfl, hmem, htend, hnotmem, fun hclosed ↦ ?_⟩
  exact hnotmem (hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem))

end Erratum3

/-! ### Erratum 4: Second-Derivative Jump Sign Requirement for Quasi Lower Solutions -/

section Erratum4

private noncomputable def erratum_ql_phi (ξ : ℝ) : ℝ :=
  if ξ < 0 then (1 / 2 : ℝ) * Real.exp (10 * ξ) else 1 - (1 / 2 : ℝ) * Real.exp (-10 * ξ)

private noncomputable def erratum_ql_dphi (ξ : ℝ) : ℝ :=
  if ξ < 0 then 5 * Real.exp (10 * ξ) else 5 * Real.exp (-10 * ξ)

private lemma erratum_ql_branch_derivs (a k : ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      (∀ x : ℝ, iteratedDeriv n (fun t : ℝ ↦ a * Real.exp (k * t)) x =
        a * k ^ n * Real.exp (k * x)) ∧
      (∀ x : ℝ, iteratedDeriv n (fun t : ℝ ↦ 1 - a * Real.exp (-k * t)) x =
        -a * (-k) ^ n * Real.exp (-k * x)) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · constructor <;> intro x
      · rw [iteratedDeriv_one]
        exact (((hasDerivAt_id x).const_mul k).exp.const_mul a).congr_deriv
          (by simp only [id_eq]; ring) |>.deriv
      · rw [iteratedDeriv_one]
        have h : HasDerivAt (fun t : ℝ ↦ 1 - a * Real.exp (-k * t))
            (-a * (-k) ^ 1 * Real.exp (-k * x)) x :=
          ((hasDerivAt_const x 1).sub
            (((hasDerivAt_id x).const_mul (-k)).exp.const_mul a)).congr_deriv
              (by simp only [id_eq]; ring)
        exact h.deriv
    · obtain ⟨ihL, ihR⟩ := ih hm
      constructor <;> intro x
      · rw [iteratedDeriv_succ, show iteratedDeriv m (fun t : ℝ ↦ a * Real.exp (k * t)) =
            fun t ↦ a * k ^ m * Real.exp (k * t) from funext ihL]
        exact (((hasDerivAt_id x).const_mul k).exp.const_mul (a * k ^ m)).congr_deriv
          (by simp only [id_eq]; ring) |>.deriv
      · rw [iteratedDeriv_succ,
          show iteratedDeriv m (fun t : ℝ ↦ 1 - a * Real.exp (-k * t)) =
            fun t ↦ -a * (-k) ^ m * Real.exp (-k * t) from funext ihR]
        exact (((hasDerivAt_id x).const_mul (-k)).exp.const_mul (-a * (-k) ^ m)).congr_deriv
          (by simp only [id_eq]; ring) |>.deriv

private lemma erratum_ql_iteratedDeriv_eq_of_mem_open {f g : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hfg : Set.EqOn f g U) :
    ∀ (n : ℕ) {x : ℝ}, x ∈ U → iteratedDeriv n f x = iteratedDeriv n g x := by
  intro n
  induction n generalizing f g with
  | zero => intro x hx; simpa using hfg hx
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    exact ih (fun y hy ↦ Filter.EventuallyEq.deriv_eq
      (Filter.Eventually.mono (hU.mem_nhds hy) fun z hz ↦ hfg hz)) hx

private lemma erratum_ql_integral_exp_mul_Iic {a : ℝ} (ha : 0 < a) :
    ∫ ξ : ℝ in Set.Iic 0, Real.exp (a * ξ) = 1 / a := by
  have hmeas := Measure.measurePreserving_neg (volume : Measure ℝ)
  have heq : ∫ ξ : ℝ in Set.Iic 0, Real.exp (a * ξ) =
      ∫ x : ℝ in Set.Ioi 0, Real.exp (-a * x) := by
    rw [integral_Iic_eq_integral_Iio,
      ← hmeas.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
        (fun ξ ↦ Real.exp (a * ξ)) (Set.Iio 0),
      show (fun x : ℝ ↦ -x) ⁻¹' Set.Iio 0 = Set.Ioi 0 by ext x; simp]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring_nf
  rw [heq, integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]

private lemma erratum_ql_hasDeriv (x : ℝ) :
    HasDerivAt erratum_ql_phi (erratum_ql_dphi x) x := by
  let fL : ℝ → ℝ := fun ξ ↦ (1 / 2 : ℝ) * Real.exp (10 * ξ)
  let fR : ℝ → ℝ := fun ξ ↦ 1 - (1 / 2 : ℝ) * Real.exp (-10 * ξ)
  have hfL0 : fL 0 = fR 0 := by norm_num [fL, fR]
  have hdL : ∀ y : ℝ, HasDerivAt fL (5 * Real.exp (10 * y)) y := fun y ↦
    (((hasDerivAt_id y).const_mul 10).exp.const_mul (1 / 2)).congr_deriv
      (by simp only [id_eq]; ring)
  have hdR : ∀ y : ℝ, HasDerivAt fR (5 * Real.exp (-10 * y)) y := fun y ↦
    ((hasDerivAt_const y 1).sub
      (((hasDerivAt_id y).const_mul (-10)).exp.const_mul (1 / 2))).congr_deriv
        (by simp only [id_eq]; ring)
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hd0 : erratum_ql_dphi x = 5 * Real.exp (10 * x) := by simp [erratum_ql_dphi, hlt]
    rw [hd0]
    exact (hdL x).congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds hlt) fun y hy ↦ by
        simp [erratum_ql_phi, fL, Set.mem_Iio.mp hy])
  · have h0 : erratum_ql_dphi 0 = 5 := by simp [erratum_ql_dphi]
    rw [h0]
    have hLeft : HasDerivWithinAt erratum_ql_phi 5 (Set.Iic 0) 0 := by
      have hL0 : HasDerivWithinAt fL 5 (Set.Iic 0) 0 := by
        simpa using (hdL 0).hasDerivWithinAt
      refine hL0.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
      filter_upwards [self_mem_nhdsWithin] with y hy
      rcases lt_or_eq_of_le (Set.mem_Iic.mp hy) with hylt | rfl
      · simp [erratum_ql_phi, fL, hylt]
      · simp [erratum_ql_phi, fL]; norm_num
    have hRight : HasDerivWithinAt erratum_ql_phi 5 (Set.Ici 0) 0 := by
      have hR0 : HasDerivWithinAt fR 5 (Set.Ici 0) 0 := by
        simpa using (hdR 0).hasDerivWithinAt
      refine hR0.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.mpr le_rfl)
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [erratum_ql_phi, fR, not_lt.mpr (Set.mem_Ici.mp hy)]
    simpa [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hLeft.union hRight
  · have hd0 : erratum_ql_dphi x = 5 * Real.exp (-10 * x) := by
      simp [erratum_ql_dphi, not_lt.mpr hgt.le]
    rw [hd0]
    exact (hdR x).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun y hy ↦ by
        simp [erratum_ql_phi, fR, not_lt.mpr (Set.mem_Ioi.mp hy).le])

private lemma erratum_ql_memBCk_and_gamma :
    ContDiff ℝ 1 erratum_ql_phi ∧
    (∀ x : ℝ, 0 ≤ erratum_ql_phi x ∧ erratum_ql_phi x ≤ 1) ∧
    MemBCk 1 erratum_ql_phi ∧
    erratum_ql_phi ∈ Gamma 1 := by
  have hderiv_eq : deriv erratum_ql_phi = erratum_ql_dphi :=
    funext fun x ↦ (erratum_ql_hasDeriv x).deriv
  have hcont_dphi : Continuous erratum_ql_dphi := by
    refine Continuous.if ?_ (by fun_prop) (by fun_prop)
    intro a ha
    change a ∈ frontier (Set.Iio (0 : ℝ)) at ha
    rw [frontier_Iio, Set.mem_singleton_iff] at ha
    subst ha
    norm_num
  have hcd1 : ContDiff ℝ 1 erratum_ql_phi :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (erratum_ql_hasDeriv x).differentiableAt,
      hderiv_eq ▸ hcont_dphi⟩
  have hbound : ∀ x : ℝ, 0 ≤ erratum_ql_phi x ∧ erratum_ql_phi x ≤ 1 := fun x ↦ by
    by_cases hx : x < 0
    · simp only [erratum_ql_phi, hx, ↓reduceIte]
      have hexp1 : 0 ≤ Real.exp (10 * x) := (Real.exp_pos _).le
      have hexp2 : Real.exp (10 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      constructor <;> linarith
    · simp only [erratum_ql_phi, hx, ↓reduceIte]
      have hexp1 : 0 ≤ Real.exp (-10 * x) := (Real.exp_pos _).le
      have hexp2 : Real.exp (-10 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [not_lt.mp hx])
      constructor <;> linarith
  have hd_nonneg : ∀ x : ℝ, 0 ≤ erratum_ql_dphi x := fun x ↦ by
    by_cases hx : x < 0 <;> simp only [erratum_ql_dphi, hx, ↓reduceIte] <;> positivity
  have hd_le : ∀ x : ℝ, |erratum_ql_dphi x| ≤ 5 := fun x ↦ by
    rw [abs_of_nonneg (hd_nonneg x)]
    by_cases hx : x < 0
    · simp only [erratum_ql_dphi, hx, ↓reduceIte]
      have hexp : Real.exp (10 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · simp only [erratum_ql_dphi, hx, ↓reduceIte]
      have hexp : Real.exp (-10 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [not_lt.mp hx])
      linarith
  have hmem1 : MemBCk 1 erratum_ql_phi := by
    rw [memBCk_iff]
    refine ⟨hcd1, fun j hj ↦ ?_⟩
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · refine ⟨1, fun x ↦ ?_⟩
      simpa [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (hbound x).1] using (hbound x).2
    · refine ⟨5, fun x ↦ ?_⟩
      simpa [iteratedDeriv_one, hderiv_eq, Real.norm_eq_abs] using hd_le x
  have hmono : Monotone erratum_ql_phi := monotone_of_deriv_nonneg hcd1.differentiable_one
    (fun x ↦ hderiv_eq ▸ hd_nonneg x)
  have hbot : Filter.Tendsto erratum_ql_phi Filter.atBot (nhds 0) := by
    have hev : erratum_ql_phi =ᶠ[Filter.atBot] fun ξ : ℝ ↦ (1 / 2 : ℝ) * Real.exp (10 * ξ) :=
      Filter.eventually_lt_atBot 0 |>.mono fun x hx ↦ by simp [erratum_ql_phi, hx]
    have hlim : Filter.Tendsto (fun ξ : ℝ ↦ (1 / 2 : ℝ) * Real.exp (10 * ξ)) Filter.atBot
        (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ ↦ 10 * x) Filter.atBot Filter.atBot :=
        (Filter.tendsto_id).const_mul_atBot (by norm_num)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (1 / 2 : ℝ)
    exact hlim.congr' hev.symm
  have htop : Filter.Tendsto erratum_ql_phi Filter.atTop (nhds 1) := by
    have hev : erratum_ql_phi =ᶠ[Filter.atTop] fun ξ : ℝ ↦ 1 - (1 / 2 : ℝ) * Real.exp (-10 * ξ) :=
      Filter.eventually_ge_atTop 0 |>.mono fun x hx ↦ by simp [erratum_ql_phi, not_lt.mpr hx]
    have hlim : Filter.Tendsto (fun ξ : ℝ ↦ 1 - (1 / 2 : ℝ) * Real.exp (-10 * ξ)) Filter.atTop
        (nhds 1) := by
      have h1 : Filter.Tendsto (fun x : ℝ ↦ (-10 : ℝ) * x) Filter.atTop Filter.atBot :=
        (Filter.tendsto_id).const_mul_atTop_of_neg (by norm_num)
      have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (1 / 2 : ℝ)
      simpa using tendsto_const_nhds.sub h2
    exact hlim.congr' hev.symm
  exact ⟨hcd1, hbound, hmem1, ⟨hcd1.continuous, hmono, hbot, htop⟩⟩

private lemma erratum_ql_iter_deriv_L (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx : x < 0) :
    iteratedDeriv n erratum_ql_phi x = (1 / 2 : ℝ) * 10 ^ n * Real.exp (10 * x) := by
  rw [erratum_ql_iteratedDeriv_eq_of_mem_open (g := fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (10 * t))
    isOpen_Iio (fun y hy ↦ by simp [erratum_ql_phi, Set.mem_Iio.mp hy]) n hx]
  exact (erratum_ql_branch_derivs (1 / 2) 10 n hn).1 x

private lemma erratum_ql_iter_deriv_R (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n erratum_ql_phi x = -(1 / 2 : ℝ) * (-10) ^ n * Real.exp (-10 * x) := by
  rw [erratum_ql_iteratedDeriv_eq_of_mem_open
    (g := fun t : ℝ ↦ 1 - (1 / 2 : ℝ) * Real.exp (-10 * t))
    isOpen_Ioi (fun y hy ↦ by simp [erratum_ql_phi, not_lt.mpr (Set.mem_Ioi.mp hy).le]) n hx]
  exact (erratum_ql_branch_derivs (1 / 2) 10 n hn).2 x

private lemma erratum_ql_isQuasiLower (hc : (0 : ℝ) < 2) (hτ : (0 : ℝ) ≤ 0) :
    IsQuasiLowerSolution 2 1 hc hτ (delayedLogisticReactionClamped 0 hτ) erratum_ql_phi ∧
    Filter.Tendsto (iteratedDeriv 2 erratum_ql_phi) (nhdsWithin 0 (Set.Iio 0)) (nhds 50) ∧
    Filter.Tendsto (iteratedDeriv 2 erratum_ql_phi) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-50)) := by
  obtain ⟨hcd1, hbound, hmem1, _⟩ := erratum_ql_memBCk_and_gamma
  have hderiv_eq : deriv erratum_ql_phi = erratum_ql_dphi :=
    funext fun x ↦ (erratum_ql_hasDeriv x).deriv
  let t : Fin 1 → ℝ := ![0]
  have hrange : Set.range t = {0} := by ext x; simp [t]
  have hfL_cd : ContDiff ℝ ⊤ (fun ξ : ℝ ↦ (1 / 2 : ℝ) * Real.exp (10 * ξ)) := by fun_prop
  have hfR_cd : ContDiff ℝ ⊤ (fun ξ : ℝ ↦ 1 - (1 / 2 : ℝ) * Real.exp (-10 * ξ)) := by fun_prop
  have hcd3 : ContDiffOn ℝ 3 erratum_ql_phi {x : ℝ | x ∉ Set.range t} := by
    intro x hx
    change x ∉ Set.range t at hx
    rw [hrange, Set.mem_singleton_iff] at hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact ((hfL_cd.of_le le_top).contDiffWithinAt.mono (Set.subset_univ _)).congr_of_eventuallyEq
        (Filter.Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds hlt)) fun y hy ↦ by
          simp [erratum_ql_phi, Set.mem_Iio.mp hy]) (by simp [erratum_ql_phi, hlt])
    · exact ((hfR_cd.of_le le_top).contDiffWithinAt.mono (Set.subset_univ _)).congr_of_eventuallyEq
        (Filter.Eventually.mono (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)) fun y hy ↦ by
          simp [erratum_ql_phi, not_lt.mpr (Set.mem_Ioi.mp hy).le])
        (by simp [erratum_ql_phi, not_lt.mpr hgt.le])
  have hac23 : ∀ a b : ℝ, Disjoint (uIcc a b) (Set.range t) →
      AbsolutelyContinuousOnInterval (iteratedDeriv 2 erratum_ql_phi) a b ∧
        AbsolutelyContinuousOnInterval (iteratedDeriv 3 erratum_ql_phi) a b := by
    intro a b hdisj
    rw [hrange] at hdisj
    have h0_notin : (0 : ℝ) ∉ uIcc a b := fun h0 ↦ disjoint_right.mp hdisj rfl h0
    have ha_ne : a ≠ 0 := fun ha0 ↦ h0_notin (ha0 ▸ left_mem_uIcc)
    have hsub : uIcc a b ⊆ Set.Iio 0 ∨ uIcc a b ⊆ Set.Ioi 0 := by
      rcases lt_or_gt_of_ne ha_ne with hlt | hgt
      · by_cases hmax : max a b < 0
        · exact Or.inl fun y hy ↦ lt_of_le_of_lt hy.2 hmax
        · exfalso; exact h0_notin ⟨(min_le_left a b).trans hlt.le, not_lt.mp hmax⟩
      · by_cases hmin : 0 < min a b
        · exact Or.inr fun y hy ↦ lt_of_lt_of_le hmin hy.1
        · exfalso; exact h0_notin ⟨not_lt.mp hmin, hgt.le.trans (le_max_left a b)⟩
    have h_ac : ∀ (k : ℕ) (g : ℝ → ℝ), ContDiff ℝ 1 g →
        (∀ y ∈ uIcc a b, iteratedDeriv k erratum_ql_phi y = g y) →
        AbsolutelyContinuousOnInterval (iteratedDeriv k erratum_ql_phi) a b := by
      intro k g hg heq
      have h1 : AbsolutelyContinuousOnInterval g a b :=
        hg.continuous.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
          countable_empty (fun y _ ↦ (hg.differentiable one_ne_zero y).hasDerivAt)
          (contDiff_one_iff_deriv.mp hg).2.continuousOn.intervalIntegrable
      exact h1.congr (fun y hy ↦ (heq y hy).symm)
    rcases hsub with hLsub | hRsub
    · exact ⟨h_ac 2 (fun y ↦ (1 / 2 : ℝ) * 10 ^ 2 * Real.exp (10 * y)) (by fun_prop)
          (fun y hy ↦ erratum_ql_iter_deriv_L 2 (by norm_num) (hLsub hy)),
        h_ac 3 (fun y ↦ (1 / 2 : ℝ) * 10 ^ 3 * Real.exp (10 * y)) (by fun_prop)
          (fun y hy ↦ erratum_ql_iter_deriv_L 3 (by norm_num) (hLsub hy))⟩
    · exact ⟨h_ac 2 (fun y ↦ -(1 / 2 : ℝ) * (-10) ^ 2 * Real.exp (-10 * y)) (by fun_prop)
          (fun y hy ↦ erratum_ql_iter_deriv_R 2 (by norm_num) (hRsub hy)),
        h_ac 3 (fun y ↦ -(1 / 2 : ℝ) * (-10) ^ 3 * Real.exp (-10 * y)) (by fun_prop)
          (fun y hy ↦ erratum_ql_iter_deriv_R 3 (by norm_num) (hRsub hy))⟩
  have hb2 : BddAbove (Set.range fun x : {x : ℝ // x ∉ Set.range t} ↦
      ‖iteratedDeriv 2 erratum_ql_phi x.1‖) := by
    refine ⟨50, ?_⟩
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    dsimp only
    change x ∉ Set.range t at hx
    rw [hrange, Set.mem_singleton_iff] at hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [erratum_ql_iter_deriv_L 2 (by norm_num) hlt, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      have hexp : Real.exp (10 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · rw [erratum_ql_iter_deriv_R 2 (by norm_num) hgt, Real.norm_eq_abs,
        show -(1 / 2 : ℝ) * (-10) ^ 2 * Real.exp (-10 * x) = -(50 * Real.exp (-10 * x)) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
      have hexp : Real.exp (-10 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
  have hb3 : BddAbove (Set.range fun x : {x : ℝ // x ∉ Set.range t} ↦
      ‖iteratedDeriv 3 erratum_ql_phi x.1‖) := by
    refine ⟨500, ?_⟩
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    dsimp only
    change x ∉ Set.range t at hx
    rw [hrange, Set.mem_singleton_iff] at hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [erratum_ql_iter_deriv_L 3 (by norm_num) hlt, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      have hexp : Real.exp (10 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · rw [erratum_ql_iter_deriv_R 3 (by norm_num) hgt, Real.norm_eq_abs,
        show -(1 / 2 : ℝ) * (-10) ^ 3 * Real.exp (-10 * x) = 500 * Real.exp (-10 * x) by ring,
        abs_of_nonneg (by positivity)]
      have hexp : Real.exp (-10 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
  have hineq : ∀ ξ : ℝ, ξ ∉ Set.range t → 0 ≤ 2 * iteratedDeriv 3 erratum_ql_phi ξ +
      1 * iteratedDeriv 2 erratum_ql_phi ξ - 2 * deriv erratum_ql_phi ξ +
      scaledReaction 2 hc hτ (delayedLogisticReactionClamped 0 hτ)
        (historySegment (2 * 0) (mul_nonneg hc.le hτ) erratum_ql_phi hcd1.continuous ξ) := by
    intro ξ hξ
    change ξ ∉ Set.range t at hξ
    rw [hrange, Set.mem_singleton_iff] at hξ
    have hreac : scaledReaction 2 hc hτ (delayedLogisticReactionClamped 0 hτ)
        (historySegment (2 * 0) (mul_nonneg hc.le hτ) erratum_ql_phi hcd1.continuous ξ) =
        erratum_ql_phi ξ * (1 - erratum_ql_phi ξ) := by
      simp only [scaledReaction_apply, delayedLogisticReactionClamped_apply,
        scaledHistory_apply, historySegment_apply, neg_zero, mul_zero, add_zero]
      rw [min_eq_right (hbound ξ).2, max_eq_right (hbound ξ).1]
    have hreac_nonneg : 0 ≤ erratum_ql_phi ξ * (1 - erratum_ql_phi ξ) :=
      mul_nonneg (hbound ξ).1 (sub_nonneg.mpr (hbound ξ).2)
    rw [hreac, hderiv_eq]
    rcases lt_or_gt_of_ne hξ with hlt | hgt
    · rw [erratum_ql_iter_deriv_L 3 (by norm_num) hlt, erratum_ql_iter_deriv_L 2 (by norm_num) hlt]
      simp only [erratum_ql_dphi, hlt, ↓reduceIte]
      have hexp : 0 ≤ Real.exp (10 * ξ) := (Real.exp_pos _).le
      linarith
    · rw [erratum_ql_iter_deriv_R 3 (by norm_num) hgt, erratum_ql_iter_deriv_R 2 (by norm_num) hgt]
      simp only [erratum_ql_dphi, not_lt.mpr hgt.le, ↓reduceIte]
      have hexp : 0 ≤ Real.exp (-10 * ξ) := (Real.exp_pos _).le
      linarith
  have hddL : Filter.Tendsto (iteratedDeriv 2 erratum_ql_phi) (nhdsWithin 0 (Set.Iio 0))
      (nhds 50) := by
    have hev : iteratedDeriv 2 erratum_ql_phi =ᶠ[nhdsWithin 0 (Set.Iio 0)]
        fun x : ℝ ↦ (50 : ℝ) * Real.exp (10 * x) :=
      eventually_mem_nhdsWithin.mono fun x hx ↦ by
        rw [erratum_ql_iter_deriv_L 2 (by norm_num) (Set.mem_Iio.mp hx)]
        ring
    have hlim : Filter.Tendsto (fun x : ℝ ↦ (50 : ℝ) * Real.exp (10 * x))
        (nhdsWithin 0 (Set.Iio 0)) (nhds 50) := by
      have hc0 : Continuous (fun x : ℝ ↦ (50 : ℝ) * Real.exp (10 * x)) := by fun_prop
      simpa using (hc0.continuousWithinAt (s := Set.Iio 0) (x := 0)).tendsto
    exact hlim.congr' hev.symm
  have hddR : Filter.Tendsto (iteratedDeriv 2 erratum_ql_phi) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-50)) := by
    have hev : iteratedDeriv 2 erratum_ql_phi =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun x : ℝ ↦ -(50 : ℝ) * Real.exp (-10 * x) :=
      eventually_mem_nhdsWithin.mono fun x hx ↦ by
        rw [erratum_ql_iter_deriv_R 2 (by norm_num) (Set.mem_Ioi.mp hx)]
        ring
    have hlim : Filter.Tendsto (fun x : ℝ ↦ -(50 : ℝ) * Real.exp (-10 * x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-50)) := by
      have hc0 : Continuous (fun x : ℝ ↦ -(50 : ℝ) * Real.exp (-10 * x)) := by fun_prop
      simpa using (hc0.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    exact hlim.congr' hev.symm
  exact ⟨⟨hmem1, 1, t, fun i j hij ↦ absurd hij (by omega), hcd3, hac23, hb2, hb3, hineq⟩,
    hddL, hddR⟩

private lemma erratum_ql_F_op_zero_lt (hc : (0 : ℝ) < 2) (hD : (0 : ℝ) < 1) (hβ : (0 : ℝ) < 1)
    (hτ : (0 : ℝ) ≤ 0) (hC3 : CondC3 2 hc hτ 1 1 (delayedLogisticReactionClamped 0 hτ))
    (hcont : Continuous erratum_ql_phi)
    (hbound : ∀ x : ℝ, 0 ≤ erratum_ql_phi x ∧ erratum_ql_phi x ≤ 1) :
    F_op 2 1 1 hc hD hβ hτ 1 (delayedLogisticReactionClamped 0 hτ) hC3
      erratum_ql_phi hcont hbound 0 < erratum_ql_phi 0 := by
  have hr₁ : charPoly 2 1 1 (↑(-1 : ℝ)) = 0 := by rw [charPoly_apply]; push_cast; norm_num
  have hr₂ : charPoly 2 1 1 (↑(-(1 / 2 : ℝ))) = 0 := by rw [charPoly_apply]; push_cast; norm_num
  have hr₃ : charPoly 2 1 1 (↑(1 : ℝ)) = 0 := by rw [charPoly_apply]; push_cast; norm_num
  let G := greenKernel 2 (-1) (-(1 / 2)) 1
  let hfun : ℝ → ℝ := fun s ↦ 2 * erratum_ql_phi s - erratum_ql_phi s ^ 2
  have hh_eq : ∀ s : ℝ,
      H_op 2 1 hc hτ (delayedLogisticReactionClamped 0 hτ) erratum_ql_phi hcont s = hfun s := by
    intro s
    simp only [H_op_apply, scaledReaction_apply, delayedLogisticReactionClamped_apply,
      scaledHistory_apply, historySegment_apply, neg_zero, mul_zero, add_zero, one_mul, hfun]
    rw [min_eq_right (hbound s).2, max_eq_right (hbound s).1]
    ring
  have hh_cont : Continuous hfun := by dsimp [hfun]; fun_prop
  have hh_bd : ∀ s : ℝ, |hfun s| ≤ 2 := fun s ↦ by
    have h0 : 0 ≤ hfun s := by dsimp [hfun]; nlinarith [(hbound s).1, (hbound s).2]
    have h1 : hfun s ≤ 2 := by dsimp [hfun]; nlinarith [(hbound s).1, (hbound s).2]
    rw [abs_of_nonneg h0]; exact h1
  let h₀ : B_mu 0 := ⟨hfun, hh_cont, ⟨2, fun s ↦ by
    rw [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs]; exact hh_bd s⟩⟩
  have hF_rep : F_op 2 1 1 hc hD hβ hτ 1 (delayedLogisticReactionClamped 0 hτ) hC3
      erratum_ql_phi hcont hbound 0 = ∫ s : ℝ, (-G (-s)) * hfun s := by
    rw [F_op_eq_neg_diffOpInvWeighted hc hD hβ hτ hC3 hcont hbound h₀
        (fun s ↦ (hh_eq s).symm) 0,
      diffOpInvWeighted_eq_greenConvolution hc hD hβ (by norm_num : (-1 : ℝ) < -(1 / 2))
        (by norm_num : (-(1 / 2 : ℝ)) < 0) one_pos hr₁ hr₂ hr₃ le_rfl
        (by norm_num : (0 : ℝ) < min (-(-(1 / 2 : ℝ))) 1) h₀ 0]
    simp only [zero_sub, G, h₀, Dynamics.ExpWeightedMap.coe_mk, neg_mul]
    rw [integral_neg]
  have hG_neg : ∀ y : ℝ, 0 ≤ -G y := fun y ↦
    neg_nonneg.mpr (greenKernel_neg hc (by norm_num : (-1 : ℝ) < -(1 / 2))
      (by norm_num : (-(1 / 2 : ℝ)) < 0) one_pos y).le
  have hG_Ioi : ∀ s : ℝ, 0 < s → -G (-s) = (1 / 6 : ℝ) * Real.exp (-s) := by
    intro s hs
    have hlt : -s < 0 := neg_lt_zero.mpr hs
    simp only [G, greenKernel_apply, hlt, ↓reduceIte, greenCoeff₃_apply, one_mul]
    ring
  have hG_Iic : ∀ s : ℝ, s ≤ 0 → -G (-s) ≤ (2 / 3 : ℝ) * Real.exp (s / 2) := by
    intro s hs
    have hge : ¬ (-s < 0) := not_lt.mpr (neg_nonneg.mpr hs)
    simp only [G, greenKernel_apply, hge, ↓reduceIte, greenCoeff₁_apply, greenCoeff₂_apply]
    have hid : -(-((-1 : ℝ) / (2 * ((-1 : ℝ) - -(1 / 2)) * (-1 - 1)) * Real.exp (-1 * -s) +
        -1 / (2 * (-(1 / 2) - -1) * (-(1 / 2) - 1)) * Real.exp (-(1 / 2) * -s))) =
        (2 / 3 : ℝ) * Real.exp (s / 2) - (1 / 2 : ℝ) * Real.exp s := by
      rw [show (-1 : ℝ) * -s = s by ring, show -(1 / 2 : ℝ) * -s = s / 2 by ring]
      ring
    rw [hid]
    linarith [Real.exp_pos s]
  have hh_nonneg : ∀ s : ℝ, 0 ≤ hfun s := fun s ↦ by
    dsimp [hfun]; nlinarith [(hbound s).1, (hbound s).2]
  have hh_le_one : ∀ s : ℝ, hfun s ≤ 1 := fun s ↦ by
    dsimp [hfun]; nlinarith [(hbound s).1, (hbound s).2]
  have hh_le_exp : ∀ s : ℝ, s ≤ 0 → hfun s ≤ Real.exp (10 * s) := fun s hs ↦ by
    rcases lt_or_eq_of_le hs with hlt | rfl
    · have hϕs : erratum_ql_phi s = (1 / 2 : ℝ) * Real.exp (10 * s) := by
        simp [erratum_ql_phi, hlt]
      have hsq : 0 ≤ erratum_ql_phi s ^ 2 := sq_nonneg _
      dsimp [hfun]
      linarith
    · have hϕ0 : erratum_ql_phi 0 = 1 / 2 := by simp [erratum_ql_phi]; norm_num
      dsimp [hfun]
      rw [hϕ0]
      norm_num
  have hint_Ioi_bound : IntegrableOn (fun s : ℝ ↦ (1 / 6 : ℝ) * Real.exp (-s)) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun s : ℝ ↦ (1 / 6 : ℝ) * Real.exp (-1 * s)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (1 / 6)
    exact h1.congr_fun (fun s _ ↦ by ring_nf) measurableSet_Ioi
  have hint_Iic_bound :
      IntegrableOn (fun s : ℝ ↦ (2 / 3 : ℝ) * Real.exp ((21 / 2 : ℝ) * s)) (Set.Iic 0) := by
    have hmeas := Measure.measurePreserving_neg (volume : Measure ℝ)
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    refine (hmeas.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
      (s := Set.Iio 0) (f := fun s : ℝ ↦ (2 / 3 : ℝ) * Real.exp ((21 / 2 : ℝ) * s))).1 ?_
    rw [show (fun x : ℝ ↦ -x) ⁻¹' Set.Iio 0 = Set.Ioi 0 by ext x; simp]
    have h1 : IntegrableOn (fun x : ℝ ↦ (2 / 3 : ℝ) * Real.exp (-(21 / 2 : ℝ) * x)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-(21 / 2 : ℝ)) < 0) 0).const_mul (2 / 3)
    exact h1.congr_fun (fun x _ ↦ by dsimp [Function.comp_def]; ring_nf) measurableSet_Ioi
  have hcont_int : Continuous (fun s : ℝ ↦ (-G (-s)) * hfun s) :=
    ((greenKernel_continuous hc.ne' (by norm_num) (by norm_num) (by norm_num)).comp
      continuous_neg).neg.mul hh_cont
  have hint_Ioi : IntegrableOn (fun s : ℝ ↦ (-G (-s)) * hfun s) (Set.Ioi 0) := by
    refine hint_Ioi_bound.mono' hcont_int.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG_neg (-s)) (hh_nonneg s)),
      hG_Ioi s (Set.mem_Ioi.mp hs)]
    exact mul_le_of_le_one_right (by positivity) (hh_le_one s)
  have hint_Iic : IntegrableOn (fun s : ℝ ↦ (-G (-s)) * hfun s) (Set.Iic 0) := by
    refine hint_Iic_bound.mono' hcont_int.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG_neg (-s)) (hh_nonneg s))]
    have h1 := mul_le_mul (hG_Iic s (Set.mem_Iic.mp hs)) (hh_le_exp s (Set.mem_Iic.mp hs))
      (hh_nonneg s) (by positivity)
    refine h1.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hint : Integrable (fun s : ℝ ↦ (-G (-s)) * hfun s) :=
    integrableOn_univ.mp ((hint_Iic.union hint_Ioi).mono_set (by rw [Set.Iic_union_Ioi]))
  have hsplit : ∫ s : ℝ, (-G (-s)) * hfun s =
      (∫ s : ℝ in Set.Iic 0, (-G (-s)) * hfun s) +
      (∫ s : ℝ in Set.Ioi 0, (-G (-s)) * hfun s) := by
    have h := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint
    simpa [Set.compl_Iic] using h.symm
  have hval_Ioi : ∫ s : ℝ in Set.Ioi 0, (-G (-s)) * hfun s ≤ 1 / 6 := by
    have hle : ∫ s : ℝ in Set.Ioi 0, (-G (-s)) * hfun s ≤
        ∫ s : ℝ in Set.Ioi 0, (1 / 6 : ℝ) * Real.exp (-s) := by
      refine setIntegral_mono_on hint_Ioi hint_Ioi_bound measurableSet_Ioi fun s hs ↦ ?_
      rw [hG_Ioi s (Set.mem_Ioi.mp hs)]
      exact mul_le_of_le_one_right (by positivity) (hh_le_one s)
    have heq : ∫ s : ℝ in Set.Ioi 0, (1 / 6 : ℝ) * Real.exp (-s) = 1 / 6 := by
      rw [integral_const_mul, show (fun s : ℝ ↦ Real.exp (-s)) = fun s ↦ Real.exp (-1 * s) by
        ext s; ring_nf, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0)]
      norm_num
    linarith only [hle, heq]
  have hval_Iic : ∫ s : ℝ in Set.Iic 0, (-G (-s)) * hfun s ≤ 4 / 63 := by
    have hle : ∫ s : ℝ in Set.Iic 0, (-G (-s)) * hfun s ≤
        ∫ s : ℝ in Set.Iic 0, (2 / 3 : ℝ) * Real.exp ((21 / 2 : ℝ) * s) := by
      refine setIntegral_mono_on hint_Iic hint_Iic_bound measurableSet_Iic fun s hs ↦ ?_
      have h1 := mul_le_mul (hG_Iic s (Set.mem_Iic.mp hs)) (hh_le_exp s (Set.mem_Iic.mp hs))
        (hh_nonneg s) (by positivity)
      refine h1.trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    have heq : ∫ s : ℝ in Set.Iic 0, (2 / 3 : ℝ) * Real.exp ((21 / 2 : ℝ) * s) = 4 / 63 := by
      rw [integral_const_mul, erratum_ql_integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 21 / 2)]
      norm_num
    linarith only [hle, heq]
  have hϕ0 : erratum_ql_phi 0 = 1 / 2 := by simp [erratum_ql_phi]; norm_num
  calc
    F_op 2 1 1 hc hD hβ hτ 1 (delayedLogisticReactionClamped 0 hτ) hC3
        erratum_ql_phi hcont hbound 0
      = (∫ s : ℝ in Set.Iic 0, (-G (-s)) * hfun s) +
          (∫ s : ℝ in Set.Ioi 0, (-G (-s)) * hfun s) := hF_rep.trans hsplit
    _ ≤ 4 / 63 + 1 / 6 := add_le_add hval_Iic hval_Ioi
    _ < 1 / 2 := by norm_num
    _ = erratum_ql_phi 0 := hϕ0.symm

/-- Even for `(c, D, β) = (2, 1, 1)` (whose characteristic polynomial has three distinct real roots
`-1 < -1/2 < 0 < 1`, so `-G > 0`), `τ = 0`, `K = 1`, and the clamped delayed logistic reaction,
a monotone `BC^1` quasi lower solution (and subsolution) `ϕ ∈ Γ` can violate `ϕ ≤ F(ϕ)` when its
second-derivative jump at a corner satisfies `ϕ''(0^+) < ϕ''(0^-)`. -/
theorem erratum_quasiLower_without_dd_jump_violates_F :
    ∃ (c D β τ K : ℝ) (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) (hτ : 0 ≤ τ)
      (f : HistorySpace τ → ℝ) (_hC1 : CondC1 hτ K f) (_hC2 : CondC2 c hc hτ K β f)
      (hC3 : CondC3 c hc hτ K β f) (lam₁ lam₂ lam₃ : ℝ),
      lam₁ < lam₂ ∧ lam₂ < 0 ∧ 0 < lam₃ ∧
      charPoly c D β (lam₁ : ℂ) = 0 ∧
      charPoly c D β (lam₂ : ℂ) = 0 ∧
      charPoly c D β (lam₃ : ℂ) = 0 ∧
      ∃ (ϕ : ℝ → ℝ) (hmem1 : MemBCk 1 ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K),
        ϕ ∈ Gamma K ∧
        IsQuasiLowerSolution c D hc hτ f ϕ ∧
        IsSubsolution c D hc hτ f ϕ ∧
        (∃ ddL ddR : ℝ,
          Filter.Tendsto (iteratedDeriv 2 ϕ) (nhdsWithin 0 (Set.Iio 0)) (nhds ddL) ∧
          Filter.Tendsto (iteratedDeriv 2 ϕ) (nhdsWithin 0 (Set.Ioi 0)) (nhds ddR) ∧
          ddR < ddL) ∧
        F_op c D β hc hD hβ hτ K f hC3 ϕ hmem1.1.continuous hbound 0 < ϕ 0 := by
  have hc : (0 : ℝ) < 2 := by norm_num
  have hD : (0 : ℝ) < 1 := one_pos
  have hβ : (0 : ℝ) < 1 := one_pos
  have hτ : (0 : ℝ) ≤ 0 := le_rfl
  have hC1 : CondC1 hτ 1 (delayedLogisticReactionClamped 0 hτ) :=
    delayedLogisticClamped_condC1 hτ
  have hC2 : CondC2 2 hc hτ 1 1 (delayedLogisticReactionClamped 0 hτ) :=
    delayedLogisticClamped_condC2 hc hτ le_rfl
  have hC3 : CondC3 2 hc hτ 1 1 (delayedLogisticReactionClamped 0 hτ) :=
    delayedLogisticClamped_condC3 hc hτ le_rfl
  have hr₁ : charPoly 2 1 1 (↑(-1 : ℝ)) = 0 := by rw [charPoly_apply]; push_cast; norm_num
  have hr₂ : charPoly 2 1 1 (↑(-(1 / 2 : ℝ))) = 0 := by rw [charPoly_apply]; push_cast; norm_num
  have hr₃ : charPoly 2 1 1 (↑(1 : ℝ)) = 0 := by rw [charPoly_apply]; push_cast; norm_num
  obtain ⟨_, hbound, hmem1, hgamma⟩ := erratum_ql_memBCk_and_gamma
  obtain ⟨hql, hddL, hddR⟩ := erratum_ql_isQuasiLower hc hτ
  have hF_lt := erratum_ql_F_op_zero_lt hc hD hβ hτ hC3 hmem1.1.continuous hbound
  refine ⟨2, 1, 1, 0, 1, ?_⟩
  refine ⟨hc, hD, hβ, hτ, delayedLogisticReactionClamped 0 hτ, ?_⟩
  refine ⟨hC1, hC2, hC3, -1, -(1 / 2), 1, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, hr₁, hr₂, hr₃, ?_⟩
  refine ⟨erratum_ql_phi, hmem1, hbound, ?_⟩
  exact ⟨hgamma, hql, hql.isSubsolution, ⟨50, -50, hddL, hddR, by norm_num⟩, hF_lt⟩

end Erratum4

/-! ### Erratum 5: Non-Delayed Characteristic Roots in Lemma 4.1 -/

section Erratum5

/-- Lemma 4.1 (lines 1782–1791) asserts that `Δ₀(λ) = cλ³ + Dλ² - cλ + 1`
always possesses two positive real roots for `c, D > 0` without a negative-minimum condition.
For `(c, D) = (1, 1)`, `Δ₀(λ) ≥ 22 / 27 > 0` for all `λ ≥ 0`, so no positive root exists. -/
theorem erratum_nondelay_root_counterexample :
    (∀ lam : ℝ, 0 ≤ lam → 22 / 27 ≤ charPolyZeroReal 1 1 lam) ∧
    ¬ ∃ lam : ℝ, 0 ≤ lam ∧ charPolyZeroReal 1 1 lam = 0 := by
  refine ⟨fun _ hlam ↦ charPolyZero_c1_D1_pos_on_nonneg hlam, ?_⟩
  rintro ⟨lam, hlam, hroot⟩
  have hpos := charPolyZero_c1_D1_pos_on_nonneg hlam
  linarith

end Erratum5

/-! ### Erratum 6: Multiple Negative Real Roots for Positive Delay in Lemma 4.2 -/

section Erratum6

/-- Lemma 4.2 (lines 1810–1813) claims that for small `r > 0`, `Δ_r(λ)` has a
unique negative real root. For `(c, D, r) = (4, 1, 1 / 100)`, the exponential term `e^{-λ / 100}`
overtakes `4λ³` as `λ → -∞`, yielding at least two distinct negative real roots
`lam₁ < lam₂ < 0`. -/
theorem erratum_delay_multiple_negative_roots :
    ∃ lam₁ lam₂ : ℝ, lam₁ < lam₂ ∧ lam₂ < 0 ∧
      charDelayReal 4 1 (1 / 100) lam₁ = 0 ∧
      charDelayReal 4 1 (1 / 100) lam₂ = 0 := by
  have hcont : Continuous (charDelayReal 4 1 (1 / 100)) := continuous_charDelayReal 4 1 (1 / 100)
  have hneg1 : 0 < charDelayReal 4 1 (1 / 100) (-1) := by
    simp only [charDelayReal_apply]
    have hexp : 0 < Real.exp (-(-1 : ℝ) * (1 / 100)) := Real.exp_pos _
    linarith
  have hneg32 : charDelayReal 4 1 (1 / 100) (-(3 / 2)) < 0 := by
    simp only [charDelayReal_apply]
    have hexp : Real.exp (-(-(3 / 2 : ℝ)) * (1 / 100)) < 3 := by
      have hle : -(-(3 / 2 : ℝ)) * (1 / 100) ≤ 1 := by norm_num
      exact (Real.exp_le_exp.2 hle).trans_lt Real.exp_one_lt_three
    linarith
  have hneg4000 : 0 < charDelayReal 4 1 (1 / 100) (-4000) := by
    simp only [charDelayReal_apply]
    have hexp : (256000000000 : ℝ) < Real.exp (-(-4000 : ℝ) * (1 / 100)) := by
      rw [show -(-4000 : ℝ) * (1 / 100) = (40 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have h1 : (256000000000 : ℝ) < (2 : ℝ) ^ 40 := by norm_num
      have h2 : (2 : ℝ) ^ 40 < Real.exp 1 ^ 40 :=
        pow_lt_pow_left₀ Real.exp_one_gt_two (by positivity) (by decide)
      linarith
    linarith
  have hzero2 : (0 : ℝ) ∈ Set.Icc (charDelayReal 4 1 (1 / 100) (-(3 / 2)))
      (charDelayReal 4 1 (1 / 100) (-1)) :=
    ⟨hneg32.le, hneg1.le⟩
  obtain ⟨lam₂, hlam₂_mem, hlam₂_root⟩ :=
    intermediate_value_Icc (by norm_num : (-(3 / 2 : ℝ)) ≤ -1) hcont.continuousOn hzero2
  have hzero1 : (0 : ℝ) ∈ Set.Icc (charDelayReal 4 1 (1 / 100) (-(3 / 2)))
      (charDelayReal 4 1 (1 / 100) (-4000)) :=
    ⟨hneg32.le, hneg4000.le⟩
  obtain ⟨lam₁, hlam₁_mem, hlam₁_root⟩ :=
    intermediate_value_Icc' (by norm_num : (-4000 : ℝ) ≤ -(3 / 2)) hcont.continuousOn hzero1
  have hlam₁_lt : lam₁ < -(3 / 2) := by
    rcases lt_or_eq_of_le hlam₁_mem.2 with hlt | rfl
    · exact hlt
    · linarith
  have hlam₂_gt : -(3 / 2) < lam₂ := by
    rcases lt_or_eq_of_le hlam₂_mem.1 with hlt | hEq
    · exact hlt
    · rw [← hEq] at hlam₂_root
      linarith
  exact ⟨lam₁, lam₂, hlam₁_lt.trans hlam₂_gt, lt_of_le_of_lt hlam₂_mem.2 (by norm_num),
    hlam₁_root, hlam₂_root⟩

end Erratum6

/-! ### Erratum 7: Global Lipschitz Failure in `(C2)` for Delayed Logistic Reaction -/

section Erratum7

/-- For any `τ ≥ 0`, `delayedLogisticReaction τ hτ` fails to be globally Lipschitz on
`HistorySpace τ = C([-τ, 0], ℝ)`: evaluating on constant histories `n` and `n + 1` gives
`dist = 1` while `|f(n + 1) - f(n)| = 2 * n`. Consequently `(C2)` fails on all of `C([-τ, 0], ℝ)`,
whereas the `[0, 1]`-clamped functional `delayedLogisticReactionClamped τ hτ` satisfies
`(C1)`–`(C3)`. -/
theorem erratum_delayedLogistic_not_globally_lipschitz {τ : ℝ} (hτ : 0 ≤ τ) :
    (¬ ∃ L : NNReal, LipschitzWith L (delayedLogisticReaction τ hτ)) ∧
    (∀ (c : ℝ) (hc : 0 < c) (β : ℝ),
      ¬ CondC2 c hc hτ 1 β (delayedLogisticReaction τ hτ)) := by
  have hnot_lip : ¬ ∃ L : NNReal, LipschitzWith L (delayedLogisticReaction τ hτ) := by
    rintro ⟨L, hL⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((L : ℝ) / 2)
    let φ : HistorySpace τ := ContinuousMap.const _ ((n : ℝ) + 1)
    let ψ : HistorySpace τ := ContinuousMap.const _ (n : ℝ)
    have hdist : dist φ ψ ≤ 1 := by
      rw [ContinuousMap.dist_le zero_le_one]
      intro s
      simp only [φ, ψ, ContinuousMap.const_apply, Real.dist_eq]
      norm_num
    have hlip := hL.dist_le_mul φ ψ
    have hdiff : dist (delayedLogisticReaction τ hτ φ) (delayedLogisticReaction τ hτ ψ) =
        2 * (n : ℝ) := by
      simp only [delayedLogisticReaction_apply, φ, ψ, ContinuousMap.const_apply, Real.dist_eq]
      have hid : ((n : ℝ) + 1) * (1 - ((n : ℝ) + 1)) - (n : ℝ) * (1 - (n : ℝ)) =
          -(2 * (n : ℝ)) := by ring
      rw [hid, abs_neg, abs_of_nonneg (by positivity)]
    rw [hdiff] at hlip
    have hbound : 2 * (n : ℝ) ≤ (L : ℝ) := hlip.trans (mul_le_of_le_one_right L.coe_nonneg hdist)
    linarith
  exact ⟨hnot_lip, fun c hc β hC2 ↦ let ⟨L, _, hL⟩ := hC2.1; hnot_lip ⟨L, hL⟩⟩

end Erratum7

end Papers.arxiv_2510_22349

end

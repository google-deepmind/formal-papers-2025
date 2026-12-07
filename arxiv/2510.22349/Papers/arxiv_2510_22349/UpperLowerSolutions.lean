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

public import Papers.arxiv_2510_22349.LinearOperator

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 3 (Part III): Upper and Lower Solutions and Integral Profile Operator `F`

This module formalizes Definition 3.4 and Lemma 3.5 (with sharp
counterexamples showing necessity of the root-sign hypothesis) from Section 3 of Barker, Dong,
Luong, and Toan, "Traveling waves in nonclassical diffusion equations" (`arXiv:2510.22349`):

1. **Upper and lower solutions**: `IsUpperSolution` and `IsLowerSolution` (with `_def` and `_iff`
   unfolding lemmas) and the nonlinear integral operator `F_op = -L⁻¹ ∘ H`
   (`F_op_eq_neg_diffOpInvWeighted`).
2. **Order implications and fixed points**: when `charPoly c D β` has three distinct real roots
   `λ₁ < λ₂ < 0 < λ₃`, any upper solution satisfies `F(ϕ) ≤ ϕ` (`upperSolution_imp_F_le`), any
   lower solution satisfies `ϕ ≤ F(ϕ)` (`lowerSolution_imp_le_F`), and fixed points of `F` in
   `BC^3(ℝ, [0, K])` coincide with traveling-wave profile solutions
   (`F_op_eq_self_iff_profileODE`).
3. **Sharpness of the differential inequality converse**: even when `charPoly c D β` has three
   distinct real roots `λ₁ < λ₂ < 0 < λ₃` and `(C1)`–`(C3)` hold, there exist
   `ϕ ∈ BC^3(ℝ, [0, K])` with `F(ϕ) ≤ ϕ` that are not upper solutions
   (`not_upperSolution_of_F_le_counterexample`), and analogously for lower solutions
   (`not_lowerSolution_of_le_F_counterexample`).

## Main declarations

* `Papers.arxiv_2510_22349.IsUpperSolution`, `Papers.arxiv_2510_22349.IsLowerSolution`,
  `Papers.arxiv_2510_22349.F_op`,
  `Papers.arxiv_2510_22349.F_op_eq_neg_diffOpInvWeighted`.
* `Papers.arxiv_2510_22349.upperSolution_imp_F_le`,
  `Papers.arxiv_2510_22349.lowerSolution_imp_le_F`,
  `Papers.arxiv_2510_22349.F_op_eq_self_iff_profileODE`.
* `Papers.arxiv_2510_22349.not_upperSolution_of_F_le_counterexample`,
  `Papers.arxiv_2510_22349.not_lowerSolution_of_le_F_counterexample`.

## Source correspondence

* Section 3 (*Main Results*, Definition 3.4 and Lemma 3.5, lines 750–774),
  `Traveling_waves_in_nonclassical_diffusion_equations.tex`:
  * Definition of upper and lower solutions (Definition 3.4, lines 752–766): `IsUpperSolution`,
    `IsLowerSolution`, `F_op`.
  * Order implications and fixed-point equivalence (Lemma 3.5, lines 768–774):
    `upperSolution_imp_F_le`, `lowerSolution_imp_le_F`, `F_op_eq_self_iff_profileODE`.
  * Strict sharpness of the converse implications:
    `not_upperSolution_of_F_le_counterexample`, `not_lowerSolution_of_le_F_counterexample`.

## Formalization notes

* Lemma 3.5 (lines 768–772) holds as an implication from upper/lower solutions
  to `F(ϕ) ≤ ϕ` / `ϕ ≤ F(ϕ)` when the Green kernel of `L` is nonpositive (e.g. `charPoly c D β`
  has three distinct real roots `λ₁ < λ₂ < 0 < λ₃`); the reverse differential-inequality converse
  fails in general (`not_upperSolution_of_F_le_counterexample`,
  `not_lowerSolution_of_le_F_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_22349

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Interval Topology

/-! ### 6. Upper and lower solutions, operator `F`, and Lemma 3.5 -/

section UpperLowerSolutions

open scoped BoundedContinuousFunction

/-- Definition 3.4: `ϕ ∈ BC^3(ℝ, ℝ)` is an upper solution of Eq. (3.3)
if `c ϕ'''(ξ) + D ϕ''(ξ) - c ϕ'(ξ) + f_c(ϕ_ξ) ≤ 0` for all `ξ ∈ ℝ`. -/
@[expose] def IsUpperSolution (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ∃ hϕ : MemBCk 3 ϕ, ∀ ξ : ℝ,
    c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
      scaledReaction c hc hτ f
        (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ.1.continuous ξ) ≤ 0

/-- Definitional expansion of `IsUpperSolution`. -/
theorem isUpperSolution_def (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) :
    IsUpperSolution c D hc hτ f ϕ =
      (∃ hϕ : MemBCk 3 ϕ, ∀ ξ : ℝ,
        c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
          scaledReaction c hc hτ f
            (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ.1.continuous ξ) ≤ 0) :=
  rfl

/-- Characterization of `IsUpperSolution`. -/
@[simp, grind =]
theorem isUpperSolution_iff (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) :
    IsUpperSolution c D hc hτ f ϕ ↔
      ∃ hϕ : MemBCk 3 ϕ, ∀ ξ : ℝ,
        c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
          scaledReaction c hc hτ f
            (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ.1.continuous ξ) ≤ 0 :=
  Iff.rfl

/-- Definition 3.4: `ϕ ∈ BC^3(ℝ, ℝ)` is a lower solution of Eq. (3.3)
if `c ϕ'''(ξ) + D ϕ''(ξ) - c ϕ'(ξ) + f_c(ϕ_ξ) ≥ 0` for all `ξ ∈ ℝ`. -/
@[expose] def IsLowerSolution (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ∃ hϕ : MemBCk 3 ϕ, ∀ ξ : ℝ,
    0 ≤ c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
      scaledReaction c hc hτ f
        (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ.1.continuous ξ)

/-- Definitional expansion of `IsLowerSolution`. -/
theorem isLowerSolution_def (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) :
    IsLowerSolution c D hc hτ f ϕ =
      (∃ hϕ : MemBCk 3 ϕ, ∀ ξ : ℝ,
        0 ≤ c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
          scaledReaction c hc hτ f
            (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ.1.continuous ξ)) :=
  rfl

/-- Characterization of `IsLowerSolution`. -/
@[simp, grind =]
theorem isLowerSolution_iff (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) :
    IsLowerSolution c D hc hτ f ϕ ↔
      ∃ hϕ : MemBCk 3 ϕ, ∀ ξ : ℝ,
        0 ≤ c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
          scaledReaction c hc hτ f
            (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ.1.continuous ξ) :=
  Iff.rfl

/-- Nonlinear integral operator `F = -L⁻¹ ∘ H` on `BC(ℝ, [0, K])` under `(C3)`. -/
@[expose] noncomputable def F_op (c D β : ℝ) (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) (K : ℝ) (f : HistorySpace τ → ℝ)
    (hC3 : CondC3 c hc hτ K β f) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ)
    (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) (t : ℝ) : ℝ :=
  let ϕ_bc : ℝ →ᵇ ℝ := (BoundedContinuousFunction.ofNormedAddCommGroup ϕ hϕ K fun ξ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound ξ).1]
    exact (hbound ξ).2)
  let g : ℝ →ᵇ ℝ := Classical.choose hC3.1 ⟨ϕ_bc, hbound⟩
  let g₀ : B_mu 0 := (Dynamics.ExpWeightedMap.mkOfBound g g.continuous ‖g‖ fun ξ ↦ by
    simpa using g.norm_coe_le_norm ξ)
  Neg.neg (diffOpInvWeighted c D β 0 hc hD hβ le_rfl (spectralGap_zero hc hD hβ) g₀ t)

private noncomputable def H_opBZero {c β : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    {K : ℝ} {f : HistorySpace τ → ℝ} (hC3 : CondC3 c hc hτ K β f)
    (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) : B_mu 0 :=
  let ϕ_bc : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup ϕ hϕ K fun ξ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound ξ).1]
    exact (hbound ξ).2
  let g : ℝ →ᵇ ℝ := Classical.choose hC3.1 ⟨ϕ_bc, hbound⟩
  have hspec : ∀ ξ : ℝ, (g : ℝ → ℝ) ξ = H_op c β hc hτ f ϕ hϕ ξ := fun ξ ↦
    (Classical.choose_spec hC3.1).1 ⟨ϕ_bc, hbound⟩ ξ
  ⟨H_op c β hc hτ f ϕ hϕ,
    by rw [show H_op c β hc hτ f ϕ hϕ = g from (funext hspec).symm]; exact g.continuous,
    ⟨‖g‖, fun ξ ↦ by rw [← hspec ξ]; simpa using g.norm_coe_le_norm ξ⟩⟩

/-- Representation of `F_op` via any `h : B_mu 0` equal to `H_op c β hc hτ f ϕ hϕ`. -/
lemma F_op_eq_neg_diffOpInvWeighted {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ} (hC3 : CondC3 c hc hτ K β f)
    {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K)
    (h : B_mu 0) (hh : ∀ ξ : ℝ, h ξ = H_op c β hc hτ f ϕ hϕ ξ) (t : ℝ) :
    F_op c D β hc hD hβ hτ K f hC3 ϕ hϕ hbound t =
      -(diffOpInvWeighted c D β 0 hc hD hβ le_rfl (spectralGap_zero hc hD hβ) h t) := by
  let ϕ_bc : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup ϕ hϕ K fun ξ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound ξ).1]
    exact (hbound ξ).2
  let g : ℝ →ᵇ ℝ := Classical.choose hC3.1 ⟨ϕ_bc, hbound⟩
  let g₀ : B_mu 0 := Dynamics.ExpWeightedMap.mkOfBound g g.continuous ‖g‖ fun ξ ↦ by
    simpa using g.norm_coe_le_norm ξ
  have heq : g₀ = h := by
    ext ξ
    exact ((Classical.choose_spec hC3.1).1 ⟨ϕ_bc, hbound⟩ ξ).trans (hh ξ).symm
  change -(diffOpInvWeighted c D β 0 hc hD hβ le_rfl (spectralGap_zero hc hD hβ) g₀ t) = _
  rw [heq]

private lemma phi_sub_F_op_eq_greenConvolution {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ} (hC3 : CondC3 c hc hτ K β f)
    {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {ϕ : ℝ → ℝ} (hmem : MemBCk 3 ϕ) (hϕ : Continuous ϕ)
    (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) (t : ℝ) :
    ϕ t - F_op c D β hc hD hβ hτ K f hC3 ϕ hϕ hbound t =
      ∫ s : ℝ, greenKernel c lam₁ lam₂ lam₃ (t - s) *
        (c * iteratedDeriv 3 ϕ s + D * iteratedDeriv 2 ϕ s - c * deriv ϕ s +
          scaledReaction c hc hτ f
            (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ s)) := by
  let ϕ_bc : BC3_mu 0 := ⟨ϕ, memBCk_three_memBC3_mu le_rfl hmem⟩
  let Lϕ : B_mu 0 := diffOpWeighted c D β 0 ϕ_bc
  let Hϕ : B_mu 0 := H_opBZero hc hτ hC3 ϕ hϕ hbound
  have hμ : (0 : ℝ) < min (-lam₂) lam₃ := lt_min (neg_pos.mpr h₂₀) h₀₃
  have hgap_eq : (spectralGap_zero hc hD hβ : ∀ lam : ℂ, charPoly c D β lam = 0 → 0 < |lam.re|) =
      spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ :=
    Subsingleton.elim _ _
  have hϕ_eq : ϕ t = diffOpInvWeighted c D β 0 hc hD hβ le_rfl
      (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) Lϕ t := by
    have hinv := diffOpInvWeighted_left_inv hc hD hβ le_rfl
      (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) ϕ_bc
    exact (congrArg (fun u : BC3_mu 0 ↦ u t) hinv).symm
  have hF_eq : F_op c D β hc hD hβ hτ K f hC3 ϕ hϕ hbound t =
      -(diffOpInvWeighted c D β 0 hc hD hβ le_rfl
        (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) Hϕ t) := by
    rw [F_op_eq_neg_diffOpInvWeighted hc hD hβ hτ hC3 hϕ hbound Hϕ (fun _ ↦ rfl), hgap_eq]
  rw [hϕ_eq, hF_eq, sub_neg_eq_add]
  have hlin : diffOpInvWeighted c D β 0 hc hD hβ le_rfl
      (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) Lϕ t +
      diffOpInvWeighted c D β 0 hc hD hβ le_rfl
        (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) Hϕ t =
      diffOpInvWeighted c D β 0 hc hD hβ le_rfl
        (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) (Lϕ + Hϕ) t := by
    rw [map_add, BC3_mu.add_apply]
  rw [hlin, diffOpInvWeighted_eq_greenConvolution hc hD hβ h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ le_rfl hμ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  have hadd : (Lϕ + Hϕ) s =
      c * iteratedDeriv 3 ϕ s + D * iteratedDeriv 2 ϕ s - c * deriv ϕ s +
        scaledReaction c hc hτ f
          (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ s) := by
    rw [Dynamics.ExpWeightedMap.add_apply, diffOpWeighted_apply, diffOp_apply]
    change (c * iteratedDeriv 3 ϕ s + D * iteratedDeriv 2 ϕ s - c * deriv ϕ s - β * ϕ s) +
      H_op c β hc hτ f ϕ hϕ s = _
    rw [H_op_apply]
    ring
  rw [hadd]

/-- Lemma 3.5 (upper solution implication): if `ϕ ∈ BC^3(ℝ, [0, K])`
is an upper solution and `Δ(λ)` has three distinct real roots `λ₁ < λ₂ < 0 < λ₃`, then
`F(ϕ)(t) ≤ ϕ(t)` for all `t ∈ ℝ`. -/
theorem upperSolution_imp_F_le {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC3 : CondC3 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ}
    (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {ϕ : ℝ → ℝ} (hmem : MemBCk 3 ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K)
    (hup : IsUpperSolution c D hc hτ f ϕ) :
    ∀ t : ℝ, F_op c D β hc hD hβ hτ K f hC3 ϕ hmem.1.continuous hbound t ≤ ϕ t := by
  obtain ⟨_, hle⟩ := hup
  intro t
  rw [← sub_nonneg, phi_sub_F_op_eq_greenConvolution hc hD hβ hτ hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃
    hmem hmem.1.continuous hbound t]
  refine integral_nonneg fun s ↦ ?_
  exact mul_nonneg_of_nonpos_of_nonpos
    (greenKernel_neg hc h₁₂ h₂₀ h₀₃ (t - s)).le (hle s)

/-- Lemma 3.5 (lower solution implication): if `ϕ ∈ BC^3(ℝ, [0, K])`
is a lower solution and `Δ(λ)` has three distinct real roots `λ₁ < λ₂ < 0 < λ₃`, then
`ϕ(t) ≤ F(ϕ)(t)` for all `t ∈ ℝ`. -/
theorem lowerSolution_imp_le_F {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC3 : CondC3 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ}
    (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {ϕ : ℝ → ℝ} (hmem : MemBCk 3 ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K)
    (hlow : IsLowerSolution c D hc hτ f ϕ) :
    ∀ t : ℝ, ϕ t ≤ F_op c D β hc hD hβ hτ K f hC3 ϕ hmem.1.continuous hbound t := by
  obtain ⟨_, hge⟩ := hlow
  intro t
  rw [← sub_nonpos, phi_sub_F_op_eq_greenConvolution hc hD hβ hτ hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃
    hmem hmem.1.continuous hbound t]
  refine integral_nonpos fun s ↦ ?_
  exact mul_nonpos_of_nonpos_of_nonneg
    (greenKernel_neg hc h₁₂ h₂₀ h₀₃ (t - s)).le (hge s)

/-- Fixed points of `F_op` in `BC^3(ℝ, [0, K])` coincide with solutions of `profileODE`. -/
theorem F_op_eq_self_iff_profileODE {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC3 : CondC3 c hc hτ K β f) {ϕ : ℝ → ℝ} (hmem : MemBCk 3 ϕ)
    (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) :
    (∀ t : ℝ, F_op c D β hc hD hβ hτ K f hC3 ϕ hmem.1.continuous hbound t = ϕ t) ↔
      profileODE c D hc hτ f ϕ hmem.1.continuous := by
  have hϕ : Continuous ϕ := hmem.1.continuous
  let ϕ_bc : BC3_mu 0 := ⟨ϕ, memBCk_three_memBC3_mu le_rfl hmem⟩
  let Hϕ : B_mu 0 := H_opBZero hc hτ hC3 ϕ hϕ hbound
  have hF_eq : ∀ t, F_op c D β hc hD hβ hτ K f hC3 ϕ hϕ hbound t =
      -(diffOpInvWeighted c D β 0 hc hD hβ le_rfl (spectralGap_zero hc hD hβ) Hϕ t) :=
    F_op_eq_neg_diffOpInvWeighted hc hD hβ hτ hC3 hϕ hbound Hϕ (fun _ ↦ rfl)
  constructor
  · intro hfix
    have hinv_eq : diffOpInvWeighted c D β 0 hc hD hβ le_rfl (spectralGap_zero hc hD hβ) Hϕ =
        -ϕ_bc := by
      ext t
      rw [BC3_mu.neg_apply]
      change diffOpInvWeighted c D β 0 hc hD hβ le_rfl (spectralGap_zero hc hD hβ) Hϕ t = -ϕ t
      linarith [hF_eq t, hfix t]
    have hL_eq : Hϕ = diffOpWeighted c D β 0 (-ϕ_bc) := by
      have hr := diffOpInvWeighted_right_inv hc hD hβ le_rfl (spectralGap_zero hc hD hβ) Hϕ
      rw [hinv_eq] at hr
      exact hr.symm
    intro ξ
    have hξ := congrArg (fun m : B_mu 0 ↦ m ξ) hL_eq
    rw [map_neg, Dynamics.ExpWeightedMap.neg_apply, diffOpWeighted_apply, diffOp_apply] at hξ
    change H_op c β hc hτ f ϕ hϕ ξ =
      -(c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ - β * ϕ ξ) at hξ
    rw [H_op_apply] at hξ
    change 1 * c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
      scaledReaction c hc hτ f
        (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ ξ) = 0
    linarith
  · intro hode t
    have hL_eq : Hϕ = diffOpWeighted c D β 0 (-ϕ_bc) := by
      ext ξ
      rw [map_neg, Dynamics.ExpWeightedMap.neg_apply, diffOpWeighted_apply, diffOp_apply]
      have hξ := hode ξ
      change 1 * c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
        scaledReaction c hc hτ f
          (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ ξ) = 0 at hξ
      change H_op c β hc hτ f ϕ hϕ ξ =
        -(c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ - β * ϕ ξ)
      rw [H_op_apply]
      linarith
    rw [hF_eq t, hL_eq, diffOpInvWeighted_left_inv, BC3_mu.neg_apply]
    change -(-ϕ t) = ϕ t
    ring

private noncomputable def ceSigmoid (t : ℝ) : ℝ :=
  (1 + Real.exp (-t / 10))⁻¹

private lemma ceSigmoid_pos (t : ℝ) : 0 < ceSigmoid t :=
  inv_pos.mpr (by positivity)

private lemma ceSigmoid_lt_one (t : ℝ) : ceSigmoid t < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-t / 10)])

private lemma ceSigmoid_mem_Icc (t : ℝ) : ceSigmoid t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(ceSigmoid_pos t).le, (ceSigmoid_lt_one t).le⟩

private lemma ceSigmoid_zero : ceSigmoid 0 = 1 / 2 := by
  norm_num [ceSigmoid]

private lemma ceSigmoid_hasDerivAt (t : ℝ) :
    HasDerivAt ceSigmoid ((1 / 10) * ceSigmoid t * (1 - ceSigmoid t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x / 10))
      (Real.exp (-t / 10) * (-1 / 10)) t :=
    ((hasDerivAt_id t).neg.div_const 10).exp.const_add 1
  have hne : 1 + Real.exp (-t / 10) ≠ 0 := by positivity
  refine (h1.inv hne).congr_deriv ?_
  simp only [ceSigmoid]
  field_simp
  ring

private lemma ceSigmoid_continuous : Continuous ceSigmoid :=
  continuous_iff_continuousAt.2 fun t ↦ (ceSigmoid_hasDerivAt t).continuousAt

private lemma memBCk_three_of_poly_chain {P P' P₁ P₁' P₂ P₂' P₃ : ℝ → ℝ}
    (hP : ∀ u, HasDerivAt P (P' u) u)
    (h1 : ∀ u, (1 / 10) * u * (1 - u) * P' u = P₁ u)
    (hP₁ : ∀ u, HasDerivAt P₁ (P₁' u) u)
    (h2 : ∀ u, (1 / 10) * u * (1 - u) * P₁' u = P₂ u)
    (hP₂ : ∀ u, HasDerivAt P₂ (P₂' u) u)
    (h3 : ∀ u, (1 / 10) * u * (1 - u) * P₂' u = P₃ u)
    (hc0 : Continuous P) (hc1 : Continuous P₁) (hc2 : Continuous P₂) (hc3 : Continuous P₃) :
    MemBCk 3 (fun t ↦ P (ceSigmoid t)) ∧
    (∀ t, deriv (fun x ↦ P (ceSigmoid x)) t = P₁ (ceSigmoid t)) ∧
    (∀ t, iteratedDeriv 2 (fun x ↦ P (ceSigmoid x)) t = P₂ (ceSigmoid t)) ∧
    (∀ t, iteratedDeriv 3 (fun x ↦ P (ceSigmoid x)) t = P₃ (ceSigmoid t)) := by
  have hd1 : ∀ t, HasDerivAt (fun x ↦ P (ceSigmoid x)) (P₁ (ceSigmoid t)) t := fun t ↦ by
    refine ((hP (ceSigmoid t)).comp t (ceSigmoid_hasDerivAt t)).congr_deriv ?_
    rw [← h1 (ceSigmoid t)]; ring
  have hd1_eq : deriv (fun x ↦ P (ceSigmoid x)) = fun x ↦ P₁ (ceSigmoid x) :=
    funext fun t ↦ (hd1 t).deriv
  have hd2 : ∀ t, HasDerivAt (fun x ↦ P₁ (ceSigmoid x)) (P₂ (ceSigmoid t)) t := fun t ↦ by
    refine ((hP₁ (ceSigmoid t)).comp t (ceSigmoid_hasDerivAt t)).congr_deriv ?_
    rw [← h2 (ceSigmoid t)]; ring
  have hd2_eq : iteratedDeriv 2 (fun x ↦ P (ceSigmoid x)) = fun x ↦ P₂ (ceSigmoid x) :=
    funext fun t ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_eq, (hd2 t).deriv]
  have hd3 : ∀ t, HasDerivAt (fun x ↦ P₂ (ceSigmoid x)) (P₃ (ceSigmoid t)) t := fun t ↦ by
    refine ((hP₂ (ceSigmoid t)).comp t (ceSigmoid_hasDerivAt t)).congr_deriv ?_
    rw [← h3 (ceSigmoid t)]; ring
  have hd3_eq : iteratedDeriv 3 (fun x ↦ P (ceSigmoid x)) = fun x ↦ P₃ (ceSigmoid x) :=
    funext fun t ↦ by rw [iteratedDeriv_succ, hd2_eq, (hd3 t).deriv]
  have hcd2 : ContDiff ℝ (1 : ℕ) (iteratedDeriv 2 (fun x ↦ P (ceSigmoid x))) := by
    refine contDiff_one_iff_deriv.2 ⟨fun t ↦ ?_, ?_⟩
    · rw [hd2_eq]; exact (hd3 t).differentiableAt
    · have h : deriv (iteratedDeriv 2 (fun x ↦ P (ceSigmoid x))) =
          iteratedDeriv 3 (fun x ↦ P (ceSigmoid x)) := by
        conv_rhs => rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
      rw [h, hd3_eq]
      exact hc3.comp ceSigmoid_continuous
  have hcd1 : ContDiff ℝ (2 : ℕ) (deriv (fun x ↦ P (ceSigmoid x))) := by
    refine (contDiff_succ_iff_deriv (n := (1 : ℕ))).2
      ⟨fun t ↦ ?_, fun hω ↦ absurd hω (by decide), ?_⟩
    · rw [hd1_eq]; exact (hd2 t).differentiableAt
    · have h : deriv (deriv (fun x ↦ P (ceSigmoid x))) =
          iteratedDeriv 2 (fun x ↦ P (ceSigmoid x)) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      rw [h]; exact hcd2
  have hcd3 : ContDiff ℝ 3 (fun x ↦ P (ceSigmoid x)) :=
    (contDiff_succ_iff_deriv (n := (2 : ℕ))).2
      ⟨fun t ↦ (hd1 t).differentiableAt, fun hω ↦ absurd hω (by decide), hcd1⟩
  have hbdd : ∀ R : ℝ → ℝ, Continuous R → BddAbove (Set.range fun t : ℝ ↦ ‖R (ceSigmoid t)‖) := by
    intro R hR
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hR.continuousOn
    exact ⟨C, Set.forall_mem_range.2 fun t ↦ hC (ceSigmoid t) (ceSigmoid_mem_Icc t)⟩
  refine ⟨⟨hcd3, fun k hk ↦ ?_⟩,
    fun t ↦ congrFun hd1_eq t, fun t ↦ congrFun hd2_eq t, fun t ↦ congrFun hd3_eq t⟩
  rcases Nat.le_succ_iff.mp hk with hk2 | rfl
  · rcases Nat.le_succ_iff.mp hk2 with hk1 | rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
      · simpa using hbdd P hc0
      · simpa [iteratedDeriv_one, hd1_eq] using hbdd P₁ hc1
    · simpa [hd2_eq] using hbdd P₂ hc2
  · simpa [hd3_eq] using hbdd P₃ hc3

private noncomputable def ceClamp (x : ℝ) : ℝ := max 0 (min 1 x)

private noncomputable def ceGs (s u : ℝ) : ℝ :=
  u * (1 - u) * ((49 / 1000 + (106 / 1000) * u - (6 / 1000) * u ^ 2) +
    s * ((1 / 1000) * (1 - 46 * u + 372 * u ^ 2 - 1048 * u ^ 3 + 1200 * u ^ 4 - 480 * u ^ 5) +
      (5 / 100) * (1 - 22 * u + 102 * u ^ 2 - 160 * u ^ 3 + 80 * u ^ 4) -
      (1 / 10) * (1 - 10 * u + 24 * u ^ 2 - 16 * u ^ 3) -
      4 * (1 - 2 * u) ^ 2))

private noncomputable def ceFun (s : ℝ) : HistorySpace 0 → ℝ :=
  fun ψ ↦ ceGs s (ceClamp (ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 le_rfl)⟩))

private lemma ceFun_conds (s : ℝ) (hs : |s| ≤ 1 / 10000) :
    CondC1 (τ := 0) le_rfl 1 (ceFun s) ∧
    CondC2 1 zero_lt_one le_rfl 1 4 (ceFun s) ∧
    CondC3 1 zero_lt_one le_rfl 1 4 (ceFun s) := by
  let z₀ : Set.Icc (-(0 : ℝ)) 0 := ⟨0, right_mem_Icc.2 (neg_nonpos.2 le_rfl)⟩
  have hcl_mem : ∀ x, ceClamp x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
  have hcl_lip : ∀ x y : ℝ, |ceClamp y - ceClamp x| ≤ |y - x| := fun x y ↦ by
    have hmin : |min 1 y - min 1 x| ≤ |y - x| := by
      rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy
      · simp [min_eq_right hx, min_eq_right hy]
      · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (sub_nonneg.mpr hx),
          abs_of_nonneg (sub_nonneg.mpr (hx.trans hy))]
        linarith
      · rw [min_eq_left hx, min_eq_right hy, abs_sub_comm y 1, abs_sub_comm y x,
          abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
        linarith
      · simp [min_eq_left hx, min_eq_left hy]
    refine le_trans ?_ hmin
    dsimp [ceClamp]
    rcases le_total 0 (min 1 x) with hx | hx <;> rcases le_total 0 (min 1 y) with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_of_nonpos (sub_nonpos.mpr hx),
        abs_of_nonpos (sub_nonpos.mpr (hy.trans hx))]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonneg (sub_nonneg.mpr hy),
        abs_of_nonneg (sub_nonneg.mpr (hx.trans hy))]
      linarith
    · simp [max_eq_left hx, max_eq_left hy]
  have hgs_eq : ∀ x : ℝ, ceGs s x =
      ((49 / 1000) * x + (57 / 1000) * x ^ 2 - (112 / 1000) * x ^ 3 + (6 / 1000) * x ^ 4) +
        s * ((1 / 1000) * (x - 47 * x ^ 2 + 418 * x ^ 3 - 1420 * x ^ 4 + 2248 * x ^ 5 -
            1680 * x ^ 6 + 480 * x ^ 7) +
          (5 / 100) * (x - 23 * x ^ 2 + 124 * x ^ 3 - 262 * x ^ 4 + 240 * x ^ 5 - 80 * x ^ 6) -
          (1 / 10) * (x - 11 * x ^ 2 + 34 * x ^ 3 - 40 * x ^ 4 + 16 * x ^ 5) -
          4 * (x - 5 * x ^ 2 + 8 * x ^ 3 - 4 * x ^ 4)) := fun x ↦ by
    dsimp [ceGs]; ring
  let gs' : ℝ → ℝ := fun x ↦
    (49 / 1000 + (114 / 1000) * x - (336 / 1000) * x ^ 2 + (24 / 1000) * x ^ 3) +
      s * ((1 / 1000) * (1 - 94 * x + 1254 * x ^ 2 - 5680 * x ^ 3 + 11240 * x ^ 4 -
          10080 * x ^ 5 + 3360 * x ^ 6) +
        (5 / 100) * (1 - 46 * x + 372 * x ^ 2 - 1048 * x ^ 3 + 1200 * x ^ 4 - 480 * x ^ 5) -
        (1 / 10) * (1 - 22 * x + 102 * x ^ 2 - 160 * x ^ 3 + 80 * x ^ 4) -
        4 * (1 - 10 * x + 24 * x ^ 2 - 16 * x ^ 3))
  have hgs_deriv : ∀ x, HasDerivAt (ceGs s) (gs' x) x := fun x ↦ by
    rw [funext hgs_eq]
    have hA : HasDerivAt
        (fun y ↦ (49 / 1000) * y + (57 / 1000) * y ^ 2 - (112 / 1000) * y ^ 3 +
          (6 / 1000) * y ^ 4)
        (49 / 1000 + (114 / 1000) * x - (336 / 1000) * x ^ 2 + (24 / 1000) * x ^ 3) x := by
      have h1 := ((hasDerivAt_id x).const_mul (49 / 1000)).add
        ((hasDerivAt_pow 2 x).const_mul (57 / 1000))
      have h2 := (h1.sub ((hasDerivAt_pow 3 x).const_mul (112 / 1000))).add
        ((hasDerivAt_pow 4 x).const_mul (6 / 1000))
      exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, id_eq])).congr_deriv (by norm_num; ring)
    have h7 : HasDerivAt
        (fun y ↦ y - 47 * y ^ 2 + 418 * y ^ 3 - 1420 * y ^ 4 + 2248 * y ^ 5 -
          1680 * y ^ 6 + 480 * y ^ 7)
        (1 - 94 * x + 1254 * x ^ 2 - 5680 * x ^ 3 + 11240 * x ^ 4 -
          10080 * x ^ 5 + 3360 * x ^ 6) x := by
      have h1 := ((((((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).const_mul 47)).add
        ((hasDerivAt_pow 3 x).const_mul 418)).sub ((hasDerivAt_pow 4 x).const_mul 1420)).add
        ((hasDerivAt_pow 5 x).const_mul 2248)).sub ((hasDerivAt_pow 6 x).const_mul 1680)).add
        ((hasDerivAt_pow 7 x).const_mul 480)
      exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, id_eq])).congr_deriv (by norm_num; ring)
    have h6 : HasDerivAt
        (fun y ↦ y - 23 * y ^ 2 + 124 * y ^ 3 - 262 * y ^ 4 + 240 * y ^ 5 - 80 * y ^ 6)
        (1 - 46 * x + 372 * x ^ 2 - 1048 * x ^ 3 + 1200 * x ^ 4 - 480 * x ^ 5) x := by
      have h1 := (((((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).const_mul 23)).add
        ((hasDerivAt_pow 3 x).const_mul 124)).sub ((hasDerivAt_pow 4 x).const_mul 262)).add
        ((hasDerivAt_pow 5 x).const_mul 240)).sub ((hasDerivAt_pow 6 x).const_mul 80)
      exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, id_eq])).congr_deriv (by norm_num; ring)
    have h5 : HasDerivAt
        (fun y ↦ y - 11 * y ^ 2 + 34 * y ^ 3 - 40 * y ^ 4 + 16 * y ^ 5)
        (1 - 22 * x + 102 * x ^ 2 - 160 * x ^ 3 + 80 * x ^ 4) x := by
      have h1 := ((((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).const_mul 11)).add
        ((hasDerivAt_pow 3 x).const_mul 34)).sub ((hasDerivAt_pow 4 x).const_mul 40)).add
        ((hasDerivAt_pow 5 x).const_mul 16)
      exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, id_eq])).congr_deriv (by norm_num; ring)
    have h4 : HasDerivAt
        (fun y ↦ y - 5 * y ^ 2 + 8 * y ^ 3 - 4 * y ^ 4)
        (1 - 10 * x + 24 * x ^ 2 - 16 * x ^ 3) x := by
      have h1 := (((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).const_mul 5)).add
        ((hasDerivAt_pow 3 x).const_mul 8)).sub ((hasDerivAt_pow 4 x).const_mul 4)
      exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, id_eq])).congr_deriv (by norm_num; ring)
    have hB := (((h7.const_mul (1 / 1000)).add (h6.const_mul (5 / 100))).sub
      (h5.const_mul (1 / 10))).sub (h4.const_mul 4)
    exact hA.add (hB.const_mul s)
  have hgs_lip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |ceGs s v - ceGs s u| ≤ 2 * |v - u| := by
    have hgb : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖gs' x‖ ≤ 2 := fun x hx ↦ by
      obtain ⟨hx0, hx1⟩ := hx
      have x2u : x ^ 2 ≤ 1 := by nlinarith
      have x3u : x ^ 3 ≤ 1 := by nlinarith
      have x4u : x ^ 4 ≤ 1 := by nlinarith
      have x5u : x ^ 5 ≤ 1 := by nlinarith
      have x6u : x ^ 6 ≤ 1 := by nlinarith
      have x2l : 0 ≤ x ^ 2 := sq_nonneg x
      have x3l : 0 ≤ x ^ 3 := pow_nonneg hx0 3
      have x4l : 0 ≤ x ^ 4 := pow_nonneg hx0 4
      have x5l : 0 ≤ x ^ 5 := pow_nonneg hx0 5
      have x6l : 0 ≤ x ^ 6 := pow_nonneg hx0 6
      have hA : |49 / 1000 + (114 / 1000) * x - (336 / 1000) * x ^ 2 +
          (24 / 1000) * x ^ 3| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [hx0, hx1, x2u, x3u, x2l, x3l],
          by linarith only [hx0, hx1, x2u, x3u, x2l, x3l]⟩
      have hpoly : |(1 / 1000) * (1 - 94 * x + 1254 * x ^ 2 - 5680 * x ^ 3 + 11240 * x ^ 4 -
            10080 * x ^ 5 + 3360 * x ^ 6) +
          (5 / 100) * (1 - 46 * x + 372 * x ^ 2 - 1048 * x ^ 3 + 1200 * x ^ 4 - 480 * x ^ 5) -
          (1 / 10) * (1 - 22 * x + 102 * x ^ 2 - 160 * x ^ 3 + 80 * x ^ 4) -
          4 * (1 - 10 * x + 24 * x ^ 2 - 16 * x ^ 3)| ≤ 400 :=
        abs_le.mpr
          ⟨by linarith only [hx0, hx1, x2u, x3u, x4u, x5u, x6u, x2l, x3l, x4l, x5l, x6l],
           by linarith only [hx0, hx1, x2u, x3u, x4u, x5u, x6u, x2l, x3l, x4l, x5l, x6l]⟩
      have hsB : |s * ((1 / 1000) * (1 - 94 * x + 1254 * x ^ 2 - 5680 * x ^ 3 +
            11240 * x ^ 4 - 10080 * x ^ 5 + 3360 * x ^ 6) +
          (5 / 100) * (1 - 46 * x + 372 * x ^ 2 - 1048 * x ^ 3 + 1200 * x ^ 4 - 480 * x ^ 5) -
          (1 / 10) * (1 - 22 * x + 102 * x ^ 2 - 160 * x ^ 3 + 80 * x ^ 4) -
          4 * (1 - 10 * x + 24 * x ^ 2 - 16 * x ^ 3))| ≤ 1 := by
        rw [abs_mul]
        nlinarith only [hs, hpoly, abs_nonneg s]
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans ((add_le_add hA hsB).trans (by norm_num))
    intro u hu v hv
    simpa [Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (fun x _ ↦ (hgs_deriv x).differentiableAt)
        (fun x hx ↦ by rw [(hgs_deriv x).deriv]; exact hgb x hx) hu hv
  have hC1 : CondC1 (τ := 0) le_rfl 1 (ceFun s) := by
    refine ⟨zero_lt_one, ?_, ?_, ?_⟩
    · simp [ceFun, ceClamp, ceGs]
    · simp [ceFun, ceClamp, ceGs]
    · intro u hu0 hu1
      have hfu : ceFun s (ContinuousMap.const _ u) = ceGs s u := by
        change ceGs s (ceClamp u) = ceGs s u
        simp [ceClamp, min_eq_right hu1.le, max_eq_right hu0.le]
      rw [hfu]
      dsimp [ceGs]
      have hu2 : u ^ 2 ≤ 1 := by nlinarith
      have hu3 : u ^ 3 ≤ 1 := by nlinarith
      have hu4 : u ^ 4 ≤ 1 := by nlinarith
      have hu5 : u ^ 5 ≤ 1 := by nlinarith
      have hp2 : 0 ≤ u ^ 2 := sq_nonneg u
      have hp3 : 0 ≤ u ^ 3 := pow_nonneg hu0.le 3
      have hp4 : 0 ≤ u ^ 4 := pow_nonneg hu0.le 4
      have hp5 : 0 ≤ u ^ 5 := pow_nonneg hu0.le 5
      have hQ₀ : 43 / 1000 ≤ 49 / 1000 + (106 / 1000) * u - (6 / 1000) * u ^ 2 := by
        linarith only [hu0, hu2, hp2]
      have hQw : |(1 / 1000) * (1 - 46 * u + 372 * u ^ 2 - 1048 * u ^ 3 + 1200 * u ^ 4 -
            480 * u ^ 5) +
          (5 / 100) * (1 - 22 * u + 102 * u ^ 2 - 160 * u ^ 3 + 80 * u ^ 4) -
          (1 / 10) * (1 - 10 * u + 24 * u ^ 2 - 16 * u ^ 3) -
          4 * (1 - 2 * u) ^ 2| ≤ 40 := by
        rw [show (1 - 2 * u) ^ 2 = 1 - 4 * u + 4 * u ^ 2 by ring]
        exact abs_le.mpr
          ⟨by linarith only [hu0, hu1, hu2, hu3, hu4, hu5, hp2, hp3, hp4, hp5],
           by linarith only [hu0, hu1, hu2, hu3, hu4, hu5, hp2, hp3, hp4, hp5]⟩
      have hsQw : |s * ((1 / 1000) * (1 - 46 * u + 372 * u ^ 2 - 1048 * u ^ 3 +
            1200 * u ^ 4 - 480 * u ^ 5) +
          (5 / 100) * (1 - 22 * u + 102 * u ^ 2 - 160 * u ^ 3 + 80 * u ^ 4) -
          (1 / 10) * (1 - 10 * u + 24 * u ^ 2 - 16 * u ^ 3) -
          4 * (1 - 2 * u) ^ 2)| ≤ 4 / 1000 := by
        rw [abs_mul]
        nlinarith only [hs, hQw, abs_nonneg s]
      have hsum_pos : 0 < (49 / 1000 + (106 / 1000) * u - (6 / 1000) * u ^ 2) +
          s * ((1 / 1000) * (1 - 46 * u + 372 * u ^ 2 - 1048 * u ^ 3 + 1200 * u ^ 4 -
              480 * u ^ 5) +
            (5 / 100) * (1 - 22 * u + 102 * u ^ 2 - 160 * u ^ 3 + 80 * u ^ 4) -
            (1 / 10) * (1 - 10 * u + 24 * u ^ 2 - 16 * u ^ 3) -
            4 * (1 - 2 * u) ^ 2) := by
        linarith only [(abs_le.mp hsQw).1, hQ₀]
      exact mul_pos (mul_pos hu0 (sub_pos.mpr hu1)) hsum_pos
  have hlip_f : ∀ a b : HistorySpace 0, |ceFun s a - ceFun s b| ≤ 2 * |a z₀ - b z₀| := fun a b ↦
    (hgs_lip (ceClamp (b z₀)) (hcl_mem _) (ceClamp (a z₀)) (hcl_mem _)).trans
      (mul_le_mul_of_nonneg_left (hcl_lip _ _) (by norm_num))
  have hC2 : CondC2 1 zero_lt_one le_rfl 1 4 (ceFun s) := by
    refine ⟨⟨2, by norm_num, LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ ?_⟩, by norm_num, ?_⟩
    · rw [Real.dist_eq]
      refine (hlip_f ψ₁ ψ₂).trans ?_
      rw [← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left
        ((ContinuousMap.dist_le (f := ψ₁) (g := ψ₂) dist_nonneg).1 le_rfl z₀) (by norm_num)
    · intro φ ψ hord
      let z₁ : Set.Icc (-(1 * (0 : ℝ))) 0 :=
        ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg zero_lt_one.le le_rfl))⟩
      have hseg_eq : ∀ χ : HistorySpace (1 * (0 : ℝ)),
          scaledHistory 1 zero_lt_one χ z₀ = χ z₁ := fun χ ↦ by
        rw [scaledHistory_apply]
        exact congrArg χ (Subtype.ext (by simp [z₁, z₀]))
      have hdiff := hlip_f (scaledHistory 1 zero_lt_one φ) (scaledHistory 1 zero_lt_one ψ)
      rw [hseg_eq φ, hseg_eq ψ] at hdiff
      have hsub := (abs_le.mp hdiff).1
      have hpos_sub : 0 ≤ φ z₁ - ψ z₁ := sub_nonneg.mpr (hord z₁).2.1
      have habs_eq : |φ z₁ - ψ z₁| = φ z₁ - ψ z₁ := abs_of_nonneg hpos_sub
      rw [scaledReaction_apply, scaledReaction_apply]
      change 0 ≤ ceFun s (scaledHistory 1 zero_lt_one φ) -
        ceFun s (scaledHistory 1 zero_lt_one ψ) + 4 * (φ z₁ - ψ z₁)
      linarith only [hsub, habs_eq, hpos_sub]
  exact ⟨hC1, hC2, condC3_of_condC1_condC2 zero_lt_one le_rfl hC1 hC2⟩

private lemma exists_counterexample_family (s : ℝ) (hs : |s| ≤ 1 / 10000) :
    ∃ (c D β τ K : ℝ) (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) (hτ : 0 ≤ τ)
      (f : HistorySpace τ → ℝ) (_ : CondC1 hτ K f) (_ : CondC2 c hc hτ K β f)
      (hC3 : CondC3 c hc hτ K β f) (lam₁ lam₂ lam₃ : ℝ),
      lam₁ < lam₂ ∧ lam₂ < 0 ∧ 0 < lam₃ ∧
      charPoly c D β (lam₁ : ℂ) = 0 ∧
      charPoly c D β (lam₂ : ℂ) = 0 ∧
      charPoly c D β (lam₃ : ℂ) = 0 ∧
      ∃ (ϕ : ℝ → ℝ) (hmem : MemBCk 3 ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K),
        (∀ t : ℝ, ϕ t - F_op c D β hc hD hβ hτ K f hC3 ϕ hmem.1.continuous hbound t =
          s * ceSigmoid t * (1 - ceSigmoid t) * (1 - 2 * ceSigmoid t) ^ 2) ∧
        c * iteratedDeriv 3 ϕ 0 + D * iteratedDeriv 2 ϕ 0 - c * deriv ϕ 0 +
          scaledReaction c hc hτ f
            (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hmem.1.continuous 0) =
          s / 160 := by
  have hchar_cont : Continuous (charPolyReal 1 5 4) := by
    change Continuous (fun lam : ℝ ↦ 1 * lam ^ 3 + 5 * lam ^ 2 - 1 * lam - 4)
    fun_prop
  have hiv1 : (0 : ℝ) ∈ Set.Icc (charPolyReal 1 5 4 (-6)) (charPolyReal 1 5 4 (-1)) := by
    norm_num [charPolyReal_apply]
  obtain ⟨lam₁, hlam₁_mem, hlam₁_root⟩ :=
    intermediate_value_Icc (by norm_num : (-6 : ℝ) ≤ -1) hchar_cont.continuousOn hiv1
  have hiv2 : (0 : ℝ) ∈ Set.Icc (charPolyReal 1 5 4 0) (charPolyReal 1 5 4 (-1)) := by
    norm_num [charPolyReal_apply]
  obtain ⟨lam₂, hlam₂_mem, hlam₂_root⟩ :=
    intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0) hchar_cont.continuousOn hiv2
  have hiv3 : (0 : ℝ) ∈ Set.Icc (charPolyReal 1 5 4 0) (charPolyReal 1 5 4 1) := by
    norm_num [charPolyReal_apply]
  obtain ⟨lam₃, hlam₃_mem, hlam₃_root⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hchar_cont.continuousOn hiv3
  have hlam₁_lt : lam₁ < -1 := lt_of_le_of_ne hlam₁_mem.2 (fun h ↦ by
    rw [h] at hlam₁_root; norm_num [charPolyReal_apply] at hlam₁_root)
  have hlam₂_gt : -1 < lam₂ := lt_of_le_of_ne hlam₂_mem.1 (fun h ↦ by
    rw [← h] at hlam₂_root; norm_num [charPolyReal_apply] at hlam₂_root)
  have hlam₂_lt : lam₂ < 0 := lt_of_le_of_ne hlam₂_mem.2 (fun h ↦ by
    rw [h] at hlam₂_root; norm_num [charPolyReal_apply] at hlam₂_root)
  have hlam₃_gt : 0 < lam₃ := lt_of_le_of_ne hlam₃_mem.1 (fun h ↦ by
    rw [← h] at hlam₃_root; norm_num [charPolyReal_apply] at hlam₃_root)
  let P₀ : ℝ → ℝ := fun u ↦ u
  let P₀' : ℝ → ℝ := fun _ ↦ 1
  let P₁ : ℝ → ℝ := fun u ↦ (1 / 10) * u * (1 - u)
  let P₁' : ℝ → ℝ := fun u ↦ (1 / 10) * (1 - 2 * u)
  let P₂ : ℝ → ℝ := fun u ↦ (1 / 100) * u * (1 - u) * (1 - 2 * u)
  let P₂' : ℝ → ℝ := fun u ↦ (1 / 100) * (1 - 6 * u + 6 * u ^ 2)
  let P₃ : ℝ → ℝ := fun u ↦ (1 / 1000) * u * (1 - u) * (1 - 6 * u + 6 * u ^ 2)
  have hP₀ : ∀ u, HasDerivAt P₀ (P₀' u) u := fun u ↦ hasDerivAt_id u
  have hP₁ : ∀ u, HasDerivAt P₁ (P₁' u) u := fun u ↦ by
    have heq : ∀ x, P₁ x = (1 / 10) * (id x - x ^ 2) := fun x ↦ by
      simp only [P₁, id_eq]; ring
    exact (((hasDerivAt_id u).sub (hasDerivAt_pow 2 u)).const_mul (1 / 10)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_deriv
      (by norm_num; dsimp [P₁'])
  have hP₂ : ∀ u, HasDerivAt P₂ (P₂' u) u := fun u ↦ by
    have heq : ∀ x, P₂ x = (1 / 100) * (id x - 3 * x ^ 2 + 2 * x ^ 3) := fun x ↦ by
      simp only [P₂, id_eq]; ring
    exact ((((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).const_mul 3)).add
      ((hasDerivAt_pow 3 u).const_mul 2)).const_mul (1 / 100)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_deriv
      (by norm_num; dsimp [P₂']; ring)
  obtain ⟨hϕ_mem, hϕ_d1, hϕ_d2, hϕ_d3⟩ := memBCk_three_of_poly_chain
    hP₀ (fun u ↦ by dsimp [P₀', P₁]; ring)
    hP₁ (fun u ↦ by dsimp [P₁', P₂]; ring)
    hP₂ (fun _ ↦ rfl)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  let W₀ : ℝ → ℝ := fun u ↦ s * (u - 5 * u ^ 2 + 8 * u ^ 3 - 4 * u ^ 4)
  let W₀' : ℝ → ℝ := fun u ↦ s * (1 - 10 * u + 24 * u ^ 2 - 16 * u ^ 3)
  let W₁ : ℝ → ℝ := fun u ↦ (s / 10) * (u - 11 * u ^ 2 + 34 * u ^ 3 - 40 * u ^ 4 + 16 * u ^ 5)
  let W₁' : ℝ → ℝ := fun u ↦ (s / 10) * (1 - 22 * u + 102 * u ^ 2 - 160 * u ^ 3 + 80 * u ^ 4)
  let W₂ : ℝ → ℝ := fun u ↦
    (s / 100) * (u - 23 * u ^ 2 + 124 * u ^ 3 - 262 * u ^ 4 + 240 * u ^ 5 - 80 * u ^ 6)
  let W₂' : ℝ → ℝ := fun u ↦
    (s / 100) * (1 - 46 * u + 372 * u ^ 2 - 1048 * u ^ 3 + 1200 * u ^ 4 - 480 * u ^ 5)
  let W₃ : ℝ → ℝ := fun u ↦
    (s / 1000) * (u - 47 * u ^ 2 + 418 * u ^ 3 - 1420 * u ^ 4 + 2248 * u ^ 5 - 1680 * u ^ 6 +
      480 * u ^ 7)
  let W₃' : ℝ → ℝ := fun u ↦
    (s / 1000) * (1 - 94 * u + 1254 * u ^ 2 - 5680 * u ^ 3 + 11240 * u ^ 4 - 10080 * u ^ 5 +
      3360 * u ^ 6)
  have hW₀ : ∀ u, HasDerivAt W₀ (W₀' u) u := fun u ↦ by
    have heq : ∀ x, W₀ x = s * (id x - 5 * x ^ 2 + 8 * x ^ 3 - 4 * x ^ 4) := fun x ↦ by
      simp only [W₀, id_eq]
    exact (((((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).const_mul 5)).add
      ((hasDerivAt_pow 3 u).const_mul 8)).sub ((hasDerivAt_pow 4 u).const_mul 4)).const_mul
      s |>.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_deriv
      (by norm_num; dsimp [W₀']; ring)
  have hW₁ : ∀ u, HasDerivAt W₁ (W₁' u) u := fun u ↦ by
    have heq : ∀ x, W₁ x = (s / 10) * (id x - 11 * x ^ 2 + 34 * x ^ 3 - 40 * x ^ 4 + 16 * x ^ 5) :=
      fun x ↦ by simp only [W₁, id_eq]
    exact ((((((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).const_mul 11)).add
      ((hasDerivAt_pow 3 u).const_mul 34)).sub ((hasDerivAt_pow 4 u).const_mul 40)).add
      ((hasDerivAt_pow 5 u).const_mul 16)).const_mul (s / 10)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_deriv
      (by norm_num; dsimp [W₁']; ring)
  have hW₂ : ∀ u, HasDerivAt W₂ (W₂' u) u := fun u ↦ by
    have heq : ∀ x, W₂ x = (s / 100) *
        (id x - 23 * x ^ 2 + 124 * x ^ 3 - 262 * x ^ 4 + 240 * x ^ 5 - 80 * x ^ 6) :=
      fun x ↦ by simp only [W₂, id_eq]
    exact (((((((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).const_mul 23)).add
      ((hasDerivAt_pow 3 u).const_mul 124)).sub ((hasDerivAt_pow 4 u).const_mul 262)).add
      ((hasDerivAt_pow 5 u).const_mul 240)).sub ((hasDerivAt_pow 6 u).const_mul 80)).const_mul
      (s / 100) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_deriv
      (by norm_num; dsimp [W₂']; ring)
  have hW₃ : ∀ u, HasDerivAt W₃ (W₃' u) u := fun u ↦ by
    have heq : ∀ x, W₃ x = (s / 1000) * (id x - 47 * x ^ 2 + 418 * x ^ 3 - 1420 * x ^ 4 +
        2248 * x ^ 5 - 1680 * x ^ 6 + 480 * x ^ 7) :=
      fun x ↦ by simp only [W₃, id_eq]
    exact ((((((((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).const_mul 47)).add
      ((hasDerivAt_pow 3 u).const_mul 418)).sub ((hasDerivAt_pow 4 u).const_mul 1420)).add
      ((hasDerivAt_pow 5 u).const_mul 2248)).sub ((hasDerivAt_pow 6 u).const_mul 1680)).add
      ((hasDerivAt_pow 7 u).const_mul 480)).const_mul (s / 1000)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_deriv
      (by norm_num; dsimp [W₃']; ring)
  obtain ⟨hw_mem, hw_d1, hw_d2, hw_d3⟩ := memBCk_three_of_poly_chain
    hW₀ (fun u ↦ by dsimp [W₀', W₁]; ring)
    hW₁ (fun u ↦ by dsimp [W₁', W₂]; ring)
    hW₂ (fun _ ↦ rfl)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨hC1, hC2, hC3⟩ := ceFun_conds s hs
  let ϕ : ℝ → ℝ := fun t ↦ P₀ (ceSigmoid t)
  have hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ 1 := fun t ↦ by
    simpa [ϕ, P₀] using ceSigmoid_mem_Icc t
  have hgs_eq : ∀ u, ceGs s u =
      -(P₃ u + 5 * P₂ u - P₁ u) + (W₃ u + 5 * W₂ u - W₁ u - 4 * W₀ u) := fun u ↦ by
    dsimp [ceGs, P₃, P₂, P₁, W₃, W₂, W₁, W₀]
    ring
  have hf_at_p : ∀ t : ℝ,
      scaledReaction 1 zero_lt_one le_rfl (ceFun s)
        (historySegment (1 * 0) (mul_nonneg zero_lt_one.le le_rfl) ϕ hϕ_mem.1.continuous t) =
        ceGs s (ceSigmoid t) := fun t ↦ by
    rw [scaledReaction_apply]
    change ceGs s (max 0 (min 1 (ceSigmoid (t + 1 * 0)))) = ceGs s (ceSigmoid t)
    rw [mul_zero, add_zero, min_eq_right (ceSigmoid_lt_one t).le,
      max_eq_right (ceSigmoid_pos t).le]
  let w : ℝ → ℝ := fun t ↦ W₀ (ceSigmoid t)
  have hw_eq : ∀ t : ℝ, w t = s * ceSigmoid t * (1 - ceSigmoid t) * (1 - 2 * ceSigmoid t) ^ 2 :=
    fun t ↦ by dsimp [w, W₀]; ring
  let ϕ_bc : BC3_mu 0 := ⟨ϕ, memBCk_three_memBC3_mu le_rfl hϕ_mem⟩
  let w_bc : BC3_mu 0 := ⟨w, memBCk_three_memBC3_mu le_rfl hw_mem⟩
  let Hϕ : B_mu 0 := H_opBZero zero_lt_one le_rfl hC3 ϕ hϕ_mem.1.continuous hbound
  have hH_eq : Hϕ = diffOpWeighted 1 5 4 0 (w_bc - ϕ_bc) := by
    ext t
    change H_op 1 4 zero_lt_one le_rfl (ceFun s) ϕ hϕ_mem.1.continuous t = _
    rw [H_op_apply, hf_at_p t, map_sub, Dynamics.ExpWeightedMap.sub_apply,
      diffOpWeighted_apply, diffOpWeighted_apply, diffOp_apply, diffOp_apply]
    change 4 * ϕ t + ceGs s (ceSigmoid t) =
      (1 * iteratedDeriv 3 w t + 5 * iteratedDeriv 2 w t - 1 * deriv w t - 4 * w t) -
      (1 * iteratedDeriv 3 ϕ t + 5 * iteratedDeriv 2 ϕ t - 1 * deriv ϕ t - 4 * ϕ t)
    rw [hϕ_d1 t, hϕ_d2 t, hϕ_d3 t, hw_d1 t, hw_d2 t, hw_d3 t, hgs_eq (ceSigmoid t)]
    dsimp [ϕ, P₀, w]
    ring
  have hF_eq : ∀ t : ℝ,
      ϕ t - F_op 1 5 4 zero_lt_one (by norm_num) (by norm_num) le_rfl 1 (ceFun s) hC3
        ϕ hϕ_mem.1.continuous hbound t =
        s * ceSigmoid t * (1 - ceSigmoid t) * (1 - 2 * ceSigmoid t) ^ 2 := by
    intro t
    have hF_t := @F_op_eq_neg_diffOpInvWeighted 1 5 4 zero_lt_one (by norm_num) (by norm_num)
      0 le_rfl 1 (ceFun s) hC3 ϕ hϕ_mem.1.continuous hbound Hϕ (fun _ ↦ rfl) t
    rw [hF_t, hH_eq, diffOpInvWeighted_left_inv, BC3_mu.sub_apply]
    change ϕ t - -(w t - ϕ t) = _
    rw [← hw_eq t]
    ring
  have hzero_val :
      1 * iteratedDeriv 3 ϕ 0 + 5 * iteratedDeriv 2 ϕ 0 - 1 * deriv ϕ 0 +
        scaledReaction 1 zero_lt_one le_rfl (ceFun s)
          (historySegment (1 * 0) (mul_nonneg zero_lt_one.le le_rfl) ϕ hϕ_mem.1.continuous 0) =
        s / 160 := by
    rw [hϕ_d1 0, hϕ_d2 0, hϕ_d3 0, hf_at_p 0, hgs_eq (ceSigmoid 0), ceSigmoid_zero]
    dsimp [P₃, P₂, P₁, W₃, W₂, W₁, W₀]
    ring
  refine ⟨1, 5, 4, 0, 1, zero_lt_one, by norm_num, by norm_num, le_rfl, ceFun s, hC1, hC2, hC3,
    lam₁, lam₂, lam₃, hlam₁_lt.trans hlam₂_gt, hlam₂_lt, hlam₃_gt, ?_, ?_, ?_,
    ϕ, hϕ_mem, hbound, hF_eq, hzero_val⟩
  · simp only [charPoly_apply]
    exact_mod_cast hlam₁_root
  · simp only [charPoly_apply]
    exact_mod_cast hlam₂_root
  · simp only [charPoly_apply]
    exact_mod_cast hlam₃_root

/-- Counterexample to the converse of Lemma 3.5: even when
`0 < c`, `0 < D`, `0 < β`, `charPoly c D β` has three distinct real roots `λ₁ < λ₂ < 0 < λ₃`
(so `greenKernel c λ₁ λ₂ λ₃ < 0`), and `(C1)`–`(C3)` hold, there exists
`ϕ ∈ BC^3(ℝ, [0, K])` with `F_op ϕ ≤ ϕ` everywhere on `ℝ` that is not an upper solution. -/
theorem not_upperSolution_of_F_le_counterexample :
    ∃ (c D β τ K : ℝ) (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) (hτ : 0 ≤ τ)
      (f : HistorySpace τ → ℝ) (_ : CondC1 hτ K f) (_ : CondC2 c hc hτ K β f)
      (hC3 : CondC3 c hc hτ K β f) (lam₁ lam₂ lam₃ : ℝ),
      lam₁ < lam₂ ∧ lam₂ < 0 ∧ 0 < lam₃ ∧
      charPoly c D β (lam₁ : ℂ) = 0 ∧
      charPoly c D β (lam₂ : ℂ) = 0 ∧
      charPoly c D β (lam₃ : ℂ) = 0 ∧
      ∃ (ϕ : ℝ → ℝ) (hmem : MemBCk 3 ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K),
        (∀ t : ℝ, F_op c D β hc hD hβ hτ K f hC3 ϕ hmem.1.continuous hbound t ≤ ϕ t) ∧
        ¬ IsUpperSolution c D hc hτ f ϕ := by
  obtain ⟨c, D, β, τ, K, hc, hD, hβ, hτ, f, hC1, hC2, hC3, lam₁, lam₂, lam₃,
    h₁₂, h₂₀, h₀₃, hr₁, hr₂, hr₃, ϕ, hmem, hbound, hsub, hzero⟩ :=
    exists_counterexample_family (1 / 10000) (by norm_num)
  refine ⟨c, D, β, τ, K, hc, hD, hβ, hτ, f, hC1, hC2, hC3, lam₁, lam₂, lam₃,
    h₁₂, h₂₀, h₀₃, hr₁, hr₂, hr₃, ϕ, hmem, hbound, fun t ↦ ?_, fun ⟨_, hup⟩ ↦ ?_⟩
  · have hpos : 0 ≤ (1 / 10000 : ℝ) * ceSigmoid t * (1 - ceSigmoid t) *
        (1 - 2 * ceSigmoid t) ^ 2 := by
      have hp0 := (ceSigmoid_pos t).le
      have hp1 : 0 ≤ 1 - ceSigmoid t := sub_nonneg.mpr (ceSigmoid_lt_one t).le
      positivity
    linarith [hsub t]
  · have h0 := hup 0
    linarith

/-- Counterexample to the converse of Lemma 3.5 for lower solutions:
there exists `ϕ ∈ BC^3(ℝ, [0, K])` with `ϕ ≤ F_op ϕ` everywhere on `ℝ` that is not a lower
solution. -/
theorem not_lowerSolution_of_le_F_counterexample :
    ∃ (c D β τ K : ℝ) (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) (hτ : 0 ≤ τ)
      (f : HistorySpace τ → ℝ) (_ : CondC1 hτ K f) (_ : CondC2 c hc hτ K β f)
      (hC3 : CondC3 c hc hτ K β f) (lam₁ lam₂ lam₃ : ℝ),
      lam₁ < lam₂ ∧ lam₂ < 0 ∧ 0 < lam₃ ∧
      charPoly c D β (lam₁ : ℂ) = 0 ∧
      charPoly c D β (lam₂ : ℂ) = 0 ∧
      charPoly c D β (lam₃ : ℂ) = 0 ∧
      ∃ (ϕ : ℝ → ℝ) (hmem : MemBCk 3 ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K),
        (∀ t : ℝ, ϕ t ≤ F_op c D β hc hD hβ hτ K f hC3 ϕ hmem.1.continuous hbound t) ∧
        ¬ IsLowerSolution c D hc hτ f ϕ := by
  obtain ⟨c, D, β, τ, K, hc, hD, hβ, hτ, f, hC1, hC2, hC3, lam₁, lam₂, lam₃,
    h₁₂, h₂₀, h₀₃, hr₁, hr₂, hr₃, ϕ, hmem, hbound, hsub, hzero⟩ :=
    exists_counterexample_family (-1 / 10000) (by norm_num)
  refine ⟨c, D, β, τ, K, hc, hD, hβ, hτ, f, hC1, hC2, hC3, lam₁, lam₂, lam₃,
    h₁₂, h₂₀, h₀₃, hr₁, hr₂, hr₃, ϕ, hmem, hbound, fun t ↦ ?_, fun ⟨_, hlow⟩ ↦ ?_⟩
  · have hnonpos : (-1 / 10000 : ℝ) * ceSigmoid t * (1 - ceSigmoid t) *
        (1 - 2 * ceSigmoid t) ^ 2 ≤ 0 := by
      have hp0 := (ceSigmoid_pos t).le
      have hp1 : 0 ≤ 1 - ceSigmoid t := sub_nonneg.mpr (ceSigmoid_lt_one t).le
      have hsq : 0 ≤ (1 - 2 * ceSigmoid t) ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg hp0 hp1]
    linarith [hsub t]
  · have h0 := hlow 0
    linarith

end UpperLowerSolutions

end Papers.arxiv_2510_22349

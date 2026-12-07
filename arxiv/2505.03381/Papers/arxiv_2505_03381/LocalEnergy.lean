/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariia O. Savchenko, Igor I. Skrypnik,
   Yevgeniia A. Yevgenieva, "On the continuity of solutions to the anisotropic N-Laplacian with
   $L^1$ lower order term", arXiv:2505.03381v1, https://arxiv.org/abs/2505.03381v1, DOI:
   https://doi.org/10.1007/s10231-026-01742-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03381.BoxCutoff

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Local Energy Estimate (`\label{lem3.1}`, `\label{eq3.7}`)

This module formalizes Section 3.2 (`\label{lem3.1}` / `\label{eq3.7}`) of
Savchenko--Skrypnik--Yevgenieva (`arXiv:2505.03381`).

1. **Test-function cutoff power (`posPow`, `shiftedInvFun`)**:
   Defines the pointwise auxiliary function
   `v(x) := max ((w(x) + θ / ω)⁻¹ - 4) 0` on `B₁ = openCube (0 : Fin N → ℝ) 1` together with its
   Sobolev construction `shiftedInvW1p` in `W^{1,1}(B₁) ∩ W^{1,p}(B₁)` via
   `TauCeti.W1p.exists_value_gradient_ae_eq_rpow`, and constructs the admissible test function
   `φ = [1 - (1 + (v - k)_+ / d)^(-λ)] * ζ^m ∈ W^{1,p}_0(B₁) ∩ L^∞(B₁)` (`0 ≤ φ ≤ 1`) via
   `W1p.posPartAbove`, `W1p.exists_value_gradient_ae_eq_rpow`, and `Sobolev.contDiffOneSMul`.
2. **Explicit local energy constant (`localEnergyConst`)**:
   Explicitly defines `localEnergyConst p K₁ K₂ M lam m > 0` depending only on `N, p, K₁, K₂, M`,
   `lam`, and `m` (strictly independent of `w, f̃, y, r, d, k, ω, θ, ζ`).
3. **Local energy estimate (`localEnergyEstimate`)**:
   Establishes `\label{eq3.7}` for any nonnegative bounded weak solution `w` (`0 ≤ w ≤ 1` a.e.
   on `B₁`) to the rescaled anisotropic elliptic equation with constants `K₁, K₂`.

## Main declarations

* `localEnergyConst`, `localEnergyConst_def`, `localEnergyConst_pos`.
* `shiftedInvVal`, `shiftedInvW1p`, `value_shiftedInvW1p_ae`, `partialDeriv_shiftedInvW1p_ae`,
  `memAnisotropicW1p_shiftedInvW1p`.
* `localEnergyEstimate`.

## Source correspondence

* `main.tex` (`arXiv:2505.03381`):
  * Section 3.2 (`\label{lem3.1}`, `\label{eq3.7}`): `localEnergyConst`, `shiftedInvVal`,
    `shiftedInvW1p`, `localEnergyEstimate`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient NNReal Topology

namespace Papers.arxiv_2505_03381

open TauCeti Sobolev

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Explicit Constants and Pointwise Truncated Inverse `v` -/

section ConstantsAndAuxiliary

/-- Explicit positive constant `γ(N, p, K₁, K₂, M, λ, m)` in `\label{lem3.1}` (`\label{eq3.7}`).
-/
@[expose] def localEnergyConst (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M lam m : ℝ) : ℝ :=
  (2 / (lam * K₁)) * (max 1 (2 * M)) ^ (2 * (pMax hN p - 1)) *
    (1 + m * K₂ * ∑ i : Fin N,
      ((p i)⁻¹ * ((2 * N * m * K₂ / (lam * K₁)) * 2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1) *
        2 ^ (pMax hN p + p i)))

/-- Definitional formula for `localEnergyConst`. -/
theorem localEnergyConst_def (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M lam m : ℝ) :
    localEnergyConst hN p K₁ K₂ M lam m =
      (2 / (lam * K₁)) * (max 1 (2 * M)) ^ (2 * (pMax hN p - 1)) *
        (1 + m * K₂ * ∑ i : Fin N,
          ((p i)⁻¹ * ((2 * N * m * K₂ / (lam * K₁)) * 2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1) *
            2 ^ (pMax hN p + p i))) := rfl

/-- Positivity of `localEnergyConst` for `IsAnisotropicExponents p`, `0 < K₁, K₂`, `0 < lam`,
`0 ≤ m`. -/
theorem localEnergyConst_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {K₁ K₂ lam m : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hlam : 0 < lam) (hm : 0 ≤ m) (M : ℝ) :
    0 < localEnergyConst hN p K₁ K₂ M lam m := by
  rw [localEnergyConst_def]
  have h1 : 0 < max (1 : ℝ) (2 * M) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsum : 0 ≤ ∑ i : Fin N,
      ((p i)⁻¹ * ((2 * N * m * K₂ / (lam * K₁)) * 2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1) *
        2 ^ (pMax hN p + p i)) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hpi : 0 < p i := hp.pos i
    have hbase : 0 ≤ (2 * N * m * K₂ / (lam * K₁)) * 2 ^ (2 * (pMax hN p - 1)) := by
      positivity
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 hpi.le) (Real.rpow_nonneg hbase _))
      (Real.rpow_nonneg zero_le_two _)
  have hfac : 0 < 1 + m * K₂ * ∑ i : Fin N,
      ((p i)⁻¹ * ((2 * N * m * K₂ / (lam * K₁)) * 2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1) *
        2 ^ (pMax hN p + p i)) := by
    linarith [mul_nonneg (mul_nonneg hm hK₂.le) hsum]
  positivity

/-- Pointwise shifted inverse value `v(x) = ((w x + α)⁻¹ - 4)_+` (`α = θ / ω`). -/
@[expose] def shiftedInvVal (α : ℝ) (t : ℝ) : ℝ := max ((t + α)⁻¹ - 4) 0

/-- Definitional formula for `shiftedInvVal`. -/
theorem shiftedInvVal_def (α t : ℝ) : shiftedInvVal α t = max ((t + α)⁻¹ - 4) 0 := rfl

/-- Nonnegativity of `shiftedInvVal`. -/
@[simp]
theorem shiftedInvVal_nonneg (α t : ℝ) : 0 ≤ shiftedInvVal α t := le_max_right _ _

/-- Upper bound `shiftedInvVal α t ≤ α⁻¹` when `0 < α` and `0 ≤ t`. -/
theorem shiftedInvVal_le {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) : shiftedInvVal α t ≤ α⁻¹ := by
  rw [shiftedInvVal_def]
  refine max_le ?_ (inv_nonneg.2 hα.le)
  calc (t + α)⁻¹ - 4 ≤ (t + α)⁻¹ := by linarith
    _ ≤ α⁻¹ := inv_anti₀ hα (by linarith)

/-- Smooth positive-part power `posPow m t = if 0 < t then t ^ m else 0`. -/
private def posPow (m t : ℝ) : ℝ := if 0 < t then t ^ m else 0

private lemma posPow_of_nonneg {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) : posPow m t = t ^ m := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [posPow, Real.zero_rpow hm.ne']
  · simp [posPow, hpos]

private lemma posPow_nonneg {m : ℝ} (t : ℝ) : 0 ≤ posPow m t := by
  dsimp [posPow]; split_ifs with ht
  · exact Real.rpow_nonneg ht.le _
  · exact le_rfl

private lemma posPow_le_one {m t : ℝ} (hm : 0 ≤ m) (ht : t ≤ 1) : posPow m t ≤ 1 := by
  dsimp [posPow]; split_ifs with hpos
  · exact Real.rpow_le_one hpos.le ht hm
  · exact zero_le_one

private lemma hasDerivAt_posPow {m : ℝ} (hm : 1 < m) (t : ℝ) :
    HasDerivAt (posPow m) (if 0 < t then m * t ^ (m - 1) else 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hzero : (if 0 < t then m * t ^ (m - 1) else 0) = 0 := by simp [not_lt.2 ht.le]
    rw [hzero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp [posPow, not_lt.2 (Set.mem_Iio.1 hs).le]
  · have hzero : (if 0 < (0 : ℝ) then m * (0 : ℝ) ^ (m - 1) else 0) = 0 := by simp
    rw [hzero, hasDerivAt_iff_tendsto_slope]
    have hcont : Continuous fun s : ℝ ↦ |s| ^ (m - 1) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.2 hm.le)
    have hlim : Tendsto (fun s : ℝ ↦ |s| ^ (m - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : |(0 : ℝ)| ^ (m - 1) = 0 := by
        rw [abs_zero, Real.zero_rpow (sub_pos.2 hm).ne']
      have ht0 : Tendsto (fun s : ℝ ↦ |s| ^ (m - 1)) (𝓝 (0 : ℝ)) (𝓝 (|(0 : ℝ)| ^ (m - 1))) :=
        hcont.tendsto 0
      rw [h0] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds
    have hp0 : posPow m 0 = 0 := by simp [posPow]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s _
      rw [slope_def_field, hp0, sub_zero, sub_zero]
      dsimp only [posPow]; split_ifs with hs
      · exact div_nonneg (Real.rpow_nonneg hs.le _) hs.le
      · simp
    · filter_upwards [self_mem_nhdsWithin] with s _
      rw [slope_def_field, hp0, sub_zero, sub_zero]
      dsimp only [posPow]; split_ifs with hsp
      · rw [abs_of_pos hsp, Real.rpow_sub hsp, Real.rpow_one]
      · rw [zero_div]
        exact Real.rpow_nonneg (abs_nonneg s) (m - 1)
  · have hpos : (if 0 < t then m * t ^ (m - 1) else 0) = m * t ^ (m - 1) := by simp [ht]
    rw [hpos]
    refine (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp [posPow, Set.mem_Ioi.1 hs]

private lemma contDiff_posPow {m : ℝ} (hm : 1 < m) : ContDiff ℝ 1 (posPow m) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posPow hm t).differentiableAt, ?_⟩
  rw [show deriv (posPow m) = fun t ↦ if 0 < t then m * t ^ (m - 1) else 0 from
    funext fun t ↦ (hasDerivAt_posPow hm t).deriv]
  have heq : (fun t : ℝ ↦ if 0 < t then m * t ^ (m - 1) else 0) =
      fun t : ℝ ↦ m * (max t 0) ^ (m - 1) := by
    ext t; split_ifs with ht
    · rw [max_eq_left ht.le]
    · rw [max_eq_right (le_of_not_gt ht), Real.zero_rpow (sub_pos.2 hm).ne', mul_zero]
  rw [heq]
  exact continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (sub_nonneg.2 hm.le))

end ConstantsAndAuxiliary

section SobolevShiftedInv

private lemma isFiniteMeasure_unitCube :
    IsFiniteMeasure ((volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)) :=
  isFiniteMeasure_restrict.2 (isBounded_openCube (0 : Fin N → ℝ) 1).measure_lt_top.ne

/-- Sobolev representative in `W^{1,1}(B₁)` of `v(x) = ((w(x) + α)⁻¹ - 4)_+`, constructed via
`W1p.exists_value_gradient_ae_eq_rpow` (`r = -1`) and `W1p.posPart`. -/
def shiftedInvW1p {α : ℝ} (hα : 0 < α)
    {w : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1}
    (hw : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value w x) :
    W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1 :=
  let _ := isFiniteMeasure_unitCube (N := N)
  let wα : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1 := w + W1p.const α
  have hwα : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      α ≤ W1p.value wα x := by
    filter_upwards [W1p.value_add_ae w (W1p.const α),
      Lp.coeFn_const 1 ((volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)) α,
      hw] with x h1 h2 hx
    rw [h1, Pi.add_apply, W1p.value_const, h2, Function.const_apply]; linarith
  let winv := (W1p.exists_value_gradient_ae_eq_rpow ENNReal.one_ne_top hα
    (r := -1) (by norm_num) hwα).choose
  W1p.posPart ENNReal.one_ne_top (winv - W1p.const 4)

private lemma shiftedInvW1p_props {α : ℝ} (hα : 0 < α)
    {w : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1}
    (hw : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value w x) :
    let v := shiftedInvW1p hα hw
    (∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      W1p.value v x = shiftedInvVal α (W1p.value w x)) ∧
    (∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      W1p.gradient v x =
        {y | 0 < shiftedInvVal α (W1p.value w y)}.indicator
          (fun y ↦ -((W1p.value w y + α) ^ (-2 : ℝ)) • W1p.gradient w y) x) := by
  let B₁ : Opens E := openCube (0 : Fin N → ℝ) 1
  let _ := isFiniteMeasure_unitCube (N := N)
  let wα : W1p (volume : Measure E) B₁ 1 := w + W1p.const α
  have hwα : ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E), α ≤ W1p.value wα x := by
    filter_upwards [W1p.value_add_ae w (W1p.const α),
      Lp.coeFn_const 1 ((volume : Measure E).restrict (B₁ : Set E)) α, hw] with x h1 h2 hx
    rw [h1, Pi.add_apply, W1p.value_const, h2, Function.const_apply]; linarith
  have hex := (W1p.exists_value_gradient_ae_eq_rpow ENNReal.one_ne_top hα
    (r := -1) (by norm_num) hwα).choose_spec
  set winv := (W1p.exists_value_gradient_ae_eq_rpow ENNReal.one_ne_top hα
    (r := -1) (by norm_num) hwα).choose
  have hwα_val : ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E),
      W1p.value wα x = W1p.value w x + α := by
    filter_upwards [W1p.value_add_ae w (W1p.const α),
      Lp.coeFn_const 1 ((volume : Measure E).restrict (B₁ : Set E)) α] with x h1 h2
    rw [h1, Pi.add_apply, W1p.value_const, h2, Function.const_apply]
  have hwα_grad : ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E),
      W1p.gradient wα x = W1p.gradient w x := by
    filter_upwards [Lp.coeFn_add (W1p.gradient w) (W1p.gradient (W1p.const α)),
      Lp.coeFn_zero E 1 ((volume : Measure E).restrict (B₁ : Set E))] with x _ _
    have hg : W1p.gradient wα = W1p.gradient w + W1p.gradient (W1p.const α) :=
      W1p.gradient_add w (W1p.const α)
    have hc : W1p.gradient (W1p.const α : W1p (volume : Measure E) B₁ 1) = 0 :=
      W1p.gradient_const α
    rw [hg, hc, add_zero]
  have hv_sub_val : ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E),
      W1p.value (winv - W1p.const 4) x = (W1p.value w x + α)⁻¹ - 4 := by
    filter_upwards [W1p.value_sub_ae winv (W1p.const 4), hex.1, hwα_val,
      Lp.coeFn_const 1 ((volume : Measure E).restrict (B₁ : Set E)) (4 : ℝ)]
      with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, W1p.value_const, h4, Function.const_apply, Real.rpow_neg_one]
  have hv_sub_grad : ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E),
      W1p.gradient (winv - W1p.const 4) x =
        -((W1p.value w x + α) ^ (-2 : ℝ)) • W1p.gradient w x := by
    have hg : W1p.gradient (winv - W1p.const 4) = W1p.gradient winv := by
      rw [W1p.gradient_sub, W1p.gradient_const, sub_zero]
    filter_upwards [hex.2, hwα_val, hwα_grad] with x h1 h2 h3
    change W1p.gradient (winv - W1p.const 4) x = _
    rw [hg, h1, h2, h3, show (-1 : ℝ) - 1 = -2 by norm_num,
      show (-1 : ℝ) * (W1p.value w x + α) ^ (-2 : ℝ) = -((W1p.value w x + α) ^ (-2 : ℝ)) by ring,
      neg_smul]
  have hv_eq : shiftedInvW1p hα hw = W1p.posPart ENNReal.one_ne_top (winv - W1p.const 4) := rfl
  refine ⟨?_, ?_⟩
  · filter_upwards [W1p.value_posPart ENNReal.one_ne_top (winv - W1p.const 4) ▸
      Lp.coeFn_posPart (W1p.value (winv - W1p.const 4)), hv_sub_val] with x h1 h2
    rw [hv_eq, h1, h2, shiftedInvVal_def]
  · have hae_set : ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E),
        (0 < W1p.value (winv - W1p.const 4) x ↔ 0 < shiftedInvVal α (W1p.value w x)) := by
      filter_upwards [hv_sub_val] with x hx
      rw [hx, shiftedInvVal_def, lt_max_iff]
      exact ⟨Or.inl, fun h ↦ h.elim id (fun h0 ↦ absurd h0 (lt_irrefl 0))⟩
    filter_upwards [W1p.gradient_posPart_ae ENNReal.one_ne_top (winv - W1p.const 4),
      hv_sub_grad, hae_set] with x h1 h2 h3
    rw [hv_eq, h1]
    by_cases hx : 0 < shiftedInvVal α (W1p.value w x)
    · rw [indicator_of_mem (h3.2 hx), indicator_of_mem hx, h2]
    · rw [indicator_of_notMem (mt h3.1 hx), indicator_of_notMem hx]

/-- Almost-everywhere value identity for `shiftedInvW1p`. -/
theorem value_shiftedInvW1p_ae {α : ℝ} (hα : 0 < α)
    {w : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1}
    (hw : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value w x) :
    ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      W1p.value (shiftedInvW1p hα hw) x = shiftedInvVal α (W1p.value w x) :=
  (shiftedInvW1p_props hα hw).1

/-- Almost-everywhere partial derivative identity for `shiftedInvW1p`. -/
theorem partialDeriv_shiftedInvW1p_ae {α : ℝ} (hα : 0 < α)
    {w : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1}
    (hw : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value w x)
    (i : Fin N) :
    (partialDeriv i (shiftedInvW1p hα hw) : E → ℝ) =ᵐ[
        (volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)]
      {y | 0 < shiftedInvVal α (W1p.value w y)}.indicator
        (fun y ↦ -((W1p.value w y + α) ^ (-2 : ℝ)) * partialDeriv i w y) := by
  filter_upwards [partialDeriv_ae i (shiftedInvW1p hα hw), partialDeriv_ae i w,
    (shiftedInvW1p_props hα hw).2] with x h1 h2 h3
  rw [h1, h3]
  by_cases hx : 0 < shiftedInvVal α (W1p.value w x)
  · simp [hx, h2]
  · simp [hx]

/-- Membership of `shiftedInvW1p` in `MemAnisotropicW1p (openCube 0 1) p`. -/
theorem memAnisotropicW1p_shiftedInvW1p {p : Fin N → ℝ} {α : ℝ} (hα : 0 < α)
    {w : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1}
    (hw_w1p : MemAnisotropicW1p (openCube (0 : Fin N → ℝ) 1) p w)
    (hw : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value w x) :
    MemAnisotropicW1p (openCube (0 : Fin N → ℝ) 1) p (shiftedInvW1p hα hw) := by
  refine memAnisotropicW1p_iff.2 ⟨hw_w1p.one_le, fun i ↦ ?_⟩
  refine ((hw_w1p.memLp_partialDeriv i).const_mul (α ^ (-2 : ℝ))).of_le
    ((Lp.aestronglyMeasurable _).mono_measure le_rfl) ?_
  filter_upwards [partialDeriv_shiftedInvW1p_ae hα hw i, hw] with x hpd hx
  rw [hpd, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hx0 : 0 < shiftedInvVal α (W1p.value w x)
  · rw [indicator_of_mem hx0, abs_mul, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hα.le _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact Real.rpow_le_rpow_of_nonpos hα (by linarith) (by norm_num)
  · rw [indicator_of_notMem hx0, abs_zero]
    positivity

end SobolevShiftedInv

/-! ### Test Function and Local Energy Estimate (`\label{lem3.1}`, `\label{eq3.7}`) -/

section LocalEnergyProof

/-- Smooth $C^1(\mathbb{R})$ function extending `t ↦ 1 - (1 + t / d)^(-lam)` (`t ≥ 0`) by
`(lam / d) * t` (`t ≤ 0`). -/
private def oneSubPow (lam d t : ℝ) : ℝ :=
  if 0 < t then 1 - (1 + t / d) ^ (-lam) else (lam / d) * t

private lemma oneSubPow_zero (lam d : ℝ) : oneSubPow lam d 0 = 0 := by
  simp [oneSubPow]

private lemma oneSubPow_of_nonneg {lam d t : ℝ} (ht : 0 ≤ t) :
    oneSubPow lam d t = 1 - (1 + t / d) ^ (-lam) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [oneSubPow]
  · simp [oneSubPow, hpos]

private lemma oneSubPow_mem_Icc {lam d t : ℝ} (hlam : 0 < lam) (hd : 0 < d) (ht : 0 ≤ t) :
    oneSubPow lam d t ∈ Set.Icc 0 1 := by
  rw [oneSubPow_of_nonneg ht]
  have hbase : 1 ≤ 1 + t / d := le_add_of_nonneg_right (div_nonneg ht hd.le)
  have hrpow_nonneg : 0 ≤ (1 + t / d) ^ (-lam) := Real.rpow_nonneg (by linarith) _
  have hrpow_le_one : (1 + t / d) ^ (-lam) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (neg_nonpos.2 hlam.le)
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_oneSubPow {lam d : ℝ} (hd : 0 < d) (t : ℝ) :
    HasDerivAt (oneSubPow lam d) ((lam / d) * (1 + max t 0 / d) ^ (-lam - 1)) t := by
  have hlin_deriv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (lam / d) * u) (lam / d) s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul (lam / d)
  have hrhs_deriv : ∀ s : ℝ, -d < s →
      HasDerivAt (fun u : ℝ ↦ 1 - (1 + u / d) ^ (-lam))
        ((lam / d) * (1 + s / d) ^ (-lam - 1)) s := fun s hs ↦ by
    have hpos : 0 < 1 + s / d := by
      have : -1 < s / d := (lt_div_iff₀ hd).2 (by linarith)
      linarith
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u / d) d⁻¹ s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id s).mul_const d⁻¹).const_add 1
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 + u / d) ^ (-lam))
        (d⁻¹ * (-lam) * (1 + s / d) ^ (-lam - 1)) s :=
      h1.rpow_const (Or.inl hpos.ne')
    refine ((hasDerivAt_const s (1 : ℝ)).sub h2).congr_deriv ?_
    ring
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, zero_div, add_zero, Real.one_rpow, mul_one]
    refine (hlin_deriv t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp [oneSubPow, not_lt.2 (Set.mem_Iio.1 hs).le]
  · rw [max_self, zero_div, add_zero, Real.one_rpow, mul_one]
    have hleft : HasDerivWithinAt (oneSubPow lam d) (lam / d) (Iic 0) 0 :=
      (hlin_deriv 0).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun s hs ↦ by
          simp [oneSubPow, not_lt.2 (Set.mem_Iic.1 hs)])
        (by simp [oneSubPow])
    have hright : HasDerivWithinAt (oneSubPow lam d) (lam / d) (Ici 0) 0 := by
      have hr0 := hrhs_deriv 0 (by linarith)
      rw [zero_div, add_zero, Real.one_rpow, mul_one] at hr0
      exact hr0.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun s hs ↦ oneSubPow_of_nonneg (Set.mem_Ici.1 hs))
        (oneSubPow_of_nonneg le_rfl)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · rw [max_eq_left ht.le]
    refine (hrhs_deriv t (by linarith)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact oneSubPow_of_nonneg (Set.mem_Ioi.1 hs).le

private lemma contDiff_oneSubPow {lam d : ℝ} (hd : 0 < d) :
    ContDiff ℝ 1 (oneSubPow lam d) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_oneSubPow hd t).differentiableAt, ?_⟩
  rw [show deriv (oneSubPow lam d) =
      fun t : ℝ ↦ (lam / d) * (1 + max t 0 / d) ^ (-lam - 1) from
    funext fun t ↦ (hasDerivAt_oneSubPow hd t).deriv]
  refine continuous_const.mul (Continuous.rpow_const
    (continuous_const.add ((continuous_id.max continuous_const).div_const d)) fun t ↦ ?_)
  exact Or.inl (by positivity : 1 + max t 0 / d ≠ 0)

private lemma deriv_oneSubPow_nonneg_le {lam d : ℝ} (hlam : 0 < lam) (hd : 0 < d) (t : ℝ) :
    ‖deriv (oneSubPow lam d) t‖₊ ≤ (lam / d).toNNReal := by
  rw [(hasDerivAt_oneSubPow hd t).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.coe_toNNReal _ (div_nonneg hlam.le hd.le)]
  have hbase : 1 ≤ 1 + max t 0 / d := le_add_of_nonneg_right (div_nonneg (le_max_right _ _) hd.le)
  have hrpow_nonneg : 0 ≤ (1 + max t 0 / d) ^ (-lam - 1) := Real.rpow_nonneg (by linarith) _
  have hrpow_le : (1 + max t 0 / d) ^ (-lam - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg hlam.le hd.le) hrpow_nonneg)]
  exact mul_le_of_le_one_right (div_nonneg hlam.le hd.le) hrpow_le

private lemma posPow_deriv_eq {m : ℝ} (hm : 1 < m) {t : ℝ} (ht : 0 ≤ t) :
    deriv (posPow m) t = m * t ^ (m - 1) := by
  rw [(hasDerivAt_posPow hm t).deriv]
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [Real.zero_rpow (sub_pos.2 hm).ne']
  · simp [hpos]

private lemma gradient_posPow_comp_apply {m : ℝ} (hm : 1 < m) {ζ : E → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (x : E) (i : Fin N) :
    ∇ (fun z ↦ posPow m (ζ z)) x i = deriv (posPow m) (ζ x) * ∇ ζ x i := by
  have h1 : HasFDerivAt (fun z ↦ posPow m (ζ z))
      (deriv (posPow m) (ζ x) • fderiv ℝ ζ x) x :=
    (hasDerivAt_posPow hm (ζ x)).congr_deriv ((hasDerivAt_posPow hm (ζ x)).deriv.symm)
      |>.comp_hasFDerivAt x ((hζ.differentiable one_ne_zero).differentiableAt.hasFDerivAt)
  have hcoord : ∀ f : E → ℝ, ∇ f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := fun f ↦ by
    rw [← inner_gradient_left (f := f) (x := x), EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, EuclideanSpace.single]
  rw [hcoord, hcoord, h1.fderiv, smul_apply, smul_eq_mul]

private lemma young_single_term_bound (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {K₁ K₂ lam m d r H D ζ gradSum : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hlam : 0 < lam) (hm : pMax hN p ≤ m) (hd : 0 < d) (hr : 0 < r)
    (hH_pos : 0 < H) (hH_le : H ≤ 2) (hD_ge : 1 ≤ D) (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ 1)
    (hgrad_nn : 0 ≤ gradSum) {gζ : Fin N → ℝ}
    (hgζ : ∀ i : Fin N,
      |gζ i| ≤ 2 ^ (pMax hN p / p i + 1) * d ^ ((pMax hN p - p i) / p i) / r ^ (pMax hN p / p i))
    (i : Fin N) :
    K₂ * gradSum ^ (1 - (p i)⁻¹) * (m * ζ ^ (m - 1) * |gζ i|) ≤
      (2 * N : ℝ)⁻¹ * ((lam * K₁ / d) * D ^ (-(1 + lam)) * ζ ^ m * H ^ (-2 : ℝ) * gradSum) +
        m * K₂ * (p i)⁻¹ *
          ((2 * N * m * K₂ / (lam * K₁)) * 2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1) *
          2 ^ (pMax hN p + p i) * (d ^ (pMax hN p - 1) / r ^ pMax hN p) *
          D ^ ((1 + lam) * (pMax hN p - 1)) * ζ ^ (m - pMax hN p) := by
  have hpmax2 : 2 ≤ pMax hN p := two_le_pMax hp.two_le_dim hp
  have hm1 : 1 < m := by linarith
  have hm_pos : 0 < m := zero_lt_one.trans hm1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  let c₁ : ℝ := (lam * K₁ / (2 * N * d)) * D ^ (-(1 + lam)) * ζ ^ m * H ^ (-2 : ℝ)
  have hc₁_pos : 0 < c₁ := by positivity
  have hpi : 1 < p i := hp.one_lt i
  have hpi_pos : 0 < p i := zero_lt_one.trans hpi
  have hpi_le : p i ≤ pMax hN p := le_pMax hN hp.monotone i
  have hconj : (Real.conjExponent (p i)).HolderConjugate (p i) :=
    (Real.HolderConjugate.conjExponent hpi).symm
  let q := Real.conjExponent (p i)
  have hq_gt1 : 1 < q := hconj.lt
  have hq_inv : q⁻¹ = 1 - (p i)⁻¹ := hconj.symm.one_sub_inv.symm
  let A : ℝ := c₁ ^ (1 - (p i)⁻¹) * gradSum ^ (1 - (p i)⁻¹)
  let B : ℝ := (m * K₂ * |gζ i| * ζ ^ (m - 1)) * c₁ ^ (-(1 - (p i)⁻¹))
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hAB_eq : K₂ * gradSum ^ (1 - (p i)⁻¹) * (m * ζ ^ (m - 1) * |gζ i|) = A * B := by
    have hc₁_cancel : c₁ ^ (1 - (p i)⁻¹) * c₁ ^ (-(1 - (p i)⁻¹)) = 1 := by
      rw [← Real.rpow_add hc₁_pos, add_neg_cancel, Real.rpow_zero]
    calc K₂ * gradSum ^ (1 - (p i)⁻¹) * (m * ζ ^ (m - 1) * |gζ i|)
        = (gradSum ^ (1 - (p i)⁻¹) * (m * K₂ * |gζ i| * ζ ^ (m - 1))) * 1 := by ring
      _ = (gradSum ^ (1 - (p i)⁻¹) * (m * K₂ * |gζ i| * ζ ^ (m - 1))) *
            (c₁ ^ (1 - (p i)⁻¹) * c₁ ^ (-(1 - (p i)⁻¹))) := by rw [hc₁_cancel]
      _ = A * B := by dsimp only [A, B]; ring
  have hy := Real.young_inequality_of_nonneg hA_nn hB_nn hconj
  have hA_pow : A ^ q / q ≤
      (2 * N : ℝ)⁻¹ *
        ((lam * K₁ / d) * D ^ (-(1 + lam)) * ζ ^ m * H ^ (-2 : ℝ) * gradSum) := by
    have hexp_q : (1 - (p i)⁻¹) * q = 1 := by rw [← hq_inv, inv_mul_cancel₀ hconj.ne_zero]
    have hAq : A ^ q = c₁ * gradSum := by
      dsimp only [A]
      rw [Real.mul_rpow (Real.rpow_nonneg hc₁_pos.le _) (Real.rpow_nonneg hgrad_nn _),
        ← Real.rpow_mul hc₁_pos.le, ← Real.rpow_mul hgrad_nn, hexp_q, Real.rpow_one,
        Real.rpow_one]
    have hc₁_eq : c₁ * gradSum = (2 * N : ℝ)⁻¹ *
        ((lam * K₁ / d) * D ^ (-(1 + lam)) * ζ ^ m * H ^ (-2 : ℝ) * gradSum) := by
      dsimp only [c₁]; ring
    calc A ^ q / q ≤ A ^ q := div_le_self (Real.rpow_nonneg hA_nn q) hq_gt1.le
      _ = _ := by rw [hAq, hc₁_eq]
  have hB_pow : B ^ p i / p i ≤ m * K₂ * (p i)⁻¹ *
      ((2 * N * m * K₂ / (lam * K₁)) * 2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1) *
      2 ^ (pMax hN p + p i) * (d ^ (pMax hN p - 1) / r ^ pMax hN p) *
      D ^ ((1 + lam) * (pMax hN p - 1)) * ζ ^ (m - pMax hN p) := by
    have hexp_neg : -(1 - (p i)⁻¹) * p i = -(p i - 1) := by field_simp [hpi_pos.ne']
    have hB_exp : B ^ p i =
        (m * K₂) ^ p i * (|gζ i| ^ p i * (ζ ^ (m - 1)) ^ p i) * c₁ ^ (-(p i - 1)) := by
      dsimp only [B]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hc₁_pos.le _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hζ_pos.le _),
        Real.mul_rpow (by positivity) (abs_nonneg _),
        ← Real.rpow_mul hc₁_pos.le, hexp_neg]
      ring
    have hmK₂ : (m * K₂) ^ p i = m * K₂ * (m * K₂) ^ (p i - 1) := by
      conv_lhs => rw [show p i = 1 + (p i - 1) by ring]
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    have hgζ_pow : |gζ i| ^ p i ≤
        2 ^ (pMax hN p + p i) * d ^ (pMax hN p - p i) / r ^ pMax hN p := by
      have hbase := Real.rpow_le_rpow (abs_nonneg _) (hgζ i) hpi_pos.le
      have he1 : (pMax hN p / p i + 1) * p i = pMax hN p + p i := by field_simp [hpi_pos.ne']
      have he2 : (pMax hN p - p i) / p i * p i = pMax hN p - p i := by field_simp [hpi_pos.ne']
      have he3 : pMax hN p / p i * p i = pMax hN p := by field_simp [hpi_pos.ne']
      rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hr.le _),
        Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hd.le _),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hd.le, ← Real.rpow_mul hr.le,
        he1, he2, he3] at hbase
      exact hbase
    have hc₁_inv : c₁ ^ (-(p i - 1)) =
        (2 * N / (lam * K₁)) ^ (p i - 1) * d ^ (p i - 1) * D ^ ((1 + lam) * (p i - 1)) *
          ζ ^ (-(m * (p i - 1))) * H ^ (2 * (p i - 1)) := by
      have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge
      have hc₁_inv1 : c₁⁻¹ =
          (2 * N / (lam * K₁)) * d * D ^ (1 + lam) * ζ ^ (-m) * H ^ (2 : ℝ) := by
        refine inv_eq_of_mul_eq_one_right ?_
        dsimp only [c₁]
        have hD_c : D ^ (-(1 + lam)) * D ^ (1 + lam) = 1 := by
          rw [← Real.rpow_add hD_pos, neg_add_cancel, Real.rpow_zero]
        have hζ_c : ζ ^ m * ζ ^ (-m) = 1 := by
          rw [← Real.rpow_add hζ_pos, add_neg_cancel, Real.rpow_zero]
        have hH_c : H ^ (-2 : ℝ) * H ^ (2 : ℝ) = 1 := by
          rw [← Real.rpow_add hH_pos, neg_add_cancel, Real.rpow_zero]
        calc ((lam * K₁ / (2 * N * d)) * D ^ (-(1 + lam)) * ζ ^ m * H ^ (-2 : ℝ)) *
              ((2 * N / (lam * K₁)) * d * D ^ (1 + lam) * ζ ^ (-m) * H ^ (2 : ℝ))
            = ((lam * K₁ / (2 * N * d)) * ((2 * N / (lam * K₁)) * d)) *
                (D ^ (-(1 + lam)) * D ^ (1 + lam)) * (ζ ^ m * ζ ^ (-m)) *
                (H ^ (-2 : ℝ) * H ^ (2 : ℝ)) := by ring
          _ = 1 := by
              rw [hD_c, hζ_c, hH_c, mul_one, mul_one, mul_one]
              field_simp [hK₁.ne', hlam.ne', hN_pos.ne', hd.ne']
      rw [Real.rpow_neg hc₁_pos.le, ← Real.inv_rpow hc₁_pos.le, hc₁_inv1,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hH_pos.le _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hζ_pos.le _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hD_pos.le _),
        Real.mul_rpow (by positivity) hd.le,
        ← Real.rpow_mul hD_pos.le, ← Real.rpow_mul hζ_pos.le, ← Real.rpow_mul hH_pos.le,
        neg_mul]
    have hζ_pow : (ζ ^ (m - 1)) ^ p i * ζ ^ (-(m * (p i - 1))) ≤ ζ ^ (m - pMax hN p) := by
      rw [← Real.rpow_mul hζ_pos.le, ← Real.rpow_add hζ_pos,
        show (m - 1) * p i + -(m * (p i - 1)) = m - p i by ring]
      exact Real.rpow_le_rpow_of_exponent_ge hζ_pos hζ_le (by linarith)
    have hD_pow : D ^ ((1 + lam) * (p i - 1)) ≤ D ^ ((1 + lam) * (pMax hN p - 1)) :=
      Real.rpow_le_rpow_of_exponent_le hD_ge (by nlinarith)
    have hH_pow : H ^ (2 * (p i - 1)) ≤ (2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1) := by
      calc H ^ (2 * (p i - 1)) ≤ 2 ^ (2 * (p i - 1)) :=
            Real.rpow_le_rpow hH_pos.le hH_le (by linarith)
        _ ≤ 2 ^ (2 * (pMax hN p - 1) * (p i - 1)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [hpmax2])
        _ = (2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1) := Real.rpow_mul zero_le_two _ _
    have hd_pow : d ^ (pMax hN p - p i) * d ^ (p i - 1) = d ^ (pMax hN p - 1) := by
      rw [← Real.rpow_add hd]; congr 1; ring
    have hconst_pow : (m * K₂) ^ (p i - 1) *
        ((2 * N / (lam * K₁)) ^ (p i - 1) * (2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1)) =
        ((2 * N * m * K₂ / (lam * K₁)) * 2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1) := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; ring
    have hB_le : B ^ p i ≤ m * K₂ *
        ((2 * N * m * K₂ / (lam * K₁)) * 2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1) *
        2 ^ (pMax hN p + p i) * (d ^ (pMax hN p - 1) / r ^ pMax hN p) *
        D ^ ((1 + lam) * (pMax hN p - 1)) * ζ ^ (m - pMax hN p) := by
      rw [hB_exp, hmK₂, hc₁_inv]
      calc m * K₂ * (m * K₂) ^ (p i - 1) * (|gζ i| ^ p i * (ζ ^ (m - 1)) ^ p i) *
            ((2 * N / (lam * K₁)) ^ (p i - 1) * d ^ (p i - 1) * D ^ ((1 + lam) * (p i - 1)) *
              ζ ^ (-(m * (p i - 1))) * H ^ (2 * (p i - 1)))
          ≤ m * K₂ * (m * K₂) ^ (p i - 1) *
              ((2 ^ (pMax hN p + p i) * d ^ (pMax hN p - p i) / r ^ pMax hN p) *
                (ζ ^ (m - 1)) ^ p i) *
              ((2 * N / (lam * K₁)) ^ (p i - 1) * d ^ (p i - 1) *
                D ^ ((1 + lam) * (pMax hN p - 1)) *
                ζ ^ (-(m * (p i - 1))) * (2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1)) := by
            gcongr
        _ = m * K₂ * ((m * K₂) ^ (p i - 1) *
                ((2 * N / (lam * K₁)) ^ (p i - 1) * (2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1))) *
              2 ^ (pMax hN p + p i) * ((d ^ (pMax hN p - p i) * d ^ (p i - 1)) / r ^ pMax hN p) *
              D ^ ((1 + lam) * (pMax hN p - 1)) *
              ((ζ ^ (m - 1)) ^ p i * ζ ^ (-(m * (p i - 1)))) := by ring
        _ ≤ m * K₂ *
              ((2 * N * m * K₂ / (lam * K₁)) * 2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1) *
              2 ^ (pMax hN p + p i) * (d ^ (pMax hN p - 1) / r ^ pMax hN p) *
              D ^ ((1 + lam) * (pMax hN p - 1)) * ζ ^ (m - pMax hN p) := by
            rw [hconst_pow, hd_pow]; gcongr
    calc B ^ p i / p i
        = (p i)⁻¹ * B ^ p i := by ring
      _ ≤ (p i)⁻¹ * (m * K₂ *
            ((2 * N * m * K₂ / (lam * K₁)) * 2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1) *
            2 ^ (pMax hN p + p i) * (d ^ (pMax hN p - 1) / r ^ pMax hN p) *
            D ^ ((1 + lam) * (pMax hN p - 1)) * ζ ^ (m - pMax hN p)) :=
          mul_le_mul_of_nonneg_left hB_le (inv_nonneg.2 hpi_pos.le)
      _ = _ := by ring
  rw [hAB_eq]
  exact hy.trans (add_le_add hA_pow hB_pow)

private lemma young_term_bound (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {K₁ K₂ lam m d r H D ζ gradSum : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hlam : 0 < lam) (hm : pMax hN p ≤ m) (hd : 0 < d) (hr : 0 < r)
    (hH_pos : 0 < H) (hH_le : H ≤ 2) (hD_ge : 1 ≤ D) (hζ_nn : 0 ≤ ζ) (hζ_le : ζ ≤ 1)
    (hgrad_nn : 0 ≤ gradSum) {gζ : Fin N → ℝ}
    (hgζ : ∀ i : Fin N,
      |gζ i| ≤ 2 ^ (pMax hN p / p i + 1) * d ^ ((pMax hN p - p i) / p i) / r ^ (pMax hN p / p i)) :
    ∑ i : Fin N, K₂ * gradSum ^ (1 - (p i)⁻¹) * (m * ζ ^ (m - 1) * |gζ i|) ≤
      (1 / 2 : ℝ) * ((lam * K₁ / d) * D ^ (-(1 + lam)) * ζ ^ m * H ^ (-2 : ℝ) * gradSum) +
        (∑ i : Fin N, m * K₂ * (p i)⁻¹ *
          ((2 * N * m * K₂ / (lam * K₁)) * 2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1) *
          2 ^ (pMax hN p + p i)) * (d ^ (pMax hN p - 1) / r ^ pMax hN p) *
          D ^ ((1 + lam) * (pMax hN p - 1)) * ζ ^ (m - pMax hN p) := by
  have hpmax2 : 2 ≤ pMax hN p := two_le_pMax hp.two_le_dim hp
  have hm1 : 1 < m := by linarith
  have hm_pos : 0 < m := zero_lt_one.trans hm1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  rcases eq_or_lt_of_le hζ_nn with rfl | hζ_pos
  · rw [Real.zero_rpow (sub_pos.2 hm1).ne', Real.zero_rpow hm_pos.ne']
    simp only [mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    have hsum_nn : 0 ≤ ∑ i : Fin N, m * K₂ * (p i)⁻¹ *
        ((2 * N * m * K₂ / (lam * K₁)) * 2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1) *
        2 ^ (pMax hN p + p i) := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hpi : 0 < p i := hp.pos i
      have hbase : 0 ≤ (2 * N * m * K₂ / (lam * K₁)) * 2 ^ (2 * (pMax hN p - 1)) := by
        positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm_pos.le hK₂.le) (inv_nonneg.2 hpi.le))
        (Real.rpow_nonneg hbase _)) (Real.rpow_nonneg zero_le_two _)
    have hD_nn : 0 ≤ D ^ ((1 + lam) * (pMax hN p - 1)) :=
      Real.rpow_nonneg (zero_le_one.trans hD_ge) _
    exact mul_nonneg (mul_nonneg (mul_nonneg hsum_nn
      (div_nonneg (Real.rpow_nonneg hd.le (pMax hN p - 1)) (Real.rpow_nonneg hr.le (pMax hN p))))
      hD_nn) (Real.rpow_nonneg le_rfl (m - pMax hN p))
  have hN_half : (N : ℝ) * (2 * (N : ℝ))⁻¹ = 1 / 2 := by field_simp [hN_pos.ne']
  refine (Finset.sum_le_sum fun i _ ↦ young_single_term_bound hN hp hK₁ hK₂ hlam hm hd hr
    hH_pos hH_le hD_ge hζ_pos hζ_le hgrad_nn hgζ i).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, hN_half, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]

private def localEnergyRaw1 (lam d k α m : ℝ) (ζ : E → ℝ)
    (w v : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1) (i : Fin N) (x : E) : ℝ :=
  -(lam / d) * (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) *
    ζ x ^ m * (W1p.value w x + α) ^ (-2 : ℝ) * partialDeriv i w x

private def localEnergyRaw2 (m : ℝ) (ζ : E → ℝ)
    (η : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1) (i : Fin N) (x : E) : ℝ :=
  W1p.value η x * (m * ζ x ^ (m - 1) * ∇ ζ x i)

private def localEnergyGradSum
    (w : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1) (p : Fin N → ℝ) (x : E) : ℝ :=
  ∑ j : Fin N, |partialDeriv j w x| ^ p j

private def localEnergyRawLhs (lam K₁ d k α m : ℝ) (p : Fin N → ℝ) (ζ : E → ℝ)
    (w v : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1) (x : E) : ℝ :=
  (lam * K₁ / d) * (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) *
    ζ x ^ m * (W1p.value w x + α) ^ (-2 : ℝ) * localEnergyGradSum w p x

private def localEnergyCSum (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ lam m : ℝ) : ℝ :=
  ∑ i : Fin N, m * K₂ * (p i)⁻¹ *
    ((2 * N * m * K₂ / (lam * K₁)) * 2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1) *
    2 ^ (pMax hN p + p i)

private def localEnergyRawRhs (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ lam m k d r : ℝ) (ζ : E → ℝ)
    (v : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1) (x : E) : ℝ :=
  localEnergyCSum hN p K₁ K₂ lam m * (d ^ (pMax hN p - 1) / r ^ pMax hN p) *
    (1 + (W1p.value v x - k) / d) ^ ((1 + lam) * (pMax hN p - 1)) * ζ x ^ (m - pMax hN p)

private lemma localEnergy_test_split (hN : 1 ≤ N) {a : Fin N → E → E → ℝ} {p : Fin N → ℝ}
    {K₁ K₂ lam m k d r α : ℝ}
    (ha : IsAnisotropicEllipticCoeff (openCube (0 : Fin N → ℝ) 1) a p K₁ K₂)
    {f : E → ℝ} (hf : IntegrableOn f (openCube (0 : Fin N → ℝ) 1 : Set E) volume)
    {w v : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1}
    (hw_sol : IsWeakSolution (openCube (0 : Fin N → ℝ) 1) a p f w)
    (hw_nonneg : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value w x)
    (hv_w1p : MemAnisotropicW1p (openCube (0 : Fin N → ℝ) 1) p v)
    (hv_val : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      W1p.value v x = shiftedInvVal α (W1p.value w x))
    (hv_pd : ∀ i : Fin N, (partialDeriv i v : E → ℝ) =ᵐ[
        (volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)]
      {y | 0 < shiftedInvVal α (W1p.value w y)}.indicator
        (fun y ↦ -(W1p.value w y + α) ^ (-2 : ℝ) * partialDeriv i w y))
    (hlam : 0 < lam) (hm1 : 1 < m) (hk : 0 < k) (hd : 0 < d) (hr : 0 < r) (hα : 0 < α)
    {y : E} (hB_sub : anisotropicBox hN p d y r ≤ openCube (0 : Fin N → ℝ) 1)
    {ζ : E → ℝ} (hζ_cd : ContDiff ℝ 1 ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ (anisotropicBox hN p d y r : Set E))
    (hζ_range : ∀ x, ζ x ∈ Set.Icc 0 1)
    (hζ_grad : ∀ x (i : Fin N),
      |∇ ζ x i| ≤ 2 ^ (pMax hN p / p i + 1) * d ^ ((pMax hN p - p i) / p i) /
        r ^ (pMax hN p / p i)) :
    let B := (anisotropicBox hN p d y r : Set E)
    let S := B ∩ {z | k < W1p.value v z}
    ∃ η : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1,
      (∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
        W1p.value η x ∈ Set.Icc 0 1) ∧
      IntegrableOn (fun x ↦ ∑ i : Fin N,
        a i x (W1p.gradient w x) * localEnergyRaw1 lam d k α m ζ w v i x) S volume ∧
      IntegrableOn (fun x ↦ ∑ i : Fin N,
        a i x (W1p.gradient w x) * localEnergyRaw2 m ζ η i x) S volume ∧
      -(∫ x in S, ∑ i : Fin N,
          a i x (W1p.gradient w x) * localEnergyRaw1 lam d k α m ζ w v i x) ≤
        (∫ x in S, ∑ i : Fin N, a i x (W1p.gradient w x) * localEnergyRaw2 m ζ η i x) +
          ∫ x in B, |f x| * ζ x ^ m := by
  have hp := ha.exponents
  have hm_pos : 0 < m := zero_lt_one.trans hm1
  let B₁ : Opens E := openCube (0 : Fin N → ℝ) 1
  let B : Opens E := anisotropicBox hN p d y r
  obtain ⟨vk, hvk_def⟩ : ∃ vk, vk = W1p.posPartAbove ENNReal.one_ne_top hk.le v := ⟨_, rfl⟩
  have hvk_w1p : MemAnisotropicW1p B₁ p vk := hvk_def ▸ hv_w1p.posPartAbove hk.le
  have hF_cd : ContDiff ℝ 1 (oneSubPow lam d) := contDiff_oneSubPow hd
  have hF_deriv : ∀ t, ‖deriv (oneSubPow lam d) t‖₊ ≤ (lam / d).toNNReal :=
    fun t ↦ deriv_oneSubPow_nonneg_le hlam hd t
  have hF0 : oneSubPow lam d 0 = 0 := oneSubPow_zero lam d
  obtain ⟨η, hη_def⟩ : ∃ η, η = W1p.contDiffComp ENNReal.one_ne_top hF_cd hF_deriv hF0 vk :=
    ⟨_, rfl⟩
  have hη_w1p : MemAnisotropicW1p B₁ p η := hη_def ▸ hvk_w1p.contDiffComp hF_cd hF_deriv hF0
  have hη_val : ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E),
      W1p.value η x = oneSubPow lam d (max (W1p.value v x - k) 0) := by
    rw [hη_def, hvk_def]
    filter_upwards [W1p.value_contDiffComp_ae ENNReal.one_ne_top hF_cd hF_deriv hF0 _,
      W1p.value_posPartAbove_ae ENNReal.one_ne_top hk.le v] with x h1 h2
    rw [h1, h2]
  have hη_Icc : ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E),
      W1p.value η x ∈ Set.Icc 0 1 :=
    hη_val.mono fun x hx ↦ hx ▸ oneSubPow_mem_Icc hlam hd (le_max_right _ _)
  let ψ : E → ℝ := fun x ↦ posPow m (ζ x)
  have hψ_cd : ContDiff ℝ 1 ψ := (contDiff_posPow hm1).comp hζ_cd
  have hψ_supp_sub : tsupport ψ ⊆ tsupport ζ :=
    closure_minimal ((show Function.support ψ ⊆ Function.support ζ from fun x hx hz0 ↦
      hx (by simp [ψ, posPow, hz0])).trans subset_closure) hζ_cpt.isClosed
  have hψ_cpt : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hζ_cpt.isCompact
      (subset_closure.trans hψ_supp_sub)
  have hψ_ts : tsupport ψ ⊆ (B₁ : Set E) :=
    hψ_supp_sub.trans (hζ_supp.trans (SetLike.coe_subset_coe.2 hB_sub))
  let G_bound : ℝ := ∑ i : Fin N,
    2 ^ (pMax hN p / p i + 1) * d ^ ((pMax hN p - p i) / p i) / r ^ (pMax hN p / p i)
  let M_ψ : ℝ := max 1 (m * G_bound)
  have hM_ψ : 0 ≤ M_ψ := zero_le_one.trans (le_max_left _ _)
  have hψ_bd : ∀ x ∈ B₁, |ψ x| ≤ M_ψ := fun x _ ↦ by
    have h01 : ψ x ∈ Set.Icc 0 1 := by
      rw [show ψ x = ζ x ^ m from posPow_of_nonneg hm_pos (hζ_range x).1]
      exact ⟨Real.rpow_nonneg (hζ_range x).1 _,
        Real.rpow_le_one (hζ_range x).1 (hζ_range x).2 hm_pos.le⟩
    rw [abs_of_nonneg h01.1]
    exact h01.2.trans (le_max_left _ _)
  have hgradψ_bd : ∀ x ∈ B₁, ‖∇ ψ x‖ ≤ M_ψ := fun x _ ↦ by
    have hnorm : ‖∇ ψ x‖ ≤ ∑ i : Fin N, |∇ ψ x i| := by
      have hvec : ∇ ψ x = ∑ i : Fin N, ∇ ψ x i • EuclideanSpace.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
      calc ‖∇ ψ x‖ = ‖∑ i : Fin N, ∇ ψ x i • EuclideanSpace.single i (1 : ℝ)‖ := by rw [← hvec]
        _ ≤ ∑ i : Fin N, ‖∇ ψ x i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
        _ = ∑ i : Fin N, |∇ ψ x i| := Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    have hterm : ∀ i : Fin N, |∇ ψ x i| ≤
        m * (2 ^ (pMax hN p / p i + 1) * d ^ ((pMax hN p - p i) / p i) /
          r ^ (pMax hN p / p i)) := fun i ↦ by
      rw [gradient_posPow_comp_apply hm1 hζ_cd x i, posPow_deriv_eq hm1 (hζ_range x).1, abs_mul,
        abs_of_nonneg (mul_nonneg hm_pos.le (Real.rpow_nonneg (hζ_range x).1 _))]
      have hpow1 : ζ x ^ (m - 1) ≤ 1 :=
        Real.rpow_le_one (hζ_range x).1 (hζ_range x).2 (sub_nonneg.2 hm1.le)
      calc m * ζ x ^ (m - 1) * |∇ ζ x i|
          ≤ (m * 1) * _ := mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hm_pos.le) (hζ_grad x i)
            (abs_nonneg _) (by positivity)
        _ = _ := by ring
    calc ‖∇ ψ x‖ ≤ ∑ i : Fin N, |∇ ψ x i| := hnorm
      _ ≤ ∑ i : Fin N, m * (2 ^ (pMax hN p / p i + 1) * d ^ ((pMax hN p - p i) / p i) /
            r ^ (pMax hN p / p i)) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = m * G_bound := by rw [← Finset.mul_sum]
      _ ≤ M_ψ := le_max_right _ _
  have hη_ts_lp : ∀ i : Fin N, MemLp (W1p.value η) (ENNReal.ofReal (p i))
      ((volume : Measure E).restrict (tsupport ψ)) := fun i ↦
    memLp_of_ae_abs_le_on_tsupport ψ hψ_cpt hψ_ts
      (hη_Icc.mono fun _ hx ↦ abs_le.2 ⟨by linarith [hx.1], hx.2⟩) _
  obtain ⟨φ, hφ_def⟩ : ∃ φ, φ = contDiffOneSMul ψ hψ_cd hM_ψ hψ_bd hgradψ_bd η := ⟨_, rfl⟩
  have hφ_w1p0 : MemAnisotropicW1p0 B₁ p φ :=
    hφ_def ▸ MemAnisotropicW1p0.contDiffOneSMul_of_bounded hψ_cd hM_ψ hψ_bd hgradψ_bd hψ_cpt
      hψ_ts hη_w1p hη_ts_lp
  have hφ_val : ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E),
      W1p.value φ x = ψ x * W1p.value η x := by
    rw [hφ_def]; exact value_contDiffOneSMul_ae hψ_cd hM_ψ hψ_bd hgradψ_bd η
  have hφ_nonneg : ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E), 0 ≤ W1p.value φ x := by
    filter_upwards [hφ_val, hη_Icc] with x h1 h2; rw [h1]; exact mul_nonneg (posPow_nonneg _) h2.1
  have hφ_bdd : ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E), |W1p.value φ x| ≤ C := by
    refine ⟨1, ?_⟩
    filter_upwards [hφ_val, hη_Icc] with x h1 h2
    rw [h1, abs_mul, abs_of_nonneg (posPow_nonneg _), abs_of_nonneg h2.1]
    nlinarith [posPow_le_one hm_pos.le (hζ_range x).2, posPow_nonneg (m := m) (ζ x), h2.1, h2.2]
  have htest := hw_sol.test_eq hφ_w1p0 hφ_nonneg hφ_bdd
  set S : Set E := (B : Set E) ∩ {z | k < W1p.value v z}
  have hS_meas : MeasurableSet S := B.isOpen.measurableSet.inter
    ((Lp.stronglyMeasurable (W1p.value v)).measurable measurableSet_Ioi)
  have hSB₁ : S ⊆ (B₁ : Set E) := inter_subset_left.trans (SetLike.coe_subset_coe.2 hB_sub)
  have hBB₁ : (B : Set E) ⊆ (B₁ : Set E) := SetLike.coe_subset_coe.2 hB_sub
  have _ : IsFiniteMeasure ((volume : Measure E).restrict (B₁ : Set E)) :=
    isFiniteMeasure_unitCube (N := N)
  have hζ_zero_outside : ∀ x ∉ (B : Set E), ζ x = 0 ∧ ∀ i : Fin N, ∇ ζ x i = 0 := fun x hxB ↦ by
    have hxts : x ∉ tsupport ζ := fun h ↦ hxB (hζ_supp h)
    have hev : ζ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hxts
    refine ⟨image_eq_zero_of_notMem_tsupport hxts, fun i ↦ ?_⟩
    have hgrad0 : ∇ ζ x = 0 := by simp [_root_.gradient, hev.fderiv_eq]
    simp [hgrad0]
  let term1 : Fin N → E → ℝ := fun i ↦ S.indicator (localEnergyRaw1 lam d k α m ζ w v i)
  let term2 : Fin N → E → ℝ := fun i ↦ S.indicator (localEnergyRaw2 m ζ η i)
  have hpd_φ_eq : ∀ i : Fin N, (partialDeriv i φ : E → ℝ) =ᵐ[
      (volume : Measure E).restrict (B₁ : Set E)] fun x ↦ term1 i x + term2 i x := fun i ↦ by
    have hφ_pd : (partialDeriv i φ : E → ℝ) =ᵐ[(volume : Measure E).restrict (B₁ : Set E)]
        fun x ↦ ψ x * partialDeriv i η x + W1p.value η x * ∇ ψ x i :=
      hφ_def ▸ partialDeriv_contDiffOneSMul_ae hψ_cd hM_ψ hψ_bd hgradψ_bd i η
    have hη_pd : (partialDeriv i η : E → ℝ) =ᵐ[(volume : Measure E).restrict (B₁ : Set E)]
        fun x ↦ deriv (oneSubPow lam d) (W1p.value vk x) * partialDeriv i vk x :=
      hη_def ▸ partialDeriv_contDiffComp_ae ENNReal.one_ne_top hF_cd hF_deriv hF0 i vk
    have hvk_pd : (partialDeriv i vk : E → ℝ) =ᵐ[(volume : Measure E).restrict (B₁ : Set E)]
        {z | k < W1p.value v z}.indicator (partialDeriv i v) :=
      hvk_def ▸ partialDeriv_posPartAbove_ae ENNReal.one_ne_top hk.le i v
    have hvk_val : ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E),
        W1p.value vk x = max (W1p.value v x - k) 0 :=
      hvk_def ▸ W1p.value_posPartAbove_ae ENNReal.one_ne_top hk.le v
    filter_upwards [hφ_pd, hη_pd, hvk_pd, hv_pd i, hv_val, hvk_val, hη_val]
      with x h1' h2' h3' h4' h5' h6' h7
    dsimp only [term1, term2]
    rw [h1', h2', h3', h6', gradient_posPow_comp_apply hm1 hζ_cd x i,
      posPow_deriv_eq hm1 (hζ_range x).1]
    by_cases hxS : x ∈ S
    · have hklt : k < W1p.value v x := hxS.2
      have h0lt : 0 < shiftedInvVal α (W1p.value w x) := h5' ▸ hk.trans hklt
      have hsub_pos : 0 < W1p.value v x - k := sub_pos.2 hklt
      have hderiv_val : deriv (oneSubPow lam d) (max (W1p.value v x - k) 0) =
          (lam / d) * (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) := by
        rw [(hasDerivAt_oneSubPow hd _).deriv, max_eq_left hsub_pos.le, max_eq_left hsub_pos.le]
        congr 2; ring
      rw [indicator_of_mem hxS, indicator_of_mem hxS, indicator_of_mem hklt, h4',
        indicator_of_mem h0lt, hderiv_val]
      dsimp only [ψ, localEnergyRaw1, localEnergyRaw2]
      rw [posPow_of_nonneg hm_pos (hζ_range x).1]; ring
    · rw [indicator_of_notMem hxS, indicator_of_notMem hxS, add_zero]
      by_cases hxB : x ∈ (B : Set E)
      · have hnotk : ¬ k < W1p.value v x := fun hklt ↦ hxS ⟨hxB, hklt⟩
        have hη0 : W1p.value η x = 0 := by
          rw [h7, max_eq_right (sub_nonpos.2 (not_lt.1 hnotk)), oneSubPow_zero]
        rw [indicator_of_notMem hnotk, hη0]; ring
      · obtain ⟨hζ0, hgζ0⟩ := hζ_zero_outside x hxB
        have hψ0 : ψ x = 0 := by simp [ψ, posPow, hζ0]
        rw [hψ0, hζ0, hgζ0 i, Real.zero_rpow (sub_pos.2 hm1).ne']; ring
  have hterm1_memLp : ∀ i : Fin N, MemLp (term1 i) (ENNReal.ofReal (p i))
      ((volume : Measure E).restrict (B₁ : Set E)) := fun i ↦ by
    have hmeas_w : Measurable (W1p.value w : E → ℝ) := (Lp.stronglyMeasurable _).measurable
    have hmeas_v : Measurable (W1p.value v : E → ℝ) := (Lp.stronglyMeasurable _).measurable
    have hmeas_pd : Measurable (partialDeriv i w : E → ℝ) := (Lp.stronglyMeasurable _).measurable
    have hmeas : AEStronglyMeasurable (term1 i) ((volume : Measure E).restrict (B₁ : Set E)) :=
      (((((measurable_const.mul ((measurable_const.add
        ((hmeas_v.sub measurable_const).div_const d)).pow_const _)).mul
          (hζ_cd.continuous.measurable.pow_const m)).mul
          ((hmeas_w.add measurable_const).pow_const _)).mul hmeas_pd).indicator
            hS_meas).aestronglyMeasurable
    refine ((hw_sol.memAnisotropicW1p.memLp_partialDeriv i).const_mul
      ((lam / d) * α ^ (-2 : ℝ))).of_le hmeas ?_
    filter_upwards [hw_nonneg] with x hwx
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [term1]
    by_cases hxS : x ∈ S
    · have hD1 : 1 ≤ 1 + (W1p.value v x - k) / d :=
        le_add_of_nonneg_right (div_nonneg (sub_pos.2 hxS.2).le hd.le)
      have hD_pow : (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hD1 (by linarith)
      have hD_nn : 0 ≤ (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) :=
        Real.rpow_nonneg (by linarith) _
      have hζ_pow : ζ x ^ m ≤ 1 := Real.rpow_le_one (hζ_range x).1 (hζ_range x).2 hm_pos.le
      have hζ_nn : 0 ≤ ζ x ^ m := Real.rpow_nonneg (hζ_range x).1 _
      have hH_pow : (W1p.value w x + α) ^ (-2 : ℝ) ≤ α ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hα (by linarith) (by norm_num)
      have hH_nn : 0 ≤ (W1p.value w x + α) ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
      rw [indicator_of_mem hxS]; dsimp only [localEnergyRaw1]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (div_pos hlam hd).le,
        abs_of_nonneg hD_nn, abs_of_nonneg hζ_nn, abs_of_nonneg hH_nn,
        abs_of_nonneg (mul_nonneg (div_pos hlam hd).le (Real.rpow_nonneg hα.le _))]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc (lam / d) * (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) * ζ x ^ m *
            (W1p.value w x + α) ^ (-2 : ℝ)
          ≤ (lam / d) * 1 * 1 * α ^ (-2 : ℝ) := by gcongr
        _ = (lam / d) * α ^ (-2 : ℝ) := by ring
    · rw [indicator_of_notMem hxS, abs_zero]; exact abs_nonneg _
  have hterm2_memLp : ∀ i : Fin N, MemLp (term2 i) (ENNReal.ofReal (p i))
      ((volume : Measure E).restrict (B₁ : Set E)) := fun i ↦ by
    have hmeas_η : Measurable (W1p.value η : E → ℝ) := (Lp.stronglyMeasurable _).measurable
    have hgradζ_cont : Continuous fun x ↦ ∇ ζ x i :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).continuous.comp
        (ContDiff.continuous_gradient hζ_cd one_ne_zero)
    have hmeas : AEStronglyMeasurable (term2 i) ((volume : Measure E).restrict (B₁ : Set E)) :=
      ((hmeas_η.mul ((measurable_const.mul
        (hζ_cd.continuous.measurable.pow_const (m - 1))).mul hgradζ_cont.measurable)).indicator
          hS_meas).aestronglyMeasurable
    let Cᵢ : ℝ := m *
      (2 ^ (pMax hN p / p i + 1) * d ^ ((pMax hN p - p i) / p i) / r ^ (pMax hN p / p i))
    refine MemLp.of_bound hmeas Cᵢ ?_
    filter_upwards [hη_Icc] with x hηx
    rw [Real.norm_eq_abs]; dsimp only [term2]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]; dsimp only [localEnergyRaw2]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hηx.1, abs_of_nonneg hm_pos.le,
        abs_of_nonneg (Real.rpow_nonneg (hζ_range x).1 _)]
      have hζ_pow1 : ζ x ^ (m - 1) ≤ 1 :=
        Real.rpow_le_one (hζ_range x).1 (hζ_range x).2 (sub_nonneg.2 hm1.le)
      calc W1p.value η x * (m * ζ x ^ (m - 1) * |∇ ζ x i|)
          ≤ 1 * (m * 1 * (2 ^ (pMax hN p / p i + 1) * d ^ ((pMax hN p - p i) / p i) /
              r ^ (pMax hN p / p i))) := by
            refine mul_le_mul hηx.2 (mul_le_mul
              (mul_le_mul_of_nonneg_left hζ_pow1 hm_pos.le) (hζ_grad x i) (abs_nonneg _)
                (mul_nonneg hm_pos.le zero_le_one))
              (mul_nonneg (mul_nonneg hm_pos.le (Real.rpow_nonneg (hζ_range x).1 _))
                (abs_nonneg _)) zero_le_one
        _ = Cᵢ := by ring
    · rw [indicator_of_notMem hxS, abs_zero]
      exact mul_nonneg hm_pos.le
        (div_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hd.le _))
          (Real.rpow_nonneg hr.le _))
  have hint_t1 : ∀ i : Fin N, IntegrableOn (fun x ↦ a i x (W1p.gradient w x) * term1 i x)
      (B₁ : Set E) volume := fun i ↦ by
    have _ : ENNReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent (p i)))
        (ENNReal.ofReal (p i)) :=
      (Real.HolderConjugate.conjExponent (hp.one_lt i)).symm.ennrealOfReal
    exact (ha.memLp_conj_gradient hw_sol.memAnisotropicW1p i).integrable_mul (hterm1_memLp i)
  have hint_t2 : ∀ i : Fin N, IntegrableOn (fun x ↦ a i x (W1p.gradient w x) * term2 i x)
      (B₁ : Set E) volume := fun i ↦ by
    have _ : ENNReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent (p i)))
        (ENNReal.ofReal (p i)) :=
      (Real.HolderConjugate.conjExponent (hp.one_lt i)).symm.ennrealOfReal
    exact (ha.memLp_conj_gradient hw_sol.memAnisotropicW1p i).integrable_mul (hterm2_memLp i)
  have hlhs_split : ∫ x in (B₁ : Set E), ∑ i : Fin N,
        a i x (W1p.gradient w x) * partialDeriv i φ x =
      (∫ x in S, ∑ i : Fin N, a i x (W1p.gradient w x) * localEnergyRaw1 lam d k α m ζ w v i x) +
        (∫ x in S, ∑ i : Fin N, a i x (W1p.gradient w x) * localEnergyRaw2 m ζ η i x) := by
    have hae : (fun x ↦ ∑ i : Fin N, a i x (W1p.gradient w x) * partialDeriv i φ x) =ᵐ[
        (volume : Measure E).restrict (B₁ : Set E)]
        fun x ↦ (∑ i : Fin N, a i x (W1p.gradient w x) * term1 i x) +
          (∑ i : Fin N, a i x (W1p.gradient w x) * term2 i x) := by
      filter_upwards [ae_all_iff.2 hpd_φ_eq] with x hx
      simp_rw [hx, mul_add, Finset.sum_add_distrib]
    have hsum1 : IntegrableOn (fun x ↦ ∑ i : Fin N, a i x (W1p.gradient w x) * term1 i x)
        (B₁ : Set E) volume := integrable_finsetSum Finset.univ fun i _ ↦ hint_t1 i
    have hsum2 : IntegrableOn (fun x ↦ ∑ i : Fin N, a i x (W1p.gradient w x) * term2 i x)
        (B₁ : Set E) volume := integrable_finsetSum Finset.univ fun i _ ↦ hint_t2 i
    rw [integral_congr_ae hae, integral_add hsum1 hsum2]
    have h1_ind : (fun x ↦ ∑ i : Fin N, a i x (W1p.gradient w x) * term1 i x) =
        S.indicator fun x ↦ ∑ i : Fin N,
          a i x (W1p.gradient w x) * localEnergyRaw1 lam d k α m ζ w v i x := by
      ext x; by_cases hx : x ∈ S <;> simp [term1, hx]
    have h2_ind : (fun x ↦ ∑ i : Fin N, a i x (W1p.gradient w x) * term2 i x) =
        S.indicator fun x ↦ ∑ i : Fin N,
          a i x (W1p.gradient w x) * localEnergyRaw2 m ζ η i x := by
      ext x; by_cases hx : x ∈ S <;> simp [term2, hx]
    rw [h1_ind, h2_ind, setIntegral_indicator hS_meas, setIntegral_indicator hS_meas,
      inter_eq_self_of_subset_right hSB₁]
  have hrhs_B : -∫ x in (B₁ : Set E), f x * W1p.value φ x ≤
      ∫ x in (B : Set E), |f x| * ζ x ^ m := by
    have hint_fφ : IntegrableOn (fun x ↦ f x * W1p.value φ x) (B₁ : Set E) volume :=
      integrableOn_mul_value_of_integrableOn hf hφ_bdd
    have hint_fζ : IntegrableOn (fun x ↦ |f x| * ζ x ^ m) (B : Set E) volume := by
      refine (hf.mono_set hBB₁).abs.mono'
        ((hf.mono_set hBB₁).abs.aestronglyMeasurable.mul
          (hζ_cd.continuous.rpow_const fun _ ↦ Or.inr hm_pos.le).aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hζ_range x).1 _))]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.rpow_le_one (hζ_range x).1 (hζ_range x).2 hm_pos.le)
    have hae_ind : (fun x ↦ f x * W1p.value φ x) =ᵐ[(volume : Measure E).restrict (B₁ : Set E)]
        (B : Set E).indicator fun x ↦ f x * W1p.value φ x := by
      filter_upwards [hφ_val] with x hx
      by_cases hxB : x ∈ (B : Set E)
      · rw [indicator_of_mem hxB]
      · have hψ0 : ψ x = 0 := by simp [ψ, posPow, (hζ_zero_outside x hxB).1]
        rw [indicator_of_notMem hxB, hx, hψ0, zero_mul, mul_zero]
    rw [integral_congr_ae hae_ind, setIntegral_indicator B.isOpen.measurableSet,
      inter_eq_self_of_subset_right hBB₁, ← integral_neg]
    refine integral_mono_ae (hint_fφ.mono_set hBB₁).neg hint_fζ ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBB₁ hφ_val,
      ae_restrict_of_ae_restrict_of_subset hBB₁ hη_Icc] with x hxφ hxη
    have hφ_le : |W1p.value φ x| ≤ ζ x ^ m := by
      rw [hxφ, abs_mul, show ψ x = ζ x ^ m from posPow_of_nonneg hm_pos (hζ_range x).1,
        abs_of_nonneg (Real.rpow_nonneg (hζ_range x).1 _), abs_of_nonneg hxη.1]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (hζ_range x).1 _) hxη.2
    calc -(f x * W1p.value φ x) ≤ |f x * W1p.value φ x| := neg_le_abs _
      _ = |f x| * |W1p.value φ x| := abs_mul _ _
      _ ≤ |f x| * ζ x ^ m := mul_le_mul_of_nonneg_left hφ_le (abs_nonneg _)
  have hint_S1 : IntegrableOn (fun x ↦ ∑ i : Fin N,
      a i x (W1p.gradient w x) * localEnergyRaw1 lam d k α m ζ w v i x) S volume := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    exact ((hint_t1 i).mono_set hSB₁).congr_fun
      (fun x hxS ↦ by simp only [term1, indicator_of_mem hxS]) hS_meas
  have hint_S2 : IntegrableOn (fun x ↦ ∑ i : Fin N,
      a i x (W1p.gradient w x) * localEnergyRaw2 m ζ η i x) S volume := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    exact ((hint_t2 i).mono_set hSB₁).congr_fun
      (fun x hxS ↦ by simp only [term2, indicator_of_mem hxS]) hS_meas
  refine ⟨η, hη_Icc, hint_S1, hint_S2, ?_⟩
  linarith [htest, hlhs_split, hrhs_B]

private lemma localEnergy_rawLhs_le (hN : 1 ≤ N) {a : Fin N → E → E → ℝ} {p : Fin N → ℝ}
    {K₁ K₂ lam m k d r α I_f : ℝ}
    (ha : IsAnisotropicEllipticCoeff (openCube (0 : Fin N → ℝ) 1) a p K₁ K₂)
    {w v η : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1}
    (hw_w1p : MemAnisotropicW1p (openCube (0 : Fin N → ℝ) 1) p w)
    (hw_nonneg : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value w x)
    (hw_le_one : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      W1p.value w x ≤ 1)
    (hv_val : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      W1p.value v x = shiftedInvVal α (W1p.value w x))
    (hη_Icc : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      W1p.value η x ∈ Set.Icc 0 1)
    (hlam : 0 < lam) (hm : pMax hN p ≤ m) (hk : 0 < k) (hd : 0 < d)
    (hr : 0 < r) (hα : 0 < α) (hα1 : α ≤ 1)
    {y : E} (hB_sub : anisotropicBox hN p d y r ≤ openCube (0 : Fin N → ℝ) 1)
    {ζ : E → ℝ} (hζ_cd : ContDiff ℝ 1 ζ) (hζ_range : ∀ x, ζ x ∈ Set.Icc 0 1)
    (hζ_grad : ∀ x (i : Fin N),
      |∇ ζ x i| ≤ 2 ^ (pMax hN p / p i + 1) * d ^ ((pMax hN p - p i) / p i) /
        r ^ (pMax hN p / p i))
    (hint_S1 : IntegrableOn (fun x ↦ ∑ i : Fin N,
        a i x (W1p.gradient w x) * localEnergyRaw1 lam d k α m ζ w v i x)
      ((anisotropicBox hN p d y r : Set E) ∩ {z | k < W1p.value v z}) volume)
    (hint_S2 : IntegrableOn (fun x ↦ ∑ i : Fin N,
        a i x (W1p.gradient w x) * localEnergyRaw2 m ζ η i x)
      ((anisotropicBox hN p d y r : Set E) ∩ {z | k < W1p.value v z}) volume)
    (hsplit : -(∫ x in (anisotropicBox hN p d y r : Set E) ∩ {z | k < W1p.value v z},
        ∑ i : Fin N, a i x (W1p.gradient w x) * localEnergyRaw1 lam d k α m ζ w v i x) ≤
      (∫ x in (anisotropicBox hN p d y r : Set E) ∩ {z | k < W1p.value v z},
        ∑ i : Fin N, a i x (W1p.gradient w x) * localEnergyRaw2 m ζ η i x) + I_f) :
    let S := (anisotropicBox hN p d y r : Set E) ∩ {z | k < W1p.value v z}
    IntegrableOn (localEnergyRawLhs lam K₁ d k α m p ζ w v) S volume ∧
    (1 / 2 : ℝ) * (∫ x in S, localEnergyRawLhs lam K₁ d k α m p ζ w v x) ≤
      (∫ x in S, localEnergyRawRhs hN p K₁ K₂ lam m k d r ζ v x) + I_f := by
  have hp := ha.exponents
  have hpmax2 : 2 ≤ pMax hN p := two_le_pMax hp.two_le_dim hp
  have hm1 : 1 < m := by linarith
  have hm_pos : 0 < m := zero_lt_one.trans hm1
  let B₁ : Opens E := openCube (0 : Fin N → ℝ) 1
  let B : Opens E := anisotropicBox hN p d y r
  let S : Set E := (B : Set E) ∩ {z | k < W1p.value v z}
  have hS_meas : MeasurableSet S := B.isOpen.measurableSet.inter
    ((Lp.stronglyMeasurable (W1p.value v)).measurable measurableSet_Ioi)
  have hBB₁ : (B : Set E) ⊆ (B₁ : Set E) := SetLike.coe_subset_coe.2 hB_sub
  have hSB₁ : S ⊆ (B₁ : Set E) := inter_subset_left.trans hBB₁
  have hgradSum_int : IntegrableOn (localEnergyGradSum w p) (B₁ : Set E) volume := by
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hpj_pos : 0 < p j := hp.pos j
    have h := (integrable_norm_rpow_iff (hw_w1p.memLp_partialDeriv j).aestronglyMeasurable
      (ENNReal.ofReal_pos.2 hpj_pos).ne' ENNReal.ofReal_ne_top).2 (hw_w1p.memLp_partialDeriv j)
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hpj_pos.le, Real.norm_eq_abs] using h
  have hrawLhs_int : IntegrableOn (localEnergyRawLhs lam K₁ d k α m p ζ w v) S volume := by
    have hmeas_w : Measurable (W1p.value w : E → ℝ) := (Lp.stronglyMeasurable _).measurable
    have hmeas_v : Measurable (W1p.value v : E → ℝ) := (Lp.stronglyMeasurable _).measurable
    have hmeas_pre : Measurable fun x ↦ (lam * K₁ / d) *
        (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) *
          ζ x ^ m * (W1p.value w x + α) ^ (-2 : ℝ) :=
      ((measurable_const.mul ((measurable_const.add
        ((hmeas_v.sub measurable_const).div_const d)).pow_const _)).mul
          (hζ_cd.continuous.measurable.pow_const m)).mul
            ((hmeas_w.add measurable_const).pow_const _)
    refine ((hgradSum_int.mono_set hSB₁).const_mul ((lam * K₁ / d) * α ^ (-2 : ℝ))).mono'
      (hmeas_pre.aestronglyMeasurable.mul (hgradSum_int.mono_set hSB₁).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSB₁ hw_nonneg, ae_restrict_mem hS_meas]
      with x hwx hxS
    have hD1 : 1 ≤ 1 + (W1p.value v x - k) / d :=
      le_add_of_nonneg_right (div_nonneg (sub_pos.2 hxS.2).le hd.le)
    have hD_pow : (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hD1 (by linarith)
    have hD_nn : 0 ≤ (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) :=
      Real.rpow_nonneg (by linarith) _
    have hζ_pow : ζ x ^ m ≤ 1 := Real.rpow_le_one (hζ_range x).1 (hζ_range x).2 hm_pos.le
    have hζ_nn : 0 ≤ ζ x ^ m := Real.rpow_nonneg (hζ_range x).1 _
    have hH_pow : (W1p.value w x + α) ^ (-2 : ℝ) ≤ α ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hα (by linarith) (by norm_num)
    have hH_nn : 0 ≤ (W1p.value w x + α) ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hgs_nn : 0 ≤ localEnergyGradSum w p x :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hK₁ : 0 < K₁ := ha.k1_pos
    have hpre_nn : 0 ≤ (lam * K₁ / d) * (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) *
        ζ x ^ m * (W1p.value w x + α) ^ (-2 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hD_nn) hζ_nn) hH_nn
    dsimp only [localEnergyRawLhs]
    rw [Real.norm_of_nonneg (mul_nonneg hpre_nn hgs_nn)]
    refine mul_le_mul_of_nonneg_right ?_ hgs_nn
    calc (lam * K₁ / d) * (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) * ζ x ^ m *
          (W1p.value w x + α) ^ (-2 : ℝ)
        ≤ (lam * K₁ / d) * 1 * 1 * α ^ (-2 : ℝ) := by gcongr
      _ = (lam * K₁ / d) * α ^ (-2 : ℝ) := by ring
  have hrawRhs_int : IntegrableOn (localEnergyRawRhs hN p K₁ K₂ lam m k d r ζ v) S volume := by
    have hmeas_v : Measurable (W1p.value v : E → ℝ) := (Lp.stronglyMeasurable _).measurable
    have hmeas : AEStronglyMeasurable (localEnergyRawRhs hN p K₁ K₂ lam m k d r ζ v)
        ((volume : Measure E).restrict S) :=
      ((measurable_const.mul ((measurable_const.add
        ((hmeas_v.sub measurable_const).div_const d)).pow_const _)).mul
          (hζ_cd.continuous.measurable.pow_const _)).aestronglyMeasurable
    let B_rhs : ℝ := |localEnergyCSum hN p K₁ K₂ lam m| * (d ^ (pMax hN p - 1) / r ^ pMax hN p) *
      (1 + α⁻¹ / d) ^ ((1 + lam) * (pMax hN p - 1))
    have hS_lt_top : volume S < ⊤ :=
      (measure_mono hSB₁).trans_lt (isBounded_openCube (0 : Fin N → ℝ) 1).measure_lt_top
    refine (integrableOn_const (C := B_rhs) hS_lt_top.ne).mono' hmeas ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSB₁ hv_val,
      ae_restrict_of_ae_restrict_of_subset hSB₁ hw_nonneg, ae_restrict_mem hS_meas]
      with x hvv hwx hxS
    have hv_le : W1p.value v x ≤ α⁻¹ := hvv ▸ shiftedInvVal_le hα hwx
    have hD_le : 1 + (W1p.value v x - k) / d ≤ 1 + α⁻¹ / d := by gcongr; linarith
    have hD_nn : 0 ≤ 1 + (W1p.value v x - k) / d := by
      linarith [div_nonneg (sub_pos.2 hxS.2).le hd.le]
    have hD_pow : (1 + (W1p.value v x - k) / d) ^ ((1 + lam) * (pMax hN p - 1)) ≤
        (1 + α⁻¹ / d) ^ ((1 + lam) * (pMax hN p - 1)) :=
      Real.rpow_le_rpow hD_nn hD_le (by nlinarith)
    have hζ_pow : ζ x ^ (m - pMax hN p) ≤ 1 :=
      Real.rpow_le_one (hζ_range x).1 (hζ_range x).2 (sub_nonneg.2 hm)
    have hζ_nn : 0 ≤ ζ x ^ (m - pMax hN p) := Real.rpow_nonneg (hζ_range x).1 _
    have hD_pow_nn : 0 ≤ (1 + (W1p.value v x - k) / d) ^ ((1 + lam) * (pMax hN p - 1)) :=
      Real.rpow_nonneg hD_nn _
    rw [Real.norm_eq_abs]; dsimp only [localEnergyRawRhs]
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_pos (div_pos (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos hr _)),
      abs_of_nonneg hD_pow_nn, abs_of_nonneg hζ_nn]
    calc |localEnergyCSum hN p K₁ K₂ lam m| * (d ^ (pMax hN p - 1) / r ^ pMax hN p) *
          (1 + (W1p.value v x - k) / d) ^ ((1 + lam) * (pMax hN p - 1)) * ζ x ^ (m - pMax hN p)
        ≤ |localEnergyCSum hN p K₁ K₂ lam m| * (d ^ (pMax hN p - 1) / r ^ pMax hN p) *
            (1 + α⁻¹ / d) ^ ((1 + lam) * (pMax hN p - 1)) * 1 := by gcongr
      _ = B_rhs := by ring
  have hcoerc_S : ∫ x in S, localEnergyRawLhs lam K₁ d k α m p ζ w v x ≤
      -∫ x in S, ∑ i : Fin N, a i x (W1p.gradient w x) * localEnergyRaw1 lam d k α m ζ w v i x := by
    rw [← integral_neg]
    refine integral_mono_ae hrawLhs_int hint_S1.neg ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSB₁
      (ae_all_iff.2 fun i ↦ partialDeriv_ae i w),
      ae_restrict_of_ae_restrict_of_subset hSB₁ hw_nonneg, ae_restrict_mem hS_meas]
      with x hpd hwx hxS
    have hD_nn : 0 ≤ (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) :=
      Real.rpow_nonneg (by linarith [div_nonneg (sub_pos.2 hxS.2).le hd.le]) _
    have hζ_nn : 0 ≤ ζ x ^ m := Real.rpow_nonneg (hζ_range x).1 _
    have hH_nn : 0 ≤ (W1p.value w x + α) ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hpre_nn : 0 ≤ (lam / d) * (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) *
        ζ x ^ m * (W1p.value w x + α) ^ (-2 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (div_pos hlam hd).le hD_nn) hζ_nn) hH_nn
    have hc : K₁ * localEnergyGradSum w p x ≤
        ∑ i : Fin N, a i x (W1p.gradient w x) * partialDeriv i w x := by
      have h1 := ha.coercive x (hBB₁ hxS.1) (W1p.gradient w x)
      rwa [show ∑ i : Fin N, |W1p.gradient w x i| ^ p i = localEnergyGradSum w p x from
          Finset.sum_congr rfl fun i _ ↦ by rw [← hpd i],
        show ∑ i : Fin N, a i x (W1p.gradient w x) * W1p.gradient w x i =
          ∑ i : Fin N, a i x (W1p.gradient w x) * partialDeriv i w x from
          Finset.sum_congr rfl fun i _ ↦ by rw [← hpd i]] at h1
    have hneg_eq : -(∑ i : Fin N,
          a i x (W1p.gradient w x) * localEnergyRaw1 lam d k α m ζ w v i x) =
        ((lam / d) * (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) *
          ζ x ^ m * (W1p.value w x + α) ^ (-2 : ℝ)) *
          ∑ i : Fin N, a i x (W1p.gradient w x) * partialDeriv i w x := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [localEnergyRaw1]; ring
    rw [hneg_eq]
    calc localEnergyRawLhs lam K₁ d k α m p ζ w v x
        = ((lam / d) * (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) *
            ζ x ^ m * (W1p.value w x + α) ^ (-2 : ℝ)) * (K₁ * localEnergyGradSum w p x) := by
          dsimp only [localEnergyRawLhs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc hpre_nn
  have hyoung_S : ∫ x in S, ∑ i : Fin N,
        a i x (W1p.gradient w x) * localEnergyRaw2 m ζ η i x ≤
      (1 / 2 : ℝ) * (∫ x in S, localEnergyRawLhs lam K₁ d k α m p ζ w v x) +
        ∫ x in S, localEnergyRawRhs hN p K₁ K₂ lam m k d r ζ v x := by
    rw [← integral_const_mul, ← integral_add (hrawLhs_int.const_mul _) hrawRhs_int]
    refine integral_mono_ae hint_S2 ((hrawLhs_int.const_mul _).add hrawRhs_int) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSB₁
      (ae_all_iff.2 fun i ↦ partialDeriv_ae i w),
      ae_restrict_of_ae_restrict_of_subset hSB₁ hw_nonneg,
      ae_restrict_of_ae_restrict_of_subset hSB₁ hw_le_one,
      ae_restrict_of_ae_restrict_of_subset hSB₁ hη_Icc, ae_restrict_mem hS_meas]
      with x hpd hwx0 hwx1 hηx hxS
    have hgs_nn : 0 ≤ localEnergyGradSum w p x :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hK₂ : 0 < K₂ := ha.k2_pos
    have hterm_le : ∑ i : Fin N, a i x (W1p.gradient w x) * localEnergyRaw2 m ζ η i x ≤
        ∑ i : Fin N,
          K₂ * localEnergyGradSum w p x ^ (1 - (p i)⁻¹) * (m * ζ x ^ (m - 1) * |∇ ζ x i|) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hgi : |a i x (W1p.gradient w x)| ≤ K₂ * localEnergyGradSum w p x ^ (1 - (p i)⁻¹) := by
        have h1 := ha.growth x (hBB₁ hxS.1) (W1p.gradient w x) i
        rwa [show ∑ j : Fin N, |W1p.gradient w x j| ^ p j = localEnergyGradSum w p x from
          Finset.sum_congr rfl fun j _ ↦ by rw [← hpd j]] at h1
      have hfac_nn : 0 ≤ m * ζ x ^ (m - 1) * |∇ ζ x i| :=
        mul_nonneg (mul_nonneg hm_pos.le (Real.rpow_nonneg (hζ_range x).1 _)) (abs_nonneg _)
      have hη_abs : |W1p.value η x| ≤ 1 := by rw [abs_of_nonneg hηx.1]; exact hηx.2
      calc a i x (W1p.gradient w x) * localEnergyRaw2 m ζ η i x
          ≤ |a i x (W1p.gradient w x) * localEnergyRaw2 m ζ η i x| := le_abs_self _
        _ = |a i x (W1p.gradient w x)| * (|W1p.value η x| * (m * ζ x ^ (m - 1) * |∇ ζ x i|)) := by
            dsimp only [localEnergyRaw2]
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hm_pos.le,
              abs_of_nonneg (Real.rpow_nonneg (hζ_range x).1 _)]
        _ ≤ (K₂ * localEnergyGradSum w p x ^ (1 - (p i)⁻¹)) *
              (1 * (m * ζ x ^ (m - 1) * |∇ ζ x i|)) :=
            mul_le_mul hgi (mul_le_mul_of_nonneg_right hη_abs hfac_nn)
              (mul_nonneg (abs_nonneg _) hfac_nn) (mul_nonneg hK₂.le (Real.rpow_nonneg hgs_nn _))
        _ = K₂ * localEnergyGradSum w p x ^ (1 - (p i)⁻¹) *
              (m * ζ x ^ (m - 1) * |∇ ζ x i|) := by ring
    exact hterm_le.trans (young_term_bound hN hp ha.k1_pos ha.k2_pos hlam hm hd hr
      (add_pos_of_nonneg_of_pos hwx0 hα) ((add_le_add hwx1 hα1).trans_eq (by norm_num))
      (le_add_of_nonneg_right (div_nonneg (sub_pos.2 hxS.2).le hd.le))
      (hζ_range x).1 (hζ_range x).2 hgs_nn (fun i ↦ hζ_grad x i))
  refine ⟨hrawLhs_int, ?_⟩
  linarith [hcoerc_S, hsplit, hyoung_S]

/-- **Local Energy Estimate (`\label{lem3.1}`, `\label{eq3.7}`).**
For any weak solution `w` on `B₁ = openCube 0 1` with `0 ≤ w ≤ 1` a.e., anisotropic elliptic
structure `(K₁, K₂)`, `0 < λ`, `p_max ≤ m`, `0 < k, d, r`, `0 < θ`, `θ ≤ ω ≤ max 1 (2 M)` (making
`θ ≤ 1` and `r ≤ 1 / 2` in `\label{lem3.1}` unnecessary), box
`B^{(d)}_r(y) ⊆ B₁`, and $C^1_c(B^{(d)}_r(y))$ cutoff `ζ` satisfying `0 ≤ ζ ≤ 1` and the
gradient bound of `\label{lem3.1}`, the truncated inverse `v = ((w + θ / ω)⁻¹ - 4)_+` satisfies
`\label{eq3.7}` with the explicit constant `localEnergyConst hN p K₁ K₂ M lam m`. -/
theorem localEnergyEstimate (hN : 1 ≤ N) {a : Fin N → E → E → ℝ} {p : Fin N → ℝ}
    {K₁ K₂ : ℝ} (ha : IsAnisotropicEllipticCoeff (openCube (0 : Fin N → ℝ) 1) a p K₁ K₂)
    {f : E → ℝ} (hf : IntegrableOn f (openCube (0 : Fin N → ℝ) 1 : Set E) volume)
    {w : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1}
    (hw_sol : IsWeakSolution (openCube (0 : Fin N → ℝ) 1) a p f w)
    (hw_nonneg : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value w x)
    (hw_le_one : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      W1p.value w x ≤ 1)
    {lam m k d r θ ω M : ℝ} (hlam : 0 < lam) (hm : pMax hN p ≤ m) (hk : 0 < k) (hd : 0 < d)
    (hr : 0 < r) (hθ : 0 < θ) (hθω : θ ≤ ω) (hωM : ω ≤ max 1 (2 * M))
    {y : E} (hB_sub : anisotropicBox hN p d y r ≤ openCube (0 : Fin N → ℝ) 1)
    {ζ : E → ℝ} (hζ_cd : ContDiff ℝ 1 ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ (anisotropicBox hN p d y r : Set E))
    (hζ_range : ∀ x, ζ x ∈ Set.Icc 0 1)
    (hζ_grad : ∀ x (i : Fin N),
      |∇ ζ x i| ≤ 2 ^ (pMax hN p / p i + 1) * d ^ ((pMax hN p - p i) / p i) /
        r ^ (pMax hN p / p i)) :
    let v := shiftedInvW1p (div_pos hθ (hθ.trans_le hθω)) hw_nonneg
    let B := (anisotropicBox hN p d y r : Set E)
    (∑ i : Fin N, ∫ x in B ∩ {z | k < W1p.value v z},
      |partialDeriv i v x| ^ p i / (1 + (W1p.value v x - k) / d) ^ (1 + lam) * ζ x ^ m) ≤
      localEnergyConst hN p K₁ K₂ M lam m *
        ((d / r) ^ pMax hN p * θ ^ (-(2 * (pMax hN p - 1))) *
          (∫ x in B ∩ {z | k < W1p.value v z},
            (1 + (W1p.value v x - k) / d) ^ ((1 + lam) * (pMax hN p - 1)) *
              ζ x ^ (m - pMax hN p)) +
          d * θ ^ (-(2 * (pMax hN p - 1))) * ∫ x in B, |f x| * ζ x ^ m) := by
  dsimp only
  have hp := ha.exponents
  have hpmax2 : 2 ≤ pMax hN p := two_le_pMax hp.two_le_dim hp
  have hm1 : 1 < m := by linarith
  have hm_pos : 0 < m := zero_lt_one.trans hm1
  have hω : 0 < ω := hθ.trans_le hθω
  let α : ℝ := θ / ω
  have hα : 0 < α := div_pos hθ hω
  have hα1 : α ≤ 1 := (div_le_one hω).2 hθω
  have hM_max_pos : 0 < max (1 : ℝ) (2 * M) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hθ_M_le_α : θ / max (1 : ℝ) (2 * M) ≤ α := div_le_div_of_nonneg_left hθ.le hω hωM
  have hθ_M_le_1 : θ / max (1 : ℝ) (2 * M) ≤ 1 := hθ_M_le_α.trans hα1
  have hθ_M_pos : 0 < θ / max (1 : ℝ) (2 * M) := div_pos hθ hM_max_pos
  generalize hv_def : shiftedInvW1p (div_pos hθ (hθ.trans_le hθω)) hw_nonneg = v
  have hv_w1p : MemAnisotropicW1p (openCube (0 : Fin N → ℝ) 1) p v :=
    hv_def ▸ memAnisotropicW1p_shiftedInvW1p hα hw_sol.memAnisotropicW1p hw_nonneg
  have hv_val : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      W1p.value v x = shiftedInvVal α (W1p.value w x) :=
    hv_def ▸ value_shiftedInvW1p_ae hα hw_nonneg
  have hv_pd : ∀ i : Fin N, (partialDeriv i v : E → ℝ) =ᵐ[
      (volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)]
      {y | 0 < shiftedInvVal α (W1p.value w y)}.indicator
        (fun y ↦ -(W1p.value w y + α) ^ (-2 : ℝ) * partialDeriv i w y) := fun i ↦
    hv_def ▸ partialDeriv_shiftedInvW1p_ae hα hw_nonneg i
  obtain ⟨η, hη_Icc, hint_S1, hint_S2, hsplit⟩ :=
    localEnergy_test_split hN ha hf hw_sol hw_nonneg hv_w1p hv_val hv_pd
      hlam hm1 hk hd hr hα hB_sub hζ_cd hζ_cpt hζ_supp hζ_range hζ_grad
  obtain ⟨hrawLhs_int, hrawLhs_bound⟩ :=
    localEnergy_rawLhs_le hN ha hw_sol.memAnisotropicW1p hw_nonneg hw_le_one hv_val hη_Icc
      hlam hm hk hd hr hα hα1 hB_sub hζ_cd hζ_range hζ_grad hint_S1 hint_S2 hsplit
  let B₁ : Opens E := openCube (0 : Fin N → ℝ) 1
  let B : Opens E := anisotropicBox hN p d y r
  let S : Set E := (B : Set E) ∩ {z | k < W1p.value v z}
  have hS_meas : MeasurableSet S := B.isOpen.measurableSet.inter
    ((Lp.stronglyMeasurable (W1p.value v)).measurable measurableSet_Ioi)
  have hSB₁ : S ⊆ (B₁ : Set E) := inter_subset_left.trans (SetLike.coe_subset_coe.2 hB_sub)
  let vTerm : Fin N → E → ℝ := fun i x ↦
    |partialDeriv i v x| ^ p i / (1 + (W1p.value v x - k) / d) ^ (1 + lam) * ζ x ^ m
  have hvTerm_int : ∀ i : Fin N, IntegrableOn (vTerm i) S volume := fun i ↦ by
    have hpi_pos : 0 < p i := hp.pos i
    have hv_pow : IntegrableOn (fun x ↦ |partialDeriv i v x| ^ p i) S volume := by
      have h := (integrable_norm_rpow_iff (hv_w1p.memLp_partialDeriv i).aestronglyMeasurable
        (ENNReal.ofReal_pos.2 hpi_pos).ne' ENNReal.ofReal_ne_top).2 (hv_w1p.memLp_partialDeriv i)
      have hB₁ : IntegrableOn (fun x ↦ |partialDeriv i v x| ^ p i) (B₁ : Set E) volume := by
        simpa only [IntegrableOn, ENNReal.toReal_ofReal hpi_pos.le, Real.norm_eq_abs] using h
      exact hB₁.mono_set hSB₁
    have hmeas_v : Measurable (W1p.value v : E → ℝ) := (Lp.stronglyMeasurable _).measurable
    have hmeas_pd : Measurable (partialDeriv i v : E → ℝ) := (Lp.stronglyMeasurable _).measurable
    refine hv_pow.mono' ((((hmeas_pd.norm.pow_const _).div ((measurable_const.add
      ((hmeas_v.sub measurable_const).div_const d)).pow_const _)).mul
        (hζ_cd.continuous.measurable.pow_const m)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hS_meas] with x hxS
    have hD1 : 1 ≤ 1 + (W1p.value v x - k) / d :=
      le_add_of_nonneg_right (div_nonneg (sub_pos.2 hxS.2).le hd.le)
    have hD_ge1 : 1 ≤ (1 + (W1p.value v x - k) / d) ^ (1 + lam) :=
      Real.one_le_rpow hD1 (by linarith)
    have hD_pos : 0 < (1 + (W1p.value v x - k) / d) ^ (1 + lam) := by positivity
    have hζ_le : ζ x ^ m ≤ 1 := Real.rpow_le_one (hζ_range x).1 (hζ_range x).2 hm_pos.le
    have hζ_nn : 0 ≤ ζ x ^ m := Real.rpow_nonneg (hζ_range x).1 _
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hD_pos.le)
        hζ_nn)]
    calc |partialDeriv i v x| ^ p i / (1 + (W1p.value v x - k) / d) ^ (1 + lam) * ζ x ^ m
        ≤ |partialDeriv i v x| ^ p i / 1 * 1 := by gcongr
      _ = |partialDeriv i v x| ^ p i := by ring
  let c_lhs : ℝ := (lam * K₁ / d) * θ ^ (2 * (pMax hN p - 1)) *
    (max (1 : ℝ) (2 * M)) ^ (-(2 * (pMax hN p - 1)))
  have hK₁_pos : 0 < K₁ := ha.k1_pos
  have hc_lhs_pos : 0 < c_lhs := by positivity
  have hrawLhs_ge : c_lhs * ∑ i : Fin N, ∫ x in S, vTerm i x ≤
      ∫ x in S, localEnergyRawLhs lam K₁ d k α m p ζ w v x := by
    rw [← integral_finsetSum _ fun i _ ↦ hvTerm_int i, ← integral_const_mul]
    refine integral_mono_ae ((integrable_finsetSum Finset.univ fun i _ ↦
      hvTerm_int i).const_mul c_lhs) hrawLhs_int ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSB₁ (ae_all_iff.2 hv_pd),
      ae_restrict_of_ae_restrict_of_subset hSB₁ hv_val,
      ae_restrict_of_ae_restrict_of_subset hSB₁ hw_nonneg, ae_restrict_mem hS_meas]
      with x hpdv hvv hwx hxS
    have hH_ge : θ / max (1 : ℝ) (2 * M) ≤ W1p.value w x + α := by linarith
    have h0lt : 0 < shiftedInvVal α (W1p.value w x) := hvv ▸ hk.trans hxS.2
    have hD_pos : 0 < 1 + (W1p.value v x - k) / d := by
      linarith [div_nonneg (sub_pos.2 hxS.2).le hd.le]
    have hD_neg : (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) =
        ((1 + (W1p.value v x - k) / d) ^ (1 + lam))⁻¹ := Real.rpow_neg hD_pos.le _
    have hterm_le : ∀ i : Fin N,
        θ ^ (2 * (pMax hN p - 1)) * (max (1 : ℝ) (2 * M)) ^ (-(2 * (pMax hN p - 1))) *
          (|partialDeriv i v x| ^ p i / (1 + (W1p.value v x - k) / d) ^ (1 + lam) * ζ x ^ m) ≤
          (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) * ζ x ^ m *
            (W1p.value w x + α) ^ (-2 : ℝ) * |partialDeriv i w x| ^ p i := fun i ↦ by
      have hH_pos : 0 < W1p.value w x + α := by linarith
      have hpd_eq : |partialDeriv i v x| ^ p i =
          (W1p.value w x + α) ^ (-2 * p i) * |partialDeriv i w x| ^ p i := by
        rw [hpdv i, indicator_of_mem h0lt, abs_mul, abs_neg,
          abs_of_nonneg (Real.rpow_nonneg hH_pos.le _),
          Real.mul_rpow (Real.rpow_nonneg hH_pos.le _) (abs_nonneg _), ← Real.rpow_mul hH_pos.le]
      have hH_pow_ge : θ ^ (2 * (pMax hN p - 1)) *
          (max (1 : ℝ) (2 * M)) ^ (-(2 * (pMax hN p - 1))) ≤
          (W1p.value w x + α) ^ (2 * (p i - 1)) := by
        calc θ ^ (2 * (pMax hN p - 1)) * (max (1 : ℝ) (2 * M)) ^ (-(2 * (pMax hN p - 1)))
            = (θ / max (1 : ℝ) (2 * M)) ^ (2 * (pMax hN p - 1)) := by
                rw [Real.div_rpow hθ.le hM_max_pos.le, div_eq_mul_inv, Real.rpow_neg hM_max_pos.le]
          _ ≤ (θ / max (1 : ℝ) (2 * M)) ^ (2 * (p i - 1)) :=
              Real.rpow_le_rpow_of_exponent_ge hθ_M_pos hθ_M_le_1
                (by linarith [le_pMax hN hp.monotone i])
          _ ≤ (W1p.value w x + α) ^ (2 * (p i - 1)) :=
              Real.rpow_le_rpow hθ_M_pos.le hH_ge (by linarith [hp.one_lt i])
      have hH_cancel : (W1p.value w x + α) ^ (2 * (p i - 1)) * (W1p.value w x + α) ^ (-2 * p i) =
          (W1p.value w x + α) ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hH_pos]; congr 1; ring
      calc θ ^ (2 * (pMax hN p - 1)) * (max (1 : ℝ) (2 * M)) ^ (-(2 * (pMax hN p - 1))) *
            (|partialDeriv i v x| ^ p i / (1 + (W1p.value v x - k) / d) ^ (1 + lam) * ζ x ^ m)
          ≤ (W1p.value w x + α) ^ (2 * (p i - 1)) *
              (|partialDeriv i v x| ^ p i / (1 + (W1p.value v x - k) / d) ^ (1 + lam) *
                ζ x ^ m) := mul_le_mul_of_nonneg_right hH_pow_ge (mul_nonneg
              (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hD_pos.le _))
              (Real.rpow_nonneg (hζ_range x).1 _))
        _ = (1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) * ζ x ^ m *
              ((W1p.value w x + α) ^ (2 * (p i - 1)) * (W1p.value w x + α) ^ (-2 * p i)) *
              |partialDeriv i w x| ^ p i := by rw [hpd_eq, hD_neg, div_eq_mul_inv]; ring
        _ = _ := by rw [hH_cancel]
    calc c_lhs * ∑ i : Fin N, vTerm i x
        = (lam * K₁ / d) * ∑ i : Fin N,
            (θ ^ (2 * (pMax hN p - 1)) * (max (1 : ℝ) (2 * M)) ^ (-(2 * (pMax hN p - 1))) *
              vTerm i x) := by rw [← Finset.mul_sum]; dsimp only [c_lhs]; ring
      _ ≤ (lam * K₁ / d) * ∑ i : Fin N,
            ((1 + (W1p.value v x - k) / d) ^ (-(1 + lam)) * ζ x ^ m *
              (W1p.value w x + α) ^ (-2 : ℝ) * |partialDeriv i w x| ^ p i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_le i) (by positivity)
      _ = localEnergyRawLhs lam K₁ d k α m p ζ w v x := by
          rw [← Finset.mul_sum]; dsimp only [localEnergyRawLhs, localEnergyGradSum]; ring
  have hc_half_pos : 0 < (1 / 2 : ℝ) * c_lhs := by positivity
  have hdiv : ∑ i : Fin N, ∫ x in S, vTerm i x ≤
      ((∫ x in S, localEnergyRawRhs hN p K₁ K₂ lam m k d r ζ v x) +
        ∫ x in (B : Set E), |f x| * ζ x ^ m) / ((1 / 2 : ℝ) * c_lhs) :=
    (le_div_iff₀' hc_half_pos).2 <|
      calc ((1 / 2 : ℝ) * c_lhs) * ∑ i : Fin N, ∫ x in S, vTerm i x
          = (1 / 2 : ℝ) * (c_lhs * ∑ i : Fin N, ∫ x in S, vTerm i x) := mul_assoc _ _ _
        _ ≤ (1 / 2 : ℝ) * ∫ x in S, localEnergyRawLhs lam K₁ d k α m p ζ w v x :=
            mul_le_mul_of_nonneg_left hrawLhs_ge (by norm_num)
        _ ≤ _ := hrawLhs_bound
  have hinv_c_half : ((1 / 2 : ℝ) * c_lhs)⁻¹ =
      (2 / (lam * K₁)) * (max (1 : ℝ) (2 * M)) ^ (2 * (pMax hN p - 1)) *
        d * θ ^ (-(2 * (pMax hN p - 1))) := by
    refine inv_eq_of_mul_eq_one_right ?_
    have hθ_cancel : θ ^ (2 * (pMax hN p - 1)) * θ ^ (-(2 * (pMax hN p - 1))) = 1 := by
      rw [← Real.rpow_add hθ, add_neg_cancel, Real.rpow_zero]
    have hM_cancel : (max (1 : ℝ) (2 * M)) ^ (-(2 * (pMax hN p - 1))) *
        (max (1 : ℝ) (2 * M)) ^ (2 * (pMax hN p - 1)) = 1 := by
      rw [← Real.rpow_add hM_max_pos, neg_add_cancel, Real.rpow_zero]
    dsimp only [c_lhs]
    calc ((1 / 2 : ℝ) * ((lam * K₁ / d) * θ ^ (2 * (pMax hN p - 1)) *
            (max (1 : ℝ) (2 * M)) ^ (-(2 * (pMax hN p - 1))))) *
          ((2 / (lam * K₁)) * (max (1 : ℝ) (2 * M)) ^ (2 * (pMax hN p - 1)) *
            d * θ ^ (-(2 * (pMax hN p - 1))))
        = (((1 / 2 : ℝ) * 2) * ((lam * K₁ / d) * (d / (lam * K₁)))) *
            (θ ^ (2 * (pMax hN p - 1)) * θ ^ (-(2 * (pMax hN p - 1)))) *
            ((max (1 : ℝ) (2 * M)) ^ (-(2 * (pMax hN p - 1))) *
              (max (1 : ℝ) (2 * M)) ^ (2 * (pMax hN p - 1))) := by ring
      _ = 1 := by
          rw [hθ_cancel, hM_cancel, mul_one, mul_one]; field_simp [hK₁_pos.ne', hlam.ne', hd.ne']
  set I_S : ℝ := ∫ x in S,
    (1 + (W1p.value v x - k) / d) ^ ((1 + lam) * (pMax hN p - 1)) * ζ x ^ (m - pMax hN p)
  set I_f : ℝ := ∫ x in (B : Set E), |f x| * ζ x ^ m
  have hI_S_nn : 0 ≤ I_S := setIntegral_nonneg hS_meas fun x hxS ↦
    mul_nonneg (Real.rpow_nonneg (by linarith [div_nonneg (sub_pos.2 hxS.2).le hd.le]) _)
      (Real.rpow_nonneg (hζ_range x).1 _)
  have hI_f_nn : 0 ≤ I_f :=
    integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hζ_range x).1 _)
  have hrawRhs_eq : ∫ x in S, localEnergyRawRhs hN p K₁ K₂ lam m k d r ζ v x =
      localEnergyCSum hN p K₁ K₂ lam m * (d ^ (pMax hN p - 1) / r ^ pMax hN p) * I_S := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [localEnergyRawRhs]; ring)
  have hC_sum_eq : localEnergyCSum hN p K₁ K₂ lam m = m * K₂ * ∑ i : Fin N,
      ((p i)⁻¹ * ((2 * N * m * K₂ / (lam * K₁)) * 2 ^ (2 * (pMax hN p - 1))) ^ (p i - 1) *
        2 ^ (pMax hN p + p i)) := by
    dsimp only [localEnergyCSum]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hC_sum_nn : 0 ≤ localEnergyCSum hN p K₁ K₂ lam m := Finset.sum_nonneg fun i _ ↦ by
    have hpi : 0 < p i := hp.pos i
    have hK₂ : 0 < K₂ := ha.k2_pos
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm_pos.le hK₂.le) (inv_nonneg.2 hpi.le))
      (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg zero_le_two _)
  have hd_pow_eq : d * (d ^ (pMax hN p - 1) / r ^ pMax hN p) = (d / r) ^ pMax hN p := by
    rw [← mul_div_assoc, Real.div_rpow hd.le hr.le]
    congr 1; conv_lhs => arg 1; rw [← Real.rpow_one d]
    rw [← Real.rpow_add hd]; simp
  have hc_eq : localEnergyConst hN p K₁ K₂ M lam m =
      (2 / (lam * K₁)) * (max (1 : ℝ) (2 * M)) ^ (2 * (pMax hN p - 1)) *
        (1 + localEnergyCSum hN p K₁ K₂ lam m) := by rw [localEnergyConst_def, hC_sum_eq]
  have hpre_nn : 0 ≤ (2 / (lam * K₁)) * (max (1 : ℝ) (2 * M)) ^ (2 * (pMax hN p - 1)) := by
    positivity
  have hS_term_nn : 0 ≤ (d / r) ^ pMax hN p * θ ^ (-(2 * (pMax hN p - 1))) * I_S := by positivity
  have hf_term_nn : 0 ≤ d * θ ^ (-(2 * (pMax hN p - 1))) * I_f := by positivity
  calc ∑ i : Fin N, ∫ x in S, vTerm i x
      ≤ ((∫ x in S, localEnergyRawRhs hN p K₁ K₂ lam m k d r ζ v x) + I_f) /
          ((1 / 2 : ℝ) * c_lhs) := hdiv
    _ = (2 / (lam * K₁)) * (max (1 : ℝ) (2 * M)) ^ (2 * (pMax hN p - 1)) *
          localEnergyCSum hN p K₁ K₂ lam m *
          ((d / r) ^ pMax hN p * θ ^ (-(2 * (pMax hN p - 1))) * I_S) +
        (2 / (lam * K₁)) * (max (1 : ℝ) (2 * M)) ^ (2 * (pMax hN p - 1)) * 1 *
          (d * θ ^ (-(2 * (pMax hN p - 1))) * I_f) := by
        rw [hrawRhs_eq, div_eq_mul_inv, hinv_c_half, ← hd_pow_eq]; ring
    _ ≤ (2 / (lam * K₁)) * (max (1 : ℝ) (2 * M)) ^ (2 * (pMax hN p - 1)) *
          (1 + localEnergyCSum hN p K₁ K₂ lam m) *
          ((d / r) ^ pMax hN p * θ ^ (-(2 * (pMax hN p - 1))) * I_S) +
        (2 / (lam * K₁)) * (max (1 : ℝ) (2 * M)) ^ (2 * (pMax hN p - 1)) *
          (1 + localEnergyCSum hN p K₁ K₂ lam m) *
          (d * θ ^ (-(2 * (pMax hN p - 1))) * I_f) :=
        add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hpre_nn) hS_term_nn)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hC_sum_nn) hpre_nn) hf_term_nn)
    _ = localEnergyConst hN p K₁ K₂ M lam m *
          ((d / r) ^ pMax hN p * θ ^ (-(2 * (pMax hN p - 1))) * I_S +
            d * θ ^ (-(2 * (pMax hN p - 1))) * I_f) := by rw [hc_eq]; ring

end LocalEnergyProof

end Papers.arxiv_2505_03381

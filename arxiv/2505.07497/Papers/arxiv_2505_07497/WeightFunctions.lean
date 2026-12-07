module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "Generalized upper and
   lower Legendre conjugates for weight functions", arXiv:2505.07497 (v2),
   https://arxiv.org/abs/2505.07497, DOI: https://doi.org/10.36045/j.bbms.250615. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Weight Functions and Growth Indices

Formalization of Sections 2.3 and 2.4 of Gerhard Schindl, *Generalized upper and lower Legendre
conjugates for weight functions* (`arXiv:2505.07497v2`).

This module develops abstract weight functions $\omega \colon [0, \infty) \to [0, \infty)$, the
asymptotic order and equivalence relations $\preceq$, $\sim$, $\vartriangleleft$, standard
substitutions and examples ($\omega^\iota$, $\omega^{1/\alpha}$, $\omega^\alpha$,
$\mathrm{id}^{1/\alpha}$, $\log_+$), slow variation, the Braun–Meise–Taylor growth conditions
$(\omega_1)$ and $(\omega_6)$, the dilation properties $(P_{\omega,\gamma})$ and
$(\overline{P}_{\omega,\gamma})$, and the growth indices $\gamma(\omega)$ and
$\overline{\gamma}(\omega)$ taking values in $\mathbb{R}_{\ge 0}^\infty$.

## Main declarations

* `IsWeightFun`, `WeightPreceq`, `WeightEquiv`, `WeightTriangle`: weight functions and their
  asymptotic comparison relations, with real-inequality characterizations
  (`weightPreceq_iff_exists`, `weightPreceq_iff_exists_single`,
  `weightTriangle_iff_forall_pos`) and preorder/asymmetry properties.
* `weightInv`, `weightRpow`, `weightPow`, `idRpow`, `logPlus`, `IsSlowlyVaryingWeight`: weight
  substitutions, standard weight examples, and slow variation.
* `HasPropP`, `HasPropPBar`: Braun–Meise–Taylor dilation properties with `ℝ≥0∞`-valued
  `limsup`/`liminf` guards, real-inequality characterizations (`hasPropP_iff_exists_bound`,
  `hasPropPBar_iff_exists_bound`), monotonicity, openness in `(0, ∞)` (`HasPropP.exists_gt`,
  `HasPropPBar.exists_lt`), `K ^ n` / `A ^ n` iteration, and arbitrary-large-parameter lemmas
  (`hasPropP_eventually_K`, `hasPropPBar_eventually_A`).
* `gammaIndex`, `gammaBarIndex`: growth indices $\gamma(\omega), \overline{\gamma}(\omega) \in
  \mathbb{R}_{\ge 0}^\infty$, ordering (`gammaIndex_le_gammaBarIndex`), congruence under
  `WeightEquiv`, equivalence with `HasOmega1` and `HasOmega6`, exact values on `idRpow`, and
  infinite values for slowly varying weights and `logPlus`.

## Source correspondence

Corresponds to Sections 2.3 and 2.4 of
`GeneralizedLegendreenvelope.tex`:
* Section 2.3 ("Weight functions", `weightfctsection`): Definition `weightfctdef`,
  `bigOrelation`, `smallOrelation`, and weight substitutions.
* Section 2.4 ("The growth indices", `growthindexsect`): `newindex1`–`newindex4`,
  Remarks `om1om6indexrem` and `Gevreyweightrem`, and Lemma `bigKremark` with its
  power-iteration remarks.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal Asymptotics

namespace Papers.arxiv_2505_07497

/-! ### Weight functions and asymptotic relations (Section 2.3) -/

/-- A function `ω : ℝ≥0 → ℝ≥0` is a weight function if it is nondecreasing and diverges to `+∞` as
`t → +∞`. -/
def IsWeightFun (ω : ℝ≥0 → ℝ≥0) : Prop :=
  Monotone ω ∧ Tendsto ω atTop atTop

lemma isWeightFun_def (ω : ℝ≥0 → ℝ≥0) :
    IsWeightFun ω = (Monotone ω ∧ Tendsto ω atTop atTop) := rfl

@[simp, grind =] lemma isWeightFun_iff (ω : ℝ≥0 → ℝ≥0) :
    IsWeightFun ω ↔ Monotone ω ∧ Tendsto ω atTop atTop := Iff.rfl

lemma IsWeightFun.monotone {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) : Monotone ω := hω.1
lemma IsWeightFun.tendsto_atTop {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) : Tendsto ω atTop atTop := hω.2
lemma IsWeightFun.eventually_pos {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) :
    ∀ᶠ t in atTop, 0 < ω t := hω.tendsto_atTop.eventually_gt_atTop 0

lemma IsWeightFun.tendsto_coe_real_atTop {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) :
    Tendsto (fun t : ℝ≥0 ↦ (ω t : ℝ)) atTop atTop :=
  Filter.tendsto_atTop.2 fun b ↦
    (hω.tendsto_atTop.eventually_ge_atTop b.toNNReal).mono fun _ ht ↦
      Real.toNNReal_le_iff_le_coe.1 ht

/-- The asymptotic preorder `σ ≼ τ`, defined by `τ(t) = O(σ(t))` as `t → +∞`. -/
def WeightPreceq (σ τ : ℝ≥0 → ℝ≥0) : Prop :=
  (fun t ↦ (τ t : ℝ)) =O[atTop] (fun t ↦ (σ t : ℝ))

lemma weightPreceq_def (σ τ : ℝ≥0 → ℝ≥0) :
    WeightPreceq σ τ = ((fun t ↦ (τ t : ℝ)) =O[atTop] (fun t ↦ (σ t : ℝ))) := rfl

@[simp, grind =] lemma weightPreceq_iff (σ τ : ℝ≥0 → ℝ≥0) :
    WeightPreceq σ τ ↔ (fun t ↦ (τ t : ℝ)) =O[atTop] (fun t ↦ (σ t : ℝ)) := Iff.rfl

lemma WeightPreceq.refl (ω : ℝ≥0 → ℝ≥0) : WeightPreceq ω ω := Asymptotics.isBigO_refl _ _

lemma WeightPreceq.trans {σ τ ρ : ℝ≥0 → ℝ≥0}
    (h₁ : WeightPreceq σ τ) (h₂ : WeightPreceq τ ρ) : WeightPreceq σ ρ :=
  Asymptotics.IsBigO.trans h₂ h₁

lemma weightPreceq_iff_exists {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) :
    WeightPreceq σ τ ↔
      ∃ C ≥ (1 : ℝ), ∃ D ≥ (1 : ℝ), ∀ t : ℝ≥0, (τ t : ℝ) ≤ C * (σ t : ℝ) + D := by
  constructor
  · intro h
    obtain ⟨c, _, hc⟩ := Asymptotics.isBigO_iff'.1 h
    obtain ⟨T, hT⟩ := eventually_atTop.1 hc
    refine ⟨max c 1, le_max_right _ _, max (τ T : ℝ) 1, le_max_right _ _, fun t ↦ ?_⟩
    rcases le_total t T with ht | ht
    · calc (τ t : ℝ) ≤ (τ T : ℝ) := NNReal.coe_le_coe.2 (hτ.monotone ht)
        _ ≤ max (τ T : ℝ) 1 := le_max_left _ _
        _ ≤ max c 1 * (σ t : ℝ) + max (τ T : ℝ) 1 :=
            le_add_of_nonneg_left (mul_nonneg (by positivity) (NNReal.coe_nonneg _))
    · have hct := hT t ht
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg (τ t)),
        Real.norm_of_nonneg (NNReal.coe_nonneg (σ t))] at hct
      calc (τ t : ℝ) ≤ c * (σ t : ℝ) := hct
        _ ≤ max c 1 * (σ t : ℝ) := by gcongr; exact le_max_left _ _
        _ ≤ max c 1 * (σ t : ℝ) + max (τ T : ℝ) 1 := le_add_of_nonneg_right (by positivity)
  · rintro ⟨C, hC, D, hD, h⟩
    refine Asymptotics.IsBigO.of_bound (C + 1) ?_
    filter_upwards [hσ.tendsto_coe_real_atTop.eventually_ge_atTop D] with t ht
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg (τ t)),
      Real.norm_of_nonneg (NNReal.coe_nonneg (σ t))]
    linarith [h t]

lemma weightPreceq_iff_exists_single {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) :
    WeightPreceq σ τ ↔ ∃ C ≥ (1 : ℝ), ∀ t : ℝ≥0, (τ t : ℝ) ≤ C * (σ t : ℝ) + C := by
  rw [weightPreceq_iff_exists hσ hτ]
  constructor
  · rintro ⟨C, hC, D, hD, h⟩
    refine ⟨max C D, le_trans hC (le_max_left _ _), fun t ↦ ?_⟩
    calc (τ t : ℝ) ≤ C * (σ t : ℝ) + D := h t
      _ ≤ max C D * (σ t : ℝ) + max C D := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
  · rintro ⟨C, hC, h⟩; exact ⟨C, hC, C, hC, h⟩

/-- Equivalence of weight functions `σ ∼ τ`, meaning `σ ≼ τ` and `τ ≼ σ`. -/
def WeightEquiv (σ τ : ℝ≥0 → ℝ≥0) : Prop := WeightPreceq σ τ ∧ WeightPreceq τ σ

lemma weightEquiv_def (σ τ : ℝ≥0 → ℝ≥0) :
    WeightEquiv σ τ = (WeightPreceq σ τ ∧ WeightPreceq τ σ) := rfl

@[simp, grind =] lemma weightEquiv_iff (σ τ : ℝ≥0 → ℝ≥0) :
    WeightEquiv σ τ ↔ WeightPreceq σ τ ∧ WeightPreceq τ σ := Iff.rfl

lemma WeightEquiv.refl (ω : ℝ≥0 → ℝ≥0) : WeightEquiv ω ω :=
  ⟨WeightPreceq.refl ω, WeightPreceq.refl ω⟩

lemma WeightEquiv.symm {σ τ : ℝ≥0 → ℝ≥0} (h : WeightEquiv σ τ) : WeightEquiv τ σ := ⟨h.2, h.1⟩

lemma WeightEquiv.trans {σ τ ρ : ℝ≥0 → ℝ≥0}
    (h₁ : WeightEquiv σ τ) (h₂ : WeightEquiv τ ρ) : WeightEquiv σ ρ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Strict asymptotic dominance `σ ◁ τ`, defined by `τ(t) = o(σ(t))` as `t → +∞`. -/
def WeightTriangle (σ τ : ℝ≥0 → ℝ≥0) : Prop :=
  (fun t ↦ (τ t : ℝ)) =o[atTop] (fun t ↦ (σ t : ℝ))

lemma weightTriangle_def (σ τ : ℝ≥0 → ℝ≥0) :
    WeightTriangle σ τ = ((fun t ↦ (τ t : ℝ)) =o[atTop] (fun t ↦ (σ t : ℝ))) := rfl

@[simp, grind =] lemma weightTriangle_iff (σ τ : ℝ≥0 → ℝ≥0) :
    WeightTriangle σ τ ↔ (fun t ↦ (τ t : ℝ)) =o[atTop] (fun t ↦ (σ t : ℝ)) := Iff.rfl

lemma weightTriangle_iff_forall_pos {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) :
    WeightTriangle σ τ ↔
      ∀ c > (0 : ℝ), ∃ D ≥ (1 : ℝ), ∀ t : ℝ≥0, (τ t : ℝ) ≤ c * (σ t : ℝ) + D := by
  constructor
  · intro h c hc
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h.bound hc)
    refine ⟨max (τ T : ℝ) 1, le_max_right _ _, fun t ↦ ?_⟩
    rcases le_total t T with ht | ht
    · calc (τ t : ℝ) ≤ (τ T : ℝ) := NNReal.coe_le_coe.2 (hτ.monotone ht)
        _ ≤ max (τ T : ℝ) 1 := le_max_left _ _
        _ ≤ c * (σ t : ℝ) + max (τ T : ℝ) 1 :=
            le_add_of_nonneg_left (mul_nonneg hc.le (NNReal.coe_nonneg _))
    · have hct := hT t ht
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg (τ t)),
        Real.norm_of_nonneg (NNReal.coe_nonneg (σ t))] at hct
      exact hct.trans (le_add_of_nonneg_right (by positivity))
  · intro h
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    obtain ⟨D, _, hD⟩ := h (c / 2) (half_pos hc)
    filter_upwards [hσ.tendsto_coe_real_atTop.eventually_ge_atTop (2 * D / c)] with t ht
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg (τ t)),
      Real.norm_of_nonneg (NNReal.coe_nonneg (σ t))]
    have hDle : D ≤ c / 2 * (σ t : ℝ) := by
      have h1 : 2 * D ≤ (σ t : ℝ) * c := (div_le_iff₀ hc).1 ht
      linarith
    linarith [hD t]

lemma WeightTriangle.weightPreceq {σ τ : ℝ≥0 → ℝ≥0} (h : WeightTriangle σ τ) :
    WeightPreceq σ τ := Asymptotics.IsLittleO.isBigO h

lemma not_weightTriangle_self {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) :
    ¬ WeightTriangle σ σ := by
  intro h
  obtain ⟨t, ht1, ht2⟩ := ((h.bound (by norm_num : (0 : ℝ) < 1 / 2)).and hσ.eventually_pos).exists
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg (σ t))] at ht1
  have hpos : (0 : ℝ) < (σ t : ℝ) := NNReal.coe_pos.2 ht2
  linarith

lemma WeightTriangle.not_weightPreceq {σ τ : ℝ≥0 → ℝ≥0}
    (h : WeightTriangle σ τ) (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) :
    ¬ WeightPreceq τ σ := by
  intro hle
  obtain ⟨C, hC, hCbound⟩ := (weightPreceq_iff_exists_single hτ hσ).1 hle
  obtain ⟨D, _, hDbound⟩ := (weightTriangle_iff_forall_pos hσ hτ).1 h (1 / (2 * C)) (by positivity)
  have hC0 : C ≠ 0 := (zero_lt_one.trans_le hC).ne'
  have hbound : ∀ t : ℝ≥0, (σ t : ℝ) ≤ (1 / 2) * (σ t : ℝ) + (C * D + C) := fun t ↦ by
    calc (σ t : ℝ) ≤ C * (τ t : ℝ) + C := hCbound t
      _ ≤ C * ((1 / (2 * C)) * (σ t : ℝ) + D) + C := by gcongr; exact hDbound t
      _ = (1 / 2) * (σ t : ℝ) + (C * D + C) := by field_simp [hC0]; ring
  obtain ⟨t, ht⟩ := (hσ.tendsto_coe_real_atTop.eventually_gt_atTop (2 * (C * D + C))).exists
  linarith [hbound t]

lemma WeightTriangle.not_symm {σ τ : ℝ≥0 → ℝ≥0}
    (h : WeightTriangle σ τ) (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) :
    ¬ WeightTriangle τ σ := fun h' ↦ h.not_weightPreceq hσ hτ h'.weightPreceq

lemma WeightPreceq.not_weightTriangle {σ τ : ℝ≥0 → ℝ≥0}
    (h : WeightPreceq σ τ) (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) :
    ¬ WeightTriangle τ σ := fun h' ↦ h'.not_weightPreceq hτ hσ h

/-! ### Weight substitutions and standard examples -/

/-- Inversion of the variable `ω^ι(t) = ω(t⁻¹)`. -/
noncomputable def weightInv (ω : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : ℝ≥0 := ω t⁻¹

lemma weightInv_def (ω : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : weightInv ω t = ω t⁻¹ := rfl
@[simp, grind =] lemma weightInv_apply (ω : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : weightInv ω t = ω t⁻¹ := rfl

/-- Power-root substitution `ω^{1/α}(t) = ω(t^{1/α})`. -/
noncomputable def weightRpow (ω : ℝ≥0 → ℝ≥0) (α : ℝ) (t : ℝ≥0) : ℝ≥0 := ω (t ^ (1 / α))

lemma weightRpow_def (ω : ℝ≥0 → ℝ≥0) (α : ℝ) (t : ℝ≥0) :
    weightRpow ω α t = ω (t ^ (1 / α)) := rfl

@[simp, grind =] lemma weightRpow_apply (ω : ℝ≥0 → ℝ≥0) (α : ℝ) (t : ℝ≥0) :
    weightRpow ω α t = ω (t ^ (1 / α)) := rfl

/-- Power substitution `ω^α(t) = ω(t^α)`. -/
noncomputable def weightPow (ω : ℝ≥0 → ℝ≥0) (α : ℝ) (t : ℝ≥0) : ℝ≥0 := ω (t ^ α)

lemma weightPow_def (ω : ℝ≥0 → ℝ≥0) (α : ℝ) (t : ℝ≥0) : weightPow ω α t = ω (t ^ α) := rfl
@[simp, grind =] lemma weightPow_apply (ω : ℝ≥0 → ℝ≥0) (α : ℝ) (t : ℝ≥0) :
    weightPow ω α t = ω (t ^ α) := rfl

lemma weightPow_eq_weightRpow_inv (ω : ℝ≥0 → ℝ≥0) (α : ℝ) :
    weightPow ω α = weightRpow ω (1 / α) := by funext t; simp [weightPow, weightRpow]

lemma IsWeightFun.weightRpow {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) {α : ℝ} (hα : 0 < α) :
    IsWeightFun (weightRpow ω α) :=
  ⟨fun _ _ ht ↦ hω.monotone (NNReal.rpow_le_rpow ht (one_div_nonneg.2 hα.le)),
   hω.tendsto_atTop.comp (NNReal.tendsto_rpow_atTop (one_div_pos.2 hα))⟩

lemma IsWeightFun.weightPow {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) {α : ℝ} (hα : 0 < α) :
    IsWeightFun (weightPow ω α) := by
  rw [weightPow_eq_weightRpow_inv]; exact hω.weightRpow (one_div_pos.2 hα)

lemma weightRpow_weightInv (ω : ℝ≥0 → ℝ≥0) (α : ℝ) (t : ℝ≥0) :
    weightRpow (weightInv ω) α t = weightInv (weightRpow ω α) t := by
  simp only [weightRpow_apply, weightInv_apply, NNReal.inv_rpow]

lemma weightRpow_weightInv_eq {ω : ℝ≥0 → ℝ≥0} {α : ℝ} (_hα : 0 < α) :
    ∀ t : ℝ≥0, 0 < t → weightRpow (weightInv ω) α t = weightInv (weightRpow ω α) t :=
  fun t _ ↦ weightRpow_weightInv ω α t

/-- Standard Gevrey-type power weight `t ↦ t^{1/α}`. -/
noncomputable def idRpow (α : ℝ) (t : ℝ≥0) : ℝ≥0 := t ^ (1 / α)

lemma idRpow_def (α : ℝ) (t : ℝ≥0) : idRpow α t = t ^ (1 / α) := rfl
@[simp, grind =] lemma idRpow_apply (α : ℝ) (t : ℝ≥0) : idRpow α t = t ^ (1 / α) := rfl

lemma isWeightFun_idRpow {α : ℝ} (hα : 0 < α) : IsWeightFun (idRpow α) :=
  ⟨fun _ _ ht ↦ NNReal.rpow_le_rpow ht (one_div_nonneg.2 hα.le),
   NNReal.tendsto_rpow_atTop (one_div_pos.2 hα)⟩

lemma idRpow_zero {α : ℝ} (hα : 0 < α) : idRpow α 0 = 0 := by
  rw [idRpow_apply, NNReal.zero_rpow (one_div_pos.2 hα).ne']

@[simp] lemma idRpow_one : idRpow 1 = id := by funext t; simp [idRpow]

/-- Positive logarithm weight `log_+(t) = max 0 (log t)`. -/
noncomputable def logPlus (t : ℝ≥0) : ℝ≥0 := Real.toNNReal (Real.log (t : ℝ))

lemma logPlus_def (t : ℝ≥0) : logPlus t = Real.toNNReal (Real.log (t : ℝ)) := rfl
@[simp, grind =] lemma logPlus_apply (t : ℝ≥0) :
    logPlus t = Real.toNNReal (Real.log (t : ℝ)) := rfl

lemma logPlus_zero : logPlus 0 = 0 := by simp [logPlus]

lemma logPlus_eq_zero_of_le_one {t : ℝ≥0} (ht : t ≤ 1) : logPlus t = 0 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact logPlus_zero
  · rw [logPlus_apply, Real.toNNReal_of_nonpos]
    exact Real.log_nonpos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)).le (NNReal.coe_le_coe.2 ht)

lemma coe_logPlus_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) : (logPlus t : ℝ) = Real.log (t : ℝ) := by
  rw [logPlus_apply, Real.coe_toNNReal]
  exact Real.log_nonneg (NNReal.coe_le_coe.2 ht)

lemma isWeightFun_logPlus : IsWeightFun logPlus := by
  refine ⟨fun t₁ t₂ ht ↦ ?_, ?_⟩
  · rcases eq_or_ne t₁ 0 with rfl | ht₁
    · simp
    · exact Real.toNNReal_le_toNNReal (Real.log_le_log
        (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht₁)) (NNReal.coe_le_coe.2 ht))
  · exact Real.tendsto_toNNReal_atTop_iff.2 <|
      Real.tendsto_log_atTop.comp <| tendsto_atTop.2 fun b ↦
        (eventually_ge_atTop b.toNNReal).mono fun _ h ↦ Real.toNNReal_le_iff_le_coe.1 h

/-- Slow variation of a weight function: `ω(tu) / ω(u) → 1` as `u → +∞` for every `t > 0`. -/
def IsSlowlyVaryingWeight (ω : ℝ≥0 → ℝ≥0) : Prop :=
  ∀ t : ℝ≥0, 0 < t → Tendsto (fun u : ℝ≥0 ↦ (ω (t * u) : ℝ) / (ω u : ℝ)) atTop (𝓝 1)

lemma isSlowlyVaryingWeight_def (ω : ℝ≥0 → ℝ≥0) :
    IsSlowlyVaryingWeight ω =
      (∀ t : ℝ≥0, 0 < t → Tendsto (fun u : ℝ≥0 ↦ (ω (t * u) : ℝ) / (ω u : ℝ)) atTop (𝓝 1)) :=
  rfl

@[simp, grind =]
lemma isSlowlyVaryingWeight_iff (ω : ℝ≥0 → ℝ≥0) :
    IsSlowlyVaryingWeight ω ↔
      ∀ t : ℝ≥0, 0 < t → Tendsto (fun u : ℝ≥0 ↦ (ω (t * u) : ℝ) / (ω u : ℝ)) atTop (𝓝 1) :=
  Iff.rfl

lemma isSlowlyVaryingWeight_logPlus : IsSlowlyVaryingWeight logPlus := by
  intro t ht
  have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 ht
  have hlog : Tendsto (fun u : ℝ≥0 ↦ Real.log (u : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp <| tendsto_atTop.2 fun b ↦
      (eventually_ge_atTop b.toNNReal).mono fun _ h ↦ Real.toNNReal_le_iff_le_coe.1 h
  have hlim : Tendsto (fun u : ℝ≥0 ↦ Real.log (t : ℝ) / Real.log (u : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop hlog).add tendsto_const_nhds
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ≥0), eventually_ge_atTop t⁻¹] with u hu1 huinv
  have htu : 1 ≤ t * u := by
    calc (1 : ℝ≥0) = t * t⁻¹ := (mul_inv_cancel₀ ht.ne').symm
      _ ≤ t * u := mul_le_mul_right huinv t
  have hu_pos : (0 : ℝ) < (u : ℝ) := NNReal.coe_pos.2 (zero_lt_one.trans hu1)
  have hlog_ne : Real.log (u : ℝ) ≠ 0 := (Real.log_pos (NNReal.coe_lt_coe.2 hu1)).ne'
  rw [coe_logPlus_of_one_le htu, coe_logPlus_of_one_le hu1.le, NNReal.coe_mul,
    Real.log_mul htR.ne' hu_pos.ne']
  field_simp

/-! ### Growth indices and Braun–Meise–Taylor conditions (Section 2.4) -/

/-- Dilation property `(P_{ω,γ})`: there exists `K > 1` such that
`limsup_{t → ∞} ω(K^γ t) / ω(t) < K`, formulated in `ℝ≥0∞` to guard against unbounded ratios. -/
def HasPropP (ω : ℝ≥0 → ℝ≥0) (γ : ℝ) : Prop :=
  ∃ K : ℝ, 1 < K ∧
    Filter.limsup
      (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (K ^ γ) * t) : ℝ) / (ω t : ℝ)))
      atTop < ENNReal.ofReal K

lemma hasPropP_def (ω : ℝ≥0 → ℝ≥0) (γ : ℝ) :
    HasPropP ω γ =
      (∃ K : ℝ, 1 < K ∧
        Filter.limsup
          (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (K ^ γ) * t) : ℝ) / (ω t : ℝ)))
          atTop < ENNReal.ofReal K) :=
  rfl

@[simp, grind =]
lemma hasPropP_iff (ω : ℝ≥0 → ℝ≥0) (γ : ℝ) :
    HasPropP ω γ ↔
      ∃ K : ℝ, 1 < K ∧
        Filter.limsup
          (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (K ^ γ) * t) : ℝ) / (ω t : ℝ)))
          atTop < ENNReal.ofReal K :=
  Iff.rfl

/-- Dilation property `(\overline{P}_{ω,γ})`: there exists `A > 1` such that
`A < liminf_{t → ∞} ω(A^γ t) / ω(t)`, formulated in `ℝ≥0∞`. -/
def HasPropPBar (ω : ℝ≥0 → ℝ≥0) (γ : ℝ) : Prop :=
  ∃ A : ℝ, 1 < A ∧
    ENNReal.ofReal A <
      Filter.liminf
        (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (A ^ γ) * t) : ℝ) / (ω t : ℝ)))
        atTop

lemma hasPropPBar_def (ω : ℝ≥0 → ℝ≥0) (γ : ℝ) :
    HasPropPBar ω γ =
      (∃ A : ℝ, 1 < A ∧
        ENNReal.ofReal A <
          Filter.liminf
            (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (A ^ γ) * t) : ℝ) / (ω t : ℝ)))
            atTop) :=
  rfl

@[simp, grind =]
lemma hasPropPBar_iff (ω : ℝ≥0 → ℝ≥0) (γ : ℝ) :
    HasPropPBar ω γ ↔
      ∃ A : ℝ, 1 < A ∧
        ENNReal.ofReal A <
          Filter.liminf
            (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (A ^ γ) * t) : ℝ) / (ω t : ℝ)))
            atTop :=
  Iff.rfl

private lemma rpow_natCast_comm {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (x : ℝ) :
    (a ^ x) ^ n = (a ^ n) ^ x := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast a n, ← Real.rpow_mul ha,
    ← Real.rpow_mul ha, mul_comm]

private lemma toNNReal_rpow_natCast {K : ℝ} (hK : 0 < K) (n : ℕ) (γ : ℝ) :
    Real.toNNReal ((K ^ n) ^ γ) = (Real.toNNReal (K ^ γ)) ^ n := by
  apply NNReal.coe_injective
  rw [NNReal.coe_pow, Real.coe_toNNReal _ (Real.rpow_nonneg (pow_nonneg hK.le n) γ),
    Real.coe_toNNReal _ (Real.rpow_nonneg hK.le γ), ← rpow_natCast_comm hK.le n γ]

private lemma pow_floor_log_bounds {K₁ K : ℝ} (hK₁ : 1 < K₁) (hK : K₁ ≤ K) :
    let m := ⌊Real.log K / Real.log K₁⌋₊
    K₁ ^ m ≤ K ∧ K < K₁ ^ (m + 1) := by
  intro m
  have hK₁0 : 0 < K₁ := zero_lt_one.trans hK₁
  have hK0 : 0 < K := hK₁0.trans_le hK
  have hlogK₁ : 0 < Real.log K₁ := Real.log_pos hK₁
  have hnonneg : 0 ≤ Real.log K / Real.log K₁ :=
    div_nonneg (Real.log_nonneg (hK₁.le.trans hK)) hlogK₁.le
  have hm_le : (m : ℝ) * Real.log K₁ ≤ Real.log K :=
    (le_div_iff₀ hlogK₁).1 (Nat.floor_le hnonneg)
  have hlt_n : Real.log K < ((m + 1 : ℕ) : ℝ) * Real.log K₁ := by
    have hlt := Nat.lt_floor_add_one (Real.log K / Real.log K₁)
    rw [← Nat.cast_add_one] at hlt
    exact (div_lt_iff₀ hlogK₁).1 hlt
  refine ⟨?_, ?_⟩
  · rw [← Real.exp_log hK0, ← Real.rpow_natCast K₁ m, Real.rpow_def_of_pos hK₁0, mul_comm]
    exact Real.exp_le_exp.2 hm_le
  · rw [← Real.exp_log hK0, ← Real.rpow_natCast K₁ (m + 1), Real.rpow_def_of_pos hK₁0, mul_comm]
    exact Real.exp_lt_exp.2 hlt_n

private lemma limsup_ratio_lt_iff_bound {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω)
    {K : ℝ} (hK : 1 < K) (γ : ℝ) :
    Filter.limsup
      (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (K ^ γ) * t) : ℝ) / (ω t : ℝ)))
      atTop < ENNReal.ofReal K ↔
      ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ H ≥ (1 : ℝ),
        ∀ t : ℝ≥0, (ω (Real.toNNReal (K ^ γ) * t) : ℝ) ≤ K ^ (1 - ε) * (ω t : ℝ) + H := by
  have hK0 : 0 < K := zero_lt_one.trans hK
  have hlogK : 0 < Real.log K := Real.log_pos hK
  constructor
  · intro hlim
    set L := Filter.limsup
      (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (K ^ γ) * t) : ℝ) / (ω t : ℝ))) atTop
    have hL_ne : L ≠ ⊤ := (lt_of_lt_of_le hlim ENNReal.ofReal_lt_top.le).ne
    have hL_lt : L.toReal < K := ENNReal.toReal_lt_of_lt_ofReal hlim
    set b := (max 1 L.toReal + K) / 2
    have hb1 : 1 < b := by dsimp only [b]; linarith [le_max_left 1 L.toReal]
    have hbK : b < K := by dsimp only [b]; linarith [max_lt hK hL_lt]
    have hLb : L.toReal < b := by
      dsimp only [b]; linarith [le_max_right 1 L.toReal, max_lt hK hL_lt]
    have hL_lt_b : L < ENNReal.ofReal b := by
      rw [← ENNReal.ofReal_toReal hL_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hb1)).2 hLb
    set ε := 1 - Real.log b / Real.log K
    have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨sub_pos.2 ((div_lt_one hlogK).2 (Real.log_lt_log (zero_lt_one.trans hb1) hbK)), ?_⟩
      dsimp only [ε]; linarith [div_pos (Real.log_pos hb1) hlogK]
    have hKb : K ^ (1 - ε) = b := by
      have h1e : 1 - ε = Real.log b / Real.log K := by dsimp only [ε]; ring
      rw [h1e, Real.rpow_def_of_pos hK0, mul_comm, div_mul_cancel₀ _ hlogK.ne',
        Real.exp_log (zero_lt_one.trans hb1)]
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((Filter.eventually_lt_of_limsup_lt hL_lt_b).and hω.eventually_pos)
    refine ⟨ε, hε, max (ω (Real.toNNReal (K ^ γ) * T) : ℝ) 1, le_max_right _ _, fun t ↦ ?_⟩
    rcases le_total t T with ht | ht
    · calc (ω (Real.toNNReal (K ^ γ) * t) : ℝ)
          ≤ (ω (Real.toNNReal (K ^ γ) * T) : ℝ) :=
            NNReal.coe_le_coe.2 (hω.monotone (by gcongr))
        _ ≤ max (ω (Real.toNNReal (K ^ γ) * T) : ℝ) 1 := le_max_left _ _
        _ ≤ K ^ (1 - ε) * (ω t : ℝ) + max (ω (Real.toNNReal (K ^ γ) * T) : ℝ) 1 :=
            le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hK0.le _) (NNReal.coe_nonneg _))
    · obtain ⟨hlt, hpos⟩ := hT t ht
      have hωpos : (0 : ℝ) < (ω t : ℝ) := NNReal.coe_pos.2 hpos
      have hdiv : (ω (Real.toNNReal (K ^ γ) * t) : ℝ) / (ω t : ℝ) < b :=
        (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hb1)).1 hlt
      calc (ω (Real.toNNReal (K ^ γ) * t) : ℝ)
          ≤ b * (ω t : ℝ) := ((div_lt_iff₀ hωpos).1 hdiv).le
        _ = K ^ (1 - ε) * (ω t : ℝ) := by rw [hKb]
        _ ≤ K ^ (1 - ε) * (ω t : ℝ) + max (ω (Real.toNNReal (K ^ γ) * T) : ℝ) 1 :=
            le_add_of_nonneg_right (by positivity)
  · rintro ⟨ε, hε, H, _, hbound⟩
    set b := K ^ (1 - ε)
    have hbK : b < K := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hK (sub_lt_self 1 hε.1)
    set b' := (b + K) / 2
    have hbb' : b < b' := by dsimp only [b']; linarith
    have hb'K : b' < K := by dsimp only [b']; linarith
    have hev : ∀ᶠ t : ℝ≥0 in atTop,
        ENNReal.ofReal ((ω (Real.toNNReal (K ^ γ) * t) : ℝ) / (ω t : ℝ)) ≤ ENNReal.ofReal b' := by
      filter_upwards [hω.eventually_pos,
        hω.tendsto_coe_real_atTop.eventually_ge_atTop (H / (b' - b))] with t hpos ht
      have hωpos : (0 : ℝ) < (ω t : ℝ) := NNReal.coe_pos.2 hpos
      have hHle : H ≤ (ω t : ℝ) * (b' - b) := (div_le_iff₀ (sub_pos.2 hbb')).1 ht
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hωpos]
      linarith [hbound t]
    exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hK0).2 hb'K)

private lemma lt_liminf_ratio_iff_bound {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω)
    {A : ℝ} (hA : 1 < A) (γ : ℝ) :
    ENNReal.ofReal A <
      Filter.liminf
        (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (A ^ γ) * t) : ℝ) / (ω t : ℝ)))
        atTop ↔
      ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ H ≥ (1 : ℝ),
        ∀ t : ℝ≥0, A ^ (1 + ε) * (ω t : ℝ) - H ≤ (ω (Real.toNNReal (A ^ γ) * t) : ℝ) := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hlogA : 0 < Real.log A := Real.log_pos hA
  constructor
  · intro hlim
    set L := Filter.liminf
      (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (A ^ γ) * t) : ℝ) / (ω t : ℝ))) atTop
    set m := min L (ENNReal.ofReal (A ^ 2))
    have hm_gt : ENNReal.ofReal A < m :=
      lt_min hlim ((ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hA0)).2 (by nlinarith))
    have hm_le : m ≤ ENNReal.ofReal (A ^ 2) := min_le_right _ _
    have hm_ne : m ≠ ⊤ := (lt_of_le_of_lt hm_le ENNReal.ofReal_lt_top).ne
    have hm_pos : 0 < m.toReal := ENNReal.toReal_pos (lt_of_le_of_lt bot_le hm_gt).ne' hm_ne
    have hAm : A < m.toReal := by
      rw [← ENNReal.ofReal_toReal hm_ne] at hm_gt
      exact (ENNReal.ofReal_lt_ofReal_iff hm_pos).1 hm_gt
    have hmA2 : m.toReal ≤ A ^ 2 := ENNReal.toReal_le_of_le_ofReal (sq_nonneg A) hm_le
    set b := (A + m.toReal) / 2
    have hAb : A < b := by dsimp only [b]; linarith
    have hbm : b < m.toReal := by dsimp only [b]; linarith
    have hb0 : 0 < b := hA0.trans hAb
    have hb_lt_m : ENNReal.ofReal b < m := by
      rw [← ENNReal.ofReal_toReal hm_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hm_pos).2 hbm
    have hbL : ENNReal.ofReal b < L := hb_lt_m.trans_le (min_le_left _ _)
    set ε := Real.log b / Real.log A - 1
    have hlog_lt2 : Real.log b < 2 * Real.log A := by
      have h1 := Real.log_lt_log hb0 (lt_of_lt_of_le hbm hmA2)
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨sub_pos.2 ((one_lt_div hlogA).2 (Real.log_lt_log hA0 hAb)), ?_⟩
      dsimp only [ε]; rw [sub_lt_iff_lt_add, one_add_one_eq_two, div_lt_iff₀ hlogA]
      exact hlog_lt2
    have hAb_eq : A ^ (1 + ε) = b := by
      have h1e : 1 + ε = Real.log b / Real.log A := by dsimp only [ε]; ring
      rw [h1e, Real.rpow_def_of_pos hA0, mul_comm, div_mul_cancel₀ _ hlogA.ne', Real.exp_log hb0]
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((Filter.eventually_lt_of_lt_liminf hbL).and hω.eventually_pos)
    refine ⟨ε, hε, max (b * (ω T : ℝ)) 1, le_max_right _ _, fun t ↦ ?_⟩
    rw [hAb_eq]
    rcases le_total t T with ht | ht
    · have h1 : b * (ω t : ℝ) ≤ b * (ω T : ℝ) :=
        mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hω.monotone ht)) hb0.le
      have h2 : b * (ω t : ℝ) ≤ max (b * (ω T : ℝ)) 1 := h1.trans (le_max_left _ _)
      linarith [NNReal.coe_nonneg (ω (Real.toNNReal (A ^ γ) * t))]
    · obtain ⟨hlt, hpos⟩ := hT t ht
      have hωpos : (0 : ℝ) < (ω t : ℝ) := NNReal.coe_pos.2 hpos
      have hdiv : b < (ω (Real.toNNReal (A ^ γ) * t) : ℝ) / (ω t : ℝ) := by
        by_contra hle
        push Not at hle
        exact hlt.not_ge (ENNReal.ofReal_le_ofReal hle)
      have hmul : b * (ω t : ℝ) ≤ (ω (Real.toNNReal (A ^ γ) * t) : ℝ) :=
        ((lt_div_iff₀ hωpos).1 hdiv).le
      linarith [le_max_right (b * (ω T : ℝ)) 1]
  · rintro ⟨ε, hε, H, _, hbound⟩
    set b := A ^ (1 + ε)
    have hAb : A < b := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt hA (lt_add_of_pos_right 1 hε.1)
    set b' := (A + b) / 2
    have hAb' : A < b' := by dsimp only [b']; linarith
    have hb'b : b' < b := by dsimp only [b']; linarith
    have hev : ∀ᶠ t : ℝ≥0 in atTop,
        ENNReal.ofReal b' ≤
          ENNReal.ofReal ((ω (Real.toNNReal (A ^ γ) * t) : ℝ) / (ω t : ℝ)) := by
      filter_upwards [hω.eventually_pos,
        hω.tendsto_coe_real_atTop.eventually_ge_atTop (H / (b - b'))] with t hpos ht
      have hωpos : (0 : ℝ) < (ω t : ℝ) := NNReal.coe_pos.2 hpos
      have hHle : H ≤ (ω t : ℝ) * (b - b') := (div_le_iff₀ (sub_pos.2 hb'b)).1 ht
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ hωpos]
      linarith [hbound t]
    exact ((ENNReal.ofReal_lt_ofReal_iff (hA0.trans hAb')).2 hAb').trans_le
      (Filter.le_liminf_of_le (by isBoundedDefault) hev)

lemma hasPropP_iff_exists_bound {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) (γ : ℝ) :
    HasPropP ω γ ↔
      ∃ K > (1 : ℝ), ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ H ≥ (1 : ℝ),
        ∀ t : ℝ≥0, (ω (Real.toNNReal (K ^ γ) * t) : ℝ) ≤ K ^ (1 - ε) * (ω t : ℝ) + H := by
  rw [hasPropP_iff]
  exact ⟨fun ⟨K, hK, hl⟩ ↦ let ⟨ε, hε, H, hH, hb⟩ := (limsup_ratio_lt_iff_bound hω hK γ).1 hl
      ⟨K, hK, ε, hε, H, hH, hb⟩,
    fun ⟨K, hK, ε, hε, H, hH, hb⟩ ↦
      ⟨K, hK, (limsup_ratio_lt_iff_bound hω hK γ).2 ⟨ε, hε, H, hH, hb⟩⟩⟩

lemma hasPropPBar_iff_exists_bound {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) (γ : ℝ) :
    HasPropPBar ω γ ↔
      ∃ A > (1 : ℝ), ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ H ≥ (1 : ℝ),
        ∀ t : ℝ≥0, A ^ (1 + ε) * (ω t : ℝ) - H ≤ (ω (Real.toNNReal (A ^ γ) * t) : ℝ) := by
  rw [hasPropPBar_iff]
  exact ⟨fun ⟨A, hA, hl⟩ ↦ let ⟨ε, hε, H, hH, hb⟩ := (lt_liminf_ratio_iff_bound hω hA γ).1 hl
      ⟨A, hA, ε, hε, H, hH, hb⟩,
    fun ⟨A, hA, ε, hε, H, hH, hb⟩ ↦
      ⟨A, hA, (lt_liminf_ratio_iff_bound hω hA γ).2 ⟨ε, hε, H, hH, hb⟩⟩⟩

lemma HasPropP.anti {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) {γ γ' : ℝ}
    (hγ : γ' ≤ γ) (h : HasPropP ω γ) : HasPropP ω γ' := by
  obtain ⟨K, hK, hlim⟩ := h
  refine ⟨K, hK, lt_of_le_of_lt ?_ hlim⟩
  refine Filter.limsup_le_limsup (Eventually.of_forall fun t ↦ ENNReal.ofReal_le_ofReal ?_)
  have hle : Real.toNNReal (K ^ γ') ≤ Real.toNNReal (K ^ γ) :=
    Real.toNNReal_le_toNNReal (Real.rpow_le_rpow_of_exponent_le hK.le hγ)
  gcongr
  exact hω.monotone (by gcongr)

lemma hasPropP_of_nonpos {ω : ℝ≥0 → ℝ≥0} {γ : ℝ} (hγ : γ ≤ 0) (hω : IsWeightFun ω) :
    HasPropP ω γ := by
  refine ⟨2, by norm_num, ?_⟩
  have hle : Real.toNNReal ((2 : ℝ) ^ γ) ≤ 1 := by
    rw [Real.toNNReal_le_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hγ
  have hev : ∀ᶠ t : ℝ≥0 in atTop,
      ENNReal.ofReal ((ω (Real.toNNReal ((2 : ℝ) ^ γ) * t) : ℝ) / (ω t : ℝ)) ≤ 1 := by
    filter_upwards with t
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rcases eq_or_ne (ω t) 0 with h0 | hne
    · simp [h0]
    · rw [div_le_one (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hne))]
      exact NNReal.coe_le_coe.2
        (hω.monotone (by simpa using mul_le_mul_of_nonneg_right hle (zero_le : 0 ≤ t)))
  calc Filter.limsup
        (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal ((2 : ℝ) ^ γ) * t) : ℝ) / (ω t : ℝ)))
        atTop
      ≤ 1 := Filter.limsup_le_of_le (by isBoundedDefault) hev
    _ < ENNReal.ofReal 2 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

lemma HasPropPBar.mono {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) {γ γ' : ℝ}
    (hγ : γ ≤ γ') (h : HasPropPBar ω γ) : HasPropPBar ω γ' := by
  obtain ⟨A, hA, hlim⟩ := h
  refine ⟨A, hA, lt_of_lt_of_le hlim ?_⟩
  refine Filter.liminf_le_liminf (Eventually.of_forall fun t ↦ ENNReal.ofReal_le_ofReal ?_)
  have hle : Real.toNNReal (A ^ γ) ≤ Real.toNNReal (A ^ γ') :=
    Real.toNNReal_le_toNNReal (Real.rpow_le_rpow_of_exponent_le hA.le hγ)
  gcongr
  exact hω.monotone (by gcongr)

lemma not_hasPropPBar_of_nonpos {ω : ℝ≥0 → ℝ≥0} {γ : ℝ} (hγ : γ ≤ 0) (hω : IsWeightFun ω) :
    ¬ HasPropPBar ω γ := by
  rintro ⟨A, hA, hlim⟩
  have hle : Real.toNNReal (A ^ γ) ≤ 1 := by
    rw [Real.toNNReal_le_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos hA.le hγ
  have hev : ∀ᶠ t : ℝ≥0 in atTop,
      ENNReal.ofReal ((ω (Real.toNNReal (A ^ γ) * t) : ℝ) / (ω t : ℝ)) ≤ 1 := by
    filter_upwards with t
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rcases eq_or_ne (ω t) 0 with h0 | hne
    · simp [h0]
    · rw [div_le_one (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hne))]
      exact NNReal.coe_le_coe.2
        (hω.monotone (by simpa using mul_le_mul_of_nonneg_right hle (zero_le : 0 ≤ t)))
  have hlim_le : Filter.liminf
      (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (A ^ γ) * t) : ℝ) / (ω t : ℝ)))
      atTop ≤ 1 :=
    Filter.liminf_le_of_frequently_le' hev.frequently
  have h1lt : (1 : ℝ≥0∞) < ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hA)).2 hA
  exact not_lt_of_ge hlim_le (h1lt.trans hlim)

lemma HasPropP.exists_gt {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) {γ : ℝ}
    (hγ : 0 < γ) (h : HasPropP ω γ) : ∃ γ' > γ, HasPropP ω γ' := by
  obtain ⟨K, hK, ε, hε, H, hH, hbound⟩ := (hasPropP_iff_exists_bound hω γ).1 h
  have h1e : 0 < 1 - ε / 2 := by linarith [hε.2]
  have h2e0 : 2 - ε ≠ 0 := by linarith [hε.2]
  set γ' := γ / (1 - ε / 2)
  have hγ' : γ < γ' := (lt_div_iff₀ h1e).2 (by nlinarith [hε.1])
  set K' := K ^ (1 - ε / 2)
  have hK' : 1 < K' := Real.one_lt_rpow hK h1e
  set ε' := 1 - (1 - ε) / (1 - ε / 2)
  have hε' : ε' ∈ Set.Ioo (0 : ℝ) 1 := by
    have hnum : 0 < 1 - ε := sub_pos.2 hε.2
    refine ⟨sub_pos.2 ((div_lt_one h1e).2 (by linarith [hε.1])), ?_⟩
    dsimp only [ε']; linarith [div_pos hnum h1e]
  have hK'pow : K' ^ γ' = K ^ γ := by
    rw [← Real.rpow_mul (zero_lt_one.trans hK).le]
    have hexp : (1 - ε / 2) * γ' = γ := by dsimp only [γ']; field_simp [h2e0]
    rw [hexp]
  have hK'bound : K' ^ (1 - ε') = K ^ (1 - ε) := by
    rw [← Real.rpow_mul (zero_lt_one.trans hK).le]
    have hexp : (1 - ε / 2) * (1 - ε') = 1 - ε := by dsimp only [ε']; field_simp [h2e0]; ring
    rw [hexp]
  refine ⟨γ', hγ', (hasPropP_iff_exists_bound hω γ').2 ⟨K', hK', ε', hε', H, hH, fun t ↦ ?_⟩⟩
  rw [hK'pow, hK'bound]
  exact hbound t

lemma HasPropPBar.exists_lt {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) {γ : ℝ}
    (hγ : 0 < γ) (h : HasPropPBar ω γ) : ∃ γ' ∈ Set.Ioo 0 γ, HasPropPBar ω γ' := by
  obtain ⟨A, hA, ε, hε, H, hH, hbound⟩ := (hasPropPBar_iff_exists_bound hω γ).1 h
  have h1e0 : 0 < 1 + ε / 2 := by linarith [hε.1]
  have h2e0 : 2 + ε ≠ 0 := by linarith [hε.1]
  set γ' := γ / (1 + ε / 2)
  have hγ' : γ' ∈ Set.Ioo 0 γ := ⟨div_pos hγ h1e0, (div_lt_iff₀ h1e0).2 (by nlinarith [hε.1])⟩
  set A' := A ^ (1 + ε / 2)
  have hA' : 1 < A' := Real.one_lt_rpow hA h1e0
  set ε' := (ε / 2) / (1 + ε / 2)
  have hε' : ε' ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [ε']
    exact ⟨div_pos (half_pos hε.1) h1e0, (div_lt_one h1e0).2 (by linarith)⟩
  have hA'pow : A' ^ γ' = A ^ γ := by
    rw [← Real.rpow_mul (zero_lt_one.trans hA).le]
    have hexp : (1 + ε / 2) * γ' = γ := by dsimp only [γ']; field_simp [h2e0]
    rw [hexp]
  have hA'bound : A' ^ (1 + ε') = A ^ (1 + ε) := by
    rw [← Real.rpow_mul (zero_lt_one.trans hA).le]
    have hexp : (1 + ε / 2) * (1 + ε') = 1 + ε := by dsimp only [ε']; field_simp [h2e0]; ring
    rw [hexp]
  refine ⟨γ', hγ', (hasPropPBar_iff_exists_bound hω γ').2 ⟨A', hA', ε', hε', H, hH, fun t ↦ ?_⟩⟩
  rw [hA'pow, hA'bound]
  exact hbound t

/-! ### Iteration lemmas and `bigKremark` -/

private lemma iterate_hasPropP_bound {ω : ℝ≥0 → ℝ≥0} {r : ℝ≥0} {c H : ℝ}
    (hc : 1 < c) (hH : 1 ≤ H)
    (hstep : ∀ t : ℝ≥0, (ω (r * t) : ℝ) ≤ c * (ω t : ℝ) + H) :
    ∀ n : ℕ, ∃ Hn ≥ (1 : ℝ), ∀ t : ℝ≥0, (ω (r ^ n * t) : ℝ) ≤ c ^ n * (ω t : ℝ) + Hn := by
  intro n
  induction n with
  | zero => exact ⟨1, le_rfl, fun t ↦ by simp⟩
  | succ n ih =>
    obtain ⟨Hn, hHn, hbn⟩ := ih
    refine ⟨c * Hn + H, by nlinarith, fun t ↦ ?_⟩
    rw [pow_succ', mul_assoc]
    calc (ω (r * (r ^ n * t)) : ℝ)
        ≤ c * (ω (r ^ n * t) : ℝ) + H := hstep (r ^ n * t)
      _ ≤ c * (c ^ n * (ω t : ℝ) + Hn) + H := by gcongr; exact hbn t
      _ = c ^ (n + 1) * (ω t : ℝ) + (c * Hn + H) := by ring

private lemma iterate_hasPropPBar_bound {ω : ℝ≥0 → ℝ≥0} {r : ℝ≥0} {c H : ℝ}
    (hc : 1 < c) (hH : 1 ≤ H)
    (hstep : ∀ t : ℝ≥0, c * (ω t : ℝ) - H ≤ (ω (r * t) : ℝ)) :
    ∀ n : ℕ, ∃ Hn ≥ (1 : ℝ), ∀ t : ℝ≥0, c ^ n * (ω t : ℝ) - Hn ≤ (ω (r ^ n * t) : ℝ) := by
  intro n
  induction n with
  | zero => exact ⟨1, le_rfl, fun t ↦ by simp⟩
  | succ n ih =>
    obtain ⟨Hn, hHn, hbn⟩ := ih
    refine ⟨c ^ n * H + Hn, by nlinarith [pow_pos (zero_lt_one.trans hc) n], fun t ↦ ?_⟩
    rw [pow_succ, pow_succ, mul_assoc, mul_assoc]
    calc c ^ n * (c * (ω t : ℝ)) - (c ^ n * H + Hn)
        = c ^ n * (c * (ω t : ℝ) - H) - Hn := by ring
      _ ≤ c ^ n * (ω (r * t) : ℝ) - Hn := by gcongr; exact hstep t
      _ ≤ (ω (r ^ n * (r * t)) : ℝ) := hbn (r * t)

lemma hasPropP_pow_nat {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) {K : ℝ} (hK : 1 < K) (γ : ℝ)
    {n : ℕ} (hn : 0 < n)
    (hlim : Filter.limsup
      (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (K ^ γ) * t) : ℝ) / (ω t : ℝ)))
      atTop < ENNReal.ofReal K) :
    Filter.limsup
      (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal ((K ^ n) ^ γ) * t) : ℝ) / (ω t : ℝ)))
      atTop < ENNReal.ofReal (K ^ n) := by
  have hK0 : 0 < K := zero_lt_one.trans hK
  obtain ⟨ε, hε, H, hH, hbound⟩ := (limsup_ratio_lt_iff_bound hω hK γ).1 hlim
  obtain ⟨Hn, hHn, hbn⟩ :=
    iterate_hasPropP_bound (Real.one_lt_rpow hK (sub_pos.2 hε.2)) hH hbound n
  refine (limsup_ratio_lt_iff_bound hω (one_lt_pow₀ hK hn.ne') γ).2 ⟨ε, hε, Hn, hHn, fun t ↦ ?_⟩
  rw [toNNReal_rpow_natCast hK0 n γ, ← rpow_natCast_comm hK0.le n (1 - ε)]
  exact hbn t

lemma hasPropPBar_pow_nat {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) {A : ℝ} (hA : 1 < A) (γ : ℝ)
    {n : ℕ} (hn : 0 < n)
    (hlim : ENNReal.ofReal A < Filter.liminf
      (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (A ^ γ) * t) : ℝ) / (ω t : ℝ)))
      atTop) :
    ENNReal.ofReal (A ^ n) < Filter.liminf
      (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal ((A ^ n) ^ γ) * t) : ℝ) / (ω t : ℝ)))
      atTop := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  obtain ⟨ε, hε, H, hH, hbound⟩ := (lt_liminf_ratio_iff_bound hω hA γ).1 hlim
  obtain ⟨Hn, hHn, hbn⟩ :=
    iterate_hasPropPBar_bound (Real.one_lt_rpow hA (by linarith [hε.1])) hH hbound n
  refine (lt_liminf_ratio_iff_bound hω (one_lt_pow₀ hA hn.ne') γ).2 ⟨ε, hε, Hn, hHn, fun t ↦ ?_⟩
  rw [toNNReal_rpow_natCast hA0 n γ, ← rpow_natCast_comm hA0.le n (1 + ε)]
  exact hbn t

lemma hasPropP_eventually_K_bound {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) {γ : ℝ}
    (hγ : 0 < γ) (h : HasPropP ω γ) :
    ∃ K₀ > (1 : ℝ), ∀ K ≥ K₀, ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ H ≥ (1 : ℝ),
      ∀ t : ℝ≥0, (ω (Real.toNNReal (K ^ γ) * t) : ℝ) ≤ K ^ (1 - ε) * (ω t : ℝ) + H := by
  obtain ⟨K₁, hK₁, ε, hε, H₁, hH₁, hbound⟩ := (hasPropP_iff_exists_bound hω γ).1 h
  have hK₁0 : 0 < K₁ := zero_lt_one.trans hK₁
  have hε0 : ε ≠ 0 := hε.1.ne'
  set K₀ := K₁ ^ (2 / ε)
  have hK₁_lt_K₀ : K₁ < K₀ := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt hK₁ ((one_lt_div hε.1).2 (by linarith [hε.2]))
  refine ⟨K₀, hK₁.trans hK₁_lt_K₀, fun K hK ↦ ?_⟩
  have hK₁K : K₁ < K := hK₁_lt_K₀.trans_le hK
  have hK0 : 0 < K := hK₁0.trans hK₁K
  set m := ⌊Real.log K / Real.log K₁⌋₊
  set n := m + 1
  obtain ⟨hpow_le_K, hK_lt_pow⟩ := pow_floor_log_bounds hK₁ hK₁K.le
  have hpow_le_mul : K₁ ^ n ≤ K₁ * K := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hpow_le_K hK₁0.le
  obtain ⟨Hn, hHn, hbn⟩ :=
    iterate_hasPropP_bound (Real.one_lt_rpow hK₁ (sub_pos.2 hε.2)) hH₁ hbound n
  refine ⟨ε / 2, ⟨half_pos hε.1, by linarith [hε.2]⟩, Hn, hHn, fun t ↦ ?_⟩
  have hr_le : Real.toNNReal (K ^ γ) ≤ (Real.toNNReal (K₁ ^ γ)) ^ n := by
    rw [← toNNReal_rpow_natCast hK₁0 n γ]
    exact Real.toNNReal_le_toNNReal (Real.rpow_le_rpow hK0.le hK_lt_pow.le hγ.le)
  have hcoef2 : K₁ ^ (1 - ε) ≤ K ^ (ε / 2) := by
    have h1 : K₁ ^ (1 - ε) ≤ K₁ := by
      have h := Real.rpow_le_rpow_of_exponent_le hK₁.le (by linarith [hε.1] : 1 - ε ≤ 1)
      rwa [Real.rpow_one] at h
    have hK₀_pow : K₀ ^ (ε / 2) = K₁ := by
      rw [← Real.rpow_mul hK₁0.le]
      have hexp : (2 / ε) * (ε / 2) = 1 := by field_simp [hε0]
      rw [hexp, Real.rpow_one]
    exact h1.trans (hK₀_pow ▸ Real.rpow_le_rpow (zero_lt_one.trans (hK₁.trans hK₁_lt_K₀)).le
      hK (half_pos hε.1).le)
  have hcoef : (K₁ ^ (1 - ε)) ^ n ≤ K ^ (1 - ε / 2) := by
    calc (K₁ ^ (1 - ε)) ^ n
        = (K₁ ^ n) ^ (1 - ε) := rpow_natCast_comm hK₁0.le n (1 - ε)
      _ ≤ (K₁ * K) ^ (1 - ε) :=
          Real.rpow_le_rpow (pow_nonneg hK₁0.le n) hpow_le_mul (sub_pos.2 hε.2).le
      _ = K₁ ^ (1 - ε) * K ^ (1 - ε) := Real.mul_rpow hK₁0.le hK0.le
      _ ≤ K ^ (ε / 2) * K ^ (1 - ε) := mul_le_mul_of_nonneg_right hcoef2 (Real.rpow_nonneg hK0.le _)
      _ = K ^ (ε / 2 + (1 - ε)) := (Real.rpow_add hK0 _ _).symm
      _ = K ^ (1 - ε / 2) := by ring_nf
  calc (ω (Real.toNNReal (K ^ γ) * t) : ℝ)
      ≤ (ω ((Real.toNNReal (K₁ ^ γ)) ^ n * t) : ℝ) :=
        NNReal.coe_le_coe.2 (hω.monotone (by gcongr))
    _ ≤ (K₁ ^ (1 - ε)) ^ n * (ω t : ℝ) + Hn := hbn t
    _ ≤ K ^ (1 - ε / 2) * (ω t : ℝ) + Hn := by gcongr

lemma hasPropP_eventually_K {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) {γ : ℝ}
    (hγ : 0 < γ) (h : HasPropP ω γ) :
    ∃ K₀ > (1 : ℝ), ∀ K ≥ K₀,
      Filter.limsup
        (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (K ^ γ) * t) : ℝ) / (ω t : ℝ)))
        atTop < ENNReal.ofReal K := by
  obtain ⟨K₀, hK₀, hbound⟩ := hasPropP_eventually_K_bound hω hγ h
  exact ⟨K₀, hK₀, fun K hK ↦ (limsup_ratio_lt_iff_bound hω (hK₀.trans_le hK) γ).2 (hbound K hK)⟩

lemma hasPropPBar_eventually_A_bound {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) {γ : ℝ}
    (hγ : 0 < γ) (h : HasPropPBar ω γ) :
    ∃ A₀ > (1 : ℝ), ∀ A ≥ A₀, ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ H ≥ (1 : ℝ),
      ∀ t : ℝ≥0, A ^ (1 + ε) * (ω t : ℝ) - H ≤ (ω (Real.toNNReal (A ^ γ) * t) : ℝ) := by
  obtain ⟨A₁, hA₁, ε, hε, H₁, hH₁, hbound⟩ := (hasPropPBar_iff_exists_bound hω γ).1 h
  have hA₁0 : 0 < A₁ := zero_lt_one.trans hA₁
  have hε0 : ε ≠ 0 := hε.1.ne'
  set A₀ := A₁ ^ (4 / ε)
  have hA₁_lt_A₀ : A₁ < A₀ := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt hA₁ ((one_lt_div hε.1).2 (by linarith [hε.2]))
  refine ⟨A₀, hA₁.trans hA₁_lt_A₀, fun A hA ↦ ?_⟩
  have hA₁A : A₁ < A := hA₁_lt_A₀.trans_le hA
  have hA0 : 0 < A := hA₁0.trans hA₁A
  set n := ⌊Real.log A / Real.log A₁⌋₊
  obtain ⟨hpow_le_A, hA_lt_pow⟩ := pow_floor_log_bounds hA₁ hA₁A.le
  have hdiv_le_pow : A / A₁ ≤ A₁ ^ n := by
    rw [div_le_iff₀ hA₁0]
    simpa [pow_succ] using hA_lt_pow.le
  obtain ⟨Hn, hHn, hbn⟩ :=
    iterate_hasPropPBar_bound (Real.one_lt_rpow hA₁ (by linarith [hε.1])) hH₁ hbound n
  refine ⟨ε / 2, ⟨half_pos hε.1, by linarith [hε.2]⟩, Hn, hHn, fun t ↦ ?_⟩
  have hr_le : (Real.toNNReal (A₁ ^ γ)) ^ n ≤ Real.toNNReal (A ^ γ) := by
    rw [← toNNReal_rpow_natCast hA₁0 n γ]
    exact Real.toNNReal_le_toNNReal (Real.rpow_le_rpow (pow_nonneg hA₁0.le n) hpow_le_A hγ.le)
  have hcoef2 : A₁ ^ (1 + ε) ≤ A ^ (ε / 2) := by
    have h1 : A₁ ^ (1 + ε) ≤ A₁ ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hA₁.le (by linarith [hε.2])
    have hA₀_pow : A₀ ^ (ε / 2) = A₁ ^ 2 := by
      rw [← Real.rpow_mul hA₁0.le]
      have hexp : (4 / ε) * (ε / 2) = (2 : ℝ) := by field_simp [hε0]; norm_num
      rw [hexp, Real.rpow_two]
    exact h1.trans (hA₀_pow ▸ Real.rpow_le_rpow (zero_lt_one.trans (hA₁.trans hA₁_lt_A₀)).le
      hA (half_pos hε.1).le)
  have hcoef : A ^ (1 + ε / 2) ≤ (A₁ ^ (1 + ε)) ^ n := by
    calc A ^ (1 + ε / 2)
        = A ^ (1 + ε) / A ^ (ε / 2) := by rw [← Real.rpow_sub hA0]; ring_nf
      _ ≤ A ^ (1 + ε) / A₁ ^ (1 + ε) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hA0.le _)
            (Real.rpow_pos_of_pos hA₁0 _) hcoef2
      _ = (A / A₁) ^ (1 + ε) := (Real.div_rpow hA0.le hA₁0.le (1 + ε)).symm
      _ ≤ (A₁ ^ n) ^ (1 + ε) :=
          Real.rpow_le_rpow (div_nonneg hA0.le hA₁0.le) hdiv_le_pow (by linarith [hε.1])
      _ = (A₁ ^ (1 + ε)) ^ n := (rpow_natCast_comm hA₁0.le n (1 + ε)).symm
  calc A ^ (1 + ε / 2) * (ω t : ℝ) - Hn
      ≤ (A₁ ^ (1 + ε)) ^ n * (ω t : ℝ) - Hn := by gcongr
    _ ≤ (ω ((Real.toNNReal (A₁ ^ γ)) ^ n * t) : ℝ) := hbn t
    _ ≤ (ω (Real.toNNReal (A ^ γ) * t) : ℝ) :=
        NNReal.coe_le_coe.2 (hω.monotone (by gcongr))

lemma hasPropPBar_eventually_A {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) {γ : ℝ}
    (hγ : 0 < γ) (h : HasPropPBar ω γ) :
    ∃ A₀ > (1 : ℝ), ∀ A ≥ A₀,
      ENNReal.ofReal A < Filter.liminf
        (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (A ^ γ) * t) : ℝ) / (ω t : ℝ)))
        atTop := by
  obtain ⟨A₀, hA₀, hbound⟩ := hasPropPBar_eventually_A_bound hω hγ h
  exact ⟨A₀, hA₀, fun A hA ↦ (lt_liminf_ratio_iff_bound hω (hA₀.trans_le hA) γ).2 (hbound A hA)⟩

/-! ### Growth indices `γ(ω)` and `γ̄(ω)` -/

/-- Lower growth index `γ(ω) = sup { γ > 0 | (P_{ω,γ}) } ∈ ℝ≥0∞` (with `sSup ∅ = 0`). -/
noncomputable def gammaIndex (ω : ℝ≥0 → ℝ≥0) : ℝ≥0∞ :=
  sSup {x : ℝ≥0∞ | ∃ γ : ℝ, 0 < γ ∧ HasPropP ω γ ∧ x = ENNReal.ofReal γ}

lemma gammaIndex_def (ω : ℝ≥0 → ℝ≥0) :
    gammaIndex ω = sSup {x : ℝ≥0∞ | ∃ γ : ℝ, 0 < γ ∧ HasPropP ω γ ∧ x = ENNReal.ofReal γ} :=
  rfl

/-- Upper growth index `γ̄(ω) = inf { γ > 0 | (\overline{P}_{ω,γ}) } ∈ ℝ≥0∞`
(with `sInf ∅ = ⊤`). -/
noncomputable def gammaBarIndex (ω : ℝ≥0 → ℝ≥0) : ℝ≥0∞ :=
  sInf {x : ℝ≥0∞ | ∃ γ : ℝ, 0 < γ ∧ HasPropPBar ω γ ∧ x = ENNReal.ofReal γ}

lemma gammaBarIndex_def (ω : ℝ≥0 → ℝ≥0) :
    gammaBarIndex ω = sInf {x : ℝ≥0∞ | ∃ γ : ℝ, 0 < γ ∧ HasPropPBar ω γ ∧ x = ENNReal.ofReal γ} :=
  rfl

lemma ofReal_lt_gammaIndex_iff {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) {γ : ℝ} (hγ : 0 < γ) :
    ENNReal.ofReal γ < gammaIndex ω ↔ HasPropP ω γ := by
  rw [gammaIndex_def, lt_sSup_iff]
  constructor
  · rintro ⟨_, ⟨γ', hγ', hP, rfl⟩, hlt⟩
    exact hP.anti hω ((ENNReal.ofReal_lt_ofReal_iff hγ').1 hlt).le
  · intro hP
    obtain ⟨γ', hγ'gt, hP'⟩ := hP.exists_gt hω hγ
    exact ⟨ENNReal.ofReal γ', ⟨γ', hγ.trans hγ'gt, hP', rfl⟩,
      (ENNReal.ofReal_lt_ofReal_iff (hγ.trans hγ'gt)).2 hγ'gt⟩

lemma gammaBarIndex_lt_ofReal_iff {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) {γ : ℝ} (hγ : 0 < γ) :
    gammaBarIndex ω < ENNReal.ofReal γ ↔ HasPropPBar ω γ := by
  rw [gammaBarIndex_def, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨γ', _, hP, rfl⟩, hlt⟩
    exact hP.mono hω ((ENNReal.ofReal_lt_ofReal_iff hγ).1 hlt).le
  · intro hP
    obtain ⟨γ', hγ'mem, hP'⟩ := hP.exists_lt hω hγ
    exact ⟨ENNReal.ofReal γ', ⟨γ', hγ'mem.1, hP', rfl⟩,
      (ENNReal.ofReal_lt_ofReal_iff hγ).2 hγ'mem.2⟩

lemma gammaIndex_le_gammaBarIndex {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) :
    gammaIndex ω ≤ gammaBarIndex ω := by
  by_contra hlt
  push Not at hlt
  rw [gammaIndex_def, lt_sSup_iff] at hlt
  obtain ⟨_, ⟨γ, hγ, hP, rfl⟩, hbar⟩ := hlt
  have hPBar : HasPropPBar ω γ := (gammaBarIndex_lt_ofReal_iff hω hγ).1 hbar
  obtain ⟨K₀, _, hPK⟩ := hasPropP_eventually_K hω hγ hP
  obtain ⟨A₀, _, hPA⟩ := hasPropPBar_eventually_A hω hγ hPBar
  set M := max K₀ A₀
  have hle : Filter.liminf
      (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (M ^ γ) * t) : ℝ) / (ω t : ℝ))) atTop ≤
      Filter.limsup
      (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal (M ^ γ) * t) : ℝ) / (ω t : ℝ))) atTop :=
    Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
  exact lt_irrefl (ENNReal.ofReal M)
    (((hPA M (le_max_right _ _)).trans_le hle).trans (hPK M (le_max_left _ _)))

private lemma weightEquiv_common_bound {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) (heq : WeightEquiv σ τ) :
    ∃ C ≥ (1 : ℝ), (∀ t : ℝ≥0, (τ t : ℝ) ≤ C * (σ t : ℝ) + C) ∧
      (∀ t : ℝ≥0, (σ t : ℝ) ≤ C * (τ t : ℝ) + C) := by
  obtain ⟨C₁, hC₁, hτ_le⟩ := (weightPreceq_iff_exists_single hσ hτ).1 heq.1
  obtain ⟨C₂, hC₂, hσ_le⟩ := (weightPreceq_iff_exists_single hτ hσ).1 heq.2
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun t ↦ ?_, fun t ↦ ?_⟩
  · calc (τ t : ℝ) ≤ C₁ * (σ t : ℝ) + C₁ := hτ_le t
      _ ≤ max C₁ C₂ * (σ t : ℝ) + max C₁ C₂ := by gcongr <;> exact le_max_left _ _
  · calc (σ t : ℝ) ≤ C₂ * (τ t : ℝ) + C₂ := hσ_le t
      _ ≤ max C₁ C₂ * (τ t : ℝ) + max C₁ C₂ := by gcongr <;> exact le_max_right _ _

private lemma pow_sq_bound_of_one_lt {K₁ ε C : ℝ} (hK₁ : 1 < K₁) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ C ^ 2 ≤ (K₁ ^ (ε / 2)) ^ n := by
  have hbase : 1 < K₁ ^ (ε / 2) := Real.one_lt_rpow hK₁ (half_pos hε)
  obtain ⟨m, hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt hbase).eventually_ge_atTop (C ^ 2) |>.exists
  exact ⟨max m 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
    hm.trans (pow_le_pow_right₀ hbase.le (le_max_left _ _))⟩

private lemma hasPropP_of_weightEquiv {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) (heq : WeightEquiv σ τ) {γ : ℝ}
    (h : HasPropP σ γ) : HasPropP τ γ := by
  obtain ⟨C, hC, hτ_le, hσ_le⟩ := weightEquiv_common_bound hσ hτ heq
  obtain ⟨K₁, hK₁, ε, hε, H₁, hH₁, hbound⟩ := (hasPropP_iff_exists_bound hσ γ).1 h
  have hK₁0 : 0 < K₁ := zero_lt_one.trans hK₁
  obtain ⟨n, hn0, hpowC⟩ := pow_sq_bound_of_one_lt (C := C) hK₁ hε.1
  set K := K₁ ^ n
  have hK : 1 < K := one_lt_pow₀ hK₁ hn0.ne'
  have hK0 : 0 < K := zero_lt_one.trans hK
  obtain ⟨Hn, hHn, hbn⟩ :=
    iterate_hasPropP_bound (Real.one_lt_rpow hK₁ (sub_pos.2 hε.2)) hH₁ hbound n
  have hpos1 : 0 ≤ C ^ 2 * (K₁ ^ (1 - ε)) ^ n := by positivity
  have hpos2 : 0 ≤ C * Hn := by positivity
  refine (hasPropP_iff_exists_bound hτ γ).2 ⟨K, hK, ε / 2, ⟨half_pos hε.1, by linarith [hε.2]⟩,
    C ^ 2 * (K₁ ^ (1 - ε)) ^ n + C * Hn + C, by linarith, fun t ↦ ?_⟩
  have hcoef : C ^ 2 * (K₁ ^ (1 - ε)) ^ n ≤ K ^ (1 - ε / 2) := by
    have h1 : (K₁ ^ (ε / 2)) ^ n = K ^ (ε / 2) := rpow_natCast_comm hK₁0.le n (ε / 2)
    have h2 : (K₁ ^ (1 - ε)) ^ n = K ^ (1 - ε) := rpow_natCast_comm hK₁0.le n (1 - ε)
    calc C ^ 2 * (K₁ ^ (1 - ε)) ^ n
        ≤ K ^ (ε / 2) * K ^ (1 - ε) := by rw [← h1, ← h2]; gcongr
      _ = K ^ (ε / 2 + (1 - ε)) := (Real.rpow_add hK0 _ _).symm
      _ = K ^ (1 - ε / 2) := by ring_nf
  calc (τ (Real.toNNReal (K ^ γ) * t) : ℝ)
      ≤ C * (σ ((Real.toNNReal (K₁ ^ γ)) ^ n * t) : ℝ) + C := by
        rw [toNNReal_rpow_natCast hK₁0 n γ]; exact hτ_le _
    _ ≤ C * ((K₁ ^ (1 - ε)) ^ n * (σ t : ℝ) + Hn) + C := by gcongr; exact hbn t
    _ ≤ C * ((K₁ ^ (1 - ε)) ^ n * (C * (τ t : ℝ) + C) + Hn) + C := by gcongr; exact hσ_le t
    _ = C ^ 2 * (K₁ ^ (1 - ε)) ^ n * (τ t : ℝ) +
          (C ^ 2 * (K₁ ^ (1 - ε)) ^ n + C * Hn + C) := by ring
    _ ≤ K ^ (1 - ε / 2) * (τ t : ℝ) +
          (C ^ 2 * (K₁ ^ (1 - ε)) ^ n + C * Hn + C) := by gcongr

private lemma hasPropPBar_of_weightEquiv {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) (heq : WeightEquiv σ τ) {γ : ℝ}
    (h : HasPropPBar σ γ) : HasPropPBar τ γ := by
  obtain ⟨C, hC, hτ_le, hσ_le⟩ := weightEquiv_common_bound hσ hτ heq
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨A₁, hA₁, ε, hε, H₁, hH₁, hbound⟩ := (hasPropPBar_iff_exists_bound hσ γ).1 h
  have hA₁0 : 0 < A₁ := zero_lt_one.trans hA₁
  obtain ⟨n, hn0, hpowC⟩ := pow_sq_bound_of_one_lt (C := C) hA₁ hε.1
  set A := A₁ ^ n
  have hA : 1 < A := one_lt_pow₀ hA₁ hn0.ne'
  have hA0 : 0 < A := zero_lt_one.trans hA
  obtain ⟨Hn, hHn, hbn⟩ :=
    iterate_hasPropPBar_bound (Real.one_lt_rpow hA₁ (by linarith [hε.1])) hH₁ hbound n
  set H' := max ((A₁ ^ (1 + ε)) ^ n / C + Hn / C + 1) 1
  refine (hasPropPBar_iff_exists_bound hτ γ).2
    ⟨A, hA, ε / 2, ⟨half_pos hε.1, by linarith [hε.2]⟩, H', le_max_right _ _, fun t ↦ ?_⟩
  have hcoef : A ^ (1 + ε / 2) ≤ (A₁ ^ (1 + ε)) ^ n / C ^ 2 := by
    have h1 : (A₁ ^ (ε / 2)) ^ n = A ^ (ε / 2) := rpow_natCast_comm hA₁0.le n (ε / 2)
    have h2 : (A₁ ^ (1 + ε)) ^ n = A ^ (1 + ε) := rpow_natCast_comm hA₁0.le n (1 + ε)
    rw [h2, le_div_iff₀ (sq_pos_of_pos hC0)]
    calc A ^ (1 + ε / 2) * C ^ 2
        ≤ A ^ (1 + ε / 2) * A ^ (ε / 2) := by
          rw [← h1]; exact mul_le_mul_of_nonneg_left hpowC (Real.rpow_nonneg hA0.le _)
      _ = A ^ (1 + ε / 2 + ε / 2) := (Real.rpow_add hA0 _ _).symm
      _ = A ^ (1 + ε) := by ring_nf
  have h1 : (A₁ ^ (1 + ε)) ^ n * ((τ t : ℝ) / C - 1) - Hn ≤
      (σ ((Real.toNNReal (A₁ ^ γ)) ^ n * t) : ℝ) := by
    have hσt : (τ t : ℝ) / C - 1 ≤ (σ t : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hC0]; linarith [hτ_le t]
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hσt (by positivity)) Hn).trans (hbn t)
  have h2 : (σ ((Real.toNNReal (A₁ ^ γ)) ^ n * t) : ℝ) ≤
      C * (τ (Real.toNNReal (A ^ γ) * t) : ℝ) + C := by
    rw [← toNNReal_rpow_natCast hA₁0 n γ]; exact hσ_le _
  have h3 : ((A₁ ^ (1 + ε)) ^ n * ((τ t : ℝ) / C - 1) - Hn - C) / C ≤
      (τ (Real.toNNReal (A ^ γ) * t) : ℝ) := by
    rw [div_le_iff₀ hC0]; linarith [h1, h2]
  have h4 : ((A₁ ^ (1 + ε)) ^ n * ((τ t : ℝ) / C - 1) - Hn - C) / C =
      ((A₁ ^ (1 + ε)) ^ n / C ^ 2) * (τ t : ℝ) - ((A₁ ^ (1 + ε)) ^ n / C + Hn / C + 1) := by
    field_simp [hC0.ne']; ring
  rw [h4] at h3
  have hH' : (A₁ ^ (1 + ε)) ^ n / C + Hn / C + 1 ≤ H' := le_max_left _ _
  calc A ^ (1 + ε / 2) * (τ t : ℝ) - H'
      ≤ ((A₁ ^ (1 + ε)) ^ n / C ^ 2) * (τ t : ℝ) - H' := by gcongr
    _ ≤ ((A₁ ^ (1 + ε)) ^ n / C ^ 2) * (τ t : ℝ) - ((A₁ ^ (1 + ε)) ^ n / C + Hn / C + 1) := by
        gcongr
    _ ≤ (τ (Real.toNNReal (A ^ γ) * t) : ℝ) := h3

lemma gammaIndex_congr {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (heq : WeightEquiv σ τ) : gammaIndex σ = gammaIndex τ := by
  simp only [gammaIndex_def]
  congr 1
  ext x
  constructor <;> rintro ⟨γ, hγ, hP, rfl⟩
  · exact ⟨γ, hγ, hasPropP_of_weightEquiv hσ hτ heq hP, rfl⟩
  · exact ⟨γ, hγ, hasPropP_of_weightEquiv hτ hσ heq.symm hP, rfl⟩

lemma gammaBarIndex_congr {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (heq : WeightEquiv σ τ) : gammaBarIndex σ = gammaBarIndex τ := by
  simp only [gammaBarIndex_def]
  congr 1
  ext x
  constructor <;> rintro ⟨γ, hγ, hP, rfl⟩
  · exact ⟨γ, hγ, hasPropPBar_of_weightEquiv hσ hτ heq hP, rfl⟩
  · exact ⟨γ, hγ, hasPropPBar_of_weightEquiv hτ hσ heq.symm hP, rfl⟩

/-! ### Braun–Meise–Taylor conditions `(ω_1)` and `(ω_6)` (Remark 2.3) -/

/-- Braun–Meise–Taylor condition `(ω_1)`: `∃ L ≥ 1, ∀ t ≥ 0, ω(2t) ≤ L ω(t) + L`. -/
def HasOmega1 (ω : ℝ≥0 → ℝ≥0) : Prop :=
  ∃ L ≥ (1 : ℝ), ∀ t : ℝ≥0, (ω (2 * t) : ℝ) ≤ L * (ω t : ℝ) + L

lemma hasOmega1_def (ω : ℝ≥0 → ℝ≥0) :
    HasOmega1 ω = (∃ L ≥ (1 : ℝ), ∀ t : ℝ≥0, (ω (2 * t) : ℝ) ≤ L * (ω t : ℝ) + L) := rfl

@[simp, grind =] lemma hasOmega1_iff (ω : ℝ≥0 → ℝ≥0) :
    HasOmega1 ω ↔ ∃ L ≥ (1 : ℝ), ∀ t : ℝ≥0, (ω (2 * t) : ℝ) ≤ L * (ω t : ℝ) + L := Iff.rfl

lemma hasOmega1_iff_isBigO {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) :
    HasOmega1 ω ↔ (fun t ↦ (ω (2 * t) : ℝ)) =O[atTop] (fun t ↦ (ω t : ℝ)) := by
  have h2ω : IsWeightFun (fun t ↦ ω (2 * t)) :=
    ⟨fun _ _ ht ↦ hω.monotone (by gcongr),
     hω.tendsto_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))⟩
  simpa [HasOmega1, WeightPreceq] using (weightPreceq_iff_exists_single hω h2ω).symm

lemma HasOmega1.iterate {ω : ℝ≥0 → ℝ≥0} (h : HasOmega1 ω) (n : ℕ) :
    ∃ L ≥ (1 : ℝ), ∀ t : ℝ≥0, (ω (2 ^ n * t) : ℝ) ≤ L * (ω t : ℝ) + L := by
  obtain ⟨L, hL, hbound⟩ := h
  induction n with
  | zero => exact ⟨1, le_rfl, fun t ↦ by simp⟩
  | succ n ih =>
    obtain ⟨Ln, hLn, hbn⟩ := ih
    refine ⟨L * Ln + L, by nlinarith, fun t ↦ ?_⟩
    rw [pow_succ', mul_assoc]
    calc (ω (2 * (2 ^ n * t)) : ℝ) ≤ L * (ω (2 ^ n * t) : ℝ) + L := hbound _
      _ ≤ L * (Ln * (ω t : ℝ) + Ln) + L := by gcongr; exact hbn t
      _ = (L * Ln) * (ω t : ℝ) + (L * Ln + L) := by ring
      _ ≤ (L * Ln + L) * (ω t : ℝ) + (L * Ln + L) := by gcongr; linarith

lemma hasOmega1_iff_gammaIndex_pos {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) :
    HasOmega1 ω ↔ 0 < gammaIndex ω := by
  constructor
  · rintro ⟨L, hL, hbound⟩
    set K := (L + 1) ^ 2
    have hK : 1 < K := by dsimp only [K]; nlinarith
    have hK0 : 0 < K := zero_lt_one.trans hK
    have hlogK : 0 < Real.log K := Real.log_pos hK
    set γ := Real.log 2 / Real.log K
    have hγ : 0 < γ := div_pos (Real.log_pos (by norm_num)) hlogK
    have hKpow : Real.toNNReal (K ^ γ) = 2 := by
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg hK0.le γ), Real.rpow_def_of_pos hK0,
        mul_comm, div_mul_cancel₀ _ hlogK.ne', Real.exp_log (by norm_num)]
      norm_num
    have hKr : K ^ (1 - (1 / 2 : ℝ)) = L + 1 := by
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h12, ← Real.sqrt_eq_rpow]; exact Real.sqrt_sq (by linarith)
    have hP : HasPropP ω γ := (hasPropP_iff_exists_bound hω γ).2
      ⟨K, hK, 1 / 2, ⟨by norm_num, by norm_num⟩, L, hL, fun t ↦ by
        rw [hKpow, hKr]; calc (ω (2 * t) : ℝ) ≤ L * (ω t : ℝ) + L := hbound t
          _ ≤ (L + 1) * (ω t : ℝ) + L := by gcongr; linarith⟩
    exact lt_trans (ENNReal.ofReal_pos.2 hγ) ((ofReal_lt_gammaIndex_iff hω hγ).2 hP)
  · intro hpos
    rw [gammaIndex_def, lt_sSup_iff] at hpos
    obtain ⟨_, ⟨γ, hγ, hP, rfl⟩, _⟩ := hpos
    obtain ⟨K, hK, ε, hε, H, hH, hbound⟩ := (hasPropP_iff_exists_bound hω γ).1 hP
    have hK0 : 0 < K := zero_lt_one.trans hK
    have hKγ : 1 < K ^ γ := Real.one_lt_rpow hK hγ
    set n := ⌊Real.log 2 / Real.log (K ^ γ)⌋₊ + 1
    have hlt_n : Real.log 2 < (n : ℝ) * Real.log (K ^ γ) := by
      have hlt := Nat.lt_floor_add_one (Real.log 2 / Real.log (K ^ γ))
      rw [← Nat.cast_add_one] at hlt
      exact (div_lt_iff₀ (Real.log_pos hKγ)).1 hlt
    have h2_lt : (2 : ℝ) < (K ^ γ) ^ n := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast (K ^ γ) n,
        Real.rpow_def_of_pos (zero_lt_one.trans hKγ), mul_comm]
      exact Real.exp_lt_exp.2 hlt_n
    have h2_nn : (2 : ℝ≥0) ≤ (Real.toNNReal (K ^ γ)) ^ n := by
      rw [← toNNReal_rpow_natCast hK0 n γ, ← NNReal.coe_le_coe, NNReal.coe_ofNat,
        Real.coe_toNNReal _ (Real.rpow_nonneg (pow_nonneg hK0.le n) γ),
        ← rpow_natCast_comm hK0.le n γ]
      exact h2_lt.le
    obtain ⟨Hn, hHn, hbn⟩ :=
      iterate_hasPropP_bound (Real.one_lt_rpow hK (sub_pos.2 hε.2)) hH hbound n
    refine ⟨max ((K ^ (1 - ε)) ^ n) Hn, le_trans hHn (le_max_right _ _), fun t ↦ ?_⟩
    calc (ω (2 * t) : ℝ) ≤ (ω ((Real.toNNReal (K ^ γ)) ^ n * t) : ℝ) :=
          NNReal.coe_le_coe.2 (hω.monotone (by gcongr))
      _ ≤ (K ^ (1 - ε)) ^ n * (ω t : ℝ) + Hn := hbn t
      _ ≤ max ((K ^ (1 - ε)) ^ n) Hn * (ω t : ℝ) + max ((K ^ (1 - ε)) ^ n) Hn := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]

/-- Braun–Meise–Taylor condition `(ω_6)`: `∃ H ≥ 1, ∀ t ≥ 0, 2 ω(t) ≤ ω(Ht) + H`. -/
def HasOmega6 (ω : ℝ≥0 → ℝ≥0) : Prop :=
  ∃ H ≥ (1 : ℝ), ∀ t : ℝ≥0, 2 * (ω t : ℝ) ≤ (ω (Real.toNNReal H * t) : ℝ) + H

lemma hasOmega6_def (ω : ℝ≥0 → ℝ≥0) :
    HasOmega6 ω = (∃ H ≥ (1 : ℝ), ∀ t : ℝ≥0, 2 * (ω t : ℝ) ≤ (ω (Real.toNNReal H * t) : ℝ) + H) :=
  rfl

@[simp, grind =] lemma hasOmega6_iff (ω : ℝ≥0 → ℝ≥0) :
    HasOmega6 ω ↔ ∃ H ≥ (1 : ℝ), ∀ t : ℝ≥0, 2 * (ω t : ℝ) ≤ (ω (Real.toNNReal H * t) : ℝ) + H :=
  Iff.rfl

lemma HasOmega6.iterate {ω : ℝ≥0 → ℝ≥0} (hω : Monotone ω) (h : HasOmega6 ω) (n : ℕ) :
    ∃ H ≥ (1 : ℝ), ∀ t : ℝ≥0, (2 : ℝ) ^ n * (ω t : ℝ) ≤ (ω (Real.toNNReal H * t) : ℝ) + H := by
  obtain ⟨H₀, hH₀, hbound⟩ := h
  induction n with
  | zero => exact ⟨1, le_rfl, fun t ↦ by simp⟩
  | succ n ih =>
    obtain ⟨Hn, hHn, hbn⟩ := ih
    set H := max (Hn * H₀) (Hn + 2 ^ n * H₀)
    refine ⟨H, le_trans (by nlinarith) (le_max_left _ _), fun t ↦ ?_⟩
    have hmul : Real.toNNReal Hn * Real.toNNReal H₀ ≤ Real.toNNReal H := by
      rw [← Real.toNNReal_mul (zero_le_one.trans hHn)]
      exact Real.toNNReal_le_toNNReal (le_max_left _ _)
    have hadd : Hn + 2 ^ n * H₀ ≤ H := le_max_right _ _
    calc (2 : ℝ) ^ (n + 1) * (ω t : ℝ) = (2 : ℝ) ^ n * (2 * (ω t : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ n * ((ω (Real.toNNReal H₀ * t) : ℝ) + H₀) := by gcongr; exact hbound t
      _ ≤ ((ω (Real.toNNReal Hn * (Real.toNNReal H₀ * t)) : ℝ) + Hn) + 2 ^ n * H₀ := by
          have hstep := hbn (Real.toNNReal H₀ * t); linarith
      _ = (ω ((Real.toNNReal Hn * Real.toNNReal H₀) * t) : ℝ) + (Hn + 2 ^ n * H₀) := by
          rw [mul_assoc, add_assoc]
      _ ≤ (ω (Real.toNNReal H * t) : ℝ) + H := by gcongr; exact hω (by gcongr)

lemma hasOmega6_iff_gammaBarIndex_lt_top {ω : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) :
    HasOmega6 ω ↔ gammaBarIndex ω < ⊤ := by
  constructor
  · intro h6
    obtain ⟨H, hH, hbound⟩ := h6.iterate hω.monotone 2
    set γ := Real.log (H + 1) / Real.log 2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hγ : 0 < γ := div_pos (Real.log_pos (by linarith)) hlog2
    have h2γ : (2 : ℝ) ^ γ = H + 1 := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm, div_mul_cancel₀ _ hlog2.ne',
        Real.exp_log (by linarith)]
    have hHM : Real.toNNReal H ≤ Real.toNNReal ((2 : ℝ) ^ γ) := by
      rw [h2γ]; exact Real.toNNReal_le_toNNReal (by linarith)
    have h2pow : (2 : ℝ) ^ (1 + (1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hPBar : HasPropPBar ω γ := (hasPropPBar_iff_exists_bound hω γ).2
      ⟨2, by norm_num, 1 / 2, ⟨by norm_num, by norm_num⟩, H, hH, fun t ↦ by
        have h1 : (2 : ℝ) ^ (1 + (1 / 2 : ℝ)) * (ω t : ℝ) - H ≤ (2 : ℝ) ^ 2 * (ω t : ℝ) - H := by
          gcongr
        have h3 : (ω (Real.toNNReal H * t) : ℝ) ≤ (ω (Real.toNNReal ((2 : ℝ) ^ γ) * t) : ℝ) :=
          NNReal.coe_le_coe.2 (hω.monotone (by gcongr))
        linarith [hbound t]⟩
    exact lt_of_le_of_lt (sInf_le ⟨γ, hγ, hPBar, rfl⟩) ENNReal.ofReal_lt_top
  · intro hlt
    rw [gammaBarIndex_def, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨γ, hγ, hPBar, rfl⟩, _⟩ := hlt
    obtain ⟨A, hA, ε, hε, H₁, hH₁, hbound⟩ := (hasPropPBar_iff_exists_bound hω γ).1 hPBar
    have hA0 : 0 < A := zero_lt_one.trans hA
    have hc : 1 < A ^ (1 + ε) := Real.one_lt_rpow hA (by linarith [hε.1])
    obtain ⟨m, hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt hc).eventually_ge_atTop 2 |>.exists
    set n := max m 1
    have hpow2 : 2 ≤ (A ^ (1 + ε)) ^ n := hm.trans (pow_le_pow_right₀ hc.le (le_max_left _ _))
    obtain ⟨Hn, hHn, hbn⟩ := iterate_hasPropPBar_bound hc hH₁ hbound n
    set H := max ((A ^ γ) ^ n) Hn
    refine ⟨H, le_trans hHn (le_max_right _ _), fun t ↦ ?_⟩
    have hr_le : (Real.toNNReal (A ^ γ)) ^ n ≤ Real.toNNReal H := by
      rw [← toNNReal_rpow_natCast hA0 n γ]
      exact Real.toNNReal_le_toNNReal
        (((rpow_natCast_comm hA0.le n γ).symm).trans_le (le_max_left _ _))
    have h1 : 2 * (ω t : ℝ) ≤ (A ^ (1 + ε)) ^ n * (ω t : ℝ) := by gcongr
    have h2 : (A ^ (1 + ε)) ^ n * (ω t : ℝ) - Hn ≤ (ω (Real.toNNReal H * t) : ℝ) :=
      (hbn t).trans (NNReal.coe_le_coe.2 (hω.monotone (by gcongr)))
    linarith [le_max_right ((A ^ γ) ^ n) Hn]

/-! ### Exact indices for `idRpow` and slowly varying weights (Remark 2.4) -/

private lemma idRpow_ratio_eventuallyEq (α γ : ℝ) {K : ℝ} (hK : 1 < K) :
    (fun t : ℝ≥0 ↦
      ENNReal.ofReal ((idRpow α (Real.toNNReal (K ^ γ) * t) : ℝ) / (idRpow α t : ℝ))) =ᶠ[atTop]
      fun _ ↦ ENNReal.ofReal (K ^ (γ / α)) := by
  have hK0 : 0 < K := zero_lt_one.trans hK
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 ht
  have h1 : (idRpow α t : ℝ) = (t : ℝ) ^ (1 / α) := rfl
  have h2 : (idRpow α (Real.toNNReal (K ^ γ) * t) : ℝ) =
      (K ^ γ) ^ (1 / α) * (t : ℝ) ^ (1 / α) := by
    simp only [idRpow_apply, NNReal.coe_rpow, NNReal.coe_mul]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg hK0.le γ),
      Real.mul_rpow (Real.rpow_nonneg hK0.le γ) htR.le]
  rw [h1, h2, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos htR _).ne',
    ← Real.rpow_mul hK0.le, mul_one_div]

private lemma hasPropP_idRpow_iff {α γ : ℝ} (hα : 0 < α) :
    HasPropP (idRpow α) γ ↔ γ < α := by
  constructor
  · rintro ⟨K, hK, hlim⟩
    rw [Filter.limsup_congr (idRpow_ratio_eventuallyEq α γ hK), Filter.limsup_const] at hlim
    have hlt := (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hK)).1 hlim
    refine (div_lt_one hα).1 ?_
    by_contra hge
    push Not at hge
    have hle := Real.rpow_le_rpow_of_exponent_le hK.le hge
    rw [Real.rpow_one] at hle
    exact not_lt_of_ge hle hlt
  · intro hlt
    refine ⟨2, by norm_num, ?_⟩
    rw [Filter.limsup_congr (idRpow_ratio_eventuallyEq α γ (by norm_num : (1 : ℝ) < 2)),
      Filter.limsup_const]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ((div_lt_one hα).2 hlt)

private lemma hasPropPBar_idRpow_iff {α γ : ℝ} (hα : 0 < α) :
    HasPropPBar (idRpow α) γ ↔ α < γ := by
  constructor
  · rintro ⟨A, hA, hlim⟩
    rw [Filter.liminf_congr (idRpow_ratio_eventuallyEq α γ hA), Filter.liminf_const] at hlim
    have hlt := (ENNReal.ofReal_lt_ofReal_iff
      (Real.rpow_pos_of_pos (zero_lt_one.trans hA) _)).1 hlim
    refine (one_lt_div hα).1 ?_
    by_contra hle
    push Not at hle
    have hle' := Real.rpow_le_rpow_of_exponent_le hA.le hle
    rw [Real.rpow_one] at hle'
    exact not_lt_of_ge hle' hlt
  · intro hlt
    refine ⟨2, by norm_num, ?_⟩
    rw [Filter.liminf_congr (idRpow_ratio_eventuallyEq α γ (by norm_num : (1 : ℝ) < 2)),
      Filter.liminf_const]
    apply (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by norm_num) _)).2
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ((one_lt_div hα).2 hlt)

lemma gammaIndex_idRpow {α : ℝ} (hα : 0 < α) :
    gammaIndex (idRpow α) = ENNReal.ofReal α := by
  apply le_antisymm
  · rw [gammaIndex_def]
    refine sSup_le ?_
    rintro _ ⟨γ, _, hP, rfl⟩
    exact ENNReal.ofReal_le_ofReal ((hasPropP_idRpow_iff hα).1 hP).le
  · refine le_of_forall_lt fun x hx ↦ ?_
    have hx_ne : x ≠ ⊤ := (lt_of_lt_of_le hx ENNReal.ofReal_lt_top.le).ne
    have hx_lt : x.toReal < α := ENNReal.toReal_lt_of_lt_ofReal hx
    have hx0 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
    set γ := (x.toReal + α) / 2
    have hγ : 0 < γ := by dsimp only [γ]; linarith
    have hγ_lt : γ < α := by dsimp only [γ]; linarith
    have hx_lt_γ : x < ENNReal.ofReal γ := by
      rw [← ENNReal.ofReal_toReal hx_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hγ).2 (by dsimp only [γ]; linarith)
    rw [gammaIndex_def]
    exact hx_lt_γ.trans_le (le_sSup ⟨γ, hγ, (hasPropP_idRpow_iff hα).2 hγ_lt, rfl⟩)

lemma gammaBarIndex_idRpow {α : ℝ} (hα : 0 < α) :
    gammaBarIndex (idRpow α) = ENNReal.ofReal α := by
  apply le_antisymm
  · refine le_of_forall_gt fun x hx ↦ ?_
    rw [gammaBarIndex_def]
    rcases eq_or_ne x ⊤ with rfl | hx_ne
    · refine lt_of_le_of_lt (sInf_le ⟨α + 1, by linarith,
        (hasPropPBar_idRpow_iff hα).2 (by linarith), rfl⟩) ENNReal.ofReal_lt_top
    · have hx_pos : 0 < x.toReal :=
        ENNReal.toReal_pos (lt_of_le_of_lt bot_le hx).ne' hx_ne
      have hα_lt : α < x.toReal := by
        rw [← ENNReal.ofReal_toReal hx_ne] at hx
        exact (ENNReal.ofReal_lt_ofReal_iff hx_pos).1 hx
      set γ := (α + x.toReal) / 2
      have hαγ : α < γ := by dsimp only [γ]; linarith
      have hγx : ENNReal.ofReal γ < x := by
        rw [← ENNReal.ofReal_toReal hx_ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hx_pos).2 (by dsimp only [γ]; linarith)
      exact lt_of_le_of_lt (sInf_le ⟨γ, hα.trans hαγ,
        (hasPropPBar_idRpow_iff hα).2 hαγ, rfl⟩) hγx
  · rw [gammaBarIndex_def]
    refine le_sInf ?_
    rintro _ ⟨γ, _, hPBar, rfl⟩
    exact ENNReal.ofReal_le_ofReal ((hasPropPBar_idRpow_iff hα).1 hPBar).le

lemma gammaIndex_eq_top_of_isSlowlyVaryingWeight {ω : ℝ≥0 → ℝ≥0}
    (hω : IsWeightFun ω) (hsv : IsSlowlyVaryingWeight ω) : gammaIndex ω = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun x hx ↦ ?_
  have hx_ne : x ≠ ⊤ := hx.ne
  have hx0 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  set γ := x.toReal + 1
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  have hK0 : (0 : ℝ≥0) < Real.toNNReal ((2 : ℝ) ^ γ) :=
    Real.toNNReal_pos.2 (Real.rpow_pos_of_pos (by norm_num) γ)
  have htend : Tendsto
      (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal ((2 : ℝ) ^ γ) * t) : ℝ) / (ω t : ℝ)))
      atTop (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal (hsv _ hK0)
  have hlim : Filter.limsup
      (fun t : ℝ≥0 ↦ ENNReal.ofReal ((ω (Real.toNNReal ((2 : ℝ) ^ γ) * t) : ℝ) / (ω t : ℝ)))
      atTop < ENNReal.ofReal 2 := by
    rw [htend.limsup_eq, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have hx_lt : x < ENNReal.ofReal γ := by
    rw [← ENNReal.ofReal_toReal hx_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hγ).2 (by dsimp only [γ]; linarith)
  exact hx_lt.trans ((ofReal_lt_gammaIndex_iff hω hγ).2 ⟨2, by norm_num, hlim⟩)

lemma gammaBarIndex_eq_top_of_isSlowlyVaryingWeight {ω : ℝ≥0 → ℝ≥0}
    (hω : IsWeightFun ω) (hsv : IsSlowlyVaryingWeight ω) : gammaBarIndex ω = ⊤ := by
  rw [eq_top_iff, ← gammaIndex_eq_top_of_isSlowlyVaryingWeight hω hsv]
  exact gammaIndex_le_gammaBarIndex hω

lemma gammaIndex_logPlus : gammaIndex logPlus = ⊤ :=
  gammaIndex_eq_top_of_isSlowlyVaryingWeight isWeightFun_logPlus isSlowlyVaryingWeight_logPlus

lemma gammaBarIndex_logPlus : gammaBarIndex logPlus = ⊤ :=
  gammaBarIndex_eq_top_of_isSlowlyVaryingWeight isWeightFun_logPlus isSlowlyVaryingWeight_logPlus

end Papers.arxiv_2505_07497

end


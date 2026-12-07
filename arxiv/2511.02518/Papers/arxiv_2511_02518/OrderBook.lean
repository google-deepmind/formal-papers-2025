module

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulin Aubert, Etienne Chevalier, Vathana
   Ly Vath, "Option market making with hedging-induced market impact", arXiv:2511.02518 (v2),
   https://arxiv.org/abs/2511.02518, DOI: https://doi.org/10.1080/1350486X.2026.2671725.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Order Book Representation and Generalized Inverses

Formalization of the static limit-order-book model, cumulative liquidity functions, and
generalized inverses from Paulin Aubert, Etienne Chevalier, and Vathana Ly Vath, *Option market
making with hedging-induced market impact* (`main.tex`,
`arXiv:2511.02518v2`, §2.1.1).

## Main declarations

- **Assumptions**: `IsIntegrableOrderBook`, `IsRightTruncatedOrderBook`,
  `IsAdmissibleOrderBook`, and integrability extraction helpers.
- **Cumulative liquidity**: `cumLiquidityBid`, `cumLiquidityAsk`, `totalLiquidityAsk`,
  non-negativity, monotonicity, continuity, saturation, and display bounds.
- **Generalized inverses**: `invLiquidityBid`, `invLiquidityAsk`, Galois correspondences, exact
  right-inverse identities, monotonicity, bounds, and interval integrability.

## Source correspondence

- `\label{ASS:market_making_orderbook_integrability}` (`main.tex` Assumption 2.1):
  `IsIntegrableOrderBook`, `isIntegrableOrderBook_def`, `isIntegrableOrderBook_iff`.
- `\label{ASS:market_making_right_truncated_depth}` (`main.tex` Assumption 2.2):
  `IsRightTruncatedOrderBook`, `isRightTruncatedOrderBook_def`, `isRightTruncatedOrderBook_iff`,
  `IsAdmissibleOrderBook`.
- `\label{EQN:market_making_cumulative_dist_function_bid}`,
  `\label{EQN:market_making_cumulative_dist_function_ask}` (`main.tex` §2.1.1):
  `cumLiquidityBid`, `cumLiquidityAsk`, `totalLiquidityAsk`, `cumLiquidityBid_bounds`,
  `cumLiquidityAsk_bounds`.
- `\label{DEF:market_making_inverse}`, `\label{EQN:market_making_phi_inv}` (`main.tex` Def. 2.1):
  `invLiquidityBid`, `invLiquidityAsk`, `invLiquidityBid_le_iff`, `invLiquidityAsk_le_iff`,
  `cumLiquidityBid_invLiquidityBid`, `cumLiquidityAsk_invLiquidityAsk`, `invLiquidityBid_mem_Icc`,
  `invLiquidityBid_le_self`, `invLiquidityAsk_mem_Icc`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2511_02518

/-! ### Order book integrability and right-truncation assumptions -/

section Assumptions

/-- Integrability and non-negativity conditions for a pair of bid and ask order book densities
`(fB, fA)`: `fB ≥ 0` on `(-∞, 0]`, `fA ≥ 0` on `[0, ∞)`, `(1 + |u|) * fB u` is integrable on
`(-∞, 0]`, and `(1 + u) * fA u` is integrable on `[0, ∞)`. -/
def IsIntegrableOrderBook (fB fA : ℝ → ℝ) : Prop :=
  (∀ u ≤ 0, 0 ≤ fB u) ∧ (∀ u ≥ 0, 0 ≤ fA u) ∧
    IntegrableOn (fun u ↦ (1 + |u|) * fB u) (Iic 0) volume ∧
    IntegrableOn (fun u ↦ (1 + u) * fA u) (Ici 0) volume

/-- Definitional unfolding of `IsIntegrableOrderBook`. -/
theorem isIntegrableOrderBook_def (fB fA : ℝ → ℝ) :
    IsIntegrableOrderBook fB fA =
      ((∀ u ≤ 0, 0 ≤ fB u) ∧ (∀ u ≥ 0, 0 ≤ fA u) ∧
        IntegrableOn (fun u ↦ (1 + |u|) * fB u) (Iic 0) volume ∧
        IntegrableOn (fun u ↦ (1 + u) * fA u) (Ici 0) volume) := by
  rfl

/-- Characterization of `IsIntegrableOrderBook`. -/
@[simp, grind =]
theorem isIntegrableOrderBook_iff {fB fA : ℝ → ℝ} :
    IsIntegrableOrderBook fB fA ↔
      (∀ u ≤ 0, 0 ≤ fB u) ∧ (∀ u ≥ 0, 0 ≤ fA u) ∧
        IntegrableOn (fun u ↦ (1 + |u|) * fB u) (Iic 0) volume ∧
        IntegrableOn (fun u ↦ (1 + u) * fA u) (Ici 0) volume :=
  Iff.rfl

/-- Non-negativity of the bid density on `(-∞, 0]`. -/
theorem IsIntegrableOrderBook.nonneg_bid {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA)
    {u : ℝ} (hu : u ≤ 0) : 0 ≤ fB u := h.1 u hu

/-- Non-negativity of the ask density on `[0, ∞)`. -/
theorem IsIntegrableOrderBook.nonneg_ask {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ fA u := h.2.1 u hu

/-- Integrability of the bid density `fB` on `(-∞, 0]`. -/
theorem IsIntegrableOrderBook.integrableOn_bid {fB fA : ℝ → ℝ}
    (h : IsIntegrableOrderBook fB fA) : IntegrableOn fB (Iic 0) volume := by
  have hmeas : AEStronglyMeasurable fB (volume.restrict (Iic 0)) := by
    have hmul : AEStronglyMeasurable (fun u ↦ (1 + |u|)⁻¹ * ((1 + |u|) * fB u))
        (volume.restrict (Iic 0)) :=
      (measurable_const.add continuous_abs.measurable).inv.aestronglyMeasurable.mul
        h.2.2.1.aestronglyMeasurable
    refine hmul.congr (ae_of_all _ fun u ↦ ?_)
    have hpos : 1 + |u| ≠ 0 := by positivity
    field_simp [hpos]
  refine h.2.2.1.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Iic fun u hu ↦ ?_)
  rw [Real.norm_of_nonneg (h.nonneg_bid hu)]
  nlinarith [h.nonneg_bid hu, abs_nonneg u]

/-- Integrability of the ask density `fA` on `[0, ∞)`. -/
theorem IsIntegrableOrderBook.integrableOn_ask {fB fA : ℝ → ℝ}
    (h : IsIntegrableOrderBook fB fA) : IntegrableOn fA (Ici 0) volume := by
  have hmeas : AEStronglyMeasurable fA (volume.restrict (Ici 0)) := by
    have hmul : AEStronglyMeasurable (fun u ↦ (1 + u)⁻¹ * ((1 + u) * fA u))
        (volume.restrict (Ici 0)) :=
      (measurable_const.add measurable_id).inv.aestronglyMeasurable.mul
        h.2.2.2.aestronglyMeasurable
    refine hmul.congr (ae_restrict_of_forall_mem measurableSet_Ici fun u (hu : 0 ≤ u) ↦ ?_)
    have hpos : 1 + u ≠ 0 := by linarith
    field_simp [hpos]
  refine h.2.2.2.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ici fun u (hu : 0 ≤ u) ↦ ?_)
  rw [Real.norm_of_nonneg (h.nonneg_ask hu)]
  nlinarith [h.nonneg_ask hu]

/-- Integrability of `fB` on `(-x, 0]` for every `x : ℝ`. -/
theorem IsIntegrableOrderBook.integrableOn_bid_Ioc {fB fA : ℝ → ℝ}
    (h : IsIntegrableOrderBook fB fA) (x : ℝ) : IntegrableOn fB (Ioc (-x) 0) volume :=
  h.integrableOn_bid.mono_set fun _ hu ↦ hu.2

/-- Integrability of `fA` on `(0, x]` for every `x : ℝ`. -/
theorem IsIntegrableOrderBook.integrableOn_ask_Ioc {fB fA : ℝ → ℝ}
    (h : IsIntegrableOrderBook fB fA) (x : ℝ) : IntegrableOn fA (Ioc 0 x) volume :=
  h.integrableOn_ask.mono_set fun _ hu ↦ hu.1.le

/-- Integrability of `u ↦ u * fB u` on `(-∞, 0]`. -/
theorem IsIntegrableOrderBook.integrableOn_mul_bid {fB fA : ℝ → ℝ}
    (h : IsIntegrableOrderBook fB fA) : IntegrableOn (fun u ↦ u * fB u) (Iic 0) volume := by
  refine h.2.2.1.mono' (measurable_id.aestronglyMeasurable.mul
      h.integrableOn_bid.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Iic fun u hu ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg_bid hu)]
  nlinarith [h.nonneg_bid hu, abs_nonneg u]

/-- Integrability of `u ↦ u * fA u` on `[0, ∞)`. -/
theorem IsIntegrableOrderBook.integrableOn_mul_ask {fB fA : ℝ → ℝ}
    (h : IsIntegrableOrderBook fB fA) : IntegrableOn (fun u ↦ u * fA u) (Ici 0) volume := by
  refine h.2.2.2.mono' (measurable_id.aestronglyMeasurable.mul
      h.integrableOn_ask.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ici fun u (hu : 0 ≤ u) ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg hu (h.nonneg_ask hu))]
  nlinarith [h.nonneg_ask hu]

/-- Integrability of `u ↦ u * fB u` on `(-x, 0]` for every `x : ℝ`. -/
theorem IsIntegrableOrderBook.integrableOn_mul_bid_Ioc {fB fA : ℝ → ℝ}
    (h : IsIntegrableOrderBook fB fA) (x : ℝ) :
    IntegrableOn (fun u ↦ u * fB u) (Ioc (-x) 0) volume :=
  h.integrableOn_mul_bid.mono_set fun _ hu ↦ hu.2

/-- Integrability of `u ↦ u * fA u` on `(0, x]` for every `x : ℝ`. -/
theorem IsIntegrableOrderBook.integrableOn_mul_ask_Ioc {fB fA : ℝ → ℝ}
    (h : IsIntegrableOrderBook fB fA) (x : ℝ) :
    IntegrableOn (fun u ↦ u * fA u) (Ioc 0 x) volume :=
  h.integrableOn_mul_ask.mono_set fun _ hu ↦ hu.1.le

/-- Integrability of `u ↦ (b + u) * fB u` on `(-x, 0]` for all `b, x : ℝ`. -/
theorem IsIntegrableOrderBook.integrableOn_add_mul_bid_Ioc {fB fA : ℝ → ℝ}
    (h : IsIntegrableOrderBook fB fA) (b x : ℝ) :
    IntegrableOn (fun u ↦ (b + u) * fB u) (Ioc (-x) 0) volume := by
  rw [show (fun u ↦ (b + u) * fB u) = fun u ↦ b * fB u + u * fB u by ext u; ring]
  exact ((h.integrableOn_bid_Ioc x).const_mul b).add (h.integrableOn_mul_bid_Ioc x)

/-- Integrability of `u ↦ (a + u) * fA u` on `(0, x]` for all `a, x : ℝ`. -/
theorem IsIntegrableOrderBook.integrableOn_add_mul_ask_Ioc {fB fA : ℝ → ℝ}
    (h : IsIntegrableOrderBook fB fA) (a x : ℝ) :
    IntegrableOn (fun u ↦ (a + u) * fA u) (Ioc 0 x) volume := by
  rw [show (fun u ↦ (a + u) * fA u) = fun u ↦ a * fA u + u * fA u by ext u; ring]
  exact ((h.integrableOn_ask_Ioc x).const_mul a).add (h.integrableOn_mul_ask_Ioc x)

/-- Right-truncated depth condition: `0 < UB`, `0 < UA`, `fB = 0` a.e. below `-UB`, and `fA = 0`
a.e. above `UA`. -/
def IsRightTruncatedOrderBook (fB fA : ℝ → ℝ) (UB UA : ℝ) : Prop :=
  0 < UB ∧ 0 < UA ∧
    (∀ᵐ u ∂volume, u < -UB → fB u = 0) ∧ (∀ᵐ u ∂volume, UA < u → fA u = 0)

/-- Definitional unfolding of `IsRightTruncatedOrderBook`. -/
theorem isRightTruncatedOrderBook_def (fB fA : ℝ → ℝ) (UB UA : ℝ) :
    IsRightTruncatedOrderBook fB fA UB UA =
      (0 < UB ∧ 0 < UA ∧
        (∀ᵐ u ∂volume, u < -UB → fB u = 0) ∧ (∀ᵐ u ∂volume, UA < u → fA u = 0)) := by
  rfl

/-- Characterization of `IsRightTruncatedOrderBook`. -/
@[simp, grind =]
theorem isRightTruncatedOrderBook_iff {fB fA : ℝ → ℝ} {UB UA : ℝ} :
    IsRightTruncatedOrderBook fB fA UB UA ↔
      0 < UB ∧ 0 < UA ∧
        (∀ᵐ u ∂volume, u < -UB → fB u = 0) ∧ (∀ᵐ u ∂volume, UA < u → fA u = 0) :=
  Iff.rfl

/-- Admissible order book condition combining integrability, non-negativity, and right-truncated
depth bounds `UB` and `UA`. -/
def IsAdmissibleOrderBook (fB fA : ℝ → ℝ) (UB UA : ℝ) : Prop :=
  IsIntegrableOrderBook fB fA ∧ IsRightTruncatedOrderBook fB fA UB UA

/-- Definitional unfolding of `IsAdmissibleOrderBook`. -/
theorem isAdmissibleOrderBook_def (fB fA : ℝ → ℝ) (UB UA : ℝ) :
    IsAdmissibleOrderBook fB fA UB UA =
      (IsIntegrableOrderBook fB fA ∧ IsRightTruncatedOrderBook fB fA UB UA) := by
  rfl

/-- Characterization of `IsAdmissibleOrderBook`. -/
@[simp, grind =]
theorem isAdmissibleOrderBook_iff {fB fA : ℝ → ℝ} {UB UA : ℝ} :
    IsAdmissibleOrderBook fB fA UB UA ↔
      IsIntegrableOrderBook fB fA ∧ IsRightTruncatedOrderBook fB fA UB UA :=
  Iff.rfl

/-- Projection from `IsAdmissibleOrderBook` to `IsIntegrableOrderBook`. -/
theorem IsAdmissibleOrderBook.integrable {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) : IsIntegrableOrderBook fB fA :=
  h.1

/-- Projection from `IsAdmissibleOrderBook` to `IsRightTruncatedOrderBook`. -/
theorem IsAdmissibleOrderBook.rightTruncated {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) : IsRightTruncatedOrderBook fB fA UB UA :=
  h.2

end Assumptions

/-! ### Cumulative liquidity functions -/

section CumulativeLiquidity

/-- Cumulative bid-side liquidity up to depth `x`: `∫ u in Ioc (-x) 0, fB u`. -/
def cumLiquidityBid (fB : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in Ioc (-x) 0, fB u

/-- Function-level unfolding of `cumLiquidityBid`. -/
theorem cumLiquidityBid_def (fB : ℝ → ℝ) :
    cumLiquidityBid fB = fun x ↦ ∫ u in Ioc (-x) 0, fB u := by rfl

/-- Pointwise evaluation of `cumLiquidityBid`. -/
@[simp, grind =]
theorem cumLiquidityBid_apply (fB : ℝ → ℝ) (x : ℝ) :
    cumLiquidityBid fB x = ∫ u in Ioc (-x) 0, fB u := by rfl

/-- Cumulative ask-side liquidity up to depth `x`: `∫ u in Ioc 0 x, fA u`. -/
def cumLiquidityAsk (fA : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in Ioc 0 x, fA u

/-- Function-level unfolding of `cumLiquidityAsk`. -/
theorem cumLiquidityAsk_def (fA : ℝ → ℝ) :
    cumLiquidityAsk fA = fun x ↦ ∫ u in Ioc 0 x, fA u := by rfl

/-- Pointwise evaluation of `cumLiquidityAsk`. -/
@[simp, grind =]
theorem cumLiquidityAsk_apply (fA : ℝ → ℝ) (x : ℝ) :
    cumLiquidityAsk fA x = ∫ u in Ioc 0 x, fA u := by rfl

/-- Total ask-side liquidity available across `[0, ∞)`: `∫ u in Ici 0, fA u`. -/
def totalLiquidityAsk (fA : ℝ → ℝ) : ℝ := ∫ u in Ici 0, fA u

/-- Definitional unfolding of `totalLiquidityAsk`. -/
theorem totalLiquidityAsk_def (fA : ℝ → ℝ) : totalLiquidityAsk fA = ∫ u in Ici 0, fA u := by rfl

/-- Evaluation of `totalLiquidityAsk`. -/
@[simp, grind =]
theorem totalLiquidityAsk_apply (fA : ℝ → ℝ) :
    totalLiquidityAsk fA = ∫ u in Ici 0, fA u := by rfl

/-- The cumulative bid-side liquidity vanishes at depth `x ≤ 0`. -/
theorem cumLiquidityBid_of_nonpos (fB : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    cumLiquidityBid fB x = 0 := by
  rw [cumLiquidityBid_apply, Ioc_eq_empty (not_lt.mpr (neg_nonneg.mpr hx)), setIntegral_empty]

/-- The cumulative bid-side liquidity vanishes at depth `0`. -/
theorem cumLiquidityBid_zero (fB : ℝ → ℝ) : cumLiquidityBid fB 0 = 0 :=
  cumLiquidityBid_of_nonpos fB le_rfl

/-- The cumulative ask-side liquidity vanishes at depth `x ≤ 0`. -/
theorem cumLiquidityAsk_of_nonpos (fA : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    cumLiquidityAsk fA x = 0 := by
  rw [cumLiquidityAsk_apply, Ioc_eq_empty (not_lt.mpr hx), setIntegral_empty]

/-- The cumulative ask-side liquidity vanishes at depth `0`. -/
theorem cumLiquidityAsk_zero (fA : ℝ → ℝ) : cumLiquidityAsk fA 0 = 0 :=
  cumLiquidityAsk_of_nonpos fA le_rfl

/-- Cumulative bid-side liquidity is non-negative everywhere. -/
theorem cumLiquidityBid_nonneg {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA) (x : ℝ) :
    0 ≤ cumLiquidityBid fB x :=
  setIntegral_nonneg measurableSet_Ioc fun _ hu ↦ h.nonneg_bid hu.2

/-- Cumulative ask-side liquidity is non-negative everywhere. -/
theorem cumLiquidityAsk_nonneg {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA) (x : ℝ) :
    0 ≤ cumLiquidityAsk fA x :=
  setIntegral_nonneg measurableSet_Ioc fun _ hu ↦ h.nonneg_ask hu.1.le

/-- Total ask-side liquidity is non-negative. -/
theorem totalLiquidityAsk_nonneg {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA) :
    0 ≤ totalLiquidityAsk fA :=
  setIntegral_nonneg measurableSet_Ici fun _ hu ↦ h.nonneg_ask hu

/-- Cumulative bid-side liquidity is monotone non-decreasing on `ℝ`. -/
theorem cumLiquidityBid_mono {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA) :
    Monotone (cumLiquidityBid fB) := fun _ y hxy ↦
  setIntegral_mono_set (h.integrableOn_bid_Ioc y)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hu ↦ h.nonneg_bid hu.2)
    (ae_of_all _ fun _ hu ↦ Ioc_subset_Ioc_left (neg_le_neg hxy) hu)

/-- Cumulative ask-side liquidity is monotone non-decreasing on `ℝ`. -/
theorem cumLiquidityAsk_mono {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA) :
    Monotone (cumLiquidityAsk fA) := fun _ y hxy ↦
  setIntegral_mono_set (h.integrableOn_ask_Ioc y)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hu ↦ h.nonneg_ask hu.1.le)
    (ae_of_all _ fun _ hu ↦ Ioc_subset_Ioc_right hxy hu)

/-- Cumulative ask-side liquidity at any depth `x` does not exceed total ask-side liquidity. -/
theorem cumLiquidityAsk_le_totalLiquidityAsk {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA)
    (x : ℝ) : cumLiquidityAsk fA x ≤ totalLiquidityAsk fA :=
  setIntegral_mono_set h.integrableOn_ask
    (ae_restrict_of_forall_mem measurableSet_Ici fun _ hu ↦ h.nonneg_ask hu)
    (ae_of_all _ fun _ hu ↦ hu.1.le)

/-- Cumulative bid-side liquidity is continuous on `ℝ`. -/
theorem continuous_cumLiquidityBid {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA) :
    Continuous (cumLiquidityBid fB) := by
  let gB : ℝ → ℝ := (Iic (0 : ℝ)).indicator fB
  have hgB : Integrable gB volume :=
    (integrable_indicator_iff measurableSet_Iic).mpr h.integrableOn_bid
  have hcont_prim : Continuous (fun y : ℝ ↦ ∫ u in y..0, gB u) := by
    rw [show (fun y : ℝ ↦ ∫ u in y..0, gB u) = fun y ↦ -∫ u in (0 : ℝ)..y, gB u by
      ext y; exact intervalIntegral.integral_symm 0 y]
    exact (intervalIntegral.continuous_primitive (fun _ _ ↦ hgB.intervalIntegrable) 0).neg
  have hrep : cumLiquidityBid fB = fun x ↦ ∫ u in (-max x 0)..0, gB u := by
    ext x; rcases le_or_gt 0 x with hx | hx
    · rw [max_eq_left hx, intervalIntegral.integral_of_le (neg_nonpos.mpr hx),
        cumLiquidityBid_apply]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ hu ↦ (indicator_of_mem hu.2 fB).symm
    · rw [max_eq_right hx.le, neg_zero, intervalIntegral.integral_same,
        cumLiquidityBid_of_nonpos fB hx.le]
  rw [hrep]
  exact hcont_prim.comp (continuous_max.comp (continuous_id.prodMk continuous_const)).neg

/-- Cumulative ask-side liquidity is continuous on `ℝ`. -/
theorem continuous_cumLiquidityAsk {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA) :
    Continuous (cumLiquidityAsk fA) := by
  let gA : ℝ → ℝ := (Ici (0 : ℝ)).indicator fA
  have hgA : Integrable gA volume :=
    (integrable_indicator_iff measurableSet_Ici).mpr h.integrableOn_ask
  have hrep : cumLiquidityAsk fA = fun x ↦ ∫ u in (0 : ℝ)..(max x 0), gA u := by
    ext x; rcases le_or_gt 0 x with hx | hx
    · rw [max_eq_left hx, intervalIntegral.integral_of_le hx, cumLiquidityAsk_apply]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ hu ↦ (indicator_of_mem hu.1.le fA).symm
    · rw [max_eq_right hx.le, intervalIntegral.integral_same, cumLiquidityAsk_of_nonpos fA hx.le]
  rw [hrep]
  exact (intervalIntegral.continuous_primitive (fun _ _ ↦ hgA.intervalIntegrable) 0).comp
    (continuous_max.comp (continuous_id.prodMk continuous_const))

/-- Above the truncation level `UB`, cumulative bid-side liquidity saturates at `UB`. -/
theorem cumLiquidityBid_eq_of_ge_trunc {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {x : ℝ} (hx : UB ≤ x) :
    cumLiquidityBid fB x = cumLiquidityBid fB UB := by
  have hUB : 0 < UB := h.rightTruncated.1
  have hzero : ∫ u in Ioc (-x) (-UB), fB u = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h.rightTruncated.2.2.1,
      compl_mem_ae_iff.mpr (measure_singleton (-UB))] with u hu hne hm
    exact hu (lt_of_le_of_ne hm.2 (by simpa using hne))
  rw [cumLiquidityBid_apply, cumLiquidityBid_apply,
    ← Ioc_union_Ioc_eq_Ioc (neg_le_neg hx) (neg_nonpos.mpr hUB.le),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((h.integrable.integrableOn_bid_Ioc x).mono_set
        (Ioc_subset_Ioc_right (neg_nonpos.mpr hUB.le)))
      (h.integrable.integrableOn_bid_Ioc UB), hzero, zero_add]

/-- Above the truncation level `UA`, cumulative ask-side liquidity saturates at `UA`. -/
theorem cumLiquidityAsk_eq_of_ge_trunc {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {x : ℝ} (hx : UA ≤ x) :
    cumLiquidityAsk fA x = cumLiquidityAsk fA UA := by
  have hUA : 0 < UA := h.rightTruncated.2.1
  have hzero : ∫ u in Ioc UA x, fA u = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h.rightTruncated.2.2.2] with u hu hm using hu hm.1
  rw [cumLiquidityAsk_apply, cumLiquidityAsk_apply, ← Ioc_union_Ioc_eq_Ioc hUA.le hx,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (h.integrable.integrableOn_ask_Ioc UA)
      ((h.integrable.integrableOn_ask_Ioc x).mono_set (Ioc_subset_Ioc_left hUA.le)),
    hzero, add_zero]

/-- Total ask-side liquidity equals cumulative ask-side liquidity evaluated at `UA`. -/
theorem totalLiquidityAsk_eq_cumLiquidityAsk {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) :
    totalLiquidityAsk fA = cumLiquidityAsk fA UA := by
  have hUA : 0 < UA := h.rightTruncated.2.1
  have hzero : ∫ u in Ioi UA, fA u = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h.rightTruncated.2.2.2] with u hu hm using hu hm
  rw [totalLiquidityAsk_apply, setIntegral_congr_set Ioi_ae_eq_Ici.symm,
    ← Ioc_union_Ioi_eq_Ioi hUA.le, cumLiquidityAsk_apply,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (h.integrable.integrableOn_ask_Ioc UA)
      (h.integrable.integrableOn_ask.mono_set (Ioi_subset_Ici hUA.le)), hzero, add_zero]

/-- Monotonicity and truncation upper bounds for `cumLiquidityBid`: for `x ≤ b`,
`0 ≤ Φ_B(x) ≤ Φ_B(b) ≤ Φ_B(U_B)`. -/
theorem cumLiquidityBid_bounds {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {b x : ℝ} (hxb : x ≤ b) :
    0 ≤ cumLiquidityBid fB x ∧ cumLiquidityBid fB x ≤ cumLiquidityBid fB b ∧
      cumLiquidityBid fB b ≤ cumLiquidityBid fB UB := by
  refine ⟨cumLiquidityBid_nonneg h.integrable x, cumLiquidityBid_mono h.integrable hxb, ?_⟩
  rcases le_total b UB with hb | hb
  · exact cumLiquidityBid_mono h.integrable hb
  · exact (cumLiquidityBid_eq_of_ge_trunc h hb).le

/-- Monotonicity and saturation bounds for `cumLiquidityAsk`: for every `x : ℝ`,
`0 ≤ Φ_A(x) ≤ Φ_A(+∞) = Φ_A(U_A)`. -/
theorem cumLiquidityAsk_bounds {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (x : ℝ) :
    0 ≤ cumLiquidityAsk fA x ∧ cumLiquidityAsk fA x ≤ totalLiquidityAsk fA ∧
      totalLiquidityAsk fA = cumLiquidityAsk fA UA :=
  ⟨cumLiquidityAsk_nonneg h.integrable x, cumLiquidityAsk_le_totalLiquidityAsk h.integrable x,
    totalLiquidityAsk_eq_cumLiquidityAsk h⟩

end CumulativeLiquidity

/-! ### Generalized inverse cumulative liquidity functions -/

section GeneralizedInverse

/-- Generalized inverse cumulative bid liquidity: `Φ_B⁻¹(y) = inf {x ≥ 0 | y ≤ Φ_B(x)}`. -/
def invLiquidityBid (fB : ℝ → ℝ) (y : ℝ) : ℝ := sInf {x : ℝ | 0 ≤ x ∧ y ≤ cumLiquidityBid fB x}

/-- Function-level unfolding of `invLiquidityBid`. -/
theorem invLiquidityBid_def (fB : ℝ → ℝ) :
    invLiquidityBid fB = fun y ↦ sInf {x : ℝ | 0 ≤ x ∧ y ≤ cumLiquidityBid fB x} := by rfl

/-- Pointwise evaluation of `invLiquidityBid`. -/
@[simp, grind =]
theorem invLiquidityBid_apply (fB : ℝ → ℝ) (y : ℝ) :
    invLiquidityBid fB y = sInf {x : ℝ | 0 ≤ x ∧ y ≤ cumLiquidityBid fB x} := by rfl

/-- Generalized inverse cumulative ask liquidity: `Φ_A⁻¹(y) = inf {x ≥ 0 | y ≤ Φ_A(x)}`. -/
def invLiquidityAsk (fA : ℝ → ℝ) (y : ℝ) : ℝ := sInf {x : ℝ | 0 ≤ x ∧ y ≤ cumLiquidityAsk fA x}

/-- Function-level unfolding of `invLiquidityAsk`. -/
theorem invLiquidityAsk_def (fA : ℝ → ℝ) :
    invLiquidityAsk fA = fun y ↦ sInf {x : ℝ | 0 ≤ x ∧ y ≤ cumLiquidityAsk fA x} := by rfl

/-- Pointwise evaluation of `invLiquidityAsk`. -/
@[simp, grind =]
theorem invLiquidityAsk_apply (fA : ℝ → ℝ) (y : ℝ) :
    invLiquidityAsk fA y = sInf {x : ℝ | 0 ≤ x ∧ y ≤ cumLiquidityAsk fA x} := by rfl

private lemma sInf_nonneg_le_of_nonpos {Φ : ℝ → ℝ} (h0 : Φ 0 = 0) {y : ℝ} (hy : y ≤ 0) :
    sInf {x : ℝ | 0 ≤ x ∧ y ≤ Φ x} = 0 :=
  le_antisymm (csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨le_rfl, hy.trans_eq h0.symm⟩)
    (Real.sInf_nonneg fun _ hx ↦ hx.1)

private lemma sInf_nonneg_le_iff {Φ : ℝ → ℝ} (hcont : Continuous Φ) (hmono : Monotone Φ)
    {b x y : ℝ} (hx : 0 ≤ x) (hyb : y ≤ Φ b) :
    sInf {z : ℝ | 0 ≤ z ∧ y ≤ Φ z} ≤ x ↔ y ≤ Φ x := by
  let S : Set ℝ := {z : ℝ | 0 ≤ z ∧ y ≤ Φ z}
  constructor
  · intro hle
    have hne : S.Nonempty := by
      rcases le_or_gt 0 b with hb | hb
      · exact ⟨b, hb, hyb⟩
      · exact ⟨0, le_rfl, hyb.trans (hmono hb.le)⟩
    have hmem : sInf S ∈ S :=
      (isClosed_Ici.inter (isClosed_Ici.preimage hcont)).csInf_mem hne ⟨0, fun _ hz ↦ hz.1⟩
    exact hmem.2.trans (hmono hle)
  · exact fun hyx ↦ csInf_le ⟨0, fun _ hz ↦ hz.1⟩ ⟨hx, hyx⟩

private lemma apply_sInf_nonneg_le {Φ : ℝ → ℝ} (hcont : Continuous Φ) (hmono : Monotone Φ)
    (h0 : Φ 0 = 0) {b y : ℝ} (hy : y ∈ Icc 0 (Φ b)) :
    Φ (sInf {z : ℝ | 0 ≤ z ∧ y ≤ Φ z}) = y := by
  rcases hy.1.eq_or_lt with rfl | hy₀
  · rw [sInf_nonneg_le_of_nonpos h0 le_rfl, h0]
  set x₀ : ℝ := sInf {z : ℝ | 0 ≤ z ∧ y ≤ Φ z}
  have hx₀_nn : 0 ≤ x₀ := Real.sInf_nonneg fun _ hz ↦ hz.1
  have hy_le : y ≤ Φ x₀ := (sInf_nonneg_le_iff hcont hmono hx₀_nn hy.2).mp le_rfl
  refine le_antisymm ?_ hy_le
  by_contra! hlt
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀_nn fun h ↦ hy₀.not_ge (by rwa [← h, h0] at hy_le)
  obtain ⟨δ, _, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x₀))
    ((Φ x₀ - y) / 2) (by linarith)
  let z₁ : ℝ := max 0 (x₀ - δ / 2)
  have hz₁_lt : z₁ < x₀ := max_lt hx₀_pos (by linarith)
  have hdist : dist z₁ x₀ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz₁_lt)]; linarith [le_max_right 0 (x₀ - δ / 2)]
  have hbnd := hδ hdist
  rw [Real.dist_eq] at hbnd
  exact hz₁_lt.not_ge
    ((sInf_nonneg_le_iff hcont hmono (le_max_left 0 _) hy.2).mpr (by linarith [(abs_lt.mp hbnd).1]))

/-- For `y ≤ 0`, `invLiquidityBid fB y = 0`. -/
theorem invLiquidityBid_of_nonpos (fB : ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) :
    invLiquidityBid fB y = 0 :=
  sInf_nonneg_le_of_nonpos (cumLiquidityBid_zero fB) hy

/-- Evaluation of `invLiquidityBid` at `0`: `invLiquidityBid fB 0 = 0`. -/
theorem invLiquidityBid_zero (fB : ℝ → ℝ) : invLiquidityBid fB 0 = 0 :=
  invLiquidityBid_of_nonpos fB le_rfl

/-- For `y ≤ 0`, `invLiquidityAsk fA y = 0`. -/
theorem invLiquidityAsk_of_nonpos (fA : ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) :
    invLiquidityAsk fA y = 0 :=
  sInf_nonneg_le_of_nonpos (cumLiquidityAsk_zero fA) hy

/-- Evaluation of `invLiquidityAsk` at `0`: `invLiquidityAsk fA 0 = 0`. -/
theorem invLiquidityAsk_zero (fA : ℝ → ℝ) : invLiquidityAsk fA 0 = 0 :=
  invLiquidityAsk_of_nonpos fA le_rfl

/-- `invLiquidityBid fB y` is always non-negative. -/
theorem invLiquidityBid_nonneg (fB : ℝ → ℝ) (y : ℝ) : 0 ≤ invLiquidityBid fB y :=
  Real.sInf_nonneg fun _ hx ↦ hx.1

/-- `invLiquidityAsk fA y` is always non-negative. -/
theorem invLiquidityAsk_nonneg (fA : ℝ → ℝ) (y : ℝ) : 0 ≤ invLiquidityAsk fA y :=
  Real.sInf_nonneg fun _ hx ↦ hx.1

/-- Galois correspondence for `invLiquidityBid`: for `x ≥ 0` and `y ≤ Φ_B(b)`,
`Φ_B⁻¹(y) ≤ x ↔ y ≤ Φ_B(x)`. -/
theorem invLiquidityBid_le_iff {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA)
    {b x y : ℝ} (hx : 0 ≤ x) (hyb : y ≤ cumLiquidityBid fB b) :
    invLiquidityBid fB y ≤ x ↔ y ≤ cumLiquidityBid fB x :=
  sInf_nonneg_le_iff (continuous_cumLiquidityBid h) (cumLiquidityBid_mono h) hx hyb

/-- Strict Galois correspondence for `invLiquidityBid`: for `x ≥ 0` and `y ≤ Φ_B(b)`,
`x < Φ_B⁻¹(y) ↔ Φ_B(x) < y`. -/
theorem lt_invLiquidityBid_iff {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA)
    {b x y : ℝ} (hx : 0 ≤ x) (hyb : y ≤ cumLiquidityBid fB b) :
    x < invLiquidityBid fB y ↔ cumLiquidityBid fB x < y := by
  rw [← not_le, invLiquidityBid_le_iff h hx hyb, not_le]

/-- Galois correspondence for `invLiquidityAsk`: for `x ≥ 0` and `y ≤ Φ_A(+∞)`,
`Φ_A⁻¹(y) ≤ x ↔ y ≤ Φ_A(x)`. -/
theorem invLiquidityAsk_le_iff {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {x y : ℝ} (hx : 0 ≤ x)
    (hy : y ≤ totalLiquidityAsk fA) :
    invLiquidityAsk fA y ≤ x ↔ y ≤ cumLiquidityAsk fA x := by
  rw [totalLiquidityAsk_eq_cumLiquidityAsk h] at hy
  exact sInf_nonneg_le_iff (continuous_cumLiquidityAsk h.integrable)
    (cumLiquidityAsk_mono h.integrable) hx hy

/-- Strict Galois correspondence for `invLiquidityAsk`: for `x ≥ 0` and `y ≤ Φ_A(+∞)`,
`x < Φ_A⁻¹(y) ↔ Φ_A(x) < y`. -/
theorem lt_invLiquidityAsk_iff {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {x y : ℝ} (hx : 0 ≤ x)
    (hy : y ≤ totalLiquidityAsk fA) :
    x < invLiquidityAsk fA y ↔ cumLiquidityAsk fA x < y := by
  rw [← not_le, invLiquidityAsk_le_iff h hx hy, not_le]

/-- Exact right-inverse identity on the bid side: `Φ_B(Φ_B⁻¹(y)) = y` for `y ∈ [0, Φ_B(b)]`. -/
theorem cumLiquidityBid_invLiquidityBid {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA)
    {b y : ℝ} (hy : y ∈ Icc 0 (cumLiquidityBid fB b)) :
    cumLiquidityBid fB (invLiquidityBid fB y) = y :=
  apply_sInf_nonneg_le (continuous_cumLiquidityBid h) (cumLiquidityBid_mono h)
    (cumLiquidityBid_zero fB) hy

/-- Exact right-inverse identity on the ask side: `Φ_A(Φ_A⁻¹(y)) = y` for `y ∈ [0, Φ_A(+∞)]`. -/
theorem cumLiquidityAsk_invLiquidityAsk {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {y : ℝ} (hy : y ∈ Icc 0 (totalLiquidityAsk fA)) :
    cumLiquidityAsk fA (invLiquidityAsk fA y) = y := by
  rw [totalLiquidityAsk_eq_cumLiquidityAsk h] at hy
  exact apply_sInf_nonneg_le (continuous_cumLiquidityAsk h.integrable)
    (cumLiquidityAsk_mono h.integrable) (cumLiquidityAsk_zero fA) hy

/-- `invLiquidityBid fB` is monotone non-decreasing on `[0, Φ_B(b)]`. -/
theorem monotoneOn_invLiquidityBid (fB : ℝ → ℝ) (b : ℝ) :
    MonotoneOn (invLiquidityBid fB) (Icc 0 (cumLiquidityBid fB b)) := by
  intro y₁ _ y₂ hy₂ hle
  have hne : {x : ℝ | 0 ≤ x ∧ y₂ ≤ cumLiquidityBid fB x}.Nonempty := by
    rcases le_or_gt 0 b with hb | hb
    · exact ⟨b, hb, hy₂.2⟩
    · have h0 : cumLiquidityBid fB b = 0 := cumLiquidityBid_of_nonpos fB hb.le
      rw [h0] at hy₂
      exact ⟨0, le_rfl, hy₂.2.trans (cumLiquidityBid_zero fB).symm.le⟩
  exact csInf_le_csInf ⟨0, fun _ hx ↦ hx.1⟩ hne fun _ hx ↦ ⟨hx.1, hle.trans hx.2⟩

/-- Pointwise monotonicity of `invLiquidityBid` on `[0, Φ_B(b)]`. -/
theorem invLiquidityBid_mono {fB : ℝ → ℝ} {b y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Icc 0 (cumLiquidityBid fB b)) (hy₂ : y₂ ∈ Icc 0 (cumLiquidityBid fB b))
    (hle : y₁ ≤ y₂) : invLiquidityBid fB y₁ ≤ invLiquidityBid fB y₂ :=
  monotoneOn_invLiquidityBid fB b hy₁ hy₂ hle

/-- `invLiquidityAsk fA` is monotone non-decreasing on `[0, Φ_A(+∞)]`. -/
theorem monotoneOn_invLiquidityAsk {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) :
    MonotoneOn (invLiquidityAsk fA) (Icc 0 (totalLiquidityAsk fA)) := by
  intro y₁ _ y₂ hy₂ hle
  rw [totalLiquidityAsk_eq_cumLiquidityAsk h] at hy₂
  have hne : {x : ℝ | 0 ≤ x ∧ y₂ ≤ cumLiquidityAsk fA x}.Nonempty :=
    ⟨UA, h.rightTruncated.2.1.le, hy₂.2⟩
  exact csInf_le_csInf ⟨0, fun _ hx ↦ hx.1⟩ hne fun _ hx ↦ ⟨hx.1, hle.trans hx.2⟩

/-- Pointwise monotonicity of `invLiquidityAsk` on `[0, Φ_A(+∞)]`. -/
theorem invLiquidityAsk_mono {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Icc 0 (totalLiquidityAsk fA)) (hy₂ : y₂ ∈ Icc 0 (totalLiquidityAsk fA))
    (hle : y₁ ≤ y₂) : invLiquidityAsk fA y₁ ≤ invLiquidityAsk fA y₂ :=
  monotoneOn_invLiquidityAsk h hy₁ hy₂ hle

/-- Upper bound `Φ_B⁻¹(y) ≤ b` for `0 ≤ b` and `y ≤ Φ_B(b)`. -/
theorem invLiquidityBid_le_of_le (fB : ℝ → ℝ) {b y : ℝ} (hb : 0 ≤ b)
    (hyb : y ≤ cumLiquidityBid fB b) : invLiquidityBid fB y ≤ b :=
  csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hb, hyb⟩

/-- `Φ_B⁻¹(Φ_B(b)) ≤ b` for every `0 ≤ b`. -/
theorem invLiquidityBid_le_self (fB : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    invLiquidityBid fB (cumLiquidityBid fB b) ≤ b :=
  invLiquidityBid_le_of_le fB hb le_rfl

/-- Range bound `Φ_B⁻¹(y) ∈ [0, U_B]` for `y ∈ [0, Φ_B(b)]`. -/
theorem invLiquidityBid_mem_Icc {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {b y : ℝ}
    (hy : y ∈ Icc 0 (cumLiquidityBid fB b)) :
    invLiquidityBid fB y ∈ Icc 0 UB := by
  refine ⟨invLiquidityBid_nonneg fB y, ?_⟩
  have hle : y ≤ cumLiquidityBid fB UB :=
    hy.2.trans (cumLiquidityBid_bounds h le_rfl).2.2
  exact invLiquidityBid_le_of_le fB h.rightTruncated.1.le hle

/-- Range bound `Φ_A⁻¹(y) ∈ [0, U_A]` for `y ∈ [0, Φ_A(+∞)]`. -/
theorem invLiquidityAsk_mem_Icc {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {y : ℝ} (hy : y ∈ Icc 0 (totalLiquidityAsk fA)) :
    invLiquidityAsk fA y ∈ Icc 0 UA := by
  refine ⟨invLiquidityAsk_nonneg fA y, ?_⟩
  rw [totalLiquidityAsk_eq_cumLiquidityAsk h] at hy
  exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨h.rightTruncated.2.1.le, hy.2⟩

/-- `invLiquidityBid fB` is integrable on `[0, q]` for every `q ∈ [0, Φ_B(b)]`. -/
theorem integrableOn_invLiquidityBid {fB : ℝ → ℝ} {b q : ℝ}
    (hq : q ∈ Icc 0 (cumLiquidityBid fB b)) :
    IntegrableOn (invLiquidityBid fB) (Icc 0 q) volume :=
  ((monotoneOn_invLiquidityBid fB b).mono (Icc_subset_Icc_right hq.2)).integrableOn_isCompact
    isCompact_Icc

/-- `invLiquidityBid fB` is interval-integrable on `0..q` for every `q ∈ [0, Φ_B(b)]`. -/
theorem intervalIntegrable_invLiquidityBid {fB : ℝ → ℝ} {b q : ℝ}
    (hq : q ∈ Icc 0 (cumLiquidityBid fB b)) :
    IntervalIntegrable (invLiquidityBid fB) volume 0 q :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hq.1).mpr
    ((integrableOn_invLiquidityBid hq).mono_set Ioc_subset_Icc_self)

/-- `invLiquidityAsk fA` is integrable on `[0, q]` for every `q ∈ [0, Φ_A(+∞)]`. -/
theorem integrableOn_invLiquidityAsk {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {q : ℝ} (hq : q ∈ Icc 0 (totalLiquidityAsk fA)) :
    IntegrableOn (invLiquidityAsk fA) (Icc 0 q) volume :=
  ((monotoneOn_invLiquidityAsk h).mono (Icc_subset_Icc_right hq.2)).integrableOn_isCompact
    isCompact_Icc

/-- `invLiquidityAsk fA` is interval-integrable on `0..q` for every `q ∈ [0, Φ_A(+∞)]`. -/
theorem intervalIntegrable_invLiquidityAsk {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {q : ℝ} (hq : q ∈ Icc 0 (totalLiquidityAsk fA)) :
    IntervalIntegrable (invLiquidityAsk fA) volume 0 q :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hq.1).mpr
    ((integrableOn_invLiquidityAsk h hq).mono_set Ioc_subset_Icc_self)

end GeneralizedInverse

end Papers.arxiv_2511_02518

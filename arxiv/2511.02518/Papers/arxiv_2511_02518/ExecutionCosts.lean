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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2511_02518.OrderBook

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Execution Cost Functionals and Bounded-Density Depth Inequalities

Formalization of execution revenue and cost functionals, layer-cake representations, concavity and
convexity, Lipschitz continuity, absolute continuity, a.e. differentiability, marginal price bounds
(Lemma 2.1), and bounded-density depth inequalities (used in Proposition 3.3) from Paulin Aubert,
Etienne Chevalier, and Vathana Ly Vath, *Option market making with hedging-induced market impact*
(`main.tex`, `arXiv:2511.02518v2`, §2.1.2 & §3.2).

## Main declarations

- **Execution revenue/cost**: `execRevenueBid`, `execCostAsk`, `execRevenueBid_eq_unshifted`,
  `execCostAsk_eq_unshifted`, `execRevenueBid_eq_sub_integral_inv`,
  `execCostAsk_eq_add_integral_inv`, `concaveOn_execRevenueBid`, `convexOn_execCostAsk`,
  `lipschitzOnWith_execRevenueBid`, `absolutelyContinuousOnInterval_execRevenueBid`,
  `lipschitzOnWith_execCostAsk`, `absolutelyContinuousOnInterval_execCostAsk`,
  `hasDerivAt_execRevenueBid`, `ae_hasDerivAt_execRevenueBid`, `hasDerivAt_execCostAsk`,
  `ae_hasDerivAt_execCostAsk`, `execRevenueBid_nonneg`, `execCostAsk_nonneg`,
  `execRevenueBid_le_mul`, `execRevenueBid_le_cumLiquidityBid_mul`, `mul_le_execCostAsk`,
  `execCostAsk_le_add_mul`.
- **Bounded-density depth inequalities**: `cumLiquidityBid_le_mul_of_le`,
  `cumLiquidityAsk_le_mul_of_le`, `div_le_invLiquidityBid_of_le`, `div_le_invLiquidityAsk_of_le`,
  `sq_div_two_mul_le_integral_invLiquidityBid`, `sq_div_two_mul_le_integral_invLiquidityAsk`.

## Source correspondence

- `\label{EQN:underyling_bid_price}`, `\label{EQN:underyling_ask_price}`,
  `\label{PROP:market_making_convex_concave_cost_functions}`, `\label{EQN:market_making_PB_rep}`,
  `\label{EQN:market_making_PA_rep}` (`main.tex` §2.1.2 & Lemma 2.1):
  `execRevenueBid`, `execCostAsk` through `execCostAsk_le_add_mul`.
- `main.tex` lines 722–733 (Proposition 3.3 depth inequalities):
  `cumLiquidityBid_le_mul_of_le` through `sq_div_two_mul_le_setIntegral_invLiquidityAsk`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2511_02518

/-! ### Execution revenue and cost functionals -/

section ExecutionCosts

/-- Execution revenue obtained by selling quantity `q` at best bid price `b`:
`P_B(b, q) = ∫ u in Ioc (-Φ_B⁻¹(q)) 0, (b + u) * fB u`. -/
def execRevenueBid (fB : ℝ → ℝ) (b q : ℝ) : ℝ :=
  ∫ u in Ioc (-invLiquidityBid fB q) 0, (b + u) * fB u

/-- Function-level unfolding of `execRevenueBid`. -/
theorem execRevenueBid_def (fB : ℝ → ℝ) :
    execRevenueBid fB = fun b q ↦ ∫ u in Ioc (-invLiquidityBid fB q) 0, (b + u) * fB u := by
  rfl

/-- Pointwise evaluation of `execRevenueBid`. -/
@[simp, grind =]
theorem execRevenueBid_apply (fB : ℝ → ℝ) (b q : ℝ) :
    execRevenueBid fB b q = ∫ u in Ioc (-invLiquidityBid fB q) 0, (b + u) * fB u := by
  rfl

/-- Execution cost incurred by buying quantity `q` at best ask price `a`:
`P_A(a, q) = ∫ u in Ioc 0 (Φ_A⁻¹(q)), (a + u) * fA u`. -/
def execCostAsk (fA : ℝ → ℝ) (a q : ℝ) : ℝ :=
  ∫ u in Ioc 0 (invLiquidityAsk fA q), (a + u) * fA u

/-- Function-level unfolding of `execCostAsk`. -/
theorem execCostAsk_def (fA : ℝ → ℝ) :
    execCostAsk fA = fun a q ↦ ∫ u in Ioc 0 (invLiquidityAsk fA q), (a + u) * fA u := by
  rfl

/-- Pointwise evaluation of `execCostAsk`. -/
@[simp, grind =]
theorem execCostAsk_apply (fA : ℝ → ℝ) (a q : ℝ) :
    execCostAsk fA a q = ∫ u in Ioc 0 (invLiquidityAsk fA q), (a + u) * fA u := by
  rfl

/-- Zero-volume execution revenue vanishes: `P_B(b, 0) = 0`. -/
theorem execRevenueBid_zero (fB : ℝ → ℝ) (b : ℝ) : execRevenueBid fB b 0 = 0 := by
  rw [execRevenueBid_apply, invLiquidityBid_zero, neg_zero, Ioc_self, setIntegral_empty]

/-- Zero-volume execution cost vanishes: `P_A(a, 0) = 0`. -/
theorem execCostAsk_zero (fA : ℝ → ℝ) (a : ℝ) : execCostAsk fA a 0 = 0 := by
  rw [execCostAsk_apply, invLiquidityAsk_zero, Ioc_self, setIntegral_empty]

/-- Unshifted execution-revenue integral `∫ y in Ioc (b - Φ_B⁻¹(q)) b, y * fB (y - b)`. -/
theorem execRevenueBid_eq_unshifted (fB : ℝ → ℝ) (b q : ℝ) :
    execRevenueBid fB b q = ∫ y in Ioc (b - invLiquidityBid fB q) b, y * fB (y - b) := by
  have hle : b - invLiquidityBid fB q ≤ b := sub_le_self b (invLiquidityBid_nonneg fB q)
  have hle0 : -invLiquidityBid fB q ≤ 0 := neg_nonpos.mpr (invLiquidityBid_nonneg fB q)
  rw [execRevenueBid_apply, ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_of_le hle0]
  have hcomp : (fun y : ℝ ↦ y * fB (y - b)) = fun y ↦ (b + (y - b)) * fB (y - b) := by
    ext y; ring_nf
  rw [hcomp, intervalIntegral.integral_comp_sub_right (fun u ↦ (b + u) * fB u) b]
  simp only [sub_sub_cancel_left, sub_self]

/-- Unshifted execution-cost integral `∫ y in Ioc a (a + Φ_A⁻¹(q)), y * fA (y - a)`. -/
theorem execCostAsk_eq_unshifted (fA : ℝ → ℝ) (a q : ℝ) :
    execCostAsk fA a q = ∫ y in Ioc a (a + invLiquidityAsk fA q), y * fA (y - a) := by
  have hle : a ≤ a + invLiquidityAsk fA q := le_add_of_nonneg_right (invLiquidityAsk_nonneg fA q)
  have hle0 : 0 ≤ invLiquidityAsk fA q := invLiquidityAsk_nonneg fA q
  rw [execCostAsk_apply, ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_of_le hle0]
  have hcomp : (fun y : ℝ ↦ y * fA (y - a)) = fun y ↦ (a + (y - a)) * fA (y - a) := by
    ext y; ring_nf
  rw [hcomp, intervalIntegral.integral_comp_sub_right (fun u ↦ (a + u) * fA u) a]
  simp only [sub_self, add_sub_cancel_left]

private lemma layerCake_inv_eq_setIntegral_sub {Φ Φinv : ℝ → ℝ} (hcont : Continuous Φ)
    (hmono : Monotone Φ) (hΦ_nn : ∀ v, 0 ≤ Φ v) {x q : ℝ} (hΦx : Φ x = q)
    (hgalois : ∀ v y, 0 ≤ v → y ∈ Ioc 0 q → (Φinv y ≤ v ↔ y ≤ Φ v))
    (hinv_range : ∀ y ∈ Ioc 0 q, Φinv y ∈ Icc 0 x) :
    ∫ y in Ioc 0 q, Φinv y = ∫ v in Ioc 0 x, (q - Φ v) := by
  let μx : Measure ℝ := volume.restrict (Ioc 0 x)
  let μq : Measure ℝ := volume.restrict (Ioc 0 q)
  have hμx_fin : IsFiniteMeasure μx := ⟨by simp [μx]⟩
  have hμq_fin : IsFiniteMeasure μq := ⟨by simp [μq]⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | Φ p.1 < p.2}
  have hS : MeasurableSet S := (isOpen_lt (hcont.comp continuous_fst) continuous_snd).measurableSet
  let F : ℝ × ℝ → ℝ := S.indicator (fun _ ↦ 1)
  have hF_int : Integrable F (μx.prod μq) := (integrable_const (1 : ℝ)).indicator hS
  have hleft : ∫ y in Ioc 0 q, ∫ v in Ioc 0 x, F (v, y) = ∫ y in Ioc 0 q, Φinv y := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have hinner : ∫ v in Ioc 0 x, F (v, y) =
        ∫ v in Ioc 0 x, (Ioo 0 (Φinv y)).indicator (fun _ ↦ (1 : ℝ)) v := by
      refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
      have hiff : Φ v < y ↔ v ∈ Ioo 0 (Φinv y) := by
        rw [mem_Ioo, ← not_le, ← hgalois v y hv.1.le hy, not_le]
        exact ⟨fun hlt ↦ ⟨hv.1, hlt⟩, fun hmem ↦ hmem.2⟩
      simp only [F, S, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [if_congr hiff rfl rfl]
    rw [hinner, setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right
        (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (hinv_range y hy).2)),
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo,
      max_eq_left (sub_nonneg.mpr (hinv_range y hy).1), sub_zero]
  have hright : ∫ v in Ioc 0 x, ∫ y in Ioc 0 q, F (v, y) = ∫ v in Ioc 0 x, (q - Φ v) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    have hinner : ∫ y in Ioc 0 q, F (v, y) =
        ∫ y in Ioc 0 q, (Ioi (Φ v)).indicator (fun _ ↦ (1 : ℝ)) y := by
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
      simp only [F, S, Set.indicator_apply, Set.mem_ofPred_eq, mem_Ioi]
    have hinter : Ioc 0 q ∩ Ioi (Φ v) = Ioc (Φ v) q := by
      ext y; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      exact ⟨fun ⟨⟨_, hyq⟩, hvy⟩ ↦ ⟨hvy, hyq⟩,
        fun ⟨hvy, hyq⟩ ↦ ⟨⟨(hΦ_nn v).trans_lt hvy, hyq⟩, hvy⟩⟩
    rw [hinner, setIntegral_indicator measurableSet_Ioi, hinter, setIntegral_const, smul_eq_mul,
      mul_one, Real.volume_real_Ioc_of_le (hΦx ▸ hmono hv.2)]
  rw [← hleft, ← hright]
  exact (integral_prod_symm F hF_int).symm.trans (integral_prod F hF_int)

private lemma integral_mul_ask_eq_setIntegral_inv {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {q : ℝ} (hq : q ∈ Icc 0 (totalLiquidityAsk fA)) :
    ∫ u in Ioc 0 (invLiquidityAsk fA q), u * fA u = ∫ y in Ioc 0 q, invLiquidityAsk fA y := by
  set x : ℝ := invLiquidityAsk fA q
  have hΦx : cumLiquidityAsk fA x = q := cumLiquidityAsk_invLiquidityAsk h hq
  let μx : Measure ℝ := volume.restrict (Ioc 0 x)
  have hμx_fin : IsFiniteMeasure μx := ⟨by simp [μx]⟩
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hT : MeasurableSet T := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let F : ℝ × ℝ → ℝ := T.indicator (fun p ↦ fA p.1)
  have hF_int : Integrable F (μx.prod μx) :=
    ((h.integrable.integrableOn_ask_Ioc x).integrable.comp_fst μx).indicator hT
  have hleft : ∫ u in Ioc 0 x, ∫ v in Ioc 0 x, F (u, v) = ∫ u in Ioc 0 x, u * fA u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hinner : ∫ v in Ioc 0 x, F (u, v) =
        ∫ v in Ioc 0 x, (Iio u).indicator (fun _ ↦ fA u) v := by
      refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
      simp only [F, T, Set.indicator_apply, Set.mem_ofPred_eq, mem_Iio]
    have hinter : Ioc 0 x ∩ Iio u = Ioo 0 u := by
      ext v; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans hu.2⟩, h.2⟩⟩
    rw [hinner, setIntegral_indicator measurableSet_Iio, hinter, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hu.1.le), sub_zero]
  have hright : ∫ v in Ioc 0 x, ∫ u in Ioc 0 x, F (u, v) =
      ∫ v in Ioc 0 x, (q - cumLiquidityAsk fA v) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    have hinner : ∫ u in Ioc 0 x, F (u, v) = ∫ u in Ioc 0 x, (Ioi v).indicator fA u := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      simp only [F, T, Set.indicator_apply, Set.mem_ofPred_eq, mem_Ioi]
    have hinter : Ioc 0 x ∩ Ioi v = Ioc v x := by
      ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hv.1.trans h.1, h.2⟩, h.1⟩⟩
    have hadd := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (h.integrable.integrableOn_ask_Ioc v)
      ((h.integrable.integrableOn_ask_Ioc x).mono_set (Ioc_subset_Ioc_left hv.1.le))
    rw [Ioc_union_Ioc_eq_Ioc hv.1.le hv.2] at hadd
    rw [hinner, setIntegral_indicator measurableSet_Ioi, hinter]
    have hq_eq : q = ∫ u in Ioc 0 x, fA u := cumLiquidityAsk_apply fA x ▸ hΦx.symm
    have hcv_eq : cumLiquidityAsk fA v = ∫ u in Ioc 0 v, fA u := cumLiquidityAsk_apply fA v
    linarith
  have hcake :
      ∫ v in Ioc 0 x, (q - cumLiquidityAsk fA v) = ∫ y in Ioc 0 q, invLiquidityAsk fA y := by
    refine (layerCake_inv_eq_setIntegral_sub (continuous_cumLiquidityAsk h.integrable)
      (cumLiquidityAsk_mono h.integrable) (cumLiquidityAsk_nonneg h.integrable) hΦx
      (fun v y hv hy ↦ invLiquidityAsk_le_iff h hv (hy.2.trans hq.2)) fun y hy ↦ ?_).symm
    exact ⟨invLiquidityAsk_nonneg fA y,
      invLiquidityAsk_mono h ⟨hy.1.le, hy.2.trans hq.2⟩ hq hy.2⟩
  rw [← hleft, (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int), hright, hcake]

private lemma integral_mul_bid_eq_neg_setIntegral_inv {fB fA : ℝ → ℝ}
    (h : IsIntegrableOrderBook fB fA) {b q : ℝ} (hq : q ∈ Icc 0 (cumLiquidityBid fB b)) :
    ∫ u in Ioc (-invLiquidityBid fB q) 0, u * fB u = -∫ y in Ioc 0 q, invLiquidityBid fB y := by
  set x : ℝ := invLiquidityBid fB q
  have hΦx : cumLiquidityBid fB x = q := cumLiquidityBid_invLiquidityBid h hq
  let μB : Measure ℝ := volume.restrict (Ioc (-x) 0)
  let μx : Measure ℝ := volume.restrict (Ioc 0 x)
  have hμB_fin : IsFiniteMeasure μB := ⟨by simp [μB]⟩
  have hμx_fin : IsFiniteMeasure μx := ⟨by simp [μx]⟩
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ -p.1}
  have hT : MeasurableSet T := (isClosed_le continuous_snd continuous_fst.neg).measurableSet
  let F : ℝ × ℝ → ℝ := T.indicator (fun p ↦ fB p.1)
  have hF_int : Integrable F (μB.prod μx) :=
    ((h.integrableOn_bid_Ioc x).integrable.comp_fst μx).indicator hT
  have hleft : ∫ u in Ioc (-x) 0, ∫ v in Ioc 0 x, F (u, v) =
      ∫ u in Ioc (-x) 0, (-u) * fB u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hinner : ∫ v in Ioc 0 x, F (u, v) =
        ∫ v in Ioc 0 x, (Iic (-u)).indicator (fun _ ↦ fB u) v := by
      refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
      simp only [F, T, Set.indicator_apply, Set.mem_ofPred_eq, mem_Iic]
    have hinter : Ioc 0 x ∩ Iic (-u) = Ioc 0 (-u) := by
      ext v; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans (neg_le.mp hu.1.le)⟩, h.2⟩⟩
    rw [hinner, setIntegral_indicator measurableSet_Iic, hinter, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (neg_nonneg.mpr hu.2), sub_zero]
  have hright : ∫ v in Ioc 0 x, ∫ u in Ioc (-x) 0, F (u, v) =
      ∫ v in Ioc 0 x, (q - cumLiquidityBid fB v) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    have hinner : ∫ u in Ioc (-x) 0, F (u, v) =
        ∫ u in Ioc (-x) 0, (Iic (-v)).indicator fB u := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      have hiff : v ≤ -u ↔ u ≤ -v := le_neg
      simp only [F, T, Set.indicator_apply, Set.mem_ofPred_eq, mem_Iic, hiff]
    have hinter : Ioc (-x) 0 ∩ Iic (-v) = Ioc (-x) (-v) := by
      ext u; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans (neg_nonpos.mpr hv.1.le)⟩, h.2⟩⟩
    have hadd := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((h.integrableOn_bid_Ioc x).mono_set (Ioc_subset_Ioc_right (neg_nonpos.mpr hv.1.le)))
      (h.integrableOn_bid_Ioc v)
    rw [Ioc_union_Ioc_eq_Ioc (neg_le_neg hv.2) (neg_nonpos.mpr hv.1.le)] at hadd
    rw [hinner, setIntegral_indicator measurableSet_Iic, hinter]
    have hq_eq : q = ∫ u in Ioc (-x) 0, fB u := cumLiquidityBid_apply fB x ▸ hΦx.symm
    have hcv_eq : cumLiquidityBid fB v = ∫ u in Ioc (-v) 0, fB u := cumLiquidityBid_apply fB v
    linarith
  have hcake :
      ∫ v in Ioc 0 x, (q - cumLiquidityBid fB v) = ∫ y in Ioc 0 q, invLiquidityBid fB y := by
    refine (layerCake_inv_eq_setIntegral_sub (continuous_cumLiquidityBid h)
      (cumLiquidityBid_mono h) (cumLiquidityBid_nonneg h) hΦx
      (fun v y hv hy ↦ invLiquidityBid_le_iff h hv (hy.2.trans hq.2)) fun y hy ↦ ?_).symm
    exact ⟨invLiquidityBid_nonneg fB y,
      invLiquidityBid_mono ⟨hy.1.le, hy.2.trans hq.2⟩ hq hy.2⟩
  have hneg : ∫ u in Ioc (-x) 0, (-u) * fB u = -∫ u in Ioc (-x) 0, u * fB u := by
    have heq : (fun u ↦ (-u) * fB u) = fun u ↦ -(u * fB u) := by ext u; ring
    rw [heq, integral_neg]
  have heq_main : ∫ u in Ioc (-x) 0, (-u) * fB u = ∫ y in Ioc 0 q, invLiquidityBid fB y := by
    rw [← hleft, (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int), hright, hcake]
  linarith

/-- Layer-cake set-integral representation of bid-side execution revenue:
`P_B(b, q) = b * q - ∫ y in Ioc 0 q, Φ_B⁻¹(y)` for `q ∈ [0, Φ_B(b)]`. -/
theorem execRevenueBid_eq_sub_integral_inv {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA)
    {b q : ℝ} (hq : q ∈ Icc 0 (cumLiquidityBid fB b)) :
    execRevenueBid fB b q = b * q - ∫ y in Ioc 0 q, invLiquidityBid fB y := by
  set x : ℝ := invLiquidityBid fB q
  have hsum : (fun u ↦ (b + u) * fB u) = fun u ↦ b * fB u + u * fB u := by ext u; ring
  rw [execRevenueBid_apply, hsum,
    integral_add ((h.integrableOn_bid_Ioc x).const_mul b) (h.integrableOn_mul_bid_Ioc x),
    integral_const_mul, ← cumLiquidityBid_apply, cumLiquidityBid_invLiquidityBid h hq,
    integral_mul_bid_eq_neg_setIntegral_inv h hq, sub_eq_add_neg]

/-- Layer-cake interval-integral representation of bid-side execution revenue:
`P_B(b, q) = b * q - ∫ y in (0 : ℝ)..q, Φ_B⁻¹(y)` for `q ∈ [0, Φ_B(b)]`. -/
theorem execRevenueBid_eq_sub_intervalIntegral_inv {fB fA : ℝ → ℝ}
    (h : IsIntegrableOrderBook fB fA) {b q : ℝ} (hq : q ∈ Icc 0 (cumLiquidityBid fB b)) :
    execRevenueBid fB b q = b * q - ∫ y in (0 : ℝ)..q, invLiquidityBid fB y := by
  rw [execRevenueBid_eq_sub_integral_inv h hq, intervalIntegral.integral_of_le hq.1]

/-- Layer-cake set-integral representation of ask-side execution cost:
`P_A(a, q) = a * q + ∫ y in Ioc 0 q, Φ_A⁻¹(y)` for `q ∈ [0, Φ_A(+∞)]`. -/
theorem execCostAsk_eq_add_integral_inv {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {a q : ℝ}
    (hq : q ∈ Icc 0 (totalLiquidityAsk fA)) :
    execCostAsk fA a q = a * q + ∫ y in Ioc 0 q, invLiquidityAsk fA y := by
  set x : ℝ := invLiquidityAsk fA q
  have hsum : (fun u ↦ (a + u) * fA u) = fun u ↦ a * fA u + u * fA u := by ext u; ring
  rw [execCostAsk_apply, hsum,
    integral_add ((h.integrable.integrableOn_ask_Ioc x).const_mul a)
      (h.integrable.integrableOn_mul_ask_Ioc x),
    integral_const_mul, ← cumLiquidityAsk_apply, cumLiquidityAsk_invLiquidityAsk h hq,
    integral_mul_ask_eq_setIntegral_inv h hq]

/-- Layer-cake interval-integral representation of ask-side execution cost:
`P_A(a, q) = a * q + ∫ y in (0 : ℝ)..q, Φ_A⁻¹(y)` for `q ∈ [0, Φ_A(+∞)]`. -/
theorem execCostAsk_eq_add_intervalIntegral_inv {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {a q : ℝ}
    (hq : q ∈ Icc 0 (totalLiquidityAsk fA)) :
    execCostAsk fA a q = a * q + ∫ y in (0 : ℝ)..q, invLiquidityAsk fA y := by
  rw [execCostAsk_eq_add_integral_inv h hq, intervalIntegral.integral_of_le hq.1]

private lemma intervalIntegral_le_intervalIntegral_of_monotoneOn {g : ℝ → ℝ} {Q x y : ℝ}
    (hg : MonotoneOn g (Icc 0 Q)) (hx : x ∈ Icc 0 Q) (hy : y ∈ Icc 0 Q) (hxy : x ≤ y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∫ t in (0 : ℝ)..(a * x + b * y), g t ≤
      a * (∫ t in (0 : ℝ)..x, g t) + b * (∫ t in (0 : ℝ)..y, g t) := by
  let z : ℝ := a * x + b * y
  have hxz : x ≤ z := by
    have : x = a * x + b * x := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hxy hb]
  have hzy : z ≤ y := by
    have : y = a * y + b * y := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hxy ha]
  have hz : z ∈ Icc 0 Q := ⟨hx.1.trans hxz, hzy.trans hy.2⟩
  have hint_sub : ∀ {u v : ℝ}, u ∈ Icc 0 Q → v ∈ Icc 0 Q → u ≤ v →
      IntervalIntegrable g volume u v := fun hu hv huv ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
      ((hg.mono (Icc_subset_Icc hu.1 hv.2)).integrableOn_isCompact isCompact_Icc |>.mono_set
        Ioc_subset_Icc_self)
  have h0x := hint_sub ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
  have hxz_int := hint_sub hx hz hxz
  have h0z := hint_sub ⟨le_rfl, hz.1.trans hz.2⟩ hz hz.1
  have hzy_int := hint_sub hz hy hzy
  have hsub1 : (∫ t in (0 : ℝ)..z, g t) - ∫ t in (0 : ℝ)..x, g t = ∫ t in x..z, g t := by
    linarith [intervalIntegral.integral_add_adjacent_intervals h0x hxz_int]
  have hsub2 : (∫ t in (0 : ℝ)..y, g t) - ∫ t in (0 : ℝ)..z, g t = ∫ t in z..y, g t := by
    linarith [intervalIntegral.integral_add_adjacent_intervals h0z hzy_int]
  have hle1 : ∫ t in x..z, g t ≤ (z - x) * g z := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on hxz hxz_int intervalIntegrable_const fun t ht ↦
      hg ⟨hx.1.trans ht.1, ht.2.trans hz.2⟩ hz ht.2
  have hle2 : (y - z) * g z ≤ ∫ t in z..y, g t := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on hzy intervalIntegrable_const hzy_int fun t ht ↦
      hg hz ⟨hz.1.trans ht.1, ht.2.trans hy.2⟩ ht.1
  have hzx : z - x = b * (y - x) := by
    have : (a + b) * x = x := by rw [hab, one_mul]
    dsimp [z]; linarith
  have hyz : y - z = a * (y - x) := by
    have : (a + b) * y = y := by rw [hab, one_mul]
    dsimp [z]; linarith
  have hmul1 : a * ((∫ t in (0 : ℝ)..z, g t) - ∫ t in (0 : ℝ)..x, g t) ≤
      a * (b * (y - x) * g z) :=
    mul_le_mul_of_nonneg_left (by rw [hsub1, ← hzx]; exact hle1) ha
  have hmul2 : b * (a * (y - x) * g z) ≤
      b * ((∫ t in (0 : ℝ)..y, g t) - ∫ t in (0 : ℝ)..z, g t) :=
    mul_le_mul_of_nonneg_left (by rw [hsub2, ← hyz]; exact hle2) hb
  have hcomb : a * ((∫ t in (0 : ℝ)..z, g t) - ∫ t in (0 : ℝ)..x, g t) ≤
      b * ((∫ t in (0 : ℝ)..y, g t) - ∫ t in (0 : ℝ)..z, g t) := by
    linarith [hmul1, hmul2, show a * (b * (y - x) * g z) = b * (a * (y - x) * g z) by ring]
  have hsum : (a + b) * (∫ t in (0 : ℝ)..z, g t) = ∫ t in (0 : ℝ)..z, g t := by rw [hab, one_mul]
  change ∫ t in (0 : ℝ)..z, g t ≤ a * (∫ t in (0 : ℝ)..x, g t) + b * (∫ t in (0 : ℝ)..y, g t)
  linarith

private lemma convexOn_intervalIntegral_of_monotoneOn {g : ℝ → ℝ} {Q : ℝ}
    (hg : MonotoneOn g (Icc 0 Q)) :
    ConvexOn ℝ (Icc 0 Q) (fun q ↦ ∫ t in (0 : ℝ)..q, g t) := by
  refine ⟨convex_Icc 0 Q, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact intervalIntegral_le_intervalIntegral_of_monotoneOn hg hx hy hxy ha hb hab
  · rw [add_comm (a * x), add_comm (a * ∫ t in (0 : ℝ)..x, g t)]
    exact intervalIntegral_le_intervalIntegral_of_monotoneOn hg hy hx hyx hb ha (add_comm a b ▸ hab)

private lemma linear_mul_convexOn (c : ℝ) (s : Set ℝ) (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun q ↦ c * q) :=
  ⟨hs, fun x _ y _ a b _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩

private lemma linear_mul_concaveOn (c : ℝ) (s : Set ℝ) (hs : Convex ℝ s) :
    ConcaveOn ℝ s (fun q ↦ c * q) :=
  ⟨hs, fun x _ y _ a b _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩

/-- Concavity of bid-side execution revenue `q ↦ P_B(b, q)` on `[0, Φ_B(b)]`. -/
theorem concaveOn_execRevenueBid {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA) (b : ℝ) :
    ConcaveOn ℝ (Icc 0 (cumLiquidityBid fB b)) (execRevenueBid fB b) := by
  have hconc_int : ConcaveOn ℝ (Icc 0 (cumLiquidityBid fB b))
      (fun q ↦ b * q - ∫ y in (0 : ℝ)..q, invLiquidityBid fB y) := by
    have hsub : (fun q ↦ b * q - ∫ y in (0 : ℝ)..q, invLiquidityBid fB y) =
        (fun q ↦ b * q) + fun q ↦ -(∫ y in (0 : ℝ)..q, invLiquidityBid fB y) := rfl
    rw [hsub]
    exact (linear_mul_concaveOn b _ (convex_Icc _ _)).add
      (convexOn_intervalIntegral_of_monotoneOn (monotoneOn_invLiquidityBid fB b)).neg
  exact hconc_int.congr fun q hq ↦ (execRevenueBid_eq_sub_intervalIntegral_inv h hq).symm

/-- Convexity of ask-side execution cost `q ↦ P_A(a, q)` on `[0, Φ_A(+∞)]`. -/
theorem convexOn_execCostAsk {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (a : ℝ) :
    ConvexOn ℝ (Icc 0 (totalLiquidityAsk fA)) (execCostAsk fA a) := by
  have hconv_int : ConvexOn ℝ (Icc 0 (totalLiquidityAsk fA))
      (fun q ↦ a * q + ∫ y in (0 : ℝ)..q, invLiquidityAsk fA y) :=
    (linear_mul_convexOn a _ (convex_Icc _ _)).add
      (convexOn_intervalIntegral_of_monotoneOn (monotoneOn_invLiquidityAsk h))
  exact hconv_int.congr fun q hq ↦ (execCostAsk_eq_add_intervalIntegral_inv h hq).symm

/-- Lipschitz continuity of bid-side execution revenue `q ↦ P_B(b, q)` on `[0, Φ_B(b)]`
(`main.tex` Lemma 2.1). -/
theorem lipschitzOnWith_execRevenueBid {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA)
    (b : ℝ) :
    LipschitzOnWith (2 * ‖b‖₊) (execRevenueBid fB b) (Icc 0 (cumLiquidityBid fB b)) := by
  refine LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, execRevenueBid_eq_sub_intervalIntegral_inv h hq₁,
    execRevenueBid_eq_sub_intervalIntegral_inv h hq₂]
  rcases le_or_gt b 0 with hb | hb
  · have hzero : cumLiquidityBid fB b = 0 := cumLiquidityBid_of_nonpos fB hb
    obtain rfl : q₁ = 0 := le_antisymm (hq₁.2.trans_eq hzero) hq₁.1
    obtain rfl : q₂ = 0 := le_antisymm (hq₂.2.trans_eq hzero) hq₂.1
    simp
  · have hi1 := intervalIntegrable_invLiquidityBid hq₁
    have hi2 := intervalIntegrable_invLiquidityBid hq₂
    have hdiff :
        (b * q₁ - ∫ y in (0 : ℝ)..q₁, invLiquidityBid fB y) -
          (b * q₂ - ∫ y in (0 : ℝ)..q₂, invLiquidityBid fB y) =
          b * (q₁ - q₂) + ∫ y in q₁..q₂, invLiquidityBid fB y := by
      have hsub := intervalIntegral.integral_interval_sub_left hi2 hi1
      linarith
    rw [hdiff]
    have hint : |∫ y in q₁..q₂, invLiquidityBid fB y| ≤ b * |q₁ - q₂| := by
      rw [abs_sub_comm q₁ q₂, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (invLiquidityBid_nonneg fB y)]
      have hy_le : y ≤ cumLiquidityBid fB b := by
        rcases uIoc_subset_uIcc hy with ⟨_, hy'⟩
        exact hy'.trans (max_le hq₁.2 hq₂.2)
      exact invLiquidityBid_le_of_le fB hb.le hy_le
    calc |b * (q₁ - q₂) + ∫ y in q₁..q₂, invLiquidityBid fB y|
        ≤ |b * (q₁ - q₂)| + |∫ y in q₁..q₂, invLiquidityBid fB y| := abs_add_le _ _
      _ ≤ |b| * |q₁ - q₂| + b * |q₁ - q₂| := by
          rw [abs_mul]; exact add_le_add_right hint _
      _ = ((2 * ‖b‖₊ : ℝ≥0) : ℝ) * |q₁ - q₂| := by
          rw [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs,
            abs_of_pos hb]; ring

/-- Absolute continuity of bid-side execution revenue `q ↦ P_B(b, q)` on `[0, Φ_B(b)]`
(`main.tex` Lemma 2.1). -/
theorem absolutelyContinuousOnInterval_execRevenueBid {fB fA : ℝ → ℝ}
    (h : IsIntegrableOrderBook fB fA) (b : ℝ) :
    AbsolutelyContinuousOnInterval (execRevenueBid fB b) 0 (cumLiquidityBid fB b) := by
  have hle : 0 ≤ cumLiquidityBid fB b := cumLiquidityBid_nonneg h b
  have hu : uIcc 0 (cumLiquidityBid fB b) = Icc 0 (cumLiquidityBid fB b) := uIcc_of_le hle
  exact (hu ▸ lipschitzOnWith_execRevenueBid h b).absolutelyContinuousOnInterval

/-- Lipschitz continuity of ask-side execution cost `q ↦ P_A(a, q)` on `[0, Φ_A(+∞)]`
(`main.tex` Lemma 2.1). -/
theorem lipschitzOnWith_execCostAsk {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (a : ℝ) :
    LipschitzOnWith (‖a‖₊ + Real.toNNReal UA) (execCostAsk fA a)
      (Icc 0 (totalLiquidityAsk fA)) := by
  refine LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, execCostAsk_eq_add_intervalIntegral_inv h hq₁,
    execCostAsk_eq_add_intervalIntegral_inv h hq₂]
  have hi1 := intervalIntegrable_invLiquidityAsk h hq₁
  have hi2 := intervalIntegrable_invLiquidityAsk h hq₂
  have hdiff :
      (a * q₁ + ∫ y in (0 : ℝ)..q₁, invLiquidityAsk fA y) -
        (a * q₂ + ∫ y in (0 : ℝ)..q₂, invLiquidityAsk fA y) =
        a * (q₁ - q₂) - ∫ y in q₁..q₂, invLiquidityAsk fA y := by
    have hsub := intervalIntegral.integral_interval_sub_left hi1 hi2
    rw [intervalIntegral.integral_symm q₁ q₂] at hsub
    linarith
  rw [hdiff]
  have hint : |∫ y in q₁..q₂, invLiquidityAsk fA y| ≤ UA * |q₁ - q₂| := by
    rw [abs_sub_comm q₁ q₂, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (invLiquidityAsk_nonneg fA y)]
    have hy_mem : y ∈ Icc 0 (totalLiquidityAsk fA) :=
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc hq₁ hq₂)) hy
    exact (invLiquidityAsk_mem_Icc h hy_mem).2
  have hUA_nn : 0 ≤ UA := (isRightTruncatedOrderBook_iff.mp h.rightTruncated).2.1.le
  calc |a * (q₁ - q₂) - ∫ y in q₁..q₂, invLiquidityAsk fA y|
      ≤ |a * (q₁ - q₂)| + |∫ y in q₁..q₂, invLiquidityAsk fA y| := abs_sub _ _
    _ ≤ |a| * |q₁ - q₂| + UA * |q₁ - q₂| := by
        rw [abs_mul]; exact add_le_add_right hint _
    _ = ((‖a‖₊ + Real.toNNReal UA : ℝ≥0) : ℝ) * |q₁ - q₂| := by
        rw [NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal UA hUA_nn]; ring

/-- Absolute continuity of ask-side execution cost `q ↦ P_A(a, q)` on `[0, Φ_A(+∞)]`
(`main.tex` Lemma 2.1). -/
theorem absolutelyContinuousOnInterval_execCostAsk {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (a : ℝ) :
    AbsolutelyContinuousOnInterval (execCostAsk fA a) 0 (totalLiquidityAsk fA) := by
  have hle : 0 ≤ totalLiquidityAsk fA := totalLiquidityAsk_nonneg h.integrable
  have hu : uIcc 0 (totalLiquidityAsk fA) = Icc 0 (totalLiquidityAsk fA) := uIcc_of_le hle
  exact (hu ▸ lipschitzOnWith_execCostAsk h a).absolutelyContinuousOnInterval

private lemma intervalIntegral_hasDerivAt_of_monotoneOn {g : ℝ → ℝ} {Q q : ℝ}
    (hg : MonotoneOn g (Icc 0 Q)) (hq : q ∈ Ioo 0 Q) (hq_cont : ContinuousAt g q) :
    HasDerivAt (fun u ↦ ∫ y in (0 : ℝ)..u, g y) (g q) q := by
  have hg_int_Icc : IntegrableOn g (Icc 0 Q) volume := hg.integrableOn_isCompact isCompact_Icc
  have hg_int_0q : IntervalIntegrable g volume 0 q :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hq.1.le).mpr
      (hg_int_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hq.2.le)))
  have hmeas : StronglyMeasurableAtFilter g (𝓝 q) volume :=
    ⟨Icc 0 Q, Icc_mem_nhds hq.1 hq.2, hg_int_Icc.aestronglyMeasurable⟩
  exact intervalIntegral.integral_hasDerivAt_right hg_int_0q hmeas hq_cont

private lemma ae_continuousAt_of_monotoneOn {g : ℝ → ℝ} {Q : ℝ} (hg : MonotoneOn g (Ioo 0 Q)) :
    ∀ᵐ q ∂(volume.restrict (Ioo 0 Q)), ContinuousAt g q := by
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  filter_upwards [hg.countable_not_continuousWithinAt.ae_notMem volume] with q hnot hq
  by_contra hnc
  exact hnot ⟨hq, fun hcw ↦ hnc (hcw.continuousAt (Ioo_mem_nhds hq.1 hq.2))⟩

/-- Differentiability of bid-side execution revenue `q ↦ P_B(b, q)` at every continuity point
`q ∈ (0, Φ_B(b))` of `Φ_B⁻¹`, with derivative `b - Φ_B⁻¹(q)`. -/
theorem hasDerivAt_execRevenueBid {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA)
    {b q : ℝ} (hq : q ∈ Ioo 0 (cumLiquidityBid fB b))
    (hq_cont : ContinuousAt (invLiquidityBid fB) q) :
    HasDerivAt (execRevenueBid fB b) (b - invLiquidityBid fB q) q := by
  have hprim : HasDerivAt (fun u ↦ b * u - ∫ y in (0 : ℝ)..u, invLiquidityBid fB y)
      (b - invLiquidityBid fB q) q := by
    have hlin : HasDerivAt (fun u : ℝ ↦ b * u) b q := by
      simpa using (hasDerivAt_id q).const_mul b
    exact hlin.sub (intervalIntegral_hasDerivAt_of_monotoneOn
      (monotoneOn_invLiquidityBid fB b) hq hq_cont)
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hq.1 hq.2] with u hu
  exact execRevenueBid_eq_sub_intervalIntegral_inv h ⟨hu.1.le, hu.2.le⟩

/-- Almost-everywhere differentiability of bid-side execution revenue `q ↦ P_B(b, q)` on
`(0, Φ_B(b))` with derivative `b - Φ_B⁻¹(q)`. -/
theorem ae_hasDerivAt_execRevenueBid {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA) (b : ℝ) :
    ∀ᵐ q ∂(volume.restrict (Ioo 0 (cumLiquidityBid fB b))),
      HasDerivAt (execRevenueBid fB b) (b - invLiquidityBid fB q) q := by
  have hae := ae_continuousAt_of_monotoneOn
    ((monotoneOn_invLiquidityBid fB b).mono Ioo_subset_Icc_self)
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae] with q hq hmem
  exact hasDerivAt_execRevenueBid h hmem (hq hmem)

/-- Marginal bid execution price bounds: `b - U_B ≤ b - Φ_B⁻¹(q) ≤ b` for `q ∈ [0, Φ_B(b)]`. -/
theorem sub_invLiquidityBid_mem_Icc {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {b q : ℝ}
    (hq : q ∈ Icc 0 (cumLiquidityBid fB b)) :
    b - invLiquidityBid fB q ∈ Icc (b - UB) b := by
  have hmem := invLiquidityBid_mem_Icc h hq
  exact ⟨sub_le_sub_left hmem.2 b, sub_le_self b hmem.1⟩

/-- Differentiability of ask-side execution cost `q ↦ P_A(a, q)` at every continuity point
`q ∈ (0, Φ_A(+∞))` of `Φ_A⁻¹`, with derivative `a + Φ_A⁻¹(q)`. -/
theorem hasDerivAt_execCostAsk {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {a q : ℝ}
    (hq : q ∈ Ioo 0 (totalLiquidityAsk fA))
    (hq_cont : ContinuousAt (invLiquidityAsk fA) q) :
    HasDerivAt (execCostAsk fA a) (a + invLiquidityAsk fA q) q := by
  have hprim : HasDerivAt (fun u ↦ a * u + ∫ y in (0 : ℝ)..u, invLiquidityAsk fA y)
      (a + invLiquidityAsk fA q) q := by
    have hlin : HasDerivAt (fun u : ℝ ↦ a * u) a q := by
      simpa using (hasDerivAt_id q).const_mul a
    exact hlin.add (intervalIntegral_hasDerivAt_of_monotoneOn
      (monotoneOn_invLiquidityAsk h) hq hq_cont)
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hq.1 hq.2] with u hu
  exact execCostAsk_eq_add_intervalIntegral_inv h ⟨hu.1.le, hu.2.le⟩

/-- Almost-everywhere differentiability of ask-side execution cost `q ↦ P_A(a, q)` on
`(0, Φ_A(+∞))` with derivative `a + Φ_A⁻¹(q)`. -/
theorem ae_hasDerivAt_execCostAsk {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (a : ℝ) :
    ∀ᵐ q ∂(volume.restrict (Ioo 0 (totalLiquidityAsk fA))),
      HasDerivAt (execCostAsk fA a) (a + invLiquidityAsk fA q) q := by
  have hae := ae_continuousAt_of_monotoneOn
    ((monotoneOn_invLiquidityAsk h).mono Ioo_subset_Icc_self)
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae] with q hq hmem
  exact hasDerivAt_execCostAsk h hmem (hq hmem)

/-- Marginal ask execution price bounds: `a ≤ a + Φ_A⁻¹(q) ≤ a + U_A` for
`q ∈ [0, Φ_A(+∞)]`. -/
theorem add_invLiquidityAsk_mem_Icc {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {a q : ℝ}
    (hq : q ∈ Icc 0 (totalLiquidityAsk fA)) :
    a + invLiquidityAsk fA q ∈ Icc a (a + UA) := by
  have hmem := invLiquidityAsk_mem_Icc h hq
  exact ⟨le_add_of_nonneg_right hmem.1, add_le_add_right hmem.2 a⟩

/-- Non-negativity of bid-side execution revenue: `0 ≤ P_B(b, q)` for `0 ≤ b` and
`q ∈ [0, Φ_B(b)]`. -/
theorem execRevenueBid_nonneg {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA) {b q : ℝ}
    (hb : 0 ≤ b) (hq : q ∈ Icc 0 (cumLiquidityBid fB b)) :
    0 ≤ execRevenueBid fB b q := by
  rw [execRevenueBid_apply]
  refine setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_
  have hq_le : invLiquidityBid fB q ≤ b := invLiquidityBid_le_of_le fB hb hq.2
  exact mul_nonneg (by linarith [hu.1]) (h.nonneg_bid hu.2)

/-- Non-negativity of ask-side execution cost `P_A(a, q)` whenever `0 ≤ a`. -/
theorem execCostAsk_nonneg {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA)
    {a : ℝ} (ha : 0 ≤ a) (q : ℝ) : 0 ≤ execCostAsk fA a q :=
  setIntegral_nonneg measurableSet_Ioc fun u hu ↦
    mul_nonneg (by linarith [hu.1]) (h.nonneg_ask hu.1.le)

/-- Linear upper bound on bid-side execution revenue: `P_B(b, q) ≤ b * q` for
`0 ≤ q ≤ Φ_B(b)`. -/
theorem execRevenueBid_le_mul {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA) {b q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ cumLiquidityBid fB b) :
    execRevenueBid fB b q ≤ b * q := by
  rw [execRevenueBid_eq_sub_integral_inv h ⟨hq₀, hq₁⟩]
  have hint_nn : 0 ≤ ∫ y in Ioc 0 q, invLiquidityBid fB y :=
    setIntegral_nonneg measurableSet_Ioc fun y _ ↦ invLiquidityBid_nonneg fB y
  linarith

/-- Truncated liquidation upper bound on bid-side execution revenue:
`P_B(b, min q (Φ_B(b))) ≤ Φ_B(U_B) * b` for `0 ≤ b` and `0 ≤ q`. -/
theorem execRevenueBid_le_cumLiquidityBid_mul {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) :
    execRevenueBid fB b (min q (cumLiquidityBid fB b)) ≤ cumLiquidityBid fB UB * b := by
  have hmin0 : 0 ≤ min q (cumLiquidityBid fB b) :=
    le_min hq (cumLiquidityBid_nonneg h.integrable b)
  have hle := execRevenueBid_le_mul h.integrable hmin0 (min_le_right _ _)
  have hmin_le : min q (cumLiquidityBid fB b) ≤ cumLiquidityBid fB UB :=
    (min_le_right _ _).trans (cumLiquidityBid_bounds h le_rfl).2.2
  calc
    execRevenueBid fB b (min q (cumLiquidityBid fB b))
        ≤ b * min q (cumLiquidityBid fB b) := hle
    _ ≤ b * cumLiquidityBid fB UB := mul_le_mul_of_nonneg_left hmin_le hb
    _ = cumLiquidityBid fB UB * b := mul_comm _ _

/-- Linear lower bound on ask-side execution cost: `a * q ≤ P_A(a, q)` for
`0 ≤ q ≤ Φ_A(+∞)`. -/
theorem mul_le_execCostAsk {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {a q : ℝ} (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ totalLiquidityAsk fA) :
    a * q ≤ execCostAsk fA a q := by
  set x : ℝ := invLiquidityAsk fA q
  have hsum : (fun u ↦ (a + u) * fA u) = fun u ↦ a * fA u + u * fA u := by ext u; ring
  rw [execCostAsk_apply, hsum,
    integral_add ((h.integrable.integrableOn_ask_Ioc x).const_mul a)
      (h.integrable.integrableOn_mul_ask_Ioc x),
    integral_const_mul, ← cumLiquidityAsk_apply, cumLiquidityAsk_invLiquidityAsk h ⟨hq₀, hq₁⟩]
  have hint_nn : 0 ≤ ∫ u in Ioc 0 x, u * fA u :=
    setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      mul_nonneg hu.1.le (h.integrable.nonneg_ask hu.1.le)
  linarith

/-- Linear upper bound on ask-side execution cost: `P_A(a, q) ≤ (a + U_A) * q` for
`0 ≤ q ≤ Φ_A(+∞)`. -/
theorem execCostAsk_le_add_mul {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {a q : ℝ} (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ totalLiquidityAsk fA) :
    execCostAsk fA a q ≤ (a + UA) * q := by
  set x : ℝ := invLiquidityAsk fA q
  have hx_mem : x ∈ Icc 0 UA := invLiquidityAsk_mem_Icc h ⟨hq₀, hq₁⟩
  have hmono : execCostAsk fA a q ≤ ∫ u in Ioc 0 x, (a + UA) * fA u := by
    rw [execCostAsk_apply]
    refine setIntegral_mono_on (h.integrable.integrableOn_add_mul_ask_Ioc a x)
      ((h.integrable.integrableOn_ask_Ioc x).const_mul (a + UA)) measurableSet_Ioc fun u hu ↦ ?_
    exact mul_le_mul_of_nonneg_right (by linarith [hu.2, hx_mem.2])
      (h.integrable.nonneg_ask hu.1.le)
  have hrhs : ∫ u in Ioc 0 x, (a + UA) * fA u = (a + UA) * q := by
    rw [integral_const_mul, ← cumLiquidityAsk_apply, cumLiquidityAsk_invLiquidityAsk h ⟨hq₀, hq₁⟩]
  exact hmono.trans_eq hrhs

end ExecutionCosts

/-! ### Bounded-density depth inequalities -/

section BoundedDensity

/-- Exact interval integral `∫ y in (0 : ℝ)..ξ, y / m = ξ ^ 2 / (2 * m)`. -/
theorem intervalIntegral_div_const (m ξ : ℝ) :
    ∫ y in (0 : ℝ)..ξ, y / m = ξ ^ 2 / (2 * m) := by
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, integral_id, zero_pow two_ne_zero, sub_zero]
  ring

/-- Linear upper bound on cumulative bid-side liquidity under `fB ≤ m`: `Φ_B(x) ≤ m * x`. -/
theorem cumLiquidityBid_le_mul_of_le {fB : ℝ → ℝ} {m x : ℝ} (hm : 0 < m)
    (hfB : ∀ u ≤ 0, fB u ≤ m) (hx : 0 ≤ x) :
    cumLiquidityBid fB x ≤ m * x := by
  rw [cumLiquidityBid_apply]
  by_cases hint : IntegrableOn fB (Ioc (-x) 0) volume
  · have hle : ∫ u in Ioc (-x) 0, fB u ≤ ∫ _ in Ioc (-x) 0, m :=
      setIntegral_mono_on hint (integrableOn_const (hs := by simp)) measurableSet_Ioc
        fun u hu ↦ hfB u hu.2
    have hconst : ∫ _ in Ioc (-x) 0, m = m * x := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (neg_nonpos.mpr hx),
        sub_neg_eq_add, zero_add, mul_comm]
    exact hle.trans_eq hconst
  · rw [integral_undef hint]
    exact mul_nonneg hm.le hx

/-- Linear upper bound on cumulative ask-side liquidity under `fA ≤ m`: `Φ_A(x) ≤ m * x`. -/
theorem cumLiquidityAsk_le_mul_of_le {fA : ℝ → ℝ} {m x : ℝ} (hm : 0 < m)
    (hfA : ∀ u ≥ 0, fA u ≤ m) (hx : 0 ≤ x) :
    cumLiquidityAsk fA x ≤ m * x := by
  rw [cumLiquidityAsk_apply]
  by_cases hint : IntegrableOn fA (Ioc 0 x) volume
  · have hle : ∫ u in Ioc 0 x, fA u ≤ ∫ _ in Ioc 0 x, m :=
      setIntegral_mono_on hint (integrableOn_const (hs := by simp)) measurableSet_Ioc
        fun u hu ↦ hfA u hu.1.le
    have hconst : ∫ _ in Ioc 0 x, m = m * x := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hx, sub_zero, mul_comm]
    exact hle.trans_eq hconst
  · rw [integral_undef hint]
    exact mul_nonneg hm.le hx

/-- Lower bound on generalized inverse bid-side liquidity under `fB ≤ m`: `y / m ≤ Φ_B⁻¹(y)`. -/
theorem div_le_invLiquidityBid_of_le {fB fA : ℝ → ℝ} {m b y : ℝ}
    (h : IsIntegrableOrderBook fB fA) (hm : 0 < m) (hfB : ∀ u ≤ 0, fB u ≤ m)
    (hy : y ∈ Icc 0 (cumLiquidityBid fB b)) :
    y / m ≤ invLiquidityBid fB y := by
  have h1 : y = cumLiquidityBid fB (invLiquidityBid fB y) :=
    (cumLiquidityBid_invLiquidityBid h hy).symm
  have h2 : cumLiquidityBid fB (invLiquidityBid fB y) ≤ m * invLiquidityBid fB y :=
    cumLiquidityBid_le_mul_of_le hm hfB (invLiquidityBid_nonneg fB y)
  exact (div_le_iff₀' hm).mpr (by rw [← h1] at h2; exact h2)

/-- Lower bound on generalized inverse ask-side liquidity under `fA ≤ m`: `y / m ≤ Φ_A⁻¹(y)`. -/
theorem div_le_invLiquidityAsk_of_le {fB fA : ℝ → ℝ} {UB UA m y : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hm : 0 < m) (hfA : ∀ u ≥ 0, fA u ≤ m)
    (hy : y ∈ Icc 0 (totalLiquidityAsk fA)) :
    y / m ≤ invLiquidityAsk fA y := by
  have h1 : y = cumLiquidityAsk fA (invLiquidityAsk fA y) :=
    (cumLiquidityAsk_invLiquidityAsk h hy).symm
  have h2 : cumLiquidityAsk fA (invLiquidityAsk fA y) ≤ m * invLiquidityAsk fA y :=
    cumLiquidityAsk_le_mul_of_le hm hfA (invLiquidityAsk_nonneg fA y)
  exact (div_le_iff₀' hm).mpr (by rw [← h1] at h2; exact h2)

/-- Quadratic lower bound `ξ ^ 2 / (2 * m) ≤ ∫ y in (0 : ℝ)..ξ, Φ_B⁻¹(y)` under `fB ≤ m`. -/
theorem sq_div_two_mul_le_integral_invLiquidityBid {fB fA : ℝ → ℝ} {m b ξ : ℝ}
    (h : IsIntegrableOrderBook fB fA) (hm : 0 < m) (hfB : ∀ u ≤ 0, fB u ≤ m)
    (hξ : ξ ∈ Icc 0 (cumLiquidityBid fB b)) :
    ξ ^ 2 / (2 * m) ≤ ∫ y in (0 : ℝ)..ξ, invLiquidityBid fB y := by
  rw [← intervalIntegral_div_const m ξ]
  exact intervalIntegral.integral_mono_on hξ.1 ((continuous_id.div_const m).intervalIntegrable 0 ξ)
    (intervalIntegrable_invLiquidityBid hξ) fun y hy ↦
      div_le_invLiquidityBid_of_le h hm hfB ⟨hy.1, hy.2.trans hξ.2⟩

/-- Set-integral form of `sq_div_two_mul_le_integral_invLiquidityBid`. -/
theorem sq_div_two_mul_le_setIntegral_invLiquidityBid {fB fA : ℝ → ℝ} {m b ξ : ℝ}
    (h : IsIntegrableOrderBook fB fA) (hm : 0 < m) (hfB : ∀ u ≤ 0, fB u ≤ m)
    (hξ : ξ ∈ Icc 0 (cumLiquidityBid fB b)) :
    ξ ^ 2 / (2 * m) ≤ ∫ y in Ioc 0 ξ, invLiquidityBid fB y := by
  rw [← intervalIntegral.integral_of_le hξ.1]
  exact sq_div_two_mul_le_integral_invLiquidityBid h hm hfB hξ

/-- Quadratic lower bound `ξ ^ 2 / (2 * m) ≤ ∫ y in (0 : ℝ)..ξ, Φ_A⁻¹(y)` under `fA ≤ m`. -/
theorem sq_div_two_mul_le_integral_invLiquidityAsk {fB fA : ℝ → ℝ} {UB UA m ξ : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hm : 0 < m) (hfA : ∀ u ≥ 0, fA u ≤ m)
    (hξ : ξ ∈ Icc 0 (totalLiquidityAsk fA)) :
    ξ ^ 2 / (2 * m) ≤ ∫ y in (0 : ℝ)..ξ, invLiquidityAsk fA y := by
  rw [← intervalIntegral_div_const m ξ]
  exact intervalIntegral.integral_mono_on hξ.1 ((continuous_id.div_const m).intervalIntegrable 0 ξ)
    (intervalIntegrable_invLiquidityAsk h hξ) fun y hy ↦
      div_le_invLiquidityAsk_of_le h hm hfA ⟨hy.1, hy.2.trans hξ.2⟩

/-- Set-integral form of `sq_div_two_mul_le_integral_invLiquidityAsk`. -/
theorem sq_div_two_mul_le_setIntegral_invLiquidityAsk {fB fA : ℝ → ℝ} {UB UA m ξ : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hm : 0 < m) (hfA : ∀ u ≥ 0, fA u ≤ m)
    (hξ : ξ ∈ Icc 0 (totalLiquidityAsk fA)) :
    ξ ^ 2 / (2 * m) ≤ ∫ y in Ioc 0 ξ, invLiquidityAsk fA y := by
  rw [← intervalIntegral.integral_of_le hξ.1]
  exact sq_div_two_mul_le_integral_invLiquidityAsk h hm hfA hξ

end BoundedDensity

end Papers.arxiv_2511_02518

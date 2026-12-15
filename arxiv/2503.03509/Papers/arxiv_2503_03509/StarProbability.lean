/-
Copyright (c) 2026 Valentin N. Hartmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2503_03509.RRTStar
public import Papers.arxiv_2503_03509.Probability

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Markov Operator and Block Probability Bounds for Multi-Modal RRT*

This module mirrors `Probability` for `RRTStarState` and `rrtStarStep`, proving
`tendsto_one_of_starMilestoneChain`: any finite milestone chain targeting `solvedWithin P budget`
drives the probability of finding a valid solution of cost `≤ budget` to `1` as `n → ∞`.
-/

open scoped BigOperators ENNReal
open MeasureTheory Filter

namespace Papers.arxiv_2503_03509

public section

section StarMarkovOperator

variable {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [MeasurableSpace Q] [DecidableEq Q] [DecidableEq M]

open Classical in
/-- Indicator of a predicate on `RRTStarState Q M`. -/
@[expose] noncomputable def starInd (A : RRTStarState Q M → Prop) (s : RRTStarState Q M) : ℝ≥0∞ :=
  if A s then 1 else 0

/-- Indicator of having found a valid solution of cost at most `budget`. -/
@[expose] noncomputable def solvedWithinInd (P : MRMGProblem Q M) (budget : ℝ) :
    RRTStarState Q M → ℝ≥0∞ :=
  starInd (solvedWithin P budget)

/-- One-step Markov expectation operator of Multi-Modal RRT*. -/
@[expose] noncomputable def stepOpStar (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rRewire : ℝ)
    (μQ : Measure Q) (ν : M → Measure Q)
    (f : RRTStarState Q M → ℝ≥0∞) (s : RRTStarState Q M) : ℝ≥0∞ :=
  ∑ m ∈ s.base.reached, modeWeight params s.base m *
    (ENNReal.ofReal (1 - params.pTrans) *
        ∫⁻ q, f (rrtStarStep P cost params.η rRewire s m q) ∂μQ +
     ENNReal.ofReal params.pTrans *
        ∫⁻ q, f (rrtStarStep P cost params.η rRewire s m q) ∂(ν m))

/-- Monotonicity of `stepOpStar` on valid RRT* states. -/
lemma stepOpStar_mono_valid (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rRewire : ℝ) (μQ : Measure Q) (ν : M → Measure Q)
    {f g : RRTStarState Q M → ℝ≥0∞} {s : RRTStarState Q M}
    (hs : ValidStarState P cost s)
    (hfg : ∀ s', ValidStarState P cost s' → f s' ≤ g s') :
    stepOpStar P cost params rRewire μQ ν f s ≤ stepOpStar P cost params rRewire μQ ν g s := by
  unfold stepOpStar
  apply Finset.sum_le_sum
  intro m _
  gcongr
  · exact hfg _ (validStarState_rrtStarStep params.η rRewire m _ hs)
  · exact hfg _ (validStarState_rrtStarStep params.η rRewire m _ hs)

/-- `stepOpStar` preserves constant functions on valid RRT* states. -/
lemma stepOpStar_const (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rRewire : ℝ)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    (c : ℝ≥0∞) {s : RRTStarState Q M} (hs : ValidStarState P cost s) :
    stepOpStar P cost params rRewire μQ ν (fun _ => c) s = c := by
  unfold stepOpStar
  have h1 : ENNReal.ofReal (1 - params.pTrans) + ENNReal.ofReal params.pTrans = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr params.hpTrans_lt_one.le) params.hpTrans_pos.le]
    have : 1 - params.pTrans + params.pTrans = 1 := by ring
    rw [this, ENNReal.ofReal_one]
  have hinner : ∀ m : M,
      ENNReal.ofReal (1 - params.pTrans) * (∫⁻ _q, c ∂μQ) +
      ENNReal.ofReal params.pTrans * (∫⁻ _q, c ∂(ν m)) = c := by
    intro m
    simp only [lintegral_const, measure_univ, mul_one]
    rw [← add_mul, h1, one_mul]
  simp_rw [hinner]
  rw [← Finset.sum_mul, sum_modeWeight params hs.hBase, one_mul]

/-- Iterated `stepOpStar` preserves the upper bound `1` on valid RRT* states. -/
lemma stepOpStar_iter_le_one (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rRewire : ℝ)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    {f : RRTStarState Q M → ℝ≥0∞} (hf : ∀ s, f s ≤ 1) :
    ∀ n s, ValidStarState P cost s → (stepOpStar P cost params rRewire μQ ν)^[n] f s ≤ 1 := by
  intro n
  induction n with
  | zero => intro s _; exact hf s
  | succ n ih =>
    intro s hs
    simp only [Function.iterate_succ_apply']
    calc
      stepOpStar P cost params rRewire μQ ν ((stepOpStar P cost params rRewire μQ ν)^[n] f) s
          ≤ stepOpStar P cost params rRewire μQ ν (fun _ => 1) s :=
        stepOpStar_mono_valid P cost params rRewire μQ ν hs (fun s' hs' => ih s' hs')
      _ = 1 := stepOpStar_const P cost params rRewire μQ ν 1 hs

/-- `stepOpStar` commutes with finite scalar multiplication. -/
lemma stepOpStar_const_mul (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rRewire : ℝ) (μQ : Measure Q) (ν : M → Measure Q)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : RRTStarState Q M → ℝ≥0∞) (s : RRTStarState Q M) :
    stepOpStar P cost params rRewire μQ ν (fun s' => c * f s') s =
      c * stepOpStar P cost params rRewire μQ ν f s := by
  unfold stepOpStar
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [lintegral_const_mul' c _ hc, lintegral_const_mul' c _ hc]
  ring

/-- Iterated `stepOpStar` commutes with finite scalar multiplication. -/
lemma stepOpStar_iter_const_mul (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rRewire : ℝ) (μQ : Measure Q) (ν : M → Measure Q)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : RRTStarState Q M → ℝ≥0∞) :
    ∀ n s, (stepOpStar P cost params rRewire μQ ν)^[n] (fun s' => c * f s') s =
      c * (stepOpStar P cost params rRewire μQ ν)^[n] f s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    simp only [Function.iterate_succ_apply']
    have hfun : (stepOpStar P cost params rRewire μQ ν)^[n] (fun s' => c * f s') =
        fun s' => c * (stepOpStar P cost params rRewire μQ ν)^[n] f s' := funext ih
    rw [hfun, stepOpStar_const_mul P cost params rRewire μQ ν hc]

/-- Monotonicity in iteration count `n` for monotone predicates under `rrtStarStep`. -/
lemma stepOpStar_iter_mono_nat (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rRewire : ℝ)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    {A : RRTStarState Q M → Prop}
    (hA : ∀ s m q, A s → A (rrtStarStep P cost params.η rRewire s m q)) :
    ∀ n₁ n₂, n₁ ≤ n₂ → ∀ s, ValidStarState P cost s →
      (stepOpStar P cost params rRewire μQ ν)^[n₁] (starInd A) s ≤
      (stepOpStar P cost params rRewire μQ ν)^[n₂] (starInd A) s := by
  have h1step : ∀ s, ValidStarState P cost s →
      starInd A s ≤ stepOpStar P cost params rRewire μQ ν (starInd A) s := by
    intro s hs
    by_cases hAs : A s
    · simp only [starInd, hAs, ↓reduceIte]
      have hge : ∀ m q, (1 : ℝ≥0∞) ≤ starInd A (rrtStarStep P cost params.η rRewire s m q) := by
        intro m q; simp only [starInd, hA s m q hAs, ↓reduceIte, le_refl]
      calc
        (1 : ℝ≥0∞) = stepOpStar P cost params rRewire μQ ν (fun _ => 1) s :=
          (stepOpStar_const P cost params rRewire μQ ν 1 hs).symm
        _ ≤ stepOpStar P cost params rRewire μQ ν (starInd A) s := by
          unfold stepOpStar
          apply Finset.sum_le_sum
          intro m _
          gcongr
          · exact hge m _
          · exact hge m _
    · simp only [starInd, hAs, ↓reduceIte, zero_le]
  have hsucc : ∀ n s, ValidStarState P cost s →
      (stepOpStar P cost params rRewire μQ ν)^[n] (starInd A) s ≤
      (stepOpStar P cost params rRewire μQ ν)^[n + 1] (starInd A) s := by
    intro n
    induction n with
    | zero => intro s hs; exact h1step s hs
    | succ n ih =>
      intro s hs
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact stepOpStar_mono_valid P cost params rRewire μQ ν hs (fun s' hs' => ih s' hs')
  intro n₁ n₂ hle
  induction hle with
  | refl => intro s _; exact le_refl _
  | @step m _ ih => intro s hs; exact le_trans (ih s hs) (hsucc m s hs)

/-- Single-step milestone advancement lower bound for `stepOpStar`. -/
lemma stepOpStar_milestone_step (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rRewire : ℝ)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    {s : RRTStarState Q M} (hs : ValidStarState P cost s)
    {C : ℕ} (hC : s.base.reached.card ≤ C)
    {f : RRTStarState Q M → ℝ≥0∞} {a b : ℝ≥0∞} (hab : a ≤ b)
    (hbase : ∀ m ∈ s.base.reached, ∀ q : Q,
      a ≤ f (rrtStarStep P cost params.η rRewire s m q))
    {mStar : M} (hmStar : mStar ∈ s.base.reached)
    {E : Set Q} (hE : MeasurableSet E)
    (hadv : ∀ q ∈ E, b ≤ f (rrtStarStep P cost params.η rRewire s mStar q))
    {pGood : ℝ} (_hpGood : 0 ≤ pGood)
    (hprob : ENNReal.ofReal pGood ≤ ENNReal.ofReal (1 - params.pTrans) * μQ E ∨
             ENNReal.ofReal pGood ≤ ENNReal.ofReal params.pTrans * ν mStar E) :
    a + ENNReal.ofReal (min 1 (params.modeAlpha * pGood / (C : ℝ))) * (b - a) ≤
      stepOpStar P cost params rRewire μQ ν f s := by
  have h1p : ENNReal.ofReal (1 - params.pTrans) + ENNReal.ofReal params.pTrans = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr params.hpTrans_lt_one.le) params.hpTrans_pos.le]
    have : 1 - params.pTrans + params.pTrans = 1 := by ring
    rw [this, ENNReal.ofReal_one]
  have hint_base : ∀ (m : M) (_ : m ∈ s.base.reached) (μ : Measure Q) [IsProbabilityMeasure μ],
      a ≤ ∫⁻ q, f (rrtStarStep P cost params.η rRewire s m q) ∂μ := by
    intro m hm μ _
    calc
      a = ∫⁻ _q, a ∂μ := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ q, f (rrtStarStep P cost params.η rRewire s m q) ∂μ := lintegral_mono (hbase m hm)
  have hint_adv : ∀ (μ : Measure Q) [IsProbabilityMeasure μ],
      a + (b - a) * μ E ≤ ∫⁻ q, f (rrtStarStep P cost params.η rRewire s mStar q) ∂μ := by
    intro μ _
    have hpt : ∀ q : Q, a + E.indicator (fun _ => b - a) q ≤
        f (rrtStarStep P cost params.η rRewire s mStar q) := by
      intro q
      by_cases hq : q ∈ E
      · rw [Set.indicator_of_mem hq, add_tsub_cancel_of_le hab]; exact hadv q hq
      · rw [Set.indicator_of_notMem hq, add_zero]; exact hbase mStar hmStar q
    calc
      a + (b - a) * μ E
          = (∫⁻ _q, a ∂μ) + ∫⁻ q, E.indicator (fun _ => b - a) q ∂μ := by
        rw [lintegral_const, measure_univ, mul_one, lintegral_indicator hE, setLIntegral_const]
      _ = ∫⁻ q, (a + E.indicator (fun _ => b - a) q) ∂μ :=
        (lintegral_add_left measurable_const _).symm
      _ ≤ ∫⁻ q, f (rrtStarStep P cost params.η rRewire s mStar q) ∂μ := lintegral_mono hpt
  have hmode_base : ∀ m ∈ s.base.reached,
      a ≤ ENNReal.ofReal (1 - params.pTrans) *
            ∫⁻ q, f (rrtStarStep P cost params.η rRewire s m q) ∂μQ +
          ENNReal.ofReal params.pTrans *
            ∫⁻ q, f (rrtStarStep P cost params.η rRewire s m q) ∂(ν m) := by
    intro m hm
    calc
      a = ENNReal.ofReal (1 - params.pTrans) * a + ENNReal.ofReal params.pTrans * a := by
        rw [← add_mul, h1p, one_mul]
      _ ≤ _ := by
        gcongr
        · exact hint_base m hm μQ
        · exact hint_base m hm (ν m)
  have hmode_adv :
      a + ENNReal.ofReal pGood * (b - a) ≤
        ENNReal.ofReal (1 - params.pTrans) *
          ∫⁻ q, f (rrtStarStep P cost params.η rRewire s mStar q) ∂μQ +
        ENNReal.ofReal params.pTrans *
          ∫⁻ q, f (rrtStarStep P cost params.η rRewire s mStar q) ∂(ν mStar) := by
    rcases hprob with hprobQ | hprobNu
    · calc
        a + ENNReal.ofReal pGood * (b - a)
            ≤ a + (ENNReal.ofReal (1 - params.pTrans) * μQ E) * (b - a) := by gcongr
        _ = ENNReal.ofReal (1 - params.pTrans) * (a + (b - a) * μQ E) +
            ENNReal.ofReal params.pTrans * a := by
          have hA : (ENNReal.ofReal (1 - params.pTrans) + ENNReal.ofReal params.pTrans) * a = a :=
            by rw [h1p, one_mul]
          calc
            a + (ENNReal.ofReal (1 - params.pTrans) * μQ E) * (b - a)
                = (ENNReal.ofReal (1 - params.pTrans) + ENNReal.ofReal params.pTrans) * a +
                  ENNReal.ofReal (1 - params.pTrans) * ((b - a) * μQ E) := by
              rw [hA]; ring
            _ = _ := by ring
        _ ≤ _ := by
          gcongr
          · exact hint_adv μQ
          · exact hint_base mStar hmStar (ν mStar)
    · calc
        a + ENNReal.ofReal pGood * (b - a)
            ≤ a + (ENNReal.ofReal params.pTrans * ν mStar E) * (b - a) := by gcongr
        _ = ENNReal.ofReal (1 - params.pTrans) * a +
            ENNReal.ofReal params.pTrans * (a + (b - a) * ν mStar E) := by
          have hA : (ENNReal.ofReal (1 - params.pTrans) + ENNReal.ofReal params.pTrans) * a = a :=
            by rw [h1p, one_mul]
          calc
            a + (ENNReal.ofReal params.pTrans * ν mStar E) * (b - a)
                = (ENNReal.ofReal (1 - params.pTrans) + ENNReal.ofReal params.pTrans) * a +
                  ENNReal.ofReal params.pTrans * ((b - a) * ν mStar E) := by
              rw [hA]; ring
            _ = _ := by ring
        _ ≤ _ := by
          gcongr
          · exact hint_base mStar hmStar μQ
          · exact hint_adv (ν mStar)
  have hw : ENNReal.ofReal (min 1 (params.modeAlpha * pGood / (C : ℝ))) ≤
      modeWeight params s.base mStar * ENNReal.ofReal pGood := by
    have hcard_le : (s.base.reached.card : ℝ≥0∞) ≤ (C : ℝ≥0∞) := by exact_mod_cast hC
    have hCpos : (0 : ℝ) < (C : ℝ) := by
      have : 0 < C := lt_of_lt_of_le hs.hBase.hReachedNonempty.card_pos hC
      exact Nat.cast_pos.mpr this
    have hmul_div :
        ENNReal.ofReal (params.modeAlpha * pGood / (C : ℝ)) =
        (ENNReal.ofReal params.modeAlpha / (C : ℝ≥0∞)) * ENNReal.ofReal pGood := by
      rw [ENNReal.ofReal_div_of_pos hCpos, ENNReal.ofReal_mul params.modeAlpha_pos.le,
        ENNReal.ofReal_natCast, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    calc
      ENNReal.ofReal (min 1 (params.modeAlpha * pGood / (C : ℝ)))
          ≤ ENNReal.ofReal (params.modeAlpha * pGood / (C : ℝ)) :=
        ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = (ENNReal.ofReal params.modeAlpha / (C : ℝ≥0∞)) * ENNReal.ofReal pGood := hmul_div
      _ ≤ (ENNReal.ofReal params.modeAlpha / (s.base.reached.card : ℝ≥0∞)) *
            ENNReal.ofReal pGood := by gcongr
      _ ≤ modeWeight params s.base mStar * ENNReal.ofReal pGood := by
        gcongr
        exact modeWeight_ge params hs.hBase hmStar
  unfold stepOpStar
  rw [← Finset.add_sum_erase _ _ hmStar]
  have hrest :
      (∑ m ∈ s.base.reached.erase mStar, modeWeight params s.base m) * a ≤
        ∑ m ∈ s.base.reached.erase mStar, modeWeight params s.base m *
          (ENNReal.ofReal (1 - params.pTrans) *
              ∫⁻ q, f (rrtStarStep P cost params.η rRewire s m q) ∂μQ +
           ENNReal.ofReal params.pTrans *
              ∫⁻ q, f (rrtStarStep P cost params.η rRewire s m q) ∂(ν m)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro m hm
    have := hmode_base m (Finset.mem_of_mem_erase hm)
    gcongr
  have hsum_w :
      modeWeight params s.base mStar +
        ∑ m ∈ s.base.reached.erase mStar, modeWeight params s.base m = 1 := by
    rw [Finset.add_sum_erase _ _ hmStar]
    exact sum_modeWeight params hs.hBase
  calc
    a + ENNReal.ofReal (min 1 (params.modeAlpha * pGood / (C : ℝ))) * (b - a)
        ≤ a + (modeWeight params s.base mStar * ENNReal.ofReal pGood) * (b - a) := by gcongr
    _ = (modeWeight params s.base mStar +
          ∑ m ∈ s.base.reached.erase mStar, modeWeight params s.base m) * a +
        modeWeight params s.base mStar * (ENNReal.ofReal pGood * (b - a)) := by
      rw [hsum_w, one_mul, mul_assoc]
    _ = modeWeight params s.base mStar * (a + ENNReal.ofReal pGood * (b - a)) +
        (∑ m ∈ s.base.reached.erase mStar, modeWeight params s.base m) * a := by ring
    _ ≤ _ := by gcongr

/-- Milestone chain specialized to Multi-Modal RRT* targeting `solvedWithin P budget`. -/
structure StarMilestoneChain (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rRewire budget : ℝ)
    (μQ : Measure Q) (ν : M → Measure Q) where
  /-- Number of milestone transitions. -/
  L : ℕ
  /-- Milestone sets of RRT* states indexed by `Fin (L + 1)`. -/
  reach : Fin (L + 1) → Set (RRTStarState Q M)
  /-- Uniform per-step advancement probability lower bound (given the right mode is sampled). -/
  pGood : ℝ
  /-- Positivity of `pGood`. -/
  hpGood : 0 < pGood
  /-- The initial RRT* state satisfies milestone `0`. -/
  hInit : initStarState P ∈ reach 0
  /-- Each milestone set is preserved by `rrtStarStep`. -/
  hMono : ∀ (j : Fin (L + 1)) (s : RRTStarState Q M) (m : M) (q : Q),
    ValidStarState P cost s → s ∈ reach j → rrtStarStep P cost params.η rRewire s m q ∈ reach j
  /-- Reaching the final milestone implies `solvedWithin P budget`. -/
  hEnd : ∀ s : RRTStarState Q M, ValidStarState P cost s → s ∈ reach (Fin.last L) →
    solvedWithin P budget s
  /-- Every state in milestone `j` can advance to `j + 1` with probability at least `pGood`. -/
  hStep : ∀ (j : Fin L) (s : RRTStarState Q M), ValidStarState P cost s → s ∈ reach j.castSucc →
    ∃ m ∈ s.base.reached, ∃ E : Set Q, MeasurableSet E ∧
      (∀ q ∈ E, rrtStarStep P cost params.η rRewire s m q ∈ reach j.succ) ∧
      (ENNReal.ofReal pGood ≤ ENNReal.ofReal (1 - params.pTrans) * μQ E ∨
       ENNReal.ofReal pGood ≤ ENNReal.ofReal params.pTrans * ν m E)

/-- Single-milestone block probability bound for `stepOpStar`. -/
lemma single_star_block_bound (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rRewire budget : ℝ)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    (mc : StarMilestoneChain P cost params rRewire budget μQ ν) (j : Fin mc.L) :
    ∀ (k C : ℕ) (s : RRTStarState Q M),
      ValidStarState P cost s →
      s ∈ mc.reach j.castSucc →
      s.base.reached.card ≤ C →
      ENNReal.ofReal (1 - ∏ i ∈ Finset.range k,
          (1 - min 1 (params.modeAlpha * mc.pGood / ((C + P.maxBranching * i : ℕ) : ℝ)))) ≤
        (stepOpStar P cost params rRewire μQ ν)^[k]
          (starInd (fun s' => s' ∈ mc.reach j.succ ∧
            s'.base.reached.card ≤ C + P.maxBranching * k)) s := by
  intro k
  induction k with
  | zero => intro C s _ _ _; simp
  | succ k ih =>
    intro C s hs hj hC
    simp only [Function.iterate_succ_apply']
    let q : ℕ → ℝ := fun i =>
      min 1 (params.modeAlpha * mc.pGood / ((C + P.maxBranching * i : ℕ) : ℝ))
    have hq0 : ∀ i, 0 ≤ q i := by
      intro i; apply le_min zero_le_one
      exact div_nonneg (mul_nonneg params.modeAlpha_pos.le mc.hpGood.le) (Nat.cast_nonneg _)
    have hq1 : ∀ i, q i ≤ 1 := fun i => min_le_left _ _
    let tailProd : ℝ := ∏ i ∈ Finset.range k, (1 - q (i + 1))
    have htail_nonneg : 0 ≤ tailProd :=
      Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hq1 (i + 1)))
    have htail_le_one : tailProd ≤ 1 := by
      dsimp only [tailProd]; clear ih htail_nonneg
      induction k with
      | zero => simp
      | succ t iht =>
        rw [Finset.prod_range_succ]
        have hpos : 0 ≤ ∏ i ∈ Finset.range t, (1 - q (i + 1)) :=
          Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hq1 (i + 1)))
        nlinarith [hq0 (t + 1), hq1 (t + 1)]
    let target : RRTStarState Q M → Prop :=
      fun s' => s' ∈ mc.reach j.succ ∧ s'.base.reached.card ≤ C + P.maxBranching * (k + 1)
    let f : RRTStarState Q M → ℝ≥0∞ := (stepOpStar P cost params rRewire μQ ν)^[k] (starInd target)
    have hC_shift : ∀ i, C + P.maxBranching + P.maxBranching * i =
        C + P.maxBranching * (i + 1) := by
      intro i; ring
    have htarget_eq : (fun s' : RRTStarState Q M =>
        s' ∈ mc.reach j.succ ∧ s'.base.reached.card ≤ (C + P.maxBranching) + P.maxBranching * k) =
        target := by
      ext s'; simp [target, hC_shift k]
    have hbase : ∀ m ∈ s.base.reached, ∀ qRand : Q,
        ENNReal.ofReal (1 - tailProd) ≤ f (rrtStarStep P cost params.η rRewire s m qRand) := by
      intro m _ qRand
      have hs₁ := validStarState_rrtStarStep params.η rRewire m qRand hs
      have hj₁ := mc.hMono j.castSucc s m qRand hs hj
      have hC₁ : (rrtStarStep P cost params.η rRewire s m qRand).base.reached.card ≤
          C + P.maxBranching := by
        rw [rrtStarStep_base]
        exact le_trans (reached_card_rrtStep P params.η s.base m qRand) (Nat.add_le_add_right hC _)
      have hih := ih (C + P.maxBranching) (rrtStarStep P cost params.η rRewire s m qRand)
        hs₁ hj₁ hC₁
      rw [htarget_eq] at hih
      have hprod_eq :
          (∏ i ∈ Finset.range k,
            (1 - min 1 (params.modeAlpha * mc.pGood /
              (((C + P.maxBranching) + P.maxBranching * i : ℕ) : ℝ)))) = tailProd := by
        apply Finset.prod_congr rfl; intro i _; simp only [q, hC_shift i]
      rw [hprod_eq] at hih; exact hih
    have hstay_one : ∀ (s₁ : RRTStarState Q M), ValidStarState P cost s₁ →
        s₁ ∈ mc.reach j.succ → s₁.base.reached.card ≤ C + P.maxBranching → (1 : ℝ≥0∞) ≤ f s₁ := by
      have hconst : ∀ (t D : ℕ) (u : RRTStarState Q M), ValidStarState P cost u →
          u ∈ mc.reach j.succ → u.base.reached.card ≤ D →
          (1 : ℝ≥0∞) ≤ (stepOpStar P cost params rRewire μQ ν)^[t]
            (starInd (fun s' => s' ∈ mc.reach j.succ ∧
              s'.base.reached.card ≤ D + P.maxBranching * t)) u := by
        intro t
        induction t with
        | zero =>
          intro D u _ hu hD
          simp only [Function.iterate_zero_apply, starInd, mul_zero, add_zero, hu, hD, and_self,
            ↓reduceIte, le_refl]
        | succ t iht =>
          intro D u hu hju hD
          simp only [Function.iterate_succ_apply']
          have hEq : (fun s' : RRTStarState Q M =>
              s' ∈ mc.reach j.succ ∧
              s'.base.reached.card ≤ (D + P.maxBranching) + P.maxBranching * t) =
              (fun s' : RRTStarState Q M =>
              s' ∈ mc.reach j.succ ∧ s'.base.reached.card ≤ D + P.maxBranching * (t + 1)) := by
            have hadd : D + P.maxBranching + P.maxBranching * t =
                D + P.maxBranching * (t + 1) := by ring
            ext s'; simp [hadd]
          have hstep_all : ∀ (m : M) (qRand : Q),
              (1 : ℝ≥0∞) ≤ (stepOpStar P cost params rRewire μQ ν)^[t]
                (starInd (fun s' => s' ∈ mc.reach j.succ ∧
                  s'.base.reached.card ≤ D + P.maxBranching * (t + 1)))
                (rrtStarStep P cost params.η rRewire u m qRand) := by
            intro m qRand
            have hC_u : (rrtStarStep P cost params.η rRewire u m qRand).base.reached.card ≤
                D + P.maxBranching := by
              rw [rrtStarStep_base]
              exact le_trans (reached_card_rrtStep P params.η u.base m qRand)
                (Nat.add_le_add_right hD _)
            have hstep := iht (D + P.maxBranching)
              (rrtStarStep P cost params.η rRewire u m qRand)
              (validStarState_rrtStarStep params.η rRewire m qRand hu)
              (mc.hMono j.succ u m qRand hu hju) hC_u
            rw [hEq] at hstep; exact hstep
          calc
            (1 : ℝ≥0∞) = stepOpStar P cost params rRewire μQ ν (fun _ => 1) u :=
              (stepOpStar_const P cost params rRewire μQ ν 1 hu).symm
            _ ≤ _ := by
              unfold stepOpStar
              apply Finset.sum_le_sum
              intro m _; gcongr
              · exact hstep_all m _
              · exact hstep_all m _
      intro s₁ hs₁ hj₁ hC₁
      have h := hconst k (C + P.maxBranching) s₁ hs₁ hj₁ hC₁
      rw [htarget_eq] at h; exact h
    rcases mc.hStep j s hs hj with ⟨mStar, hmStar, E, hE, hEadv, hprob⟩
    have hadv : ∀ qRand ∈ E,
        (1 : ℝ≥0∞) ≤ f (rrtStarStep P cost params.η rRewire s mStar qRand) := by
      intro qRand hqE
      have hC₁ : (rrtStarStep P cost params.η rRewire s mStar qRand).base.reached.card ≤
          C + P.maxBranching := by
        rw [rrtStarStep_base]
        exact le_trans (reached_card_rrtStep P params.η s.base mStar qRand)
          (Nat.add_le_add_right hC _)
      exact hstay_one _ (validStarState_rrtStarStep params.η rRewire mStar qRand hs)
        (hEadv qRand hqE) hC₁
    have hab : ENNReal.ofReal (1 - tailProd) ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hstep := stepOpStar_milestone_step P cost params rRewire μQ ν hs hC hab hbase hmStar hE
      hadv mc.hpGood.le hprob
    have hprod_split : ∏ i ∈ Finset.range (k + 1), (1 - q i) = (1 - q 0) * tailProd := by
      rw [Finset.prod_range_succ']; ring
    have hlhs :
        ENNReal.ofReal (1 - ∏ i ∈ Finset.range (k + 1), (1 - q i)) =
        ENNReal.ofReal (1 - tailProd) +
          ENNReal.ofReal (min 1 (params.modeAlpha * mc.pGood / (C : ℝ))) *
            (1 - ENNReal.ofReal (1 - tailProd)) := by
      have hq0_eq : q 0 = min 1 (params.modeAlpha * mc.pGood / (C : ℝ)) := by simp [q]
      rw [hprod_split, hq0_eq]
      have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 - tailProd) = ENNReal.ofReal tailProd := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr htail_le_one)]
        congr 1; ring
      rw [hsub]
      have hq0_nonneg : 0 ≤ min 1 (params.modeAlpha * mc.pGood / (C : ℝ)) := by
        rw [← hq0_eq]; exact hq0 0
      rw [← ENNReal.ofReal_mul hq0_nonneg,
        ← ENNReal.ofReal_add (sub_nonneg.mpr htail_le_one)
          (mul_nonneg hq0_nonneg htail_nonneg)]
      congr 1; ring
    rw [← hlhs] at hstep; exact hstep

/-- Main abstract asymptotic convergence theorem from any `StarMilestoneChain`. -/
theorem tendsto_one_of_starMilestoneChain (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rRewire budget : ℝ)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    (mc : StarMilestoneChain P cost params rRewire budget μQ ν) :
    Tendsto (fun n => (stepOpStar P cost params rRewire μQ ν)^[n]
        (solvedWithinInd P budget) (initStarState P))
      atTop (nhds 1) := by
  have hback : ∀ (rem : ℕ) (_hrem : rem ≤ mc.L) (C : ℕ) (_hC1 : 1 ≤ C)
      {ε : ℝ} (_hε : 0 < ε),
      ∃ N : ℕ, ∀ s : RRTStarState Q M, ValidStarState P cost s →
        s ∈ mc.reach ⟨mc.L - rem, by omega⟩ → s.base.reached.card ≤ C →
        ENNReal.ofReal (1 - ε) ≤
          (stepOpStar P cost params rRewire μQ ν)^[N] (solvedWithinInd P budget) s := by
    intro rem
    induction rem with
    | zero =>
      intro _ C _ ε hε
      refine ⟨0, fun s hs hreach _ => ?_⟩
      simp only [Function.iterate_zero_apply, Nat.sub_zero] at hreach ⊢
      have hsol := mc.hEnd s hs hreach
      simp only [solvedWithinInd, starInd, hsol, ↓reduceIte]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    | succ rem ih =>
      intro hrem C hC1 ε hε
      let j : Fin mc.L := ⟨mc.L - (rem + 1), by omega⟩
      have hj_cast : j.castSucc = ⟨mc.L - (rem + 1), by omega⟩ := rfl
      have hj_succ : j.succ = ⟨mc.L - rem, by omega⟩ := by ext; simp [j]; omega
      have hc_pos : 0 < params.modeAlpha * mc.pGood := mul_pos params.modeAlpha_pos mc.hpGood
      obtain ⟨k, hk⟩ := exists_block_prod_le hc_pos (half_pos hε) C P.maxBranching hC1
      obtain ⟨N₂, hN₂⟩ := ih (by omega) (C + P.maxBranching * k) (by omega) (half_pos hε)
      refine ⟨k + N₂, fun s hs hreach hC => ?_⟩
      rw [Function.iterate_add_apply]
      have hpoint : ∀ s' : RRTStarState Q M, ValidStarState P cost s' →
          ENNReal.ofReal (1 - ε / 2) *
            starInd (fun u => u ∈ mc.reach j.succ ∧
              u.base.reached.card ≤ C + P.maxBranching * k) s' ≤
          (stepOpStar P cost params rRewire μQ ν)^[N₂] (solvedWithinInd P budget) s' := by
        intro s' hs'
        by_cases hgood : s' ∈ mc.reach j.succ ∧ s'.base.reached.card ≤ C + P.maxBranching * k
        · simp only [starInd, hgood.1, hgood.2, and_self, ↓reduceIte, mul_one]
          rw [hj_succ] at hgood
          exact hN₂ s' hs' hgood.1 hgood.2
        · simp only [starInd, hgood, ↓reduceIte, mul_zero, zero_le]
      have hprop : ∀ (t : ℕ) (u : RRTStarState Q M), ValidStarState P cost u →
          (stepOpStar P cost params rRewire μQ ν)^[t]
            (fun s' => ENNReal.ofReal (1 - ε / 2) *
              starInd (fun v => v ∈ mc.reach j.succ ∧
                v.base.reached.card ≤ C + P.maxBranching * k) s') u ≤
          (stepOpStar P cost params rRewire μQ ν)^[t]
            ((stepOpStar P cost params rRewire μQ ν)^[N₂] (solvedWithinInd P budget)) u := by
        intro t
        induction t with
        | zero => intro u hu; exact hpoint u hu
        | succ t iht =>
          intro u hu
          simp only [Function.iterate_succ_apply']
          exact stepOpStar_mono_valid P cost params rRewire μQ ν hu (fun v hv => iht v hv)
      have h1 := hprop k s hs
      rw [stepOpStar_iter_const_mul P cost params rRewire μQ ν ENNReal.ofReal_ne_top] at h1
      have hblock := single_star_block_bound P cost params rRewire budget μQ ν mc j k C s hs
        (by rwa [hj_cast]) hC
      have hblock' : ENNReal.ofReal (1 - ε / 2) ≤
          (stepOpStar P cost params rRewire μQ ν)^[k]
            (starInd (fun v => v ∈ mc.reach j.succ ∧
              v.base.reached.card ≤ C + P.maxBranching * k)) s :=
        le_trans (ENNReal.ofReal_le_ofReal (by linarith)) hblock
      have hcomb : ENNReal.ofReal (1 - ε) ≤
          ENNReal.ofReal (1 - ε / 2) * ENNReal.ofReal (1 - ε / 2) := by
        by_cases hle : ε / 2 ≤ 1
        · rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hle)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
        · rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]; exact bot_le
      have hmul_block :
          ENNReal.ofReal (1 - ε / 2) * ENNReal.ofReal (1 - ε / 2) ≤
            ENNReal.ofReal (1 - ε / 2) *
              (stepOpStar P cost params rRewire μQ ν)^[k]
                (starInd (fun v => v ∈ mc.reach j.succ ∧
                  v.base.reached.card ≤ C + P.maxBranching * k)) s := by
        gcongr
      exact le_trans hcomb (le_trans hmul_block h1)
  have hle1 : ∀ n, (stepOpStar P cost params rRewire μQ ν)^[n]
      (solvedWithinInd P budget) (initStarState P) ≤ 1 := by
    intro n
    apply stepOpStar_iter_le_one P cost params rRewire μQ ν _ n (initStarState P)
      (validStarState_init P cost)
    intro s; unfold solvedWithinInd starInd; split_ifs <;> simp
  rw [tendsto_order]
  constructor
  · intro a ha
    have ha_ne_top : a ≠ ⊤ := ne_top_of_lt ha
    have ha_real_lt : a.toReal < 1 := by
      have := ENNReal.toReal_strict_mono ENNReal.one_ne_top ha; simpa using this
    let ε : ℝ := (1 - a.toReal) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N, hN⟩ := hback mc.L (le_refl _) 1 (le_refl _) hε
    have hinit_reach : initStarState P ∈ mc.reach ⟨mc.L - mc.L, by omega⟩ := by
      have h0 : (⟨mc.L - mc.L, by omega⟩ : Fin (mc.L + 1)) = 0 := by ext; simp
      rw [h0]; exact mc.hInit
    have hinit_card : (initStarState P).base.reached.card ≤ 1 := by simp [initStarState, initState]
    have hN_bound := hN (initStarState P) (validStarState_init P cost) hinit_reach hinit_card
    have ha_lt : a < ENNReal.ofReal (1 - ε) := by
      have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
      rw [← ENNReal.ofReal_toReal ha_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [ε]; linarith)).mpr (by dsimp [ε]; linarith)
    rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hmono := stepOpStar_iter_mono_nat P cost params rRewire μQ ν
      (fun s m q hsol => solvedWithin_mono_rrtStarStep P cost params.η rRewire budget m q hsol)
      N n hn (initStarState P) (validStarState_init P cost)
    exact lt_of_lt_of_le ha_lt (le_trans hN_bound hmono)
  · intro b hb
    rw [eventually_atTop]
    exact ⟨0, fun n _ => lt_of_le_of_lt (hle1 n) hb⟩

end StarMarkovOperator

end

end Papers.arxiv_2503_03509

/-
Copyright (c) 2026 Valentin N. Hartmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2503_03509.Planner
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Markov Operator and Block Probability Bounds for Multi-Modal RRT

This module defines the one-step Markov expectation operator `stepOp` of Multi-Modal RRT and
proves that any finite chain of milestones (with per-step advancement probability bounded below by
`c / |s.reached|`) drives the success probability to `1` as the number of iterations `n → ∞`,
even when `|s.reached|` grows linearly with `n` (as in continuous mode families).
-/

open scoped BigOperators ENNReal
open MeasureTheory Filter

namespace Papers.arxiv_2503_03509

public section

section ElementaryBounds

/-- For `x : ℕ → ℝ` with `0 ≤ x i ≤ 1`,
`∏_{i < k} (1 - x i) ≤ 1 / (1 + ∑_{i < k} x i)`. -/
lemma prod_one_sub_le_inv_one_add_sum (x : ℕ → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    ∀ k : ℕ, ∏ i ∈ Finset.range k, (1 - x i) ≤ 1 / (1 + ∑ i ∈ Finset.range k, x i) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    set S := ∑ i ∈ Finset.range k, x i
    have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => hx0 i)
    have h1S : 0 < 1 + S := by linarith
    have h1Sx : 0 < 1 + (S + x k) := by linarith [hx0 k]
    have h1mx : 0 ≤ 1 - x k := sub_nonneg.mpr (hx1 k)
    calc
      (∏ i ∈ Finset.range k, (1 - x i)) * (1 - x k)
          ≤ (1 / (1 + S)) * (1 - x k) := mul_le_mul_of_nonneg_right ih h1mx
      _ ≤ 1 / (1 + (S + x k)) := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ h1S h1Sx]
        nlinarith [hx0 k]

/-- Cauchy condensation lower bound on the harmonic series:
`∑_{i < 2^m} 1 / (i + 1) ≥ 1 + m / 2`. -/
lemma harmonic_two_pow_ge :
    ∀ m : ℕ, (1 : ℝ) + (m : ℝ) / 2 ≤ ∑ i ∈ Finset.range (2 ^ m), (1 : ℝ) / ((i : ℝ) + 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    rw [hpow, Finset.sum_range_add]
    have htail : (1 : ℝ) / 2 ≤
        ∑ x ∈ Finset.range (2 ^ m), (1 : ℝ) / (((2 ^ m + x : ℕ) : ℝ) + 1) := by
      have hterm : ∀ x ∈ Finset.range (2 ^ m),
          (1 : ℝ) / (2 * (2 ^ m : ℝ)) ≤ (1 : ℝ) / (((2 ^ m + x : ℕ) : ℝ) + 1) := by
        intro x hx
        rw [Finset.mem_range] at hx
        have hle : ((2 ^ m + x : ℕ) : ℝ) + 1 ≤ 2 * (2 ^ m : ℝ) := by
          have hnat : 2 ^ m + x + 1 ≤ 2 * 2 ^ m := by omega
          exact_mod_cast hnat
        have hpos : (0 : ℝ) < ((2 ^ m + x : ℕ) : ℝ) + 1 := by positivity
        exact one_div_le_one_div_of_le hpos hle
      calc
        (1 : ℝ) / 2 = (2 ^ m : ℝ) * ((1 : ℝ) / (2 * (2 ^ m : ℝ))) := by
          have hne : (2 ^ m : ℝ) ≠ 0 := by positivity
          field_simp [hne]
        _ = ∑ _x ∈ Finset.range (2 ^ m), (1 : ℝ) / (2 * (2 ^ m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ ∑ x ∈ Finset.range (2 ^ m), (1 : ℝ) / (((2 ^ m + x : ℕ) : ℝ) + 1) :=
          Finset.sum_le_sum hterm
    have hsucc : (1 : ℝ) + ((m + 1 : ℕ) : ℝ) / 2 = (1 + (m : ℝ) / 2) + 1 / 2 := by
      push_cast; ring
    linarith

/-- For any `c > 0`, `C ≥ 1`, `B : ℕ`, and `δ > 0`, there exists a block length `k`
such that `∏_{i < k} (1 - min 1 (c / (C + B * i))) ≤ δ`. -/
lemma exists_block_prod_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (C B : ℕ) (hC : 1 ≤ C) :
    ∃ k : ℕ, ∏ i ∈ Finset.range k, (1 - min 1 (c / ((C + B * i : ℕ) : ℝ))) ≤ δ := by
  let x : ℕ → ℝ := fun i => min 1 (c / ((C + B * i : ℕ) : ℝ))
  have hx0 : ∀ i, 0 ≤ x i := by
    intro i
    apply le_min zero_le_one
    apply div_nonneg hc.le
    exact Nat.cast_nonneg _
  have hx1 : ∀ i, x i ≤ 1 := fun i => min_le_left _ _
  have hden_pos : ∀ i, (0 : ℝ) < ((C + B * i : ℕ) : ℝ) := by
    intro i
    have : 0 < C + B * i := by omega
    exact Nat.cast_pos.mpr this
  let a : ℝ := min 1 (c / ((C + B : ℕ) : ℝ))
  have ha_pos : 0 < a := by
    apply lt_min zero_lt_one
    apply div_pos hc
    have : 0 < C + B := by omega
    exact Nat.cast_pos.mpr this
  have hterm : ∀ i : ℕ, a * (1 / ((i : ℝ) + 1)) ≤ x i := by
    intro i
    have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by linarith
    apply le_min
    · calc
        a * (1 / ((i : ℝ) + 1)) ≤ 1 * 1 := by
          apply mul_le_mul (min_le_left _ _) _ (by positivity) zero_le_one
          exact (div_le_one hi1_pos).mpr hi1
        _ = 1 := one_mul 1
    · have hCB : ((C + B * i : ℕ) : ℝ) ≤ ((C + B : ℕ) : ℝ) * ((i : ℝ) + 1) := by
        have hnat : C + B * i ≤ (C + B) * (i + 1) := by
          have : (C + B) * (i + 1) = C * i + C + B * i + B := by ring
          omega
        exact_mod_cast hnat
      have hCB_pos : (0 : ℝ) < ((C + B : ℕ) : ℝ) := by
        have : 0 < C + B := by omega
        exact Nat.cast_pos.mpr this
      calc
        a * (1 / ((i : ℝ) + 1))
            ≤ (c / ((C + B : ℕ) : ℝ)) * (1 / ((i : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = c / (((C + B : ℕ) : ℝ) * ((i : ℝ) + 1)) := by rw [mul_one_div, div_div]
        _ ≤ c / ((C + B * i : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hc.le (hden_pos i) hCB
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / (a * δ))
  refine ⟨2 ^ m, ?_⟩
  have hsum : a * (1 + (m : ℝ) / 2) ≤ ∑ i ∈ Finset.range (2 ^ m), x i := by
    calc
      a * (1 + (m : ℝ) / 2)
          ≤ a * ∑ i ∈ Finset.range (2 ^ m), (1 : ℝ) / ((i : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_two_pow_ge m) ha_pos.le
      _ = ∑ i ∈ Finset.range (2 ^ m), a * ((1 : ℝ) / ((i : ℝ) + 1)) := by
        rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range (2 ^ m), x i :=
        Finset.sum_le_sum (fun i _ => hterm i)
  have h1S : 1 / δ ≤ 1 + ∑ i ∈ Finset.range (2 ^ m), x i := by
    have haδ : 0 < a * δ := mul_pos ha_pos hδ
    have hm' : 2 < (m : ℝ) * (a * δ) := (div_lt_iff₀ haδ).mp hm
    have h1 : 1 / δ < a * ((m : ℝ) / 2) := by
      rw [div_lt_iff₀ hδ]
      linarith
    linarith
  have hprod := prod_one_sub_le_inv_one_add_sum x hx0 hx1 (2 ^ m)
  have hinv : 1 / (1 + ∑ i ∈ Finset.range (2 ^ m), x i) ≤ δ := by
    have hpos : 0 < 1 / δ := div_pos zero_lt_one hδ
    calc
      1 / (1 + ∑ i ∈ Finset.range (2 ^ m), x i) ≤ 1 / (1 / δ) :=
        one_div_le_one_div_of_le hpos h1S
      _ = δ := one_div_one_div δ
  exact le_trans hprod hinv

end ElementaryBounds

section MarkovOperator

variable {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [MeasurableSpace Q] [DecidableEq Q] [DecidableEq M]

open Classical in
/-- Indicator function `1_A : RRTState Q M → ℝ≥0∞` of a state predicate `A`. -/
@[expose] noncomputable def stateInd (A : RRTState Q M → Prop) (s : RRTState Q M) : ℝ≥0∞ :=
  if A s then 1 else 0

/-- Indicator of the solved predicate `solved P`. -/
@[expose] noncomputable def solvedIndicator (P : MRMGProblem Q M) : RRTState Q M → ℝ≥0∞ :=
  stateInd (solved P)

/-- One-step Markov expectation operator of Multi-Modal RRT:
1. Samples an active mode `m ∈ s.reached` with probability `modeWeight params s m`.
2. With probability `1 - pTrans`, draws `q ~ μQ` (free-space configuration sampler);
   with probability `pTrans`, draws `q ~ ν m` (goal/transition sampler in mode `m`).
3. Applies the deterministic RRT extension step `rrtStep P params.η s m q`. -/
@[expose] noncomputable def stepOp (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) (ν : M → Measure Q)
    (f : RRTState Q M → ℝ≥0∞) (s : RRTState Q M) : ℝ≥0∞ :=
  ∑ m ∈ s.reached, modeWeight params s m *
    (ENNReal.ofReal (1 - params.pTrans) * ∫⁻ q, f (rrtStep P params.η s m q) ∂μQ +
     ENNReal.ofReal params.pTrans * ∫⁻ q, f (rrtStep P params.η s m q) ∂(ν m))

/-- Monotonicity of `stepOp` in `f`. -/
lemma stepOp_mono (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) (ν : M → Measure Q)
    {f g : RRTState Q M → ℝ≥0∞} (hfg : ∀ s, f s ≤ g s) (s : RRTState Q M) :
    stepOp P params μQ ν f s ≤ stepOp P params μQ ν g s := by
  unfold stepOp
  apply Finset.sum_le_sum
  intro m _
  gcongr
  · exact hfg _
  · exact hfg _

/-- Monotonicity of `stepOp` restricted to valid states. -/
lemma stepOp_mono_valid (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) (ν : M → Measure Q)
    {f g : RRTState Q M → ℝ≥0∞} {s : RRTState Q M}
    (hs : ValidState P s)
    (hfg : ∀ s', ValidState P s' → f s' ≤ g s') :
    stepOp P params μQ ν f s ≤ stepOp P params μQ ν g s := by
  unfold stepOp
  apply Finset.sum_le_sum
  intro m _
  gcongr
  · exact hfg _ (validState_rrtStep params.η m _ hs)
  · exact hfg _ (validState_rrtStep params.η m _ hs)

/-- Monotonicity of iterated `stepOp`. -/
lemma stepOp_iter_mono (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) (ν : M → Measure Q)
    {f g : RRTState Q M → ℝ≥0∞} (hfg : ∀ s, f s ≤ g s) :
    ∀ n s, (stepOp P params μQ ν)^[n] f s ≤ (stepOp P params μQ ν)^[n] g s := by
  intro n
  induction n with
  | zero => intro s; exact hfg s
  | succ n ih =>
    intro s
    simp only [Function.iterate_succ_apply']
    exact stepOp_mono P params μQ ν ih s

/-- `stepOp` preserves constant functions on valid states. -/
lemma stepOp_const (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    (c : ℝ≥0∞) {s : RRTState Q M} (hs : ValidState P s) :
    stepOp P params μQ ν (fun _ => c) s = c := by
  unfold stepOp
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
  rw [← Finset.sum_mul, sum_modeWeight params hs, one_mul]

/-- `stepOp` maps functions bounded by `1` to functions bounded by `1`. -/
lemma stepOp_le_one (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    {f : RRTState Q M → ℝ≥0∞} (hf : ∀ s, f s ≤ 1) {s : RRTState Q M} (hs : ValidState P s) :
    stepOp P params μQ ν f s ≤ 1 := by
  calc
    stepOp P params μQ ν f s ≤ stepOp P params μQ ν (fun _ => 1) s :=
      stepOp_mono P params μQ ν hf s
    _ = 1 := stepOp_const P params μQ ν 1 hs

/-- Iterated `stepOp` preserves the upper bound `1` on valid states. -/
lemma stepOp_iter_le_one (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    {f : RRTState Q M → ℝ≥0∞} (hf : ∀ s, f s ≤ 1) :
    ∀ n s, ValidState P s → (stepOp P params μQ ν)^[n] f s ≤ 1 := by
  intro n
  induction n with
  | zero => intro s _; exact hf s
  | succ n ih =>
    intro s hs
    simp only [Function.iterate_succ_apply']
    calc
      stepOp P params μQ ν ((stepOp P params μQ ν)^[n] f) s
          ≤ stepOp P params μQ ν (fun _ => 1) s :=
        stepOp_mono_valid P params μQ ν hs (fun s' hs' => ih s' hs')
      _ = 1 := stepOp_const P params μQ ν 1 hs

/-- `stepOp` commutes with finite scalar multiplication. -/
lemma stepOp_const_mul (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) (ν : M → Measure Q)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : RRTState Q M → ℝ≥0∞) (s : RRTState Q M) :
    stepOp P params μQ ν (fun s' => c * f s') s = c * stepOp P params μQ ν f s := by
  unfold stepOp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [lintegral_const_mul' c _ hc, lintegral_const_mul' c _ hc]
  ring

/-- Iterated `stepOp` commutes with finite scalar multiplication. -/
lemma stepOp_iter_const_mul (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) (ν : M → Measure Q)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : RRTState Q M → ℝ≥0∞) :
    ∀ n s, (stepOp P params μQ ν)^[n] (fun s' => c * f s') s =
      c * (stepOp P params μQ ν)^[n] f s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    simp only [Function.iterate_succ_apply']
    have hfun : (stepOp P params μQ ν)^[n] (fun s' => c * f s') =
        fun s' => c * (stepOp P params μQ ν)^[n] f s' := funext ih
    rw [hfun, stepOp_const_mul P params μQ ν hc]

/-- Monotonicity in iteration count `n` when the target indicator is monotone under `rrtStep`. -/
lemma stepOp_iter_mono_nat (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    {A : RRTState Q M → Prop}
    (hA : ∀ s m q, A s → A (rrtStep P params.η s m q)) :
    ∀ n₁ n₂, n₁ ≤ n₂ → ∀ s, ValidState P s →
      (stepOp P params μQ ν)^[n₁] (stateInd A) s ≤
      (stepOp P params μQ ν)^[n₂] (stateInd A) s := by
  have h1step : ∀ s, ValidState P s → stateInd A s ≤ stepOp P params μQ ν (stateInd A) s := by
    intro s hs
    by_cases hAs : A s
    · simp only [stateInd, hAs, ↓reduceIte]
      have hge : ∀ m q, (1 : ℝ≥0∞) ≤ stateInd A (rrtStep P params.η s m q) := by
        intro m q
        simp only [stateInd, hA s m q hAs, ↓reduceIte, le_refl]
      calc
        (1 : ℝ≥0∞) = stepOp P params μQ ν (fun _ => 1) s :=
          (stepOp_const P params μQ ν 1 hs).symm
        _ ≤ stepOp P params μQ ν (stateInd A) s := by
          unfold stepOp
          apply Finset.sum_le_sum
          intro m _
          gcongr
          · exact hge m _
          · exact hge m _
    · simp only [stateInd, hAs, ↓reduceIte, zero_le]
  have hsucc : ∀ n s, ValidState P s →
      (stepOp P params μQ ν)^[n] (stateInd A) s ≤
      (stepOp P params μQ ν)^[n + 1] (stateInd A) s := by
    intro n
    induction n with
    | zero => intro s hs; exact h1step s hs
    | succ n ih =>
      intro s hs
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact stepOp_mono_valid P params μQ ν hs (fun s' hs' => ih s' hs')
  intro n₁ n₂ hle
  induction hle with
  | refl => intro s _; exact le_refl _
  | @step m _ ih =>
    intro s hs
    exact le_trans (ih s hs) (hsucc m s hs)

/-- Key single-step milestone advancement lower bound:
if `f (rrtStep s m q) ≥ a` everywhere, and on a single mode `mStar ∈ s.reached` and measurable
set `E` we have `f (rrtStep s mStar q) ≥ b ≥ a` with probability at least `pGood` (via either
`μQ` or `ν mStar`), then `stepOp f s ≥ a + qStep * (b - a)` where
`qStep = min 1 (modeAlpha * pGood / C)`. -/
lemma stepOp_milestone_step (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    {s : RRTState Q M} (hs : ValidState P s)
    {C : ℕ} (hC : s.reached.card ≤ C)
    {f : RRTState Q M → ℝ≥0∞} {a b : ℝ≥0∞} (hab : a ≤ b)
    (hbase : ∀ m ∈ s.reached, ∀ q : Q, a ≤ f (rrtStep P params.η s m q))
    {mStar : M} (hmStar : mStar ∈ s.reached)
    {E : Set Q} (hE : MeasurableSet E)
    (hadv : ∀ q ∈ E, b ≤ f (rrtStep P params.η s mStar q))
    {pGood : ℝ} (_hpGood : 0 ≤ pGood)
    (hprob : ENNReal.ofReal pGood ≤ ENNReal.ofReal (1 - params.pTrans) * μQ E ∨
             ENNReal.ofReal pGood ≤ ENNReal.ofReal params.pTrans * ν mStar E) :
    a + ENNReal.ofReal (min 1 (params.modeAlpha * pGood / (C : ℝ))) * (b - a) ≤
      stepOp P params μQ ν f s := by
  have h1p : ENNReal.ofReal (1 - params.pTrans) + ENNReal.ofReal params.pTrans = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr params.hpTrans_lt_one.le) params.hpTrans_pos.le]
    have : 1 - params.pTrans + params.pTrans = 1 := by ring
    rw [this, ENNReal.ofReal_one]
  have hint_base : ∀ (m : M) (_ : m ∈ s.reached) (μ : Measure Q) [IsProbabilityMeasure μ],
      a ≤ ∫⁻ q, f (rrtStep P params.η s m q) ∂μ := by
    intro m hm μ _
    calc
      a = ∫⁻ _q, a ∂μ := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ q, f (rrtStep P params.η s m q) ∂μ := lintegral_mono (hbase m hm)
  have hint_adv : ∀ (μ : Measure Q) [IsProbabilityMeasure μ],
      a + (b - a) * μ E ≤ ∫⁻ q, f (rrtStep P params.η s mStar q) ∂μ := by
    intro μ _
    have hpt : ∀ q : Q, a + E.indicator (fun _ => b - a) q ≤ f (rrtStep P params.η s mStar q) := by
      intro q
      by_cases hq : q ∈ E
      · rw [Set.indicator_of_mem hq, add_tsub_cancel_of_le hab]
        exact hadv q hq
      · rw [Set.indicator_of_notMem hq, add_zero]
        exact hbase mStar hmStar q
    calc
      a + (b - a) * μ E
          = (∫⁻ _q, a ∂μ) + ∫⁻ q, E.indicator (fun _ => b - a) q ∂μ := by
        rw [lintegral_const, measure_univ, mul_one, lintegral_indicator hE, setLIntegral_const]
      _ = ∫⁻ q, (a + E.indicator (fun _ => b - a) q) ∂μ :=
        (lintegral_add_left measurable_const _).symm
      _ ≤ ∫⁻ q, f (rrtStep P params.η s mStar q) ∂μ := lintegral_mono hpt
  have hmode_base : ∀ m ∈ s.reached,
      a ≤ ENNReal.ofReal (1 - params.pTrans) * ∫⁻ q, f (rrtStep P params.η s m q) ∂μQ +
          ENNReal.ofReal params.pTrans * ∫⁻ q, f (rrtStep P params.η s m q) ∂(ν m) := by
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
        ENNReal.ofReal (1 - params.pTrans) * ∫⁻ q, f (rrtStep P params.η s mStar q) ∂μQ +
        ENNReal.ofReal params.pTrans * ∫⁻ q, f (rrtStep P params.η s mStar q) ∂(ν mStar) := by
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
            _ = ENNReal.ofReal (1 - params.pTrans) * (a + (b - a) * μQ E) +
                ENNReal.ofReal params.pTrans * a := by ring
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
            _ = ENNReal.ofReal (1 - params.pTrans) * a +
                ENNReal.ofReal params.pTrans * (a + (b - a) * ν mStar E) := by ring
        _ ≤ _ := by
          gcongr
          · exact hint_base mStar hmStar μQ
          · exact hint_adv (ν mStar)
  have hw : ENNReal.ofReal (min 1 (params.modeAlpha * pGood / (C : ℝ))) ≤
      modeWeight params s mStar * ENNReal.ofReal pGood := by
    have hcard_le : (s.reached.card : ℝ≥0∞) ≤ (C : ℝ≥0∞) := by exact_mod_cast hC
    have hCpos : (0 : ℝ) < (C : ℝ) := by
      have : 0 < C := lt_of_lt_of_le hs.hReachedNonempty.card_pos hC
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
      _ ≤ (ENNReal.ofReal params.modeAlpha / (s.reached.card : ℝ≥0∞)) * ENNReal.ofReal pGood := by
        gcongr
      _ ≤ modeWeight params s mStar * ENNReal.ofReal pGood := by
        gcongr
        exact modeWeight_ge params hs hmStar
  unfold stepOp
  rw [← Finset.add_sum_erase _ _ hmStar]
  have hrest :
      (∑ m ∈ s.reached.erase mStar, modeWeight params s m) * a ≤
        ∑ m ∈ s.reached.erase mStar, modeWeight params s m *
          (ENNReal.ofReal (1 - params.pTrans) * ∫⁻ q, f (rrtStep P params.η s m q) ∂μQ +
           ENNReal.ofReal params.pTrans * ∫⁻ q, f (rrtStep P params.η s m q) ∂(ν m)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro m hm
    have := hmode_base m (Finset.mem_of_mem_erase hm)
    gcongr
  have hsum_w :
      modeWeight params s mStar + ∑ m ∈ s.reached.erase mStar, modeWeight params s m = 1 := by
    rw [Finset.add_sum_erase _ _ hmStar]
    exact sum_modeWeight params hs
  calc
    a + ENNReal.ofReal (min 1 (params.modeAlpha * pGood / (C : ℝ))) * (b - a)
        ≤ a + (modeWeight params s mStar * ENNReal.ofReal pGood) * (b - a) := by gcongr
    _ = (modeWeight params s mStar + ∑ m ∈ s.reached.erase mStar, modeWeight params s m) * a +
        modeWeight params s mStar * (ENNReal.ofReal pGood * (b - a)) := by
      rw [hsum_w, one_mul, mul_assoc]
    _ = modeWeight params s mStar * (a + ENNReal.ofReal pGood * (b - a)) +
        (∑ m ∈ s.reached.erase mStar, modeWeight params s m) * a := by ring
    _ ≤ modeWeight params s mStar *
          (ENNReal.ofReal (1 - params.pTrans) * ∫⁻ q, f (rrtStep P params.η s mStar q) ∂μQ +
           ENNReal.ofReal params.pTrans * ∫⁻ q, f (rrtStep P params.η s mStar q) ∂(ν mStar)) +
        ∑ m ∈ s.reached.erase mStar, modeWeight params s m *
          (ENNReal.ofReal (1 - params.pTrans) * ∫⁻ q, f (rrtStep P params.η s m q) ∂μQ +
           ENNReal.ofReal params.pTrans * ∫⁻ q, f (rrtStep P params.η s m q) ∂(ν m)) := by
      gcongr

/-- Abstract milestone chain for proving probabilistic completeness of Multi-Modal RRT. -/
structure MilestoneChain (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) (ν : M → Measure Q) where
  /-- Number of milestone transitions. -/
  L : ℕ
  /-- Milestone sets of planner states indexed by `Fin (L + 1)`. -/
  reach : Fin (L + 1) → Set (RRTState Q M)
  /-- Uniform per-step advancement probability lower bound (given the right mode is sampled). -/
  pGood : ℝ
  /-- Positivity of `pGood`. -/
  hpGood : 0 < pGood
  /-- The initial state satisfies milestone `0`. -/
  hInit : initState P ∈ reach 0
  /-- Each milestone set is preserved by `rrtStep`. -/
  hMono : ∀ (j : Fin (L + 1)) (s : RRTState Q M) (m : M) (q : Q),
    ValidState P s → s ∈ reach j → rrtStep P params.η s m q ∈ reach j
  /-- Reaching the final milestone implies `solved P`. -/
  hEnd : ∀ s : RRTState Q M, ValidState P s → s ∈ reach (Fin.last L) → solved P s
  /-- Every state in milestone `j` can advance to `j + 1` with probability at least `pGood`. -/
  hStep : ∀ (j : Fin L) (s : RRTState Q M), ValidState P s → s ∈ reach j.castSucc →
    ∃ m ∈ s.reached, ∃ E : Set Q, MeasurableSet E ∧
      (∀ q ∈ E, rrtStep P params.η s m q ∈ reach j.succ) ∧
      (ENNReal.ofReal pGood ≤ ENNReal.ofReal (1 - params.pTrans) * μQ E ∨
       ENNReal.ofReal pGood ≤ ENNReal.ofReal params.pTrans * ν m E)

/-- Single-milestone block bound: starting from a valid state satisfying milestone `j`
with `|s.reached| ≤ C`, after `k` iterations the probability of reaching milestone `j+1`
(while keeping `|s'.reached| ≤ C + B * k`) is at least `1 - ∏_{i < k} (1 - q(C + B * i))`. -/
lemma single_milestone_block_bound (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    (mc : MilestoneChain P params μQ ν) (j : Fin mc.L) :
    ∀ (k C : ℕ) (s : RRTState Q M),
      ValidState P s →
      s ∈ mc.reach j.castSucc →
      s.reached.card ≤ C →
      ENNReal.ofReal (1 - ∏ i ∈ Finset.range k,
          (1 - min 1 (params.modeAlpha * mc.pGood / ((C + P.maxBranching * i : ℕ) : ℝ)))) ≤
        (stepOp P params μQ ν)^[k]
          (stateInd (fun s' => s' ∈ mc.reach j.succ ∧
            s'.reached.card ≤ C + P.maxBranching * k)) s := by
  intro k
  induction k with
  | zero =>
    intro C s _ _ _
    simp
  | succ k ih =>
    intro C s hs hj hC
    simp only [Function.iterate_succ_apply']
    let q : ℕ → ℝ := fun i =>
      min 1 (params.modeAlpha * mc.pGood / ((C + P.maxBranching * i : ℕ) : ℝ))
    have hq0 : ∀ i, 0 ≤ q i := by
      intro i
      apply le_min zero_le_one
      exact div_nonneg (mul_nonneg params.modeAlpha_pos.le mc.hpGood.le) (Nat.cast_nonneg _)
    have hq1 : ∀ i, q i ≤ 1 := fun i => min_le_left _ _
    let tailProd : ℝ := ∏ i ∈ Finset.range k, (1 - q (i + 1))
    have htail_nonneg : 0 ≤ tailProd :=
      Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hq1 (i + 1)))
    have htail_le_one : tailProd ≤ 1 := by
      dsimp only [tailProd]
      clear ih htail_nonneg
      induction k with
      | zero => simp
      | succ t iht =>
        rw [Finset.prod_range_succ]
        have hpos : 0 ≤ ∏ i ∈ Finset.range t, (1 - q (i + 1)) :=
          Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hq1 (i + 1)))
        nlinarith [hq0 (t + 1), hq1 (t + 1)]
    let target : RRTState Q M → Prop :=
      fun s' => s' ∈ mc.reach j.succ ∧ s'.reached.card ≤ C + P.maxBranching * (k + 1)
    let f : RRTState Q M → ℝ≥0∞ := (stepOp P params μQ ν)^[k] (stateInd target)
    have hC_shift : ∀ i, C + P.maxBranching + P.maxBranching * i =
        C + P.maxBranching * (i + 1) := by
      intro i; ring
    have htarget_eq : (fun s' : RRTState Q M =>
        s' ∈ mc.reach j.succ ∧ s'.reached.card ≤ (C + P.maxBranching) + P.maxBranching * k) =
        target := by
      ext s'; simp [target, hC_shift k]
    have hbase : ∀ m ∈ s.reached, ∀ qRand : Q,
        ENNReal.ofReal (1 - tailProd) ≤ f (rrtStep P params.η s m qRand) := by
      intro m _ qRand
      have hs₁ := validState_rrtStep params.η m qRand hs
      have hj₁ := mc.hMono j.castSucc s m qRand hs hj
      have hC₁ : (rrtStep P params.η s m qRand).reached.card ≤ C + P.maxBranching :=
        le_trans (reached_card_rrtStep P params.η s m qRand) (Nat.add_le_add_right hC _)
      have hih := ih (C + P.maxBranching) (rrtStep P params.η s m qRand) hs₁ hj₁ hC₁
      rw [htarget_eq] at hih
      have hprod_eq :
          (∏ i ∈ Finset.range k,
            (1 - min 1 (params.modeAlpha * mc.pGood /
              (((C + P.maxBranching) + P.maxBranching * i : ℕ) : ℝ)))) = tailProd := by
        apply Finset.prod_congr rfl
        intro i _
        simp only [q, hC_shift i]
      rw [hprod_eq] at hih
      exact hih
    have hstay_one : ∀ (s₁ : RRTState Q M), ValidState P s₁ →
        s₁ ∈ mc.reach j.succ → s₁.reached.card ≤ C + P.maxBranching →
        (1 : ℝ≥0∞) ≤ f s₁ := by
      have hconst : ∀ (t D : ℕ) (u : RRTState Q M), ValidState P u →
          u ∈ mc.reach j.succ → u.reached.card ≤ D →
          (1 : ℝ≥0∞) ≤ (stepOp P params μQ ν)^[t]
            (stateInd (fun s' => s' ∈ mc.reach j.succ ∧
              s'.reached.card ≤ D + P.maxBranching * t)) u := by
        intro t
        induction t with
        | zero =>
          intro D u _ hu hD
          simp only [Function.iterate_zero_apply, stateInd, mul_zero, add_zero, hu, hD, and_self,
            ↓reduceIte, le_refl]
        | succ t iht =>
          intro D u hu hju hD
          simp only [Function.iterate_succ_apply']
          have hEq : (fun s' : RRTState Q M =>
              s' ∈ mc.reach j.succ ∧ s'.reached.card ≤ (D + P.maxBranching) + P.maxBranching * t) =
              (fun s' : RRTState Q M =>
              s' ∈ mc.reach j.succ ∧ s'.reached.card ≤ D + P.maxBranching * (t + 1)) := by
            have hadd : D + P.maxBranching + P.maxBranching * t =
                D + P.maxBranching * (t + 1) := by ring
            ext s'; simp [hadd]
          have hstep_all : ∀ (m : M) (qRand : Q),
              (1 : ℝ≥0∞) ≤ (stepOp P params μQ ν)^[t]
                (stateInd (fun s' => s' ∈ mc.reach j.succ ∧
                  s'.reached.card ≤ D + P.maxBranching * (t + 1)))
                (rrtStep P params.η u m qRand) := by
            intro m qRand
            have hstep := iht (D + P.maxBranching) (rrtStep P params.η u m qRand)
              (validState_rrtStep params.η m qRand hu)
              (mc.hMono j.succ u m qRand hu hju)
              (le_trans (reached_card_rrtStep P params.η u m qRand) (Nat.add_le_add_right hD _))
            rw [hEq] at hstep
            exact hstep
          calc
            (1 : ℝ≥0∞) = stepOp P params μQ ν (fun _ => 1) u :=
              (stepOp_const P params μQ ν 1 hu).symm
            _ ≤ stepOp P params μQ ν
                ((stepOp P params μQ ν)^[t]
                  (stateInd (fun s' => s' ∈ mc.reach j.succ ∧
                    s'.reached.card ≤ D + P.maxBranching * (t + 1)))) u := by
              unfold stepOp
              apply Finset.sum_le_sum
              intro m _
              gcongr
              · exact hstep_all m _
              · exact hstep_all m _
      intro s₁ hs₁ hj₁ hC₁
      have h := hconst k (C + P.maxBranching) s₁ hs₁ hj₁ hC₁
      rw [htarget_eq] at h
      exact h
    rcases mc.hStep j s hs hj with ⟨mStar, hmStar, E, hE, hEadv, hprob⟩
    have hadv : ∀ qRand ∈ E, (1 : ℝ≥0∞) ≤ f (rrtStep P params.η s mStar qRand) := by
      intro qRand hqE
      exact hstay_one (rrtStep P params.η s mStar qRand)
        (validState_rrtStep params.η mStar qRand hs)
        (hEadv qRand hqE)
        (le_trans (reached_card_rrtStep P params.η s mStar qRand) (Nat.add_le_add_right hC _))
    have hab : ENNReal.ofReal (1 - tailProd) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hstep := stepOp_milestone_step P params μQ ν hs hC hab hbase hmStar hE hadv
      mc.hpGood.le hprob
    have hprod_split :
        ∏ i ∈ Finset.range (k + 1), (1 - q i) = (1 - q 0) * tailProd := by
      rw [Finset.prod_range_succ']
      ring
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
    rw [← hlhs] at hstep
    exact hstep

/-- Main abstract probabilistic completeness theorem from any `MilestoneChain`:
as `n → ∞`, `(stepOp P params μQ ν)^[n] (solvedIndicator P) (initState P) → 1`. -/
theorem tendsto_one_of_milestoneChain (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    (mc : MilestoneChain P params μQ ν) :
    Tendsto (fun n => (stepOp P params μQ ν)^[n] (solvedIndicator P) (initState P))
      atTop (nhds 1) := by
  have hback : ∀ (rem : ℕ) (_hrem : rem ≤ mc.L) (C : ℕ) (_hC1 : 1 ≤ C)
      {ε : ℝ} (_hε : 0 < ε),
      ∃ N : ℕ, ∀ s : RRTState Q M, ValidState P s →
        s ∈ mc.reach ⟨mc.L - rem, by omega⟩ → s.reached.card ≤ C →
        ENNReal.ofReal (1 - ε) ≤ (stepOp P params μQ ν)^[N] (solvedIndicator P) s := by
    intro rem
    induction rem with
    | zero =>
      intro _ C _ ε hε
      refine ⟨0, ?_⟩
      intro s hs hreach _
      simp only [Function.iterate_zero_apply, Nat.sub_zero] at hreach ⊢
      have hsol : solved P s := mc.hEnd s hs hreach
      simp only [solvedIndicator, stateInd, hsol, ↓reduceIte]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    | succ rem ih =>
      intro hrem C hC1 ε hε
      let j : Fin mc.L := ⟨mc.L - (rem + 1), by omega⟩
      have hj_cast : j.castSucc = ⟨mc.L - (rem + 1), by omega⟩ := rfl
      have hj_succ : j.succ = ⟨mc.L - rem, by omega⟩ := by
        ext; simp [j]; omega
      have hc_pos : 0 < params.modeAlpha * mc.pGood := mul_pos params.modeAlpha_pos mc.hpGood
      obtain ⟨k, hk⟩ := exists_block_prod_le hc_pos (half_pos hε) C P.maxBranching hC1
      have hC'1 : 1 ≤ C + P.maxBranching * k := by omega
      obtain ⟨N₂, hN₂⟩ := ih (by omega) (C + P.maxBranching * k) hC'1 (half_pos hε)
      refine ⟨k + N₂, ?_⟩
      intro s hs hreach hC
      rw [Function.iterate_add_apply]
      have hpoint : ∀ s' : RRTState Q M, ValidState P s' →
          ENNReal.ofReal (1 - ε / 2) *
            stateInd (fun u => u ∈ mc.reach j.succ ∧
              u.reached.card ≤ C + P.maxBranching * k) s' ≤
          (stepOp P params μQ ν)^[N₂] (solvedIndicator P) s' := by
        intro s' hs'
        by_cases hgood : s' ∈ mc.reach j.succ ∧ s'.reached.card ≤ C + P.maxBranching * k
        · simp only [stateInd, hgood.1, hgood.2, and_self, ↓reduceIte, mul_one]
          rw [hj_succ] at hgood
          exact hN₂ s' hs' hgood.1 hgood.2
        · simp only [stateInd, hgood, ↓reduceIte, mul_zero, zero_le]
      have hprop : ∀ (t : ℕ) (u : RRTState Q M), ValidState P u →
          (stepOp P params μQ ν)^[t]
            (fun s' => ENNReal.ofReal (1 - ε / 2) *
              stateInd (fun v => v ∈ mc.reach j.succ ∧
                v.reached.card ≤ C + P.maxBranching * k) s') u ≤
          (stepOp P params μQ ν)^[t] ((stepOp P params μQ ν)^[N₂] (solvedIndicator P)) u := by
        intro t
        induction t with
        | zero => intro u hu; exact hpoint u hu
        | succ t iht =>
          intro u hu
          simp only [Function.iterate_succ_apply']
          exact stepOp_mono_valid P params μQ ν hu (fun v hv => iht v hv)
      have h1 := hprop k s hs
      rw [stepOp_iter_const_mul P params μQ ν ENNReal.ofReal_ne_top] at h1
      have hblock := single_milestone_block_bound P params μQ ν mc j k C s hs
        (by rwa [hj_cast]) hC
      have hblock' : ENNReal.ofReal (1 - ε / 2) ≤
          (stepOp P params μQ ν)^[k]
            (stateInd (fun v => v ∈ mc.reach j.succ ∧
              v.reached.card ≤ C + P.maxBranching * k)) s :=
        le_trans (ENNReal.ofReal_le_ofReal (by linarith)) hblock
      have hcomb :
          ENNReal.ofReal (1 - ε) ≤
            ENNReal.ofReal (1 - ε / 2) * ENNReal.ofReal (1 - ε / 2) := by
        by_cases hle : ε / 2 ≤ 1
        · rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hle)]
          apply ENNReal.ofReal_le_ofReal
          nlinarith
        · have hneg : 1 - ε ≤ 0 := by linarith
          rw [ENNReal.ofReal_eq_zero.mpr hneg]
          exact bot_le
      have hmul_block :
          ENNReal.ofReal (1 - ε / 2) * ENNReal.ofReal (1 - ε / 2) ≤
            ENNReal.ofReal (1 - ε / 2) *
              (stepOp P params μQ ν)^[k]
                (stateInd (fun v => v ∈ mc.reach j.succ ∧
                  v.reached.card ≤ C + P.maxBranching * k)) s := by
        gcongr
      exact le_trans hcomb (le_trans hmul_block h1)
  have hle1 : ∀ n, (stepOp P params μQ ν)^[n] (solvedIndicator P) (initState P) ≤ 1 := by
    intro n
    apply stepOp_iter_le_one P params μQ ν _ n (initState P) (validState_init P)
    intro s
    unfold solvedIndicator stateInd
    split_ifs <;> simp
  rw [tendsto_order]
  constructor
  · intro a ha
    have ha_ne_top : a ≠ ⊤ := ne_top_of_lt ha
    have ha_real_lt : a.toReal < 1 := by
      have := ENNReal.toReal_strict_mono ENNReal.one_ne_top ha
      simpa using this
    let ε : ℝ := (1 - a.toReal) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N, hN⟩ := hback mc.L (le_refl _) 1 (le_refl _) hε
    have hinit_reach : initState P ∈ mc.reach ⟨mc.L - mc.L, by omega⟩ := by
      have h0 : (⟨mc.L - mc.L, by omega⟩ : Fin (mc.L + 1)) = 0 := by ext; simp
      rw [h0]
      exact mc.hInit
    have hinit_card : (initState P).reached.card ≤ 1 := by simp [initState]
    have hN_bound : ENNReal.ofReal (1 - ε) ≤
        (stepOp P params μQ ν)^[N] (solvedIndicator P) (initState P) :=
      hN (initState P) (validState_init P) hinit_reach hinit_card
    have ha_lt : a < ENNReal.ofReal (1 - ε) := by
      have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
      rw [← ENNReal.ofReal_toReal ha_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [ε]; linarith)).mpr (by dsimp [ε]; linarith)
    rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hmono := stepOp_iter_mono_nat P params μQ ν
      (fun s m q hsol => solved_mono_rrtStep P params.η m q hsol)
      N n hn (initState P) (validState_init P)
    exact lt_of_lt_of_le ha_lt (le_trans hN_bound hmono)
  · intro b hb
    rw [eventually_atTop]
    exact ⟨0, fun n _ => lt_of_le_of_lt (hle1 n) hb⟩

/-- Bridge lemma: for any probability space `(Ω, μ)` carrying a Markov realization
`S : ℕ → Ω → RRTState Q M` of `stepOp`, the `n`-step operator lower-bounds the
expected value `∫⁻ ω, f (S n ω) ∂μ`. -/
lemma stepOp_iter_le_lintegral_markov (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) (ν : M → Measure Q)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → RRTState Q M)
    (hS0 : ∀ ω, S 0 ω = initState P)
    (hMarkov : ∀ (t : ℕ) (f : RRTState Q M → ℝ≥0∞),
      ∫⁻ ω, stepOp P params μQ ν f (S t ω) ∂μ ≤ ∫⁻ ω, f (S (t + 1) ω) ∂μ) :
    ∀ (n : ℕ) (f : RRTState Q M → ℝ≥0∞),
      (stepOp P params μQ ν)^[n] f (initState P) ≤ ∫⁻ ω, f (S n ω) ∂μ := by
  intro n
  induction n with
  | zero =>
    intro f
    simp only [Function.iterate_zero_apply]
    simp_rw [hS0]
    rw [lintegral_const, measure_univ, mul_one]
  | succ n ih =>
    intro f
    rw [Function.iterate_succ_apply]
    calc
      (stepOp P params μQ ν)^[n] (stepOp P params μQ ν f) (initState P)
          ≤ ∫⁻ ω, stepOp P params μQ ν f (S n ω) ∂μ := ih (stepOp P params μQ ν f)
      _ ≤ ∫⁻ ω, f (S (n + 1) ω) ∂μ := hMarkov n f

/-- Probabilistic completeness for any probability space `(Ω, μ)` carrying a
Markov realization `S : ℕ → Ω → RRTState Q M` of Multi-Modal RRT:
`μ {ω | solved P (S n ω)} → 1` as `n → ∞`. -/
theorem tendsto_one_of_markov_realization (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    (mc : MilestoneChain P params μQ ν)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → RRTState Q M)
    (hS0 : ∀ ω, S 0 ω = initState P)
    (hMarkov : ∀ (t : ℕ) (f : RRTState Q M → ℝ≥0∞),
      ∫⁻ ω, stepOp P params μQ ν f (S t ω) ∂μ ≤ ∫⁻ ω, f (S (t + 1) ω) ∂μ) :
    Tendsto (fun n => μ {ω | solved P (S n ω)}) atTop (nhds 1) := by
  have htend := tendsto_one_of_milestoneChain P params μQ ν mc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le htend tendsto_const_nhds ?_ ?_
  · intro n
    have h1 := stepOp_iter_le_lintegral_markov P params μQ ν μ S hS0 hMarkov n (solvedIndicator P)
    have h2 : ∫⁻ ω, solvedIndicator P (S n ω) ∂μ ≤ μ {ω | solved P (S n ω)} := by
      have hind : (fun ω => solvedIndicator P (S n ω)) =
          Set.indicator {ω | solved P (S n ω)} (fun _ => (1 : ℝ≥0∞)) := by
        ext ω
        unfold solvedIndicator stateInd
        by_cases h : solved P (S n ω)
        · simp [h]
        · simp [h]
      rw [hind]
      exact lintegral_indicator_one_le _
    exact le_trans h1 h2
  · intro n
    exact prob_le_one

end MarkovOperator

end

end Papers.arxiv_2503_03509

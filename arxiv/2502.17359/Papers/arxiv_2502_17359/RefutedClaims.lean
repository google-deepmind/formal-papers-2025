module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri, Thomas
   Kjær Rasmussen, Otto Anker Nielsen, "Travel Time Reliability in Stochastic Kinematic Flow
   Models", arXiv:2502.17359 (v2), https://arxiv.org/abs/2502.17359v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17359.Defs
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff

/-!
# Formal Refutations and Shock-Free Lemma 3.4(2) for `arXiv:2502.17359v2`

This module formalizes and proves under standard Lean axioms explicit counterexamples and
structural refutations for four irreparably false claims in Alexander Hammerl, Ravi Seshadri,
Thomas Kjær Rasmussen, and Otto Anker Nielsen,
*Travel Time Reliability in Stochastic Kinematic Wave Models* (`Reliability_KinematicFlow.tex`),
together with the positive shock-free version of Lemma 3.4(2) and a non-vacuous Greenshields
witness:

1. `refutation_eq9_inflow_formula`: the literal third branch of Eq. (9)
   (`Reliability_KinematicFlow.tex:135-142`) has positive slope `+b` on
   `(t_{pe}, q_p / (q_e b) + t_{pe})` and admits no choice of `t_e` making the boundary inflow
   continuous on `ℝ`.
2. `refutation_lemma_2_2_shockpriority`: under a normalized Greenshields fundamental diagram
   `Q(k) = k(1 - k)` (concave wave speed `Q'(k) = 1 - 2k`, aggressive driving `v''(k) = 0 ≤ 0`)
   and a continuous strictly unimodal uncongested inflow, an earlier characteristic at `t₁ = 0`
   achieves a strictly lower Newell cumulative count at `(1, 3/2)` than a later intersecting
   characteristic at `t₂ = 1/2`, refuting Lemma 2.2.
3. `refutation_lemma_3_4_part2_avgflow`: on a continuous `repairedTrapezoidalInflow` descending
   branch (`t_{pe} = 20 ≤ t₁ᵈ = 103/5 < t₂ᵈ = 108/5 < 23`), the exact Newell variational count
   `N(1, t)` gives downstream average flow `6/25 > 37/200` (upstream average flow), refuting
   Lemma 3.4(2) when an earlier shock/plateau characteristic governs
   downstream counts.
4. `lemma_3_4_part2_shock_free` and `lemma_3_4_part2_shock_free_witness`: under shock-free
   characteristic ordering, convex decreasing `q₀`, and convex increasing `k'`, downstream average
   flow is at most upstream average flow, witnessed non-vacuously (`avg_dn < avg_up`) on a
   continuous `repairedTrapezoidalInflow` descending ramp for normalized Greenshields.
5. `refutation_proportional_scaling_eq_3_2_3`: for any `q_b ≥ 0` and `q_b < q_p⁻ < q_p⁺`, on the
   initial ramp `t ∈ (0, (q_p⁻ - q_b)/a]` the inflows coincide (`q(0, t; q_p⁺) = q(0, t; q_p⁻)`),
   refuting the proportional scaling identity `q(0, t; q_p⁺) / q(0, t; q_p⁻) = q_p⁺ / q_p⁻`.
-/

namespace Papers.arxiv_2502_17359

noncomputable section

public section

/-! ### Non-vacuity of Trapezoidal Demand Parameters -/

/-- Joint satisfiability witness for the standing trapezoidal demand inequalities
`0 < q_b < q_e < q_p` and `(q_p - q_b) / a < t_{pe} < q_p / (q_e * b) + t_{pe}`. -/
theorem exists_valid_trapezoidal_params :
    ∃ (P : TrapezoidalDemandParams) (qp : ℝ),
      0 < P.qb ∧ P.qb < P.qe ∧ P.qe < qp ∧
        (qp - P.qb) / P.a < P.tpe ∧ P.tpe < qp / (P.qe * P.b) + P.tpe := by
  refine ⟨⟨1, zero_le_one, 2, by norm_num, 3, by norm_num, 3, 1, zero_lt_one, 1, zero_lt_one⟩,
    3, ?_⟩
  norm_num

/-! ### Refutation 1: Literal Eq. (9) Boundary Inflow Formula -/

private lemma eq9LiteralInflow_eq_on_third_branch {P : TrapezoidalDemandParams} {qp t : ℝ}
    (ht1 : (qp - P.qb) / P.a < P.tpe) (ht_lo : P.tpe < t)
    (ht_hi : t ≤ qp / (P.qe * P.b) + P.tpe) :
    eq9LiteralInflow P qp t = qp - P.b * (P.te - t) := by
  have hnot1 : ¬ t ≤ (qp - P.qb) / P.a := not_le.mpr (ht1.trans ht_lo)
  have hnot2 : ¬ t ≤ P.tpe := not_le.mpr ht_lo
  rw [eq9LiteralInflow_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot2, ite_eq_left_iff.mpr fun h ↦ absurd ht_hi h]

/-- Refutation of Eq. (9) (`Reliability_KinematicFlow.tex:135-142`): for any valid trapezoidal
demand parameter tuple and peak `q_p > q_e > 0`, the literal third-branch formula
`q_p - b(t_e - t)` is strictly increasing rather than decreasing on
`(t_{pe}, q_p / (q_e b) + t_{pe})`, and no value of `t_e` makes `eq9LiteralInflow P qp`
continuous on `ℝ`. -/
theorem refutation_eq9_inflow_formula (P : TrapezoidalDemandParams) (qp : ℝ)
    (hqe_pos : 0 < P.qe) (hqe_lt : P.qe < qp)
    (ht1 : (qp - P.qb) / P.a < P.tpe) (ht2 : P.tpe < qp / (P.qe * P.b) + P.tpe) :
    StrictMonoOn (eq9LiteralInflow P qp) (Set.Ioo P.tpe (qp / (P.qe * P.b) + P.tpe)) ∧
      ¬ Continuous (eq9LiteralInflow P qp) := by
  set tend : ℝ := qp / (P.qe * P.b) + P.tpe
  refine ⟨fun t₁ h1 t₂ h2 hlt ↦ ?_, fun hcont ↦ ?_⟩
  · rw [eq9LiteralInflow_eq_on_third_branch ht1 h1.1 h1.2.le,
      eq9LiteralInflow_eq_on_third_branch ht1 h2.1 h2.2.le]
    nlinarith [P.hb]
  · have hval_tpe : eq9LiteralInflow P qp P.tpe = qp := by
      have hnot1 : ¬ P.tpe ≤ (qp - P.qb) / P.a := not_le.mpr ht1
      rw [eq9LiteralInflow_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hval_tend : eq9LiteralInflow P qp tend = qp - P.b * (P.te - tend) :=
      eq9LiteralInflow_eq_on_third_branch ht1 ht2 le_rfl
    have hlim_tpe : Filter.Tendsto (eq9LiteralInflow P qp)
        (nhdsWithin P.tpe (Set.Ioi P.tpe)) (nhds (qp - P.b * (P.te - P.tpe))) := by
      refine Filter.Tendsto.congr' ?_
        (((continuous_const.sub
          (continuous_const.mul (continuous_const.sub continuous_id))).tendsto'
          P.tpe _ rfl).mono_left nhdsWithin_le_nhds)
      have hmem : Set.Ioo P.tpe tend ∈ nhdsWithin P.tpe (Set.Ioi P.tpe) :=
        inter_mem_nhdsWithin (Set.Ioi P.tpe) (isOpen_Iio.mem_nhds ht2)
      filter_upwards [hmem] with t ht
      exact (eq9LiteralInflow_eq_on_third_branch ht1 ht.1 ht.2.le).symm
    have hnb1 : Filter.NeBot (nhdsWithin P.tpe (Set.Ioi P.tpe)) := nhdsWithin_Ioi_neBot le_rfl
    have hte_eq : P.te = P.tpe := by
      have heq1 := tendsto_nhds_unique hcont.continuousAt.continuousWithinAt hlim_tpe
      rw [hval_tpe] at heq1
      have hmul : P.b * (P.te - P.tpe) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left P.hb.ne')
    have hlim_tend : Filter.Tendsto (eq9LiteralInflow P qp)
        (nhdsWithin tend (Set.Ioi tend)) (nhds P.qe) := by
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_mem_nhdsWithin] with t (ht : tend < t)
      have hnot1 : ¬ t ≤ (qp - P.qb) / P.a := not_le.mpr (ht1.trans (ht2.trans ht))
      have hnot2 : ¬ t ≤ P.tpe := not_le.mpr (ht2.trans ht)
      have hnot3 : ¬ t ≤ tend := not_le.mpr ht
      rw [eq9LiteralInflow_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot3]
    have hnb2 : Filter.NeBot (nhdsWithin tend (Set.Ioi tend)) := nhdsWithin_Ioi_neBot le_rfl
    have heq2 := tendsto_nhds_unique hcont.continuousAt.continuousWithinAt hlim_tend
    rw [hval_tend, hte_eq] at heq2
    have hcancel : qp - P.b * (P.tpe - tend) = qp + qp / P.qe := by
      dsimp only [tend]
      field_simp [hqe_pos.ne', P.hb.ne']
      ring
    have hdiv_pos : 0 < qp / P.qe := div_pos (hqe_pos.trans hqe_lt) hqe_pos
    linarith

/-! ### Refutation 2: Shock-Priority Characteristic Selection (Lemma 2.2) -/

/-- Normalized Greenshields corridor `Q(k) = k(1 - k)` on `[0, 1]` with `l = 1` and
`q_{bn} = 1/4`. -/
def greenshieldsUnitDiagram : FundamentalDiagramData where
  kj := 1
  q := TrafficNetwork.greenshieldsFlux 1 1
  hk := isConcaveDiagramFlux_of_isConcaveTrafficFlux
    (TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux zero_lt_one zero_lt_one)
  l := 1
  hl := zero_lt_one
  qbn := 1 / 4
  hqbn := by norm_num

/-- Continuous strictly unimodal upstream inflow profile refuting Lemma 2.2: constant `5/36` for
`t ≤ 0`, linear ramp up to `3/16` at `t = 49/100`, linear ramp down to `0` at `t = 1/2`, and `0`
for `t ≥ 1/2`. -/
@[expose] def shockPriorityCounterexampleInflow (t : ℝ) : ℝ :=
  if t ≤ 0 then
    5 / 36
  else if t ≤ 49 / 100 then
    5 / 36 + (25 / 252) * t
  else if t ≤ 1 / 2 then
    (75 / 4) * (1 / 2 - t)
  else
    0

@[simp]
theorem shockPriorityCounterexampleInflow_apply (t : ℝ) :
    shockPriorityCounterexampleInflow t =
      if t ≤ 0 then
        5 / 36
      else if t ≤ 49 / 100 then
        5 / 36 + (25 / 252) * t
      else if t ≤ 1 / 2 then
        (75 / 4) * (1 / 2 - t)
      else
        0 := rfl

/-- Exact cumulative inflow primitive `N₀(t) = ∫₀ᵗ q₀(s) ds` for
`shockPriorityCounterexampleInflow`. -/
@[expose] def shockPriorityCounterexampleCumInflow (t : ℝ) : ℝ :=
  if t ≤ 0 then
    (5 / 36) * t
  else if t ≤ 49 / 100 then
    (5 / 36) * t + (25 / 504) * t ^ 2
  else if t ≤ 1 / 2 then
    233 / 2880 - (75 / 8) * (1 / 2 - t) ^ 2
  else
    233 / 2880

@[simp]
theorem shockPriorityCounterexampleCumInflow_apply (t : ℝ) :
    shockPriorityCounterexampleCumInflow t =
      if t ≤ 0 then
        (5 / 36) * t
      else if t ≤ 49 / 100 then
        (5 / 36) * t + (25 / 504) * t ^ 2
      else if t ≤ 1 / 2 then
        233 / 2880 - (75 / 8) * (1 / 2 - t) ^ 2
      else
        233 / 2880 := rfl

private lemma hasDerivAt_piecewise_glue {f f₁ f₂ : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hbc : b < c)
    (hf_eq : f b = f₁ b) (hf₁_eq : f₁ b = f₂ b)
    (h1 : HasDerivAt f₁ d b) (h2 : HasDerivAt f₂ d b)
    (heq_left : ∀ x ∈ Set.Icc a b, f x = f₁ x)
    (heq_right : ∀ x ∈ Set.Icc b c, f x = f₂ x) :
    HasDerivAt f d b := by
  have hleft_nhds : Set.Icc a b ∈ nhdsWithin b (Set.Iic b) :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Iic b) (isOpen_Ioi.mem_nhds hab))
      fun _ hx ↦ ⟨hx.2.le, hx.1⟩
  have hright_nhds : Set.Icc b c ∈ nhdsWithin b (Set.Ici b) :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici b) (isOpen_Iio.mem_nhds hbc))
      fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  have hw1 : HasDerivWithinAt f d (Set.Iic b) b :=
    h1.hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hleft_nhds heq_left) hf_eq
  have hw2 : HasDerivWithinAt f d (Set.Ici b) b :=
    h2.hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hright_nhds heq_right) (hf_eq.trans hf₁_eq)
  have hu : Set.Iic b ∪ Set.Ici b = Set.univ := Set.Iic_union_Ici
  rw [← hasDerivWithinAt_univ, ← hu]
  exact hw1.union hw2

private lemma hasDerivAt_shockPriorityCumInflow (t : ℝ) :
    HasDerivAt shockPriorityCounterexampleCumInflow (shockPriorityCounterexampleInflow t) t := by
  set p1 : ℝ → ℝ := fun x ↦ (5 / 36) * x
  set p2 : ℝ → ℝ := fun x ↦ (5 / 36) * x + (25 / 504) * x ^ 2
  set p3 : ℝ → ℝ := fun x ↦ 233 / 2880 - (75 / 8) * (1 / 2 - x) ^ 2
  set p4 : ℝ → ℝ := fun _ ↦ 233 / 2880
  have hd1 : ∀ x, HasDerivAt p1 (5 / 36) x := fun x ↦ by
    simpa [p1] using (hasDerivAt_id x).const_mul (5 / 36 : ℝ)
  have hd2 : ∀ x, HasDerivAt p2 (5 / 36 + (25 / 252) * x) x := fun x ↦ by
    have h := ((hasDerivAt_id x).const_mul (5 / 36 : ℝ)).add
      ((hasDerivAt_pow 2 x).const_mul (25 / 504 : ℝ))
    have hfun : ((fun y : ℝ ↦ (5 / 36) * id y) + fun y : ℝ ↦ (25 / 504) * y ^ 2) = p2 := by
      ext y; dsimp [p2]
    rw [hfun] at h
    convert h using 1; ring
  have hd3 : ∀ x, HasDerivAt p3 ((75 / 4) * (1 / 2 - x)) x := fun x ↦ by
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 / 2 - y) (-1) x := by
      have h0 : ((fun _ : ℝ ↦ (1 / 2 : ℝ)) - id) = fun y : ℝ ↦ 1 / 2 - y := rfl
      rw [← h0]
      simpa using (hasDerivAt_const x (1 / 2 : ℝ)).sub (hasDerivAt_id x)
    have hsq : HasDerivAt (fun y : ℝ ↦ (1 / 2 - y) ^ 2) (2 * (1 / 2 - x) ^ (2 - 1) * (-1)) x :=
      (hasDerivAt_pow 2 (1 / 2 - x)).comp x hsub
    have h := (hasDerivAt_const x (233 / 2880 : ℝ)).sub (hsq.const_mul (75 / 8 : ℝ))
    have hfun : ((fun _ : ℝ ↦ (233 / 2880 : ℝ)) - fun y : ℝ ↦ (75 / 8) * (1 / 2 - y) ^ 2) =
        p3 := rfl
    rw [hfun] at h
    convert h using 1; ring
  have hd4 : ∀ x, HasDerivAt p4 0 x := fun x ↦ hasDerivAt_const x (233 / 2880 : ℝ)
  have hseg1 : ∀ x ≤ (0 : ℝ), shockPriorityCounterexampleCumInflow x = p1 x := fun x hx ↦ by
    rw [shockPriorityCounterexampleCumInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  have hseg2 : ∀ x ∈ Set.Icc (0 : ℝ) (49 / 100),
      shockPriorityCounterexampleCumInflow x = p2 x := fun x hx ↦ by
    rcases hx.1.eq_or_lt with rfl | hxpos
    · rw [shockPriorityCounterexampleCumInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      norm_num [p2]
    · rw [shockPriorityCounterexampleCumInflow_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hxpos),
        ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]
  have hseg3 : ∀ x ∈ Set.Icc (49 / 100 : ℝ) (1 / 2),
      shockPriorityCounterexampleCumInflow x = p3 x := fun x hx ↦ by
    rcases hx.1.eq_or_lt with rfl | hxgt
    · rw [shockPriorityCounterexampleCumInflow_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      norm_num [p3]
    · rw [shockPriorityCounterexampleCumInflow_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hxgt),
        ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]
  have hseg4 : ∀ x ≥ (1 / 2 : ℝ), shockPriorityCounterexampleCumInflow x = p4 x := fun x hx ↦ by
    rcases hx.eq_or_lt with rfl | hxgt
    · rw [shockPriorityCounterexampleCumInflow_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      norm_num [p4]
    · rw [shockPriorityCounterexampleCumInflow_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hxgt)]
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have heq : shockPriorityCounterexampleCumInflow =ᶠ[nhds t] p1 := by
      filter_upwards [isOpen_Iio.mem_nhds ht0] with x (hx : x < 0)
      exact hseg1 x hx.le
    rw [shockPriorityCounterexampleInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht0.le h]
    exact (hd1 t).congr_of_eventuallyEq heq
  · rw [shockPriorityCounterexampleInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    exact hasDerivAt_piecewise_glue (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 49 / 100)
      (by simp [p1]) (by norm_num [p1, p2]) (hd1 0) (by simpa using hd2 0)
      (fun x hx ↦ hseg1 x hx.2) hseg2
  · rcases lt_trichotomy t (49 / 100) with ht49 | rfl | ht49
    · have heq : shockPriorityCounterexampleCumInflow =ᶠ[nhds t] p2 := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht49⟩] with x hx
        exact hseg2 x ⟨hx.1.le, hx.2.le⟩
      rw [shockPriorityCounterexampleInflow_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht0),
        ite_eq_left_iff.mpr fun h ↦ absurd ht49.le h]
      exact (hd2 t).congr_of_eventuallyEq heq
    · have hval : shockPriorityCounterexampleInflow (49 / 100) = 3 / 16 := by
        rw [shockPriorityCounterexampleInflow_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
          ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
        norm_num
      rw [hval]
      exact hasDerivAt_piecewise_glue (by norm_num : (0 : ℝ) < 49 / 100)
        (by norm_num : (49 / 100 : ℝ) < 1 / 2)
        (hseg2 (49 / 100) ⟨by norm_num, le_rfl⟩) (by norm_num [p2, p3])
        (by convert hd2 (49 / 100) using 1; norm_num)
        (by convert hd3 (49 / 100) using 1; norm_num) hseg2 hseg3
    · rcases lt_trichotomy t (1 / 2) with ht50 | rfl | ht50
      · have heq : shockPriorityCounterexampleCumInflow =ᶠ[nhds t] p3 := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨ht49, ht50⟩] with x hx
          exact hseg3 x ⟨hx.1.le, hx.2.le⟩
        rw [shockPriorityCounterexampleInflow_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht49),
          ite_eq_left_iff.mpr fun h ↦ absurd ht50.le h]
        exact (hd3 t).congr_of_eventuallyEq heq
      · have hval : shockPriorityCounterexampleInflow (1 / 2) = 0 := by
          rw [shockPriorityCounterexampleInflow_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
            ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
            ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
          norm_num
        rw [hval]
        exact hasDerivAt_piecewise_glue (by norm_num : (49 / 100 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
          (hseg3 (1 / 2) ⟨by norm_num, le_rfl⟩) (by norm_num [p3, p4])
          (by convert hd3 (1 / 2) using 1; norm_num) (hd4 (1 / 2))
          hseg3 (fun x hx ↦ hseg4 x hx.1)
      · have heq : shockPriorityCounterexampleCumInflow =ᶠ[nhds t] p4 := by
          filter_upwards [isOpen_Ioi.mem_nhds ht50] with x (hx : 1 / 2 < x)
          exact hseg4 x hx.le
        rw [shockPriorityCounterexampleInflow_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht50)]
        exact (hd4 t).congr_of_eventuallyEq heq

/-- Verification that `greenshieldsUnitDiagram` and `shockPriorityCounterexampleInflow` satisfy
every standing hypothesis of Lemma 2.2 (`Reliability_KinematicFlow.tex:121-164`): concave
characteristic speed `Q'(k) = 1 - 2k`, aggressive driving `v''(k) ≤ 0`, continuous strictly
unimodal uncongested boundary inflow (`0 ≤ q₀(t) ≤ 3/16 < 1/4 = q_{bn}`), and exact primitive
`N₀` with `N₀(0) = 0`. -/
theorem shockPriorityCounterexample_standing_hyps :
    IsAggressiveDriving greenshieldsUnitDiagram ∧
      ConcaveOn ℝ Set.univ (fun k : ℝ ↦ 1 - 2 * k) ∧
      Continuous shockPriorityCounterexampleInflow ∧
      StrictMonoOn shockPriorityCounterexampleInflow (Set.Icc 0 (49 / 100)) ∧
      StrictAntiOn shockPriorityCounterexampleInflow (Set.Icc (49 / 100) (1 / 2)) ∧
      (∀ t, 0 ≤ shockPriorityCounterexampleInflow t ∧
        shockPriorityCounterexampleInflow t < greenshieldsUnitDiagram.qbn) ∧
      shockPriorityCounterexampleCumInflow 0 = 0 ∧
      ∀ t, HasDerivAt shockPriorityCounterexampleCumInflow
        (shockPriorityCounterexampleInflow t) t := by
  have hkcrit : greenshieldsUnitDiagram.kCrit = 1 / 2 :=
    (greenshieldsUnitDiagram.kCrit_eq_fluxMaximizer
      (TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux zero_lt_one zero_lt_one)).trans
      (TrafficNetwork.fluxMaximizer_greenshieldsFlux zero_lt_one zero_lt_one)
  have hspeed : Set.EqOn greenshieldsUnitDiagram.avgSpeed (fun k : ℝ ↦ 1 - k)
      (Set.Ioo 0 greenshieldsUnitDiagram.kCrit) := by
    intro k hk
    rw [FundamentalDiagramData.avgSpeed_def]
    change TrafficNetwork.greenshieldsFlux 1 1 k / k = 1 - k
    rw [TrafficNetwork.greenshieldsFlux_apply]
    field_simp [hk.1.ne']
  have hcont_q3 : Continuous (fun t : ℝ ↦ if t ≤ 1 / 2 then (75 / 4) * (1 / 2 - t) else 0) :=
    Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const fun t ht ↦ by
      rw [ht]; norm_num
  have hcont_q2 : Continuous (fun t : ℝ ↦ if t ≤ 49 / 100 then 5 / 36 + (25 / 252) * t
      else if t ≤ 1 / 2 then (75 / 4) * (1 / 2 - t) else 0) :=
    Continuous.if_le (by fun_prop) hcont_q3 continuous_id continuous_const fun t ht ↦ by
      rw [ht, ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (49 / 100 : ℝ) ≤ 1 / 2) h]
      norm_num
  have hcont_q : Continuous shockPriorityCounterexampleInflow := by
    change Continuous (fun t : ℝ ↦ if t ≤ 0 then 5 / 36 else if t ≤ 49 / 100 then
      5 / 36 + (25 / 252) * t else if t ≤ 1 / 2 then (75 / 4) * (1 / 2 - t) else 0)
    exact Continuous.if_le continuous_const hcont_q2 continuous_id continuous_const fun t ht ↦ by
      rw [ht, ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) ≤ 49 / 100) h]
      norm_num
  refine ⟨⟨?_, ?_⟩, ?_, hcont_q, ?_, ?_, ?_, ?_, hasDerivAt_shockPriorityCumInflow⟩
  · exact (contDiff_const.sub contDiff_id).contDiffOn.congr hspeed
  · intro k hk
    have heq : greenshieldsUnitDiagram.avgSpeed =ᶠ[nhds k] fun x : ℝ ↦ 1 - x :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hk) hspeed
    rw [heq.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
    simp
  · exact (concaveOn_const (1 : ℝ) convex_univ).sub (convexOn_id convex_univ |>.smul (by norm_num))
  · intro t₁ h1 t₂ h2 hlt
    rw [shockPriorityCounterexampleInflow_apply, shockPriorityCounterexampleInflow_apply]
    split_ifs <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro t₁ h1 t₂ h2 hlt
    rw [shockPriorityCounterexampleInflow_apply, shockPriorityCounterexampleInflow_apply]
    split_ifs <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro t
    dsimp [greenshieldsUnitDiagram]
    split_ifs <;> constructor <;> linarith
  · rw [shockPriorityCounterexampleCumInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    norm_num

/-- Refutation of Lemma 2.2 (`Reliability_KinematicFlow.tex:161-164`): the two free-flow
characteristics emanating at `t₁ = 0` (`k₁ = 1/6`, `q₁ = 5/36`, speed `c₁ = 2/3`) and
`t₂ = 1/2 > t₁` (`k₂ = 0`, `q₂ = 0`, speed `c₂ = 1`) both intersect `(x, t) = (1, 3/2)`, yet the
earlier characteristic `t₁ = 0` has strictly lower Newell cumulative count (`1/24 < 245/3600`)
than the later characteristic `t₂ = 1/2`. -/
theorem refutation_lemma_2_2_shockpriority :
    greenshieldsUnitDiagram.q (1 / 6) = shockPriorityCounterexampleInflow 0 ∧
      greenshieldsUnitDiagram.q 0 = shockPriorityCounterexampleInflow (1 / 2) ∧
      (0 : ℝ) + 1 / (1 - 2 * (1 / 6 : ℝ)) = 3 / 2 ∧
      (1 / 2 : ℝ) + 1 / (1 - 2 * (0 : ℝ)) = 3 / 2 ∧
      newellCharCount shockPriorityCounterexampleCumInflow 1 (3 / 2) 0 = 1 / 24 ∧
      (1 / 24 : ℝ) < 245 / 3600 ∧
      (245 / 3600 : ℝ) ≤ newellCharCount shockPriorityCounterexampleCumInflow 1 (3 / 2) (1 / 2) ∧
      newellCharCount shockPriorityCounterexampleCumInflow 1 (3 / 2) 0 <
        newellCharCount shockPriorityCounterexampleCumInflow 1 (3 / 2) (1 / 2) := by
  have hq0 : shockPriorityCounterexampleInflow 0 = 5 / 36 := by
    rw [shockPriorityCounterexampleInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  have hq50 : shockPriorityCounterexampleInflow (1 / 2) = 0 := by
    rw [shockPriorityCounterexampleInflow_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    norm_num
  have hN0 : shockPriorityCounterexampleCumInflow 0 = 0 := by
    rw [shockPriorityCounterexampleCumInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    norm_num
  have hN50 : shockPriorityCounterexampleCumInflow (1 / 2) = 233 / 2880 := by
    rw [shockPriorityCounterexampleCumInflow_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    norm_num
  have hc0 : newellCharCount shockPriorityCounterexampleCumInflow 1 (3 / 2) 0 = 1 / 24 := by
    rw [newellCharCount_apply, hN0, greenshieldsLegendreFlux_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 / (3 / 2 - 0 : ℝ)) ≤ 1) h]
    norm_num
  have hc50 :
      newellCharCount shockPriorityCounterexampleCumInflow 1 (3 / 2) (1 / 2) = 233 / 2880 := by
    rw [newellCharCount_apply, hN50, greenshieldsLegendreFlux_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 / (3 / 2 - 1 / 2 : ℝ)) ≤ 1) h]
    norm_num
  refine ⟨?_, ?_, by norm_num, by norm_num, hc0, by norm_num, ?_, ?_⟩
  · have hlhs : greenshieldsUnitDiagram.q (1 / 6) = 5 / 36 := by
      change TrafficNetwork.greenshieldsFlux 1 1 (1 / 6) = 5 / 36
      rw [TrafficNetwork.greenshieldsFlux_apply]; norm_num
    rw [hlhs, hq0]
  · have hlhs : greenshieldsUnitDiagram.q 0 = 0 := by
      change TrafficNetwork.greenshieldsFlux 1 1 0 = 0
      rw [TrafficNetwork.greenshieldsFlux_apply]; norm_num
    rw [hlhs, hq50]
  · rw [hc50]; norm_num
  · rw [hc0, hc50]; norm_num

/-! ### Repaired Trapezoidal Inflow Continuity and Cumulative Antiderivative Helpers -/

private lemma repairedInflow_eqOn_rampDown {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb_lt : P.qb < qp) (ht1_lt : (qp - P.qb) / P.a < P.tpe) :
    Set.EqOn (repairedTrapezoidalInflow P qp) (fun t ↦ qp - P.b * (t - P.tpe))
      (Set.Icc P.tpe (P.tpe + (qp - P.qe) / P.b)) := by
  intro t ht
  have ht1_pos : 0 < (qp - P.qb) / P.a := div_pos (sub_pos.mpr hqb_lt) P.ha
  rw [repairedTrapezoidalInflow_apply]
  rcases ht.1.eq_or_lt with rfl | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (ht1_pos.trans ht1_lt)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht1_lt),
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ((ht1_pos.trans ht1_lt).trans hgt)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (ht1_lt.trans hgt)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt),
      ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]

private lemma repairedTrapezoidalInflow_continuous_of_strict {P : TrapezoidalDemandParams}
    {qp : ℝ} (hqb_lt : P.qb < qp) (ht1_lt : (qp - P.qb) / P.a < P.tpe) (hqe_lt : P.qe < qp) :
    Continuous (repairedTrapezoidalInflow P qp) := by
  let t1 : ℝ := (qp - P.qb) / P.a
  let t2 : ℝ := P.tpe + (qp - P.qe) / P.b
  have ht1_pos : 0 < t1 := div_pos (sub_pos.mpr hqb_lt) P.ha
  have htpe_lt : P.tpe < t2 := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hqe_lt) P.hb)
  have h4 : Continuous (fun t : ℝ ↦ if t ≤ t2 then qp - P.b * (t - P.tpe) else P.qe) :=
    Continuous.if_le
      (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))
      continuous_const continuous_id continuous_const fun t ht ↦ by
      rw [ht]; dsimp only [t2]; rw [add_sub_cancel_left, mul_div_cancel₀ _ P.hb.ne']; ring
  have h3 : Continuous (fun t : ℝ ↦
      if t ≤ P.tpe then qp else if t ≤ t2 then qp - P.b * (t - P.tpe) else P.qe) :=
    Continuous.if_le continuous_const h4 continuous_id continuous_const fun t ht ↦ by
      rw [ht, ite_eq_left_iff.mpr fun h ↦ absurd htpe_lt.le h]; ring
  have h2 : Continuous (fun t : ℝ ↦ if t ≤ t1 then P.qb + P.a * t
      else if t ≤ P.tpe then qp else if t ≤ t2 then qp - P.b * (t - P.tpe) else P.qe) :=
    Continuous.if_le (continuous_const.add (continuous_const.mul continuous_id)) h3
      continuous_id continuous_const fun t ht ↦ by
      rw [ht, ite_eq_left_iff.mpr fun h ↦ absurd ht1_lt.le h]
      dsimp only [t1]; rw [mul_div_cancel₀ _ P.ha.ne']; ring
  rw [show repairedTrapezoidalInflow P qp = fun t : ℝ ↦
      if t ≤ 0 then P.qb else if t ≤ t1 then P.qb + P.a * t
      else if t ≤ P.tpe then qp else if t ≤ t2 then qp - P.b * (t - P.tpe) else P.qe from
    funext fun t ↦ by rw [repairedTrapezoidalInflow_apply]]
  exact Continuous.if_le continuous_const h2 continuous_id continuous_const fun t ht ↦ by
    rw [ht, ite_eq_left_iff.mpr fun h ↦ absurd ht1_pos.le h]; ring

private lemma repairedCumInflow_eqOn_Iic {P : TrapezoidalDemandParams} (qp : ℝ) :
    Set.EqOn (repairedCumInflow P qp) (fun t ↦ P.qb * t) (Set.Iic 0) := fun _ ht ↦ by
  rw [repairedCumInflow_apply]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp ht) h]

private lemma repairedCumInflow_eqOn_rampUp {P : TrapezoidalDemandParams} (qp : ℝ) :
    Set.EqOn (repairedCumInflow P qp) (fun t ↦ P.qb * t + P.a * t ^ 2 / 2)
      (Set.Icc 0 ((qp - P.qb) / P.a)) := fun _ ht ↦ by
  rw [repairedCumInflow_apply]; dsimp only
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht0),
      ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]

private lemma repairedCumInflow_eqOn_plateau {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb_lt : P.qb < qp) :
    Set.EqOn (repairedCumInflow P qp)
      (fun t ↦ let t1 := (qp - P.qb) / P.a; P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (t - t1))
      (Set.Icc ((qp - P.qb) / P.a) P.tpe) := fun _ ht ↦ by
  have ht1_pos : 0 < (qp - P.qb) / P.a := div_pos (sub_pos.mpr hqb_lt) P.ha
  rw [repairedCumInflow_apply]; dsimp only
  rcases ht.1.eq_or_lt with rfl | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht1_pos),
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (ht1_pos.trans hgt)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt),
      ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]

private lemma repairedCumInflow_eqOn_rampDown {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb_lt : P.qb < qp) (ht1_lt : (qp - P.qb) / P.a < P.tpe) :
    Set.EqOn (repairedCumInflow P qp)
      (fun t ↦ let t1 := (qp - P.qb) / P.a; P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (P.tpe - t1) +
        qp * (t - P.tpe) - P.b * (t - P.tpe) ^ 2 / 2)
      (Set.Icc P.tpe (P.tpe + (qp - P.qe) / P.b)) := fun _ ht ↦ by
  have ht1_pos : 0 < (qp - P.qb) / P.a := div_pos (sub_pos.mpr hqb_lt) P.ha
  rw [repairedCumInflow_apply]; dsimp only
  rcases ht.1.eq_or_lt with rfl | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (ht1_pos.trans ht1_lt)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht1_lt),
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ((ht1_pos.trans ht1_lt).trans hgt)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (ht1_lt.trans hgt)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt),
      ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]

private lemma repairedCumInflow_eqOn_Ici {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb_lt : P.qb < qp) (ht1_lt : (qp - P.qb) / P.a < P.tpe) (hqe_lt : P.qe < qp) :
    Set.EqOn (repairedCumInflow P qp)
      (fun t ↦ let t1 := (qp - P.qb) / P.a; let t2 := P.tpe + (qp - P.qe) / P.b
        P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (P.tpe - t1) +
          qp * (t2 - P.tpe) - P.b * (t2 - P.tpe) ^ 2 / 2 + P.qe * (t - t2))
      (Set.Ici (P.tpe + (qp - P.qe) / P.b)) := fun _ ht ↦ by
  have ht1_pos : 0 < (qp - P.qb) / P.a := div_pos (sub_pos.mpr hqb_lt) P.ha
  have htpe_lt : P.tpe < P.tpe + (qp - P.qe) / P.b :=
    lt_add_of_pos_right _ (div_pos (sub_pos.mpr hqe_lt) P.hb)
  rw [repairedCumInflow_apply]; dsimp only
  rcases ht.eq_or_lt with rfl | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (ht1_pos.trans (ht1_lt.trans htpe_lt))),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (ht1_lt.trans htpe_lt)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr htpe_lt),
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; ring
  · rw [ite_eq_right_iff.mpr
        fun h ↦ absurd h (not_le.mpr ((ht1_pos.trans (ht1_lt.trans htpe_lt)).trans hgt)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ((ht1_lt.trans htpe_lt).trans hgt)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (htpe_lt.trans hgt)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]

private lemma hasDerivAt_repairedCumInflow_of_strict {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb_lt : P.qb < qp) (ht1_lt : (qp - P.qb) / P.a < P.tpe) (hqe_lt : P.qe < qp) (t : ℝ) :
    HasDerivAt (repairedCumInflow P qp) (repairedTrapezoidalInflow P qp t) t := by
  let t1 : ℝ := (qp - P.qb) / P.a
  let t2 : ℝ := P.tpe + (qp - P.qe) / P.b
  have ht1_pos : 0 < t1 := div_pos (sub_pos.mpr hqb_lt) P.ha
  have htpe_lt : P.tpe < t2 := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hqe_lt) P.hb)
  let c3 : ℝ := P.qb * t1 + P.a * t1 ^ 2 / 2
  let c4 : ℝ := c3 + qp * (P.tpe - t1)
  let c5 : ℝ := c4 + qp * (t2 - P.tpe) - P.b * (t2 - P.tpe) ^ 2 / 2
  let p1 : ℝ → ℝ := fun s ↦ P.qb * s
  let p2 : ℝ → ℝ := fun s ↦ P.qb * s + P.a * s ^ 2 / 2
  let p3 : ℝ → ℝ := fun s ↦ c3 + qp * (s - t1)
  let p4 : ℝ → ℝ := fun s ↦ c4 + qp * (s - P.tpe) - P.b * (s - P.tpe) ^ 2 / 2
  let p5 : ℝ → ℝ := fun s ↦ c5 + P.qe * (s - t2)
  have hd1 : ∀ x, HasDerivAt p1 P.qb x := fun _ ↦ hasDerivAt_const_mul P.qb
  have hd2 : ∀ x, HasDerivAt p2 (P.qb + P.a * x) x := fun x ↦ by
    have h := (hd1 x).fun_add (((hasDerivAt_pow 2 x).const_mul P.a).div_const (2 : ℝ))
    rwa [show P.qb + P.a * ((2 : ℕ) * x ^ (2 - 1)) / 2 = P.qb + P.a * x by ring] at h
  have hd3 : ∀ x, HasDerivAt p3 qp x := fun x ↦ by
    have h := (((hasDerivAt_id' x).sub_const t1).const_mul qp).const_add c3
    rwa [mul_one] at h
  have hd4 : ∀ x, HasDerivAt p4 (qp - P.b * (x - P.tpe)) x := fun x ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - P.tpe) 1 x := (hasDerivAt_id' x).sub_const P.tpe
    have h1 : HasDerivAt (fun s : ℝ ↦ c4 + qp * (s - P.tpe)) qp x := by
      have h := (hsub.const_mul qp).const_add c4; rwa [mul_one] at h
    have h2 : HasDerivAt (fun s : ℝ ↦ P.b * (s - P.tpe) ^ 2 / 2) (P.b * (x - P.tpe)) x := by
      have h := ((hsub.fun_pow 2).const_mul P.b).div_const (2 : ℝ)
      rwa [show P.b * ((2 : ℕ) * (x - P.tpe) ^ (2 - 1) * 1) / 2 =
        P.b * (x - P.tpe) by ring] at h
    exact h1.fun_sub h2
  have hd5 : ∀ x, HasDerivAt p5 P.qe x := fun x ↦ by
    have h := (((hasDerivAt_id' x).sub_const t2).const_mul P.qe).const_add c5
    rwa [mul_one] at h
  have hs1 : ∀ x ≤ (0 : ℝ), repairedCumInflow P qp x = p1 x :=
    fun _ h ↦ repairedCumInflow_eqOn_Iic qp h
  have hs2 : ∀ x ∈ Set.Icc (0 : ℝ) t1, repairedCumInflow P qp x = p2 x :=
    fun _ h ↦ repairedCumInflow_eqOn_rampUp qp h
  have hs3 : ∀ x ∈ Set.Icc t1 P.tpe, repairedCumInflow P qp x = p3 x :=
    fun _ h ↦ repairedCumInflow_eqOn_plateau hqb_lt h
  have hs4 : ∀ x ∈ Set.Icc P.tpe t2, repairedCumInflow P qp x = p4 x :=
    fun _ h ↦ repairedCumInflow_eqOn_rampDown hqb_lt ht1_lt h
  have hs5 : ∀ x ≥ t2, repairedCumInflow P qp x = p5 x :=
    fun _ h ↦ repairedCumInflow_eqOn_Ici hqb_lt ht1_lt hqe_lt h
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [repairedTrapezoidalInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht0.le h]
    exact (hd1 t).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht0) fun x hx ↦ hs1 x (Set.mem_Iio.mp hx).le)
  · rw [repairedTrapezoidalInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    exact hasDerivAt_piecewise_glue (by norm_num : (-1 : ℝ) < 0) ht1_pos (hs1 0 le_rfl)
      (by dsimp [p1, p2]; ring) (hd1 0) (by have h := hd2 0; rwa [mul_zero, add_zero] at h)
      (fun x hx ↦ hs1 x hx.2) hs2
  · rcases lt_trichotomy t t1 with ht1 | rfl | ht1
    · rw [repairedTrapezoidalInflow_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht0),
          ite_eq_left_iff.mpr fun h ↦ absurd ht1.le h]
      exact (hd2 t).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩) fun x hx ↦ hs2 x ⟨hx.1.le,
          hx.2.le⟩)
    · rw [repairedTrapezoidalInflow_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht1_pos),
          ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      have hdt1 : P.qb + P.a * t1 = qp := by dsimp only [t1]; rw [mul_div_cancel₀ _ P.ha.ne']; ring
      rw [hdt1]
      exact hasDerivAt_piecewise_glue ht1_pos ht1_lt (hs2 t1 ⟨ht1_pos.le, le_rfl⟩)
        (by dsimp [p2, p3, c3]; ring) (hdt1 ▸ hd2 t1) (hd3 t1) hs2 hs3
    · rcases lt_trichotomy t P.tpe with htpe | rfl | htpe
      · rw [repairedTrapezoidalInflow_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (ht1_pos.trans ht1)),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht1),
            ite_eq_left_iff.mpr fun h ↦ absurd htpe.le h]
        exact (hd3 t).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨ht1, htpe⟩) fun x hx ↦ hs3 x ⟨hx.1.le,
            hx.2.le⟩)
      · rw [repairedTrapezoidalInflow_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (ht1_pos.trans ht1_lt)),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht1_lt),
            ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
        exact hasDerivAt_piecewise_glue ht1_lt htpe_lt (hs3 P.tpe ⟨ht1_lt.le, le_rfl⟩)
          (by dsimp [p3, p4, c4, c3]; ring) (hd3 P.tpe)
          (by have h := hd4 P.tpe; rwa [sub_self, mul_zero, sub_zero] at h) hs3 hs4
      · rcases lt_trichotomy t t2 with ht2 | rfl | ht2
        · rw [repairedTrapezoidalInflow_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (ht1_pos.trans (ht1_lt.trans htpe))),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (ht1_lt.trans htpe)),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr htpe),
              ite_eq_left_iff.mpr fun h ↦ absurd ht2.le h]
          exact (hd4 t).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨htpe, ht2⟩) fun x hx ↦ hs4 x ⟨hx.1.le,
              hx.2.le⟩)
        · rw [repairedTrapezoidalInflow_apply,
            ite_eq_right_iff.mpr fun h ↦
              absurd h (not_le.mpr (ht1_pos.trans (ht1_lt.trans htpe_lt))),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (ht1_lt.trans htpe_lt)),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr htpe_lt),
            ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
          have hdt2 : qp - P.b * (t2 - P.tpe) = P.qe := by
            dsimp only [t2]; rw [add_sub_cancel_left, mul_div_cancel₀ _ P.hb.ne']; ring
          rw [hdt2]
          exact hasDerivAt_piecewise_glue htpe_lt (lt_add_one t2) (hs4 t2 ⟨htpe_lt.le, le_rfl⟩)
            (by dsimp [p4, p5, c5, c4, c3]; ring) (hdt2 ▸ hd4 t2) (hd5 t2) hs4
            (fun x hx ↦ hs5 x hx.1)
        · rw [repairedTrapezoidalInflow_apply,
            ite_eq_right_iff.mpr fun h ↦
              absurd h (not_le.mpr ((ht1_pos.trans (ht1_lt.trans htpe_lt)).trans ht2)),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ((ht1_lt.trans htpe_lt).trans ht2)),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (htpe_lt.trans ht2)),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht2)]
          exact (hd5 t).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht2)
              fun x hx ↦ hs5 x (Set.mem_Ioi.mp hx).le)

/-! ### Refutation 3: Downstream vs. Upstream Average Flow on Descending Branch (Lemma 3.4(2)) -/

/-- Normalized Greenshields corridor `Q(k) = k(1 - k)` on `[0, 1]` with `l = 1` and
bottleneck capacity `q_{bn} = 249/1000 < 1/4 = q_{max}`. -/
def greenshieldsAvgFlowDiagram : FundamentalDiagramData where
  kj := 1
  q := TrafficNetwork.greenshieldsFlux 1 1
  hk := isConcaveDiagramFlux_of_isConcaveTrafficFlux
    (TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux zero_lt_one zero_lt_one)
  l := 1
  hl := zero_lt_one
  qbn := 249 / 1000
  hqbn := by norm_num

/-- Continuous trapezoidal demand parameters (`q_b = 1/25`, `q_e = 9/100`, `t_{pe} = 20`,
`a = 1/5`, `b = 1/20`) for the variational Lemma 3.4(2) counterexample. -/
def avgFlowCounterexampleParams : TrapezoidalDemandParams where
  qb := 1 / 25
  hqb := by norm_num
  qe := 9 / 100
  hqe := by norm_num
  tpe := 20
  htpe := by norm_num
  te := 20
  a := 1 / 5
  ha := by norm_num
  b := 1 / 20
  hb := by norm_num

private lemma greenshieldsAvgFlowDiagram_isAggressive :
    IsAggressiveDriving greenshieldsAvgFlowDiagram := by
  have hkcrit : greenshieldsAvgFlowDiagram.kCrit = 1 / 2 :=
    (greenshieldsAvgFlowDiagram.kCrit_eq_fluxMaximizer
      (TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux zero_lt_one zero_lt_one)).trans
      (TrafficNetwork.fluxMaximizer_greenshieldsFlux zero_lt_one zero_lt_one)
  have hspeed : Set.EqOn greenshieldsAvgFlowDiagram.avgSpeed (fun k : ℝ ↦ 1 - k)
      (Set.Ioo 0 greenshieldsAvgFlowDiagram.kCrit) := by
    intro k hk
    rw [FundamentalDiagramData.avgSpeed_def]
    change TrafficNetwork.greenshieldsFlux 1 1 k / k = 1 - k
    rw [TrafficNetwork.greenshieldsFlux_apply]
    field_simp [hk.1.ne']
  refine ⟨(contDiff_const.sub contDiff_id).contDiffOn.congr hspeed, fun k hk ↦ ?_⟩
  have heq : greenshieldsAvgFlowDiagram.avgSpeed =ᶠ[nhds k] fun x : ℝ ↦ 1 - x :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hk) hspeed
  rw [heq.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
  simp

private lemma greenshieldsAvgFlowDiagram_qMax : greenshieldsAvgFlowDiagram.qMax = 1 / 4 := by
  have hkcrit : greenshieldsAvgFlowDiagram.kCrit = 1 / 2 :=
    (greenshieldsAvgFlowDiagram.kCrit_eq_fluxMaximizer
      (TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux zero_lt_one zero_lt_one)).trans
      (TrafficNetwork.fluxMaximizer_greenshieldsFlux zero_lt_one zero_lt_one)
  rw [FundamentalDiagramData.qMax_def, hkcrit]
  change TrafficNetwork.greenshieldsFlux 1 1 (1 / 2) = 1 / 4
  rw [TrafficNetwork.greenshieldsFlux_apply]
  norm_num

private lemma greenshieldsAvgFlowDiagram_freeFlowDensity {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    greenshieldsAvgFlowDiagram.freeFlowDensity q = (1 - Real.sqrt (1 - 4 * q)) / 2 := by
  have hf := TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux zero_lt_one zero_lt_one
  have hkcrit : greenshieldsAvgFlowDiagram.kCrit = 1 / 2 :=
    (greenshieldsAvgFlowDiagram.kCrit_eq_fluxMaximizer hf).trans
      (TrafficNetwork.fluxMaximizer_greenshieldsFlux zero_lt_one zero_lt_one)
  have hdisc_nonneg : 0 ≤ 1 - 4 * q := by linarith [hq.2]
  have hsqrt_le_one : Real.sqrt (1 - 4 * q) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith [hq.1])).trans_eq Real.sqrt_one
  let k : ℝ := (1 - Real.sqrt (1 - 4 * q)) / 2
  have hk_mem : k ∈ Set.Icc 0 greenshieldsAvgFlowDiagram.kCrit := by
    rw [hkcrit]
    exact ⟨by dsimp [k]; linarith, by dsimp [k]; linarith [Real.sqrt_nonneg (1 - 4 * q)]⟩
  have hfk : greenshieldsAvgFlowDiagram.q k = q := by
    change TrafficNetwork.greenshieldsFlux 1 1 k = q
    simp only [TrafficNetwork.greenshieldsFlux_apply, k]
    calc
      1 * ((1 - Real.sqrt (1 - 4 * q)) / 2) *
          (1 - (1 - Real.sqrt (1 - 4 * q)) / 2 / 1)
        = (1 - Real.sqrt (1 - 4 * q) ^ 2) / 4 := by ring
      _ = (1 - (1 - 4 * q)) / 4 := by rw [Real.sq_sqrt hdisc_nonneg]
      _ = q := by ring
  have happ := greenshieldsAvgFlowDiagram.freeFlowDensity_apply hk_mem
  rwa [hfk] at happ

private lemma greenshieldsAvgFlowDiagram_deriv_q (k : ℝ) :
    deriv greenshieldsAvgFlowDiagram.q k = 1 - 2 * k := by
  have hq : greenshieldsAvgFlowDiagram.q = fun x : ℝ ↦ x - x ^ 2 := by
    ext x
    change TrafficNetwork.greenshieldsFlux 1 1 x = x - x ^ 2
    rw [TrafficNetwork.greenshieldsFlux_apply]
    ring
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * k) k := by
    convert hasDerivAt_pow 2 k using 1; ring
  rw [hq]
  exact ((hasDerivAt_id' k).fun_sub hsq).deriv

private lemma avgFlow_cum_branch_plateau {s : ℝ} (hs1 : 1 ≤ s) (hs20 : s ≤ 20) :
    repairedCumInflow avgFlowCounterexampleParams (6 / 25) s = (6 / 25) * s - 1 / 10 := by
  rw [repairedCumInflow_eqOn_plateau (by dsimp [avgFlowCounterexampleParams]; norm_num)
    ⟨by dsimp [avgFlowCounterexampleParams]; norm_num; exact hs1, hs20⟩]
  dsimp only [avgFlowCounterexampleParams]; ring

private lemma avgFlow_cum_branch_rampDown {s : ℝ} (hs20 : 20 ≤ s) (hs23 : s ≤ 23) :
    repairedCumInflow avgFlowCounterexampleParams (6 / 25) s =
      (6 / 25) * s - 1 / 10 - (1 / 40) * (s - 20) ^ 2 := by
  rw [repairedCumInflow_eqOn_rampDown (by dsimp [avgFlowCounterexampleParams]; norm_num)
    (by dsimp [avgFlowCounterexampleParams]; norm_num)
    ⟨hs20, by dsimp [avgFlowCounterexampleParams]; norm_num; exact hs23⟩]
  dsimp only [avgFlowCounterexampleParams]; ring

private lemma avgFlow_char_ge {t s : ℝ} (ht_lo : (231 / 10 : ℝ) ≤ t) (ht_hi : t ≤ 349 / 15)
    (hs : s < t) :
    (6 / 25 : ℝ) * t - 1 / 2 ≤
      newellCharCount (repairedCumInflow avgFlowCounterexampleParams (6 / 25)) 1 t s := by
  set u : ℝ := t - s
  have hu_pos : 0 < u := sub_pos.mpr hs
  have hu_ne : u ≠ 0 := hu_pos.ne'
  by_cases hs1 : s ≤ 1
  · have hN_ge : (1 / 25 : ℝ) * s ≤ repairedCumInflow avgFlowCounterexampleParams (6 / 25) s := by
      by_cases hs0 : s ≤ 0
      · rw [repairedCumInflow_eqOn_Iic _ hs0]; dsimp only [avgFlowCounterexampleParams]; rfl
      · push Not at hs0
        rw [repairedCumInflow_eqOn_rampUp _ ⟨hs0.le,
          by dsimp [avgFlowCounterexampleParams]; norm_num; exact hs1⟩]
        dsimp only [avgFlowCounterexampleParams]
        have hsq : 0 ≤ (1 / 5 : ℝ) * s ^ 2 / 2 := by positivity
        linarith
    have hw : 1 / u ≤ 1 := (div_le_one hu_pos).mpr (by dsimp [u]; linarith)
    rw [newellCharCount_apply, greenshieldsLegendreFlux_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hw h]
    have hid :
        (1 / 25 : ℝ) * s + u * ((1 - 1 / u) ^ 2 / 4) - ((6 / 25) * t - 1 / 2) =
          (u * (21 * u - 20 * t) + 25) / (100 * u) := by
      rw [eq_div_iff (by positivity)]; field_simp [hu_ne]; dsimp [u]; ring
    have hlin : 0 ≤ 21 * u - 20 * t := by dsimp [u]; linarith
    have hnn : 0 ≤ (u * (21 * u - 20 * t) + 25) / (100 * u) := by positivity
    linarith
  · push Not at hs1
    by_cases hs20 : s ≤ 20
    · have hN := avgFlow_cum_branch_plateau hs1.le hs20
      have hw : 1 / u ≤ 1 := (div_le_one hu_pos).mpr (by dsimp [u]; linarith)
      rw [newellCharCount_apply, hN, greenshieldsLegendreFlux_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd hw h]
      have hid :
          (6 / 25 : ℝ) * s - 1 / 10 + u * ((1 - 1 / u) ^ 2 / 4) - ((6 / 25) * t - 1 / 2) =
            (u - 5) ^ 2 / (100 * u) := by
        rw [eq_div_iff (by positivity)]; field_simp [hu_ne]; dsimp [u]; ring
      have hnn : 0 ≤ (u - 5) ^ 2 / (100 * u) := by positivity
      linarith
    · push Not at hs20
      by_cases hs23 : s ≤ 23
      · have hN := avgFlow_cum_branch_rampDown hs20.le hs23
        have hsq_le : (s - 20) ^ 2 ≤ (49 / 15 - u) ^ 2 := by
          have h1 : 0 ≤ s - 20 := by linarith
          have h2 : s - 20 ≤ 49 / 15 - u := by dsimp [u]; linarith
          nlinarith
        by_cases hw : 1 / u ≤ 1
        · have hu_ge : 1 ≤ u := (div_le_one hu_pos).mp hw
          have hu_lt : u < 49 / 15 := by dsimp [u]; linarith
          rw [newellCharCount_apply, hN, greenshieldsLegendreFlux_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd hw h]
          have hid :
              (6 / 25 : ℝ) * s - 1 / 10 - (1 / 40) * (49 / 15 - u) ^ 2 +
                  u * ((1 - 1 / u) ^ 2 / 4) - ((6 / 25) * t - 1 / 2) =
                (-225 * u ^ 3 + 1560 * u ^ 2 - 3301 * u + 2250) / (9000 * u) := by
            rw [eq_div_iff (by positivity)]; field_simp [hu_ne]; dsimp [u]; ring
          have hpoly : 0 ≤ -225 * u ^ 3 + 1560 * u ^ 2 - 3301 * u + 2250 := by
            by_cases hu2 : u ≤ 2
            · set x : ℝ := u - 1
              have hx0 : 0 ≤ x := by dsimp [x]; linarith
              have hx1 : x ≤ 1 := by dsimp [x]; linarith
              have hid_p :
                  2640 * (-225 * u ^ 3 + 1560 * u ^ 2 - 3301 * u + 2250) =
                    (1320 * x - 856) ^ 2 + 17024 + 2640 * (225 * x ^ 2 * (1 - x)) := by
                dsimp [x]; ring
              nlinarith [sq_nonneg (1320 * x - 856), sq_nonneg x]
            · push Not at hu2
              set x : ℝ := u - 2
              have hx0 : 0 ≤ x := by dsimp [x]; linarith
              have hx_hi : 15 * x ≤ 19 := by dsimp [x]; linarith
              have hid_p :
                  -225 * u ^ 3 + 1560 * u ^ 2 - 3301 * u + 2250 =
                    88 + x * (239 - 75 * x) + 15 * (19 - 15 * x) * x ^ 2 := by
                dsimp [x]; ring
              nlinarith [sq_nonneg x]
          have hnn : 0 ≤ (-225 * u ^ 3 + 1560 * u ^ 2 - 3301 * u + 2250) / (9000 * u) :=
            div_nonneg hpoly (by positivity)
          linarith
        · have hu_lt : u < 1 := (one_lt_div hu_pos).mp (not_le.mp hw)
          rw [newellCharCount_apply, hN, greenshieldsLegendreFlux_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h hw, mul_zero, add_zero]
          have hid :
              (6 / 25 : ℝ) * s - 1 / 10 - (1 / 40) * (49 / 15 - u) ^ 2 -
                  ((6 / 25) * t - 1 / 2) =
                (1199 - 690 * u - 225 * u ^ 2) / 9000 := by
            dsimp [u]; ring
          have hnum : 0 ≤ 1199 - 690 * u - 225 * u ^ 2 := by nlinarith
          linarith
      · push Not at hs23
        have hN := repairedCumInflow_eqOn_Ici (P := avgFlowCounterexampleParams) (qp := 6 / 25)
          (by dsimp [avgFlowCounterexampleParams]; norm_num)
          (by dsimp [avgFlowCounterexampleParams]; norm_num)
          (by dsimp [avgFlowCounterexampleParams]; norm_num)
          (by dsimp [avgFlowCounterexampleParams]; norm_num; exact hs23.le)
        have hu_lt : u < 1 := by dsimp [u]; linarith
        have hw : ¬ 1 / u ≤ 1 := not_le.mpr ((one_lt_div hu_pos).mpr hu_lt)
        rw [newellCharCount_apply, hN, greenshieldsLegendreFlux_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hw, mul_zero, add_zero]
        dsimp only [avgFlowCounterexampleParams]
        norm_num
        linarith

private lemma avgFlow_varCount_eq {t s0 : ℝ} (ht_lo : (231 / 10 : ℝ) ≤ t)
    (ht_hi : t ≤ 349 / 15) (hs0 : s0 < t)
    (hchar :
      newellCharCount (repairedCumInflow avgFlowCounterexampleParams (6 / 25)) 1 t s0 =
        (6 / 25 : ℝ) * t - 1 / 2) :
    newellVariationalCount (repairedCumInflow avgFlowCounterexampleParams (6 / 25)) 1 t =
      (6 / 25 : ℝ) * t - 1 / 2 := by
  refine le_antisymm
    (csInf_le ⟨(6 / 25) * t - 1 / 2, by rintro _ ⟨s, hs, rfl⟩; exact avgFlow_char_ge ht_lo ht_hi hs⟩
      ⟨s0, hs0, hchar.symm⟩)
    (le_csInf ⟨_, ⟨s0, hs0, hchar.symm⟩⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact avgFlow_char_ge ht_lo ht_hi hs))

/-- Variational refutation of Lemma 3.4(2) (`Reliability_KinematicFlow.tex:378-381`) on a continuous
repaired trapezoidal boundary inflow:
on the descending ramp `t_{pe} = 20 ≤ t₁ᵈ = 103/5 < t₂ᵈ = 108/5 < 23` of
`repairedTrapezoidalInflow`, the downstream characteristics arrive at `t₁ᵃ = 231/10 < t₂ᵃ = 349/15`,
where the plateau characteristic `s = t - 5 ∈ [181/10, 274/15]` governs the exact Newell
variational counts `N(1, 231/10) = 1261/250` and `N(1, 349/15) = 1271/250`, yielding downstream
average flow `6/25 > 37/200` (upstream average flow). -/
theorem refutation_lemma_3_4_part2_avgflow :
    let D := greenshieldsAvgFlowDiagram
    let P := avgFlowCounterexampleParams
    let qp : ℝ := 6 / 25
    let t1d : ℝ := 103 / 5
    let t2d : ℝ := 108 / 5
    let t1a : ℝ := 231 / 10
    let t2a : ℝ := 349 / 15
    IsAggressiveDriving D ∧
      0 < P.qb ∧ P.qb < P.qe ∧ P.qe < qp ∧ qp < D.qbn ∧ D.qbn < D.qMax ∧
      (qp - P.qb) / P.a < P.tpe ∧
      Continuous (repairedTrapezoidalInflow P qp) ∧
      (∀ t, HasDerivAt (repairedCumInflow P qp) (repairedTrapezoidalInflow P qp t) t) ∧
      P.tpe ≤ t1d ∧ t1d < t2d ∧ t2d < P.tpe + (qp - P.qe) / P.b ∧
      repairedTrapezoidalInflow P qp t1d = 21 / 100 ∧
      D.freeFlowDensity (21 / 100) = 3 / 10 ∧
      deriv D.q (3 / 10) = 2 / 5 ∧
      repairedTrapezoidalInflow P qp t2d = 4 / 25 ∧
      D.freeFlowDensity (4 / 25) = 1 / 5 ∧
      deriv D.q (1 / 5) = 3 / 5 ∧
      t1a = t1d + 1 / (1 - 2 * D.freeFlowDensity (repairedTrapezoidalInflow P qp t1d)) ∧
      t2a = t2d + 1 / (1 - 2 * D.freeFlowDensity (repairedTrapezoidalInflow P qp t2d)) ∧
      t1a < t2a ∧
      newellVariationalCount (repairedCumInflow P qp) D.l t1a = 1261 / 250 ∧
      newellVariationalCount (repairedCumInflow P qp) D.l t2a = 1271 / 250 ∧
      (newellVariationalCount (repairedCumInflow P qp) D.l t2a -
        newellVariationalCount (repairedCumInflow P qp) D.l t1a) / (t2a - t1a) = 6 / 25 ∧
      (repairedCumInflow P qp t2d - repairedCumInflow P qp t1d) / (t2d - t1d) = 37 / 200 ∧
      ¬ ((newellVariationalCount (repairedCumInflow P qp) D.l t2a -
          newellVariationalCount (repairedCumInflow P qp) D.l t1a) / (t2a - t1a) ≤
        (repairedCumInflow P qp t2d - repairedCumInflow P qp t1d) / (t2d - t1d)) := by
  intro D P qp t1d t2d t1a t2a
  have hDl : D.l = 1 := rfl
  have hqb : P.qb < qp := by dsimp [P, qp, avgFlowCounterexampleParams]; norm_num
  have ht1 : (qp - P.qb) / P.a < P.tpe := by
    dsimp [P, qp, avgFlowCounterexampleParams]; norm_num
  have hqe : P.qe < qp := by dsimp [P, qp, avgFlowCounterexampleParams]; norm_num
  have hcont : Continuous (repairedTrapezoidalInflow P qp) :=
    repairedTrapezoidalInflow_continuous_of_strict hqb ht1 hqe
  have hderiv : ∀ t, HasDerivAt (repairedCumInflow P qp) (repairedTrapezoidalInflow P qp t) t :=
    hasDerivAt_repairedCumInflow_of_strict hqb ht1 hqe
  have hq1d : repairedTrapezoidalInflow P qp t1d = 21 / 100 := by
    rw [repairedInflow_eqOn_rampDown hqb ht1
      ⟨by dsimp [P, t1d, avgFlowCounterexampleParams]; norm_num,
        by dsimp [P, qp, t1d, avgFlowCounterexampleParams]; norm_num⟩]
    dsimp [P, qp, t1d, avgFlowCounterexampleParams]; norm_num
  have hq2d : repairedTrapezoidalInflow P qp t2d = 4 / 25 := by
    rw [repairedInflow_eqOn_rampDown hqb ht1
      ⟨by dsimp [P, t2d, avgFlowCounterexampleParams]; norm_num,
        by dsimp [P, qp, t2d, avgFlowCounterexampleParams]; norm_num⟩]
    dsimp [P, qp, t2d, avgFlowCounterexampleParams]; norm_num
  have hk1d : D.freeFlowDensity (21 / 100) = 3 / 10 := by
    rw [greenshieldsAvgFlowDiagram_freeFlowDensity ⟨by norm_num, by norm_num⟩,
      show (1 - 4 * (21 / 100 : ℝ)) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hk2d : D.freeFlowDensity (4 / 25) = 1 / 5 := by
    rw [greenshieldsAvgFlowDiagram_freeFlowDensity ⟨by norm_num, by norm_num⟩,
      show (1 - 4 * (4 / 25 : ℝ)) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hc1 : newellCharCount (repairedCumInflow P qp) 1 t1a (181 / 10) = 1261 / 250 := by
    have hN := avgFlow_cum_branch_plateau (by norm_num : (1 : ℝ) ≤ 181 / 10) (by norm_num)
    rw [newellCharCount_apply]; dsimp only [P, qp, t1a] at hN ⊢
    rw [hN, greenshieldsLegendreFlux_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 / (231 / 10 - 181 / 10 : ℝ)) ≤ 1) h]
    norm_num
  have hc2 : newellCharCount (repairedCumInflow P qp) 1 t2a (274 / 15) = 1271 / 250 := by
    have hN := avgFlow_cum_branch_plateau (by norm_num : (1 : ℝ) ≤ 274 / 15) (by norm_num)
    rw [newellCharCount_apply]; dsimp only [P, qp, t2a] at hN ⊢
    rw [hN, greenshieldsLegendreFlux_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 / (349 / 15 - 274 / 15 : ℝ)) ≤ 1) h]
    norm_num
  have hv1 : newellVariationalCount (repairedCumInflow P qp) D.l t1a = 1261 / 250 := by
    rw [hDl]
    exact (avgFlow_varCount_eq (t := t1a) (s0 := 181 / 10) (by dsimp [t1a]; norm_num)
      (by dsimp [t1a]; norm_num) (by dsimp [t1a]; norm_num)
      (by dsimp [t1a] at hc1 ⊢; rw [hc1]; norm_num)).trans (by dsimp [t1a]; norm_num)
  have hv2 : newellVariationalCount (repairedCumInflow P qp) D.l t2a = 1271 / 250 := by
    rw [hDl]
    exact (avgFlow_varCount_eq (t := t2a) (s0 := 274 / 15) (by dsimp [t2a]; norm_num)
      (by dsimp [t2a]; norm_num) (by dsimp [t2a]; norm_num)
      (by dsimp [t2a] at hc2 ⊢; rw [hc2]; norm_num)).trans (by dsimp [t2a]; norm_num)
  have hN1d : repairedCumInflow P qp t1d = 967 / 200 := by
    have hN := avgFlow_cum_branch_rampDown (s := t1d)
      (by dsimp [t1d]; norm_num) (by dsimp [t1d]; norm_num)
    dsimp only [P, qp, t1d] at hN ⊢; rw [hN]; norm_num
  have hN2d : repairedCumInflow P qp t2d = 251 / 50 := by
    have hN := avgFlow_cum_branch_rampDown (s := t2d)
      (by dsimp [t2d]; norm_num) (by dsimp [t2d]; norm_num)
    dsimp only [P, qp, t2d] at hN ⊢; rw [hN]; norm_num
  have hdown :
      (newellVariationalCount (repairedCumInflow P qp) D.l t2a -
        newellVariationalCount (repairedCumInflow P qp) D.l t1a) / (t2a - t1a) = 6 / 25 := by
    rw [hv1, hv2]; dsimp [t1a, t2a]; norm_num
  have hup :
      (repairedCumInflow P qp t2d - repairedCumInflow P qp t1d) / (t2d - t1d) = 37 / 200 := by
    rw [hN1d, hN2d]; dsimp [t1d, t2d]; norm_num
  refine ⟨greenshieldsAvgFlowDiagram_isAggressive,
    by dsimp [P, avgFlowCounterexampleParams]; norm_num,
    by dsimp [P, avgFlowCounterexampleParams]; norm_num, hqe,
    by dsimp [D, qp, greenshieldsAvgFlowDiagram]; norm_num,
    by rw [greenshieldsAvgFlowDiagram_qMax]; dsimp [D, greenshieldsAvgFlowDiagram]; norm_num,
    ht1, hcont, hderiv,
    by dsimp [P, t1d, avgFlowCounterexampleParams]; norm_num,
    by dsimp [t1d, t2d]; norm_num,
    by dsimp [P, qp, t2d, avgFlowCounterexampleParams]; norm_num,
    hq1d, hk1d, by rw [greenshieldsAvgFlowDiagram_deriv_q]; norm_num,
    hq2d, hk2d, by rw [greenshieldsAvgFlowDiagram_deriv_q]; norm_num,
    by rw [hq1d, hk1d]; dsimp [t1a, t1d]; norm_num,
    by rw [hq2d, hk2d]; dsimp [t2a, t2d]; norm_num,
    by dsimp [t1a, t2a]; norm_num, hv1, hv2, hdown, hup, by rw [hdown, hup]; norm_num⟩

/-! ### Positive Shock-Free Lemma 3.4(2) and Non-Vacuous Greenshields Witness -/

private lemma shock_free_pointwise_le {q0 q1 k' : ℝ → ℝ} {t1d t2d : ℝ}
    (htd_lt : t1d < t2d)
    (hq0_anti : AntitoneOn q0 (Set.Icc t1d t2d))
    (hq0_conv : ConvexOn ℝ (Set.Icc t1d t2d) q0)
    (hq0_cont : ContinuousOn q0 (Set.Icc t1d t2d))
    (hk'_mono : MonotoneOn k' (q0 '' Set.Icc t1d t2d))
    (hk'_conv : ConvexOn ℝ (Set.Icc (q0 t2d) (q0 t1d)) k')
    (ha_lt : t1d + k' (q0 t1d) < t2d + k' (q0 t2d))
    (hchar_order : ∀ t ∈ Set.Icc t1d t2d, t1d + k' (q0 t1d) ≤ t + k' (q0 t))
    (hq1_anti : AntitoneOn q1 (Set.Icc (t1d + k' (q0 t1d)) (t2d + k' (q0 t2d))))
    (htransport : ∀ t ∈ Set.Icc t1d t2d, q1 (t + k' (q0 t)) = q0 t)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let t1a := t1d + k' (q0 t1d)
    let t2a := t2d + k' (q0 t2d)
    q1 ((t2a - t1a) * r + t1a) ≤ q0 ((t2d - t1d) * r + t1d) := by
  intro t1a t2a
  have ht1d_mem : t1d ∈ Set.Icc t1d t2d := ⟨le_rfl, htd_lt.le⟩
  have ht2d_mem : t2d ∈ Set.Icc t1d t2d := ⟨htd_lt.le, le_rfl⟩
  have hq_le : q0 t2d ≤ q0 t1d := hq0_anti ht1d_mem ht2d_mem htd_lt.le
  have hq_img : Set.Icc (q0 t2d) (q0 t1d) ⊆ q0 '' Set.Icc t1d t2d :=
    intermediate_value_Icc' htd_lt.le hq0_cont
  set t0 : ℝ := (1 - r) * t1d + r * t2d
  set t2 : ℝ := (1 - r) * t1a + r * t2a
  rw [show (t2d - t1d) * r + t1d = t0 by dsimp [t0]; ring,
    show (t2a - t1a) * r + t1a = t2 by dsimp [t2]; ring]
  have hr1 : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
  have hr_sum : (1 - r) + r = 1 := sub_add_cancel 1 r
  have ht0_mem : t0 ∈ Set.Icc t1d t2d :=
    ⟨by dsimp [t0]; nlinarith [htd_lt.le, hr.1, hr.2],
      by dsimp [t0]; nlinarith [htd_lt.le, hr.1, hr.2]⟩
  have ht2_le : t2 ≤ t2a := by dsimp [t2]; nlinarith [ha_lt.le, hr.1, hr.2]
  have hq0_le_mid : q0 t0 ≤ (1 - r) * q0 t1d + r * q0 t2d := by
    have hconv := hq0_conv.2 ht1d_mem ht2d_mem hr1 hr.1 hr_sum
    simp only [smul_eq_mul] at hconv
    exact hconv
  set qmid : ℝ := (1 - r) * q0 t1d + r * q0 t2d
  have hqmid_mem_Icc : qmid ∈ Set.Icc (q0 t2d) (q0 t1d) :=
    ⟨by dsimp [qmid]; nlinarith [hq_le, hr.1, hr.2],
      by dsimp [qmid]; nlinarith [hq_le, hr.1, hr.2]⟩
  have hk'_le_mid : k' (q0 t0) ≤ k' qmid :=
    hk'_mono ⟨t0, ht0_mem, rfl⟩ (hq_img hqmid_mem_Icc) hq0_le_mid
  have hk'_mid_le : k' qmid ≤ (1 - r) * k' (q0 t1d) + r * k' (q0 t2d) := by
    have hconv := hk'_conv.2 ⟨hq_le, le_rfl⟩ ⟨le_rfl, hq_le⟩ hr1 hr.1 hr_sum
    simp only [smul_eq_mul] at hconv
    exact hconv
  have hchar_le : t0 + k' (q0 t0) ≤ t2 := by
    have hsum : t0 + k' (q0 t0) ≤ t0 + ((1 - r) * k' (q0 t1d) + r * k' (q0 t2d)) :=
      add_le_add_right (hk'_le_mid.trans hk'_mid_le) t0
    exact hsum.trans_eq (by dsimp [t0, t2, t1a, t2a]; ring)
  exact (hq1_anti ⟨hchar_order t0 ht0_mem, hchar_le.trans ht2_le⟩
    ⟨(hchar_order t0 ht0_mem).trans hchar_le, ht2_le⟩ hchar_le).trans_eq
    (htransport t0 ht0_mem)

private lemma avg_flow_eq_unit_integral {f F : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (f x) x) :
    (F b - F a) / (b - a) = ∫ r in (0 : ℝ)..1, f ((b - a) * r + a) := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hcov := intervalIntegral.integral_comp_mul_add (f := f) (a := (0 : ℝ)) (b := 1) hne a
  rw [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hcov
  have hftc : ∫ x in a..b, f x = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ by rw [Set.uIcc_of_le hab.le] at hx; exact hF x hx)
      (hf.intervalIntegrable_of_Icc hab.le)
  rw [hcov, hftc, ← div_eq_inv_mul]

/-- Positive shock-free version of Lemma 3.4(2): if the upstream flow
`q₀` is continuous, convex, and decreasing on `[t₁ᵈ, t₂ᵈ]`, the inverse-derivative travel-time
shift `k'` is monotone increasing on `q₀([t₁ᵈ, t₂ᵈ])` and convex on `[q₀(t₂ᵈ), q₀(t₁ᵈ)]`, the
characteristics satisfy `t₁ᵃ ≤ t + k'(q₀(t))` with `t₁ᵃ < t₂ᵃ`, and the downstream flow `q₁` is
continuous, decreasing, and transported along characteristics (`q₁(t + k'(q₀(t))) = q₀(t)`), then
the downstream average flow on `[t₁ᵃ, t₂ᵃ]` is at most the upstream average flow on
`[t₁ᵈ, t₂ᵈ]`. -/
theorem lemma_3_4_part2_shock_free {q0 q1 N0 N1 k' : ℝ → ℝ} {t1d t2d : ℝ}
    (htd_lt : t1d < t2d)
    (hq0_anti : AntitoneOn q0 (Set.Icc t1d t2d))
    (hq0_conv : ConvexOn ℝ (Set.Icc t1d t2d) q0)
    (hq0_cont : ContinuousOn q0 (Set.Icc t1d t2d))
    (hk'_mono : MonotoneOn k' (q0 '' Set.Icc t1d t2d))
    (hk'_conv : ConvexOn ℝ (Set.Icc (q0 t2d) (q0 t1d)) k')
    (ha_lt : t1d + k' (q0 t1d) < t2d + k' (q0 t2d))
    (hchar_order : ∀ t ∈ Set.Icc t1d t2d, t1d + k' (q0 t1d) ≤ t + k' (q0 t))
    (hq1_anti : AntitoneOn q1 (Set.Icc (t1d + k' (q0 t1d)) (t2d + k' (q0 t2d))))
    (hq1_cont : ContinuousOn q1 (Set.Icc (t1d + k' (q0 t1d)) (t2d + k' (q0 t2d))))
    (htransport : ∀ t ∈ Set.Icc t1d t2d, q1 (t + k' (q0 t)) = q0 t)
    (hN0 : ∀ t ∈ Set.Icc t1d t2d, HasDerivAt N0 (q0 t) t)
    (hN1 : ∀ t ∈ Set.Icc (t1d + k' (q0 t1d)) (t2d + k' (q0 t2d)), HasDerivAt N1 (q1 t) t) :
    let t1a := t1d + k' (q0 t1d)
    let t2a := t2d + k' (q0 t2d)
    (N1 t2a - N1 t1a) / (t2a - t1a) ≤ (N0 t2d - N0 t1d) / (t2d - t1d) := by
  intro t1a t2a
  have hmaps0 : Set.MapsTo (fun r : ℝ ↦ (t2d - t1d) * r + t1d) (Set.Icc 0 1) (Set.Icc t1d t2d) :=
    fun r hr ↦ ⟨by nlinarith [htd_lt.le, hr.1, hr.2], by nlinarith [htd_lt.le, hr.1, hr.2]⟩
  have hmaps1 : Set.MapsTo (fun r : ℝ ↦ (t2a - t1a) * r + t1a) (Set.Icc 0 1) (Set.Icc t1a t2a) :=
    fun r hr ↦ ⟨by nlinarith [ha_lt.le, hr.1, hr.2], by nlinarith [ha_lt.le, hr.1, hr.2]⟩
  have hcomp0 : ContinuousOn (fun r : ℝ ↦ q0 ((t2d - t1d) * r + t1d)) (Set.Icc 0 1) :=
    hq0_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn hmaps0
  have hcomp1 : ContinuousOn (fun r : ℝ ↦ q1 ((t2a - t1a) * r + t1a)) (Set.Icc 0 1) :=
    hq1_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn hmaps1
  rw [avg_flow_eq_unit_integral ha_lt hq1_cont hN1,
    avg_flow_eq_unit_integral htd_lt hq0_cont hN0]
  exact intervalIntegral.integral_mono_on zero_le_one
    (hcomp1.intervalIntegrable_of_Icc zero_le_one)
    (hcomp0.intervalIntegrable_of_Icc zero_le_one)
    fun _ hr ↦ shock_free_pointwise_le htd_lt hq0_anti hq0_conv hq0_cont hk'_mono hk'_conv
      ha_lt hchar_order hq1_anti htransport hr

private def shockFreeWitnessParams : TrapezoidalDemandParams where
  qb := 1 / 50
  hqb := by norm_num
  qe := 1 / 25
  hqe := by norm_num
  tpe := 2
  htpe := by norm_num
  te := 2
  a := 7 / 50
  ha := by norm_num
  b := 1 / 100
  hb := by norm_num

private lemma continuousOn_invFunOn_of_compact_inj {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hinj : Set.InjOn f (Set.Icc a b)) :
    ContinuousOn (Function.invFunOn f (Set.Icc a b)) (f '' Set.Icc a b) := by
  let K : Set ℝ := Set.Icc a b
  refine continuousOn_iff_isClosed.2 fun C hC ↦ ?_
  refine ⟨f '' (C ∩ K),
    ((isCompact_Icc.inter_left hC).image_of_continuousOn
      (hf.mono Set.inter_subset_right)).isClosed, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  refine ⟨fun ⟨hyC, hy⟩ ↦ ⟨?_, hy⟩, fun ⟨⟨k, ⟨hkC, hkK⟩, hky⟩, hy⟩ ↦ ⟨?_, hy⟩⟩
  · exact ⟨Function.invFunOn f K y, ⟨hyC, Function.invFunOn_mem hy⟩, Function.invFunOn_eq hy⟩
  · rwa [← hky, hinj.leftInvOn_invFunOn hkK]

private lemma greenshieldsKInvDeriv_convexOn :
    ConvexOn ℝ (Set.Icc (1 / 25 : ℝ) (4 / 25)) (fun q ↦ 1 / Real.sqrt (1 - 4 * q)) := by
  refine ⟨convex_Icc (1 / 25) (4 / 25), fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set u : ℝ := 1 - 4 * x
  set v : ℝ := 1 - 4 * y
  set w : ℝ := 1 - 4 * (a * x + b * y)
  have hu_pos : 0 < u := by dsimp [u]; linarith [hx.2]
  have hv_pos : 0 < v := by dsimp [v]; linarith [hy.2]
  have hw_eq : w = a * u + b * v := by
    calc
      1 - 4 * (a * x + b * y) = (a + b) - 4 * (a * x + b * y) := by rw [hab]
      _ = a * (1 - 4 * x) + b * (1 - 4 * y) := by ring
  have hxy_mem := convex_Icc (1 / 25 : ℝ) (4 / 25) hx hy ha hb hab
  simp only [smul_eq_mul] at hxy_mem
  have hw_pos : 0 < w := by dsimp [w]; linarith [hxy_mem.2]
  set s : ℝ := Real.sqrt u
  set t : ℝ := Real.sqrt v
  set r : ℝ := Real.sqrt w
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hv_pos
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
  have hid :
      (a * t + b * s) ^ 2 * (a * s ^ 2 + b * t ^ 2) - (a + b) ^ 3 * s ^ 2 * t ^ 2 =
        a ^ 2 * b * t * (t - s) ^ 2 * (t + 2 * s) +
          a * b ^ 2 * s * (s - t) ^ 2 * (s + 2 * t) := by ring
  have hrhs_nn :
      0 ≤ a ^ 2 * b * t * (t - s) ^ 2 * (t + 2 * s) +
        a * b ^ 2 * s * (s - t) ^ 2 * (s + 2 * t) := by positivity
  have hsq_ge : (s * t) ^ 2 ≤ ((a * t + b * s) * r) ^ 2 := by
    have h1 : (a * t + b * s) ^ 2 * r ^ 2 - s ^ 2 * t ^ 2 ≥ 0 := by
      calc
        (a * t + b * s) ^ 2 * r ^ 2 - s ^ 2 * t ^ 2
            = (a * t + b * s) ^ 2 * (a * s ^ 2 + b * t ^ 2) - (a + b) ^ 3 * s ^ 2 * t ^ 2 := by
              rw [Real.sq_sqrt hw_pos.le, Real.sq_sqrt hu_pos.le, Real.sq_sqrt hv_pos.le,
                ← hw_eq, hab, one_pow, one_mul]
        _ = a ^ 2 * b * t * (t - s) ^ 2 * (t + 2 * s) +
              a * b ^ 2 * s * (s - t) ^ 2 * (s + 2 * t) := hid
        _ ≥ 0 := hrhs_nn
    linarith
  have hprod_nn : 0 ≤ (a * t + b * s) * r := by positivity
  have hlin_le : s * t ≤ (a * t + b * s) * r :=
    not_lt.mp fun hlt ↦ (not_le.mpr (pow_lt_pow_left₀ hlt hprod_nn two_ne_zero)) hsq_ge
  have hdiv : 0 ≤ a * (1 / s) + b * (1 / t) - 1 / r := by
    rw [show a * (1 / s) + b * (1 / t) - 1 / r = ((a * t + b * s) * r - s * t) / (s * t * r) by
      field_simp [hs_pos.ne', ht_pos.ne', hr_pos.ne']]
    exact div_nonneg (sub_nonneg.mpr hlin_le) (by positivity)
  change 1 / r ≤ a * (1 / s) + b * (1 / t)
  linarith

/-- Non-vacuous witness instantiating `lemma_3_4_part2_shock_free` on the normalized Greenshields
corridor `Q(k) = k(1 - k)` and the continuous descending ramp `[2, 14]` of
`repairedTrapezoidalInflow` (`q_b = 1/50`, `q_e = 1/25`, `q_p = 4/25`, `a = 7/50`, `b = 1/100`),
where `t ↦ t + k'(q₀(t))` is strictly increasing on `[2, 14]` and downstream average flow is
strictly smaller than upstream average flow. -/
theorem lemma_3_4_part2_shock_free_witness :
    ∃ (D : FundamentalDiagramData) (P : TrapezoidalDemandParams) (qp t1d t2d : ℝ)
      (q1 N1 k' : ℝ → ℝ),
      let q0 := repairedTrapezoidalInflow P qp
      let N0 := repairedCumInflow P qp
      let t1a := t1d + k' (q0 t1d)
      let t2a := t2d + k' (q0 t2d)
      IsAggressiveDriving D ∧
        0 < P.qb ∧ P.qb < P.qe ∧ P.qe < qp ∧ qp < D.qbn ∧ D.qbn < D.qMax ∧
        (qp - P.qb) / P.a < P.tpe ∧
        t1d < t2d ∧
        Continuous q0 ∧
        StrictAntiOn q0 (Set.Icc t1d t2d) ∧
        ConvexOn ℝ (Set.Icc t1d t2d) q0 ∧
        (∀ q ∈ Set.Icc (q0 t2d) (q0 t1d),
          k' q = D.l / deriv D.q (D.freeFlowDensity q)) ∧
        MonotoneOn k' (q0 '' Set.Icc t1d t2d) ∧
        ConvexOn ℝ (Set.Icc (q0 t2d) (q0 t1d)) k' ∧
        t1a < t2a ∧
        StrictMonoOn (fun t ↦ t + k' (q0 t)) (Set.Icc t1d t2d) ∧
        Continuous q1 ∧
        StrictAntiOn q1 (Set.Icc t1a t2a) ∧
        (∀ t ∈ Set.Icc t1d t2d, q1 (t + k' (q0 t)) = q0 t) ∧
        (∀ t, HasDerivAt N0 (q0 t) t) ∧
        (∀ t ∈ Set.Icc t1a t2a, HasDerivAt N1 (q1 t) t) ∧
        (N1 t2a - N1 t1a) / (t2a - t1a) < (N0 t2d - N0 t1d) / (t2d - t1d) ∧
        (N1 t2a - N1 t1a) / (t2a - t1a) ≤ (N0 t2d - N0 t1d) / (t2d - t1d) := by
  let D : FundamentalDiagramData := greenshieldsAvgFlowDiagram
  let P : TrapezoidalDemandParams := shockFreeWitnessParams
  let qp : ℝ := 4 / 25
  let t1d : ℝ := 2
  let t2d : ℝ := 14
  let q0 : ℝ → ℝ := repairedTrapezoidalInflow P qp
  let N0 : ℝ → ℝ := repairedCumInflow P qp
  let k' : ℝ → ℝ := fun q ↦ 1 / Real.sqrt (1 - 4 * q)
  let tauMap : ℝ → ℝ := fun t ↦ t + k' (q0 t)
  let t1a : ℝ := tauMap t1d
  let t2a : ℝ := tauMap t2d
  have hqb_lt : P.qb < qp := by dsimp [P, qp, shockFreeWitnessParams]; norm_num
  have ht1_lt : (qp - P.qb) / P.a < P.tpe := by dsimp [P, qp, shockFreeWitnessParams]; norm_num
  have hqe_lt : P.qe < qp := by dsimp [P, qp, shockFreeWitnessParams]; norm_num
  have hq0_cont_all : Continuous q0 :=
    repairedTrapezoidalInflow_continuous_of_strict hqb_lt ht1_lt hqe_lt
  have hN0_deriv : ∀ t, HasDerivAt N0 (q0 t) t :=
    hasDerivAt_repairedCumInflow_of_strict hqb_lt ht1_lt hqe_lt
  have hq0_line : ∀ t ∈ Set.Icc t1d t2d, q0 t = 4 / 25 - (1 / 100) * (t - 2) := fun t ht ↦ by
    have heq := repairedInflow_eqOn_rampDown hqb_lt ht1_lt
      ⟨by dsimp only [P, t1d, shockFreeWitnessParams] at ht ⊢; exact ht.1,
        by dsimp only [P, qp, t2d, shockFreeWitnessParams] at ht ⊢; linarith [ht.2]⟩
    dsimp only [q0, P, qp, shockFreeWitnessParams] at heq ⊢; rw [heq]
  have hq0_strictAnti : StrictAntiOn q0 (Set.Icc t1d t2d) := fun t₁ h1 t₂ h2 hlt ↦ by
    rw [hq0_line t₁ h1, hq0_line t₂ h2]; linarith
  have hq0_conv : ConvexOn ℝ (Set.Icc t1d t2d) q0 :=
    ⟨convex_Icc t1d t2d, fun x hx y hy a b _ha _hb hab ↦ by
      rw [hq0_line x hx, hq0_line y hy,
        hq0_line (a • x + b • y) (convex_Icc t1d t2d hx hy _ha _hb hab)]
      simp only [smul_eq_mul]
      have hid :
          a * (4 / 25 - (1 / 100) * (x - 2)) + b * (4 / 25 - (1 / 100) * (y - 2)) -
            (4 / 25 - (1 / 100) * (a * x + b * y - 2)) = (a + b - 1) * (9 / 50) := by ring
      rw [hab, sub_self, zero_mul] at hid; linarith⟩
  have hq2 : q0 t1d = 4 / 25 := by
    rw [hq0_line t1d ⟨le_rfl, by dsimp [t1d, t2d]; norm_num⟩]; dsimp [t1d]; norm_num
  have hq14 : q0 t2d = 1 / 25 := by
    rw [hq0_line t2d ⟨by dsimp [t1d, t2d]; norm_num, le_rfl⟩]; dsimp [t2d]; norm_num
  have hq0_mem_Icc : ∀ t ∈ Set.Icc t1d t2d, q0 t ∈ Set.Icc (1 / 25 : ℝ) (4 / 25) := fun t ht ↦ by
    rw [hq0_line t ht]; dsimp only [t1d, t2d] at ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hk'_eq_phys : ∀ q ∈ Set.Icc (q0 t2d) (q0 t1d),
      k' q = D.l / deriv D.q (D.freeFlowDensity q) := fun q hq ↦ by
    rw [hq14, hq2] at hq
    have hk_eq := greenshieldsAvgFlowDiagram_freeFlowDensity (q := q)
      ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hd_eq : deriv D.q (D.freeFlowDensity q) = Real.sqrt (1 - 4 * q) := by
      dsimp only [D]; rw [greenshieldsAvgFlowDiagram_deriv_q, hk_eq]; ring
    rw [hd_eq]; rfl
  have hk'_mono : MonotoneOn k' (q0 '' Set.Icc t1d t2d) := by
    have hm : MonotoneOn k' (Set.Icc (1 / 25 : ℝ) (4 / 25)) := fun q₁ _ q₂ h2 hle ↦
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith [h2.2]))
        (Real.sqrt_le_sqrt (by linarith))
    exact hm.mono fun _ ⟨t, ht, hqt⟩ ↦ hqt ▸ hq0_mem_Icc t ht
  have hk'_conv : ConvexOn ℝ (Set.Icc (q0 t2d) (q0 t1d)) k' := by
    rw [hq14, hq2]; exact greenshieldsKInvDeriv_convexOn
  have htau_cont : ContinuousOn tauMap (Set.Icc t1d t2d) := by
    refine continuousOn_id.add (continuousOn_const.div ?_ fun t ht ↦ ?_)
    · exact Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub (continuousOn_const.mul hq0_cont_all.continuousOn))
    · exact (Real.sqrt_pos.mpr (by linarith [(hq0_mem_Icc t ht).2])).ne'
  have htau_strictMono : StrictMonoOn tauMap (Set.Icc t1d t2d) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    set u₁ : ℝ := 1 - 4 * q0 t₁
    set u₂ : ℝ := 1 - 4 * q0 t₂
    have hu1_ge : (9 / 25 : ℝ) ≤ u₁ := by dsimp [u₁]; linarith [(hq0_mem_Icc t₁ ht₁).2]
    have hu2_ge : (9 / 25 : ℝ) ≤ u₂ := by dsimp [u₂]; linarith [(hq0_mem_Icc t₂ ht₂).2]
    have hu_diff : u₂ - u₁ = (t₂ - t₁) / 25 := by
      dsimp [u₁, u₂]; rw [hq0_line t₁ ht₁, hq0_line t₂ ht₂]; ring
    set s₁ : ℝ := Real.sqrt u₁
    set s₂ : ℝ := Real.sqrt u₂
    have hs1_ge : (3 / 5 : ℝ) ≤ s₁ := (Real.le_sqrt' (by norm_num)).mpr (by norm_num; linarith)
    have hs2_ge : (3 / 5 : ℝ) ≤ s₂ := (Real.le_sqrt' (by norm_num)).mpr (by norm_num; linarith)
    have hs1_pos : 0 < s₁ := by linarith
    have hs2_pos : 0 < s₂ := by linarith
    have hid :
        (tauMap t₂ - tauMap t₁) * (25 * s₁ * s₂ * (s₂ + s₁)) =
          (t₂ - t₁) * (25 * s₁ * s₂ * (s₂ + s₁) - 1) := by
      change ((t₂ + 1 / s₂) - (t₁ + 1 / s₁)) * (25 * s₁ * s₂ * (s₂ + s₁)) =
        (t₂ - t₁) * (25 * s₁ * s₂ * (s₂ + s₁) - 1)
      calc
        ((t₂ + 1 / s₂) - (t₁ + 1 / s₁)) * (25 * s₁ * s₂ * (s₂ + s₁))
            = (t₂ - t₁) * (25 * s₁ * s₂ * (s₂ + s₁)) - 25 * (s₂ ^ 2 - s₁ ^ 2) := by
              field_simp [hs1_pos.ne', hs2_pos.ne']; ring
        _ = (t₂ - t₁) * (25 * s₁ * s₂ * (s₂ + s₁)) - 25 * (u₂ - u₁) := by
              rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
        _ = (t₂ - t₁) * (25 * s₁ * s₂ * (s₂ + s₁)) - 25 * ((t₂ - t₁) / 25) := by rw [hu_diff]
        _ = (t₂ - t₁) * (25 * s₁ * s₂ * (s₂ + s₁) - 1) := by ring
    have hden_pos : 0 < 25 * s₁ * s₂ * (s₂ + s₁) := by positivity
    have hfac_gt : (1 : ℝ) < 25 * s₁ * s₂ * (s₂ + s₁) := by
      have hs12 : (3 / 5 : ℝ) * (3 / 5) ≤ s₁ * s₂ :=
        mul_le_mul hs1_ge hs2_ge (by norm_num) (by positivity)
      have hprod : (54 / 5 : ℝ) ≤ 25 * s₁ * s₂ * (s₂ + s₁) := by
        rw [mul_assoc 25 s₁ s₂]
        calc (54 / 5 : ℝ) = 25 * ((3 / 5) * (3 / 5)) * (3 / 5 + 3 / 5) := by norm_num
          _ ≤ 25 * (s₁ * s₂) * (s₂ + s₁) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs12 (by norm_num)) (by linarith) (by norm_num)
              (by positivity)
      linarith
    have hprod_pos : 0 < (tauMap t₂ - tauMap t₁) * (25 * s₁ * s₂ * (s₂ + s₁)) := by
      rw [hid]; exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hfac_gt)
    by_contra! hle
    exact not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le) hprod_pos
  have htd_lt : t1d < t2d := by dsimp [t1d, t2d]; norm_num
  have ha_lt : t1a < t2a := htau_strictMono ⟨le_rfl, htd_lt.le⟩ ⟨htd_lt.le, le_rfl⟩ htd_lt
  have hchar_order : ∀ t ∈ Set.Icc t1d t2d, t1a ≤ tauMap t := fun t ht ↦
    htau_strictMono.monotoneOn ⟨le_rfl, htd_lt.le⟩ ht ht.1
  have htau_img : tauMap '' Set.Icc t1d t2d = Set.Icc t1a t2a := by
    refine Set.Subset.antisymm ?_ (intermediate_value_Icc htd_lt.le htau_cont)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨htau_strictMono.monotoneOn ⟨le_rfl, htd_lt.le⟩ ht ht.1,
      htau_strictMono.monotoneOn ht ⟨htd_lt.le, le_rfl⟩ ht.2⟩
  let sInv0 : ℝ → ℝ := Function.invFunOn tauMap (Set.Icc t1d t2d)
  let clamp : ℝ → ℝ := fun y ↦ max t1a (min t2a y)
  let q1 : ℝ → ℝ := fun y ↦ q0 (sInv0 (clamp y))
  let N1 : ℝ → ℝ := fun t ↦ ∫ u in t1a..t, q1 u
  have hsInv0_cont : ContinuousOn sInv0 (Set.Icc t1a t2a) :=
    htau_img ▸ continuousOn_invFunOn_of_compact_inj htau_cont htau_strictMono.injOn
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ y : ℝ, clamp y ∈ Set.Icc t1a t2a := fun y ↦
    ⟨le_max_left _ _, max_le ha_lt.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ y ∈ Set.Icc t1a t2a, clamp y = y := fun y hy ↦ by
    dsimp [clamp]
    rcases min_cases t2a y with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases max_cases t1a (min t2a y) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith [hy.1, hy.2]
  have hq1_cont_all : Continuous q1 :=
    hq0_cont_all.comp (hsInv0_cont.comp_continuous hclamp_cont hclamp_mem)
  have hsInv0_strictMono : StrictMonoOn sInv0 (Set.Icc t1a t2a) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
    have hm1 : sInv0 y₁ ∈ Set.Icc t1d t2d := Function.invFunOn_mem (htau_img.symm.subset hy₁)
    have hm2 : sInv0 y₂ ∈ Set.Icc t1d t2d := Function.invFunOn_mem (htau_img.symm.subset hy₂)
    have he1 : tauMap (sInv0 y₁) = y₁ := Function.invFunOn_eq (htau_img.symm.subset hy₁)
    have he2 : tauMap (sInv0 y₂) = y₂ := Function.invFunOn_eq (htau_img.symm.subset hy₂)
    by_contra! hle
    exact not_lt.mpr (htau_strictMono.monotoneOn hm2 hm1 hle) (by rw [he1, he2]; exact hlt)
  have hq1_strictAnti : StrictAntiOn q1 (Set.Icc t1a t2a) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
    have hm1 : sInv0 y₁ ∈ Set.Icc t1d t2d := Function.invFunOn_mem (htau_img.symm.subset hy₁)
    have hm2 : sInv0 y₂ ∈ Set.Icc t1d t2d := Function.invFunOn_mem (htau_img.symm.subset hy₂)
    dsimp [q1]; rw [hclamp_eq y₁ hy₁, hclamp_eq y₂ hy₂]
    exact hq0_strictAnti hm1 hm2 (hsInv0_strictMono hy₁ hy₂ hlt)
  have htransport : ∀ t ∈ Set.Icc t1d t2d, q1 (tauMap t) = q0 t := fun t ht ↦ by
    have hmem : tauMap t ∈ Set.Icc t1a t2a := htau_img ▸ Set.mem_image_of_mem tauMap ht
    dsimp [q1, sInv0]; rw [hclamp_eq (tauMap t) hmem, htau_strictMono.injOn.leftInvOn_invFunOn ht]
  have hN1_deriv : ∀ t ∈ Set.Icc t1a t2a, HasDerivAt N1 (q1 t) t := fun t _ ↦
    intervalIntegral.integral_hasDerivAt_right (hq1_cont_all.intervalIntegrable t1a t)
      (hq1_cont_all.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
      hq1_cont_all.continuousAt
  have hle_avg : (N1 t2a - N1 t1a) / (t2a - t1a) ≤ (N0 t2d - N0 t1d) / (t2d - t1d) :=
    lemma_3_4_part2_shock_free htd_lt hq0_strictAnti.antitoneOn hq0_conv
      hq0_cont_all.continuousOn hk'_mono hk'_conv ha_lt hchar_order hq1_strictAnti.antitoneOn
      hq1_cont_all.continuousOn htransport (fun t _ ↦ hN0_deriv t) hN1_deriv
  have hlt_avg : (N1 t2a - N1 t1a) / (t2a - t1a) < (N0 t2d - N0 t1d) / (t2d - t1d) := by
    have hmaps0 : Set.MapsTo (fun r : ℝ ↦ (t2d - t1d) * r + t1d) (Set.Icc 0 1) (Set.Icc t1d t2d) :=
      fun r hr ↦ ⟨by nlinarith [htd_lt.le, hr.1, hr.2], by nlinarith [htd_lt.le, hr.1, hr.2]⟩
    have hmaps1 : Set.MapsTo (fun r : ℝ ↦ (t2a - t1a) * r + t1a) (Set.Icc 0 1) (Set.Icc t1a t2a) :=
      fun r hr ↦ ⟨by nlinarith [ha_lt.le, hr.1, hr.2], by nlinarith [ha_lt.le, hr.1, hr.2]⟩
    have hcomp0 : ContinuousOn (fun r : ℝ ↦ q0 ((t2d - t1d) * r + t1d)) (Set.Icc 0 1) :=
      hq0_cont_all.continuousOn.comp
        ((continuous_const.mul continuous_id).add continuous_const).continuousOn hmaps0
    have hcomp1 : ContinuousOn (fun r : ℝ ↦ q1 ((t2a - t1a) * r + t1a)) (Set.Icc 0 1) :=
      hq1_cont_all.continuousOn.comp
        ((continuous_const.mul continuous_id).add continuous_const).continuousOn hmaps1
    have ht1a_val : t1a = 11 / 3 := by
      dsimp only [t1a, tauMap, k', t1d]
      rw [hq2, show (1 - 4 * (4 / 25 : ℝ)) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hsqrt21_lt : Real.sqrt (1 - 4 * q0 t2d) < 23 / 25 := by
      rw [hq14]; exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 23 / 25)).mpr (by norm_num)
    have ht2a_gt : 14 + 25 / 23 < t2a := by
      have hdiv := one_div_lt_one_div_of_lt
        (by rw [hq14]; exact Real.sqrt_pos.mpr (by norm_num)) hsqrt21_lt
      rw [show (1 : ℝ) / (23 / 25) = 25 / 23 by norm_num] at hdiv
      change 14 + 25 / 23 < t2d + 1 / Real.sqrt (1 - 4 * q0 t2d); dsimp only [t2d]; linarith
    have h8_mem : (8 : ℝ) ∈ Set.Icc t1d t2d := by dsimp [t1d, t2d]; norm_num
    have hq8 : q0 8 = 1 / 10 := by rw [hq0_line 8 h8_mem]; norm_num
    have hsqrt35_gt : 69 / 95 < Real.sqrt (1 - 4 * q0 8) := by
      rw [hq8]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have htau8_lt : tauMap 8 < (t1a + t2a) / 2 := by
      have hdiv := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 69 / 95) hsqrt35_gt
      rw [show (1 : ℝ) / (69 / 95) = 95 / 69 by norm_num] at hdiv
      change 8 + 1 / Real.sqrt (1 - 4 * q0 8) < (t1a + t2a) / 2; linarith
    have hstrict_mid : q1 ((t2a - t1a) * (1 / 2) + t1a) < q0 ((t2d - t1d) * (1 / 2) + t1d) := by
      rw [show (t2a - t1a) * (1 / 2) + t1a = (t1a + t2a) / 2 by ring,
        show (t2d - t1d) * (1 / 2) + t1d = 8 by dsimp [t1d, t2d]; ring, ← htransport 8 h8_mem]
      exact hq1_strictAnti (htau_img ▸ Set.mem_image_of_mem tauMap h8_mem)
        ⟨by linarith, by linarith⟩ htau8_lt
    rw [avg_flow_eq_unit_integral ha_lt hq1_cont_all.continuousOn hN1_deriv,
      avg_flow_eq_unit_integral htd_lt hq0_cont_all.continuousOn fun t _ ↦ hN0_deriv t]
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      hcomp1 hcomp0
      (fun _ hr ↦ shock_free_pointwise_le htd_lt hq0_strictAnti.antitoneOn hq0_conv
        hq0_cont_all.continuousOn hk'_mono hk'_conv ha_lt hchar_order hq1_strictAnti.antitoneOn
        htransport ⟨hr.1.le, hr.2⟩)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hstrict_mid⟩
  refine ⟨D, P, qp, t1d, t2d, q1, N1, k', greenshieldsAvgFlowDiagram_isAggressive,
    by dsimp [P, shockFreeWitnessParams]; norm_num,
    by dsimp [P, shockFreeWitnessParams]; norm_num, hqe_lt,
    by dsimp [D, qp, greenshieldsAvgFlowDiagram]; norm_num,
    by rw [greenshieldsAvgFlowDiagram_qMax]; dsimp [D, greenshieldsAvgFlowDiagram]; norm_num,
    ht1_lt, htd_lt, hq0_cont_all, hq0_strictAnti, hq0_conv, hk'_eq_phys, hk'_mono,
    hk'_conv, ha_lt, htau_strictMono, hq1_cont_all, hq1_strictAnti, htransport, hN0_deriv,
    hN1_deriv, hlt_avg, hle_avg⟩

/-! ### Refutation 5: Proportional Peak-Flow Scaling Identity -/

/-- Refutation of the proportional scaling identity (`Reliability_KinematicFlow.tex:1271-1286`):
whenever `0 ≤ q_b < q_p⁻ < q_p⁺`, on the initial ramp `t ∈ (0, (q_p⁻ - q_b)/a]` both demand
profiles equal `q_b + a t`, so their ratio is `1 ≠ q_p⁺ / q_p⁻`. -/
theorem refutation_proportional_scaling_eq_3_2_3 (P : TrapezoidalDemandParams)
    (qpMinus qpPlus t : ℝ) (hqp1 : P.qb < qpMinus) (hqp2 : qpMinus < qpPlus)
    (ht : t ∈ Set.Ioc 0 ((qpMinus - P.qb) / P.a)) :
    repairedTrapezoidalInflow P qpPlus t / repairedTrapezoidalInflow P qpMinus t ≠
      qpPlus / qpMinus := by
  have hnot0 : ¬ t ≤ 0 := not_le.mpr ht.1
  have hle_plus : t ≤ (qpPlus - P.qb) / P.a :=
    ht.2.trans ((div_le_div_iff_of_pos_right P.ha).mpr (by linarith))
  rw [repairedTrapezoidalInflow_apply, repairedTrapezoidalInflow_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot0,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot0,
    ite_eq_left_iff.mpr fun h ↦ absurd hle_plus h,
    ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
  have hflow_pos : 0 < P.qb + P.a * t := by nlinarith [P.hqb, P.ha, ht.1]
  have hqpMinus_pos : 0 < qpMinus := P.hqb.trans_lt hqp1
  rw [div_self hflow_pos.ne', ne_comm]
  exact ((one_lt_div hqpMinus_pos).mpr hqp2).ne'

end

end

end Papers.arxiv_2502_17359

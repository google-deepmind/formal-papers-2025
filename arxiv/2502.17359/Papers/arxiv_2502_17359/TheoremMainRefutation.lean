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
public import Papers.arxiv_2502_17359.ConcaveNewell
public import Papers.arxiv_2502_17359.RefutedClaims
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Formal Refutations of Theorem 1, Lemma 3.4(1), and Variational Lemma 2.2

This module provides direct, self-contained formal refutations under standard Lean axioms for
three additional claims in Alexander Hammerl, Ravi Seshadri, Thomas Kjær Rasmussen, and Otto
Anker Nielsen, *Travel Time Reliability in Stochastic Kinematic Wave Models* (`arXiv:2502.17359v2`,
`Reliability_KinematicFlow.tex`):

1. `newellVariationalCount_mono`: monotonicity in `t` of the Newell-Lax-Hopf variational cumulative
   count `newellVariationalCount N0 x` when `N0` is monotone and candidate sets are bounded below.
2. `refutation_theorem_1_main`: direct counterexample to Theorem 1
   (`Reliability_KinematicFlow.tex:244-247`) on the normalized Greenshields corridor
   `Q(k) = k(1 - k)` (`IsAggressiveDriving`), repaired continuous trapezoidal boundary inflow,
   and exact variational travel time `τ(t, q_p)`, exhibiting a non-degenerate two-point peak-flow
   distribution `{17/100, 6/25}` and departure times `0 < 2/5 < t_{pe} = 2 < 20` with equal
   expected travel times `𝔼[τ(2/5)] = 𝔼[τ(20)] = 5/4` yet strictly decreasing variance
   `0 = Var[τ(20)] < Var[τ(2/5)]` (as well as reversed crossing `τ(2/5, q₁) < τ(20, q₁)` and
   `τ(20, q₂) < τ(2/5, q₂)`).
3. `refutation_lemma_3_4_part1_avgflow`: direct counterexample to Lemma 3.4(1)
   (`Reliability_KinematicFlow.tex:373-376`) on a shock-free
   monotone ascending-plus-plateau trapezoidal inflow (`29/234 < 55/432`).
4. `refutation_lemma_2_2_shockpriority_variational`: variational latest-characteristic strengthening
   of `refutation_lemma_2_2_shockpriority` (Lemma 2.2,
   `Reliability_KinematicFlow.tex:161-164`), proving `newellVariationalCount N₀ 1 (3/2) = 1/24`
   while showing `s = 1/2` is the latest characteristic reaching `(1, 3/2)` with strictly larger
   candidate count `233/2880 > 1/24`.
-/

namespace Papers.arxiv_2502_17359

noncomputable section

public section

/-! ### Part 1: Monotonicity of Newell Variational Count -/

/-- Monotonicity in time `t` of the Newell-Lax-Hopf variational cumulative count
`newellVariationalCount N0 x` when the upstream boundary cumulative count `N0` is monotone and
candidate sets are bounded below. -/
theorem newellVariationalCount_mono {N0 : ℝ → ℝ} {x : ℝ}
    (hmono : Monotone N0)
    (hbdd : ∀ t, BddBelow { y : ℝ | ∃ s < t, y = newellCharCount N0 x t s }) :
    Monotone (newellVariationalCount N0 x) := by
  intro t₁ t₂ hle
  refine le_csInf ⟨newellCharCount N0 x t₂ (t₂ - 1), t₂ - 1, sub_one_lt t₂, rfl⟩ ?_
  rintro y ⟨s₂, hs₂, rfl⟩
  set s₁ : ℝ := s₂ - (t₂ - t₁)
  have hs₁_lt : s₁ < t₁ := by dsimp [s₁]; linarith
  have hs₁_le : s₁ ≤ s₂ := by dsimp [s₁]; linarith
  have hdiff : t₁ - s₁ = t₂ - s₂ := by dsimp [s₁]; ring
  have hle_inf : newellVariationalCount N0 x t₁ ≤ newellCharCount N0 x t₁ s₁ :=
    csInf_le (hbdd t₁) ⟨s₁, hs₁_lt, rfl⟩
  have hle_char : newellCharCount N0 x t₁ s₁ ≤ newellCharCount N0 x t₂ s₂ := by
    rw [newellCharCount_apply, newellCharCount_apply, hdiff]
    linarith [hmono hs₁_le]
  exact hle_inf.trans hle_char

/-! ### Part 2: Direct Formal Refutation of Theorem 1 -/

private lemma greenshieldsLegendreFlux_nonneg (w : ℝ) : 0 ≤ greenshieldsLegendreFlux w := by
  rw [greenshieldsLegendreFlux_apply]
  split_ifs <;> positivity

private lemma greenshieldsLegendreFlux_of_le_one {w : ℝ} (hw : w ≤ 1) :
    greenshieldsLegendreFlux w = (1 - w) ^ 2 / 4 := by
  rw [greenshieldsLegendreFlux_apply, ite_eq_left_iff.mpr fun h ↦ absurd hw h]

private lemma greenshieldsLegendreFlux_of_one_lt {w : ℝ} (hw : 1 < w) :
    greenshieldsLegendreFlux w = 0 := by
  rw [greenshieldsLegendreFlux_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hw)]

private lemma greenshieldsCharTerm_ge_linear {u : ℝ} (hu : 0 < u) :
    u / 4 - 1 / 2 ≤ u * greenshieldsLegendreFlux (1 / u) := by
  by_cases hw : 1 / u ≤ 1
  · rw [greenshieldsLegendreFlux_of_le_one hw]
    have hu_ne : u ≠ 0 := hu.ne'
    have hid : u * ((1 - 1 / u) ^ 2 / 4) - (u / 4 - 1 / 2) = 1 / (4 * u) := by
      rw [eq_div_iff (by positivity)]
      field_simp [hu_ne]
      ring
    have hpos : (0 : ℝ) ≤ 1 / (4 * u) := by positivity
    linarith
  · rw [greenshieldsLegendreFlux_of_one_lt (not_le.mp hw), mul_zero]
    have hu_lt : u < 1 := (one_lt_div hu).mp (not_le.mp hw)
    linarith

private def mainRefutationDiagram : FundamentalDiagramData where
  kj := 1
  q := TrafficNetwork.greenshieldsFlux 1 1
  hk := isConcaveDiagramFlux_of_isConcaveTrafficFlux
    (TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux zero_lt_one zero_lt_one)
  l := 1
  hl := zero_lt_one
  qbn := 49 / 200
  hqbn := by norm_num

private def mainRefutationParams : TrapezoidalDemandParams where
  qb := 1 / 25
  hqb := by norm_num
  qe := 4 / 25
  hqe := by norm_num
  tpe := 2
  htpe := by norm_num
  te := 2
  a := 1 / 2
  ha := by norm_num
  b := 1 / 2
  hb := by norm_num

private lemma mainRefutationDiagram_isAggressive : IsAggressiveDriving mainRefutationDiagram := by
  have hkcrit : mainRefutationDiagram.kCrit = 1 / 2 :=
    (mainRefutationDiagram.kCrit_eq_fluxMaximizer
      (TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux zero_lt_one zero_lt_one)).trans
      (TrafficNetwork.fluxMaximizer_greenshieldsFlux zero_lt_one zero_lt_one)
  have hspeed : Set.EqOn mainRefutationDiagram.avgSpeed (fun k : ℝ ↦ 1 - k)
      (Set.Ioo 0 mainRefutationDiagram.kCrit) := by
    intro k hk
    rw [FundamentalDiagramData.avgSpeed_def]
    change TrafficNetwork.greenshieldsFlux 1 1 k / k = 1 - k
    rw [TrafficNetwork.greenshieldsFlux_apply]
    field_simp [hk.1.ne']
  refine ⟨(contDiff_const.sub contDiff_id).contDiffOn.congr hspeed, fun k hk ↦ ?_⟩
  have heq : mainRefutationDiagram.avgSpeed =ᶠ[nhds k] fun x : ℝ ↦ 1 - x :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hk) hspeed
  rw [heq.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
  simp

private lemma mainRefutationDiagram_qMax : mainRefutationDiagram.qMax = 1 / 4 := by
  have hkcrit : mainRefutationDiagram.kCrit = 1 / 2 :=
    (mainRefutationDiagram.kCrit_eq_fluxMaximizer
      (TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux zero_lt_one zero_lt_one)).trans
      (TrafficNetwork.fluxMaximizer_greenshieldsFlux zero_lt_one zero_lt_one)
  rw [FundamentalDiagramData.qMax_def, hkcrit]
  change TrafficNetwork.greenshieldsFlux 1 1 (1 / 2) = 1 / 4
  rw [TrafficNetwork.greenshieldsFlux_apply]
  norm_num

private lemma monotoneOn_glue_Icc {f : ℝ → ℝ} {a b c : ℝ}
    (h1 : MonotoneOn f (Set.Icc a b)) (h2 : MonotoneOn f (Set.Icc b c)) :
    MonotoneOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_total y b with hyb | hby
  · exact h1 ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases le_total x b with hxb | hbx
    · exact (h1 ⟨hx.1, hxb⟩ ⟨hx.1.trans hxb, le_rfl⟩ hxb).trans
        (h2 ⟨le_rfl, hby.trans hy.2⟩ ⟨hby, hy.2⟩ hby)
    · exact h2 ⟨hbx, hx.2⟩ ⟨hby, hy.2⟩ hxy

private lemma repairedCumInflow_mono {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb : P.qb ≤ qp) (hqe : P.qe ≤ qp) (hbp : (qp - P.qb) / P.a ≤ P.tpe) :
    Monotone (repairedCumInflow P qp) := by
  set t1 : ℝ := (qp - P.qb) / P.a
  set t2 : ℝ := P.tpe + (qp - P.qe) / P.b
  have ht1_nn : 0 ≤ t1 := div_nonneg (sub_nonneg.mpr hqb) P.ha.le
  have ht2_ge : P.tpe ≤ t2 := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hqe) P.hb.le)
  have hqp_nn : 0 ≤ qp := P.hqb.trans hqb
  set c1 : ℝ := P.qb * t1 + P.a * t1 ^ 2 / 2
  set c2 : ℝ := c1 + qp * (P.tpe - t1)
  set c3 : ℝ := c2 + qp * (t2 - P.tpe) - P.b * (t2 - P.tpe) ^ 2 / 2
  have hb1 : repairedCumInflow P qp 0 = 0 := by
    rw [repairedCumInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, mul_zero]
  have hb2 : repairedCumInflow P qp t1 = c1 := by
    rw [repairedCumInflow_apply]
    by_cases h1 : t1 ≤ 0
    · have ht0 : t1 = 0 := le_antisymm h1 ht1_nn
      dsimp only [c1]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ht0]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  have hb3 : repairedCumInflow P qp P.tpe = c2 := by
    rw [repairedCumInflow_apply]
    by_cases h1 : P.tpe ≤ 0
    · have htpe0 : P.tpe = 0 := le_antisymm h1 (ht1_nn.trans hbp)
      have ht10 : t1 = 0 := le_antisymm (hbp.trans h1) ht1_nn
      dsimp only [c2, c1]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, htpe0, ht10]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      by_cases h2 : P.tpe ≤ t1
      · have ht1_eq : t1 = P.tpe := le_antisymm hbp h2
        dsimp only [c2, c1]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, ht1_eq]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  have hb4 : repairedCumInflow P qp t2 = c3 := by
    rw [repairedCumInflow_apply]
    by_cases h1 : t2 ≤ 0
    · have ht20 : t2 = 0 := le_antisymm h1 ((ht1_nn.trans hbp).trans ht2_ge)
      have htpe0 : P.tpe = 0 := le_antisymm (ht2_ge.trans h1) (ht1_nn.trans hbp)
      have ht10 : t1 = 0 := le_antisymm ((hbp.trans ht2_ge).trans h1) ht1_nn
      dsimp only [c3, c2, c1]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ht20, htpe0, ht10]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      by_cases h2 : t2 ≤ t1
      · have ht1_eq : t1 = t2 := le_antisymm (hbp.trans ht2_ge) h2
        have htpe_eq : P.tpe = t2 := le_antisymm ht2_ge (h2.trans hbp)
        dsimp only [c3, c2, c1]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, ht1_eq, htpe_eq]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        by_cases h3 : t2 ≤ P.tpe
        · have htpe_eq : P.tpe = t2 := le_antisymm ht2_ge h3
          dsimp only [c3, c2, c1]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h3 h, htpe_eq]; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3,
            ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  have hm0 : MonotoneOn (repairedCumInflow P qp) (Set.Iic 0) := fun x hx y hy hxy ↦ by
    rw [repairedCumInflow_apply, repairedCumInflow_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hx) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hy) h]
    exact mul_le_mul_of_nonneg_left hxy P.hqb
  have hm1 : MonotoneOn (repairedCumInflow P qp) (Set.Icc 0 t1) := fun x hx y hy hxy ↦ by
    have hv : ∀ z ∈ Set.Icc 0 t1, repairedCumInflow P qp z = P.qb * z + P.a * z ^ 2 / 2 := by
      intro z hz
      rcases hz.1.eq_or_lt with rfl | hpos
      · rw [hb1]; ring
      · rw [repairedCumInflow_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos),
          ite_eq_left_iff.mpr fun h ↦ absurd hz.2 h]
    rw [hv x hx, hv y hy]
    have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith [hx.1, hy.1]
    nlinarith [P.hqb, P.ha]
  have hm2 : MonotoneOn (repairedCumInflow P qp) (Set.Icc t1 P.tpe) := fun x hx y hy hxy ↦ by
    have hv : ∀ z ∈ Set.Icc t1 P.tpe, repairedCumInflow P qp z = c1 + qp * (z - t1) := by
      intro z hz
      rcases hz.1.eq_or_lt with rfl | hgt
      · rw [hb2]; ring
      · rw [repairedCumInflow_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (ht1_nn.trans_lt hgt)),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt),
          ite_eq_left_iff.mpr fun h ↦ absurd hz.2 h]
    rw [hv x hx, hv y hy]
    nlinarith
  have hm3 : MonotoneOn (repairedCumInflow P qp) (Set.Icc P.tpe t2) := fun x hx y hy hxy ↦ by
    have hv : ∀ z ∈ Set.Icc P.tpe t2,
        repairedCumInflow P qp z = c2 + qp * (z - P.tpe) - P.b * (z - P.tpe) ^ 2 / 2 := by
      intro z hz
      rcases hz.1.eq_or_lt with rfl | hgt
      · rw [hb3]; ring
      · rw [repairedCumInflow_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ((ht1_nn.trans hbp).trans_lt hgt)),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hbp.trans_lt hgt)),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt),
          ite_eq_left_iff.mpr fun h ↦ absurd hz.2 h]
    rw [hv x hx, hv y hy]
    have hbx : P.b * (x - P.tpe) ≤ qp - P.qe := (le_div_iff₀' P.hb).mp (by linarith [hx.2])
    have hby : P.b * (y - P.tpe) ≤ qp - P.qe := (le_div_iff₀' P.hb).mp (by linarith [hy.2])
    have hid :
        (c2 + qp * (y - P.tpe) - P.b * (y - P.tpe) ^ 2 / 2) -
          (c2 + qp * (x - P.tpe) - P.b * (x - P.tpe) ^ 2 / 2) =
          (y - x) * (2 * qp - P.b * (x - P.tpe) - P.b * (y - P.tpe)) / 2 := by ring
    have hnn : 0 ≤ (y - x) * (2 * qp - P.b * (x - P.tpe) - P.b * (y - P.tpe)) / 2 :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (by linarith [P.hqe])) two_pos.le
    linarith
  have hm4 : MonotoneOn (repairedCumInflow P qp) (Set.Ici t2) := fun x hx y hy hxy ↦ by
    have hv : ∀ z ∈ Set.Ici t2, repairedCumInflow P qp z = c3 + P.qe * (z - t2) := by
      intro z hz
      rcases hz.eq_or_lt with rfl | hgt
      · rw [hb4]; ring
      · rw [repairedCumInflow_apply,
          ite_eq_right_iff.mpr fun h ↦
            absurd h (not_le.mpr (((ht1_nn.trans hbp).trans ht2_ge).trans_lt hgt)),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ((hbp.trans ht2_ge).trans_lt hgt)),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (ht2_ge.trans_lt hgt)),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    rw [hv x hx, hv y hy]
    nlinarith [P.hqe]
  have hm0t2 : MonotoneOn (repairedCumInflow P qp) (Set.Icc 0 t2) :=
    monotoneOn_glue_Icc (monotoneOn_glue_Icc hm1 hm2) hm3
  have ht2_nn : 0 ≤ t2 := (ht1_nn.trans hbp).trans ht2_ge
  intro x y hxy
  rcases le_total y 0 with hy0 | h0y
  · exact hm0 (hxy.trans hy0) hy0 hxy
  · rcases le_total x 0 with hx0 | h0x
    · have hx_le_0 : repairedCumInflow P qp x ≤ repairedCumInflow P qp 0 := hm0 hx0 le_rfl hx0
      rcases le_total y t2 with hyt2 | ht2y
      · exact hx_le_0.trans (hm0t2 ⟨le_rfl, ht2_nn⟩ ⟨h0y, hyt2⟩ h0y)
      · exact hx_le_0.trans ((hm0t2 ⟨le_rfl, ht2_nn⟩ ⟨ht2_nn, le_rfl⟩ ht2_nn).trans
          (hm4 le_rfl ht2y ht2y))
    · rcases le_total y t2 with hyt2 | ht2y
      · exact hm0t2 ⟨h0x, hxy.trans hyt2⟩ ⟨h0y, hyt2⟩ hxy
      · rcases le_total x t2 with hxt2 | ht2x
        · exact (hm0t2 ⟨h0x, hxt2⟩ ⟨ht2_nn, le_rfl⟩ hxt2).trans (hm4 le_rfl ht2y ht2y)
        · exact hm4 ht2x ht2y hxy

private lemma repairedCumInflow_bddBelow {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb_le : P.qb ≤ 1 / 4) (hqb : P.qb ≤ qp) (hqe : P.qe ≤ qp)
    (hbp : (qp - P.qb) / P.a ≤ P.tpe) (t : ℝ) :
    BddBelow { y : ℝ | ∃ s < t, y = newellCharCount (repairedCumInflow P qp) 1 t s } := by
  refine ⟨min 0 (min (t / 4 - 1 / 2) (P.qb * (t - 1))), ?_⟩
  rintro y ⟨s, hs, rfl⟩
  rw [newellCharCount_apply]
  have hmono := repairedCumInflow_mono hqb hqe hbp
  have h0 : repairedCumInflow P qp 0 = 0 := by
    rw [repairedCumInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, mul_zero]
  rcases le_total 0 s with hs_nn | hs_np
  · have hN_nn : 0 ≤ repairedCumInflow P qp s := h0 ▸ hmono hs_nn
    have hR_nn : 0 ≤ (t - s) * greenshieldsLegendreFlux (1 / (t - s)) :=
      mul_nonneg (sub_pos.mpr hs).le (greenshieldsLegendreFlux_nonneg _)
    exact (min_le_left _ _).trans (by linarith)
  · have hN_eq : repairedCumInflow P qp s = P.qb * s := by
      rw [repairedCumInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs_np h]
    rw [hN_eq]
    have hu_pos : 0 < t - s := sub_pos.mpr hs
    by_cases hw : 1 / (t - s) ≤ 1
    · have hquad := greenshieldsCharTerm_ge_linear hu_pos
      have hterm : 0 ≤ (P.qb - 1 / 4) * s := mul_nonneg_of_nonpos_of_nonpos (by linarith) hs_np
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)
    · rw [greenshieldsLegendreFlux_of_one_lt (not_le.mp hw), mul_zero, add_zero]
      have hu_lt : t - s < 1 := (one_lt_div hu_pos).mp (not_le.mp hw)
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_left (by linarith) P.hqb)

private lemma q1_char_ge_at_t1 (s : ℝ) (hs : s < 41 / 25) :
    (513 / 10000 : ℝ) ≤
      newellCharCount (repairedCumInflow mainRefutationParams (17 / 100)) 1 (41 / 25) s := by
  have hu_pos : 0 < 41 / 25 - s := sub_pos.mpr hs
  have hbp1 : (17 / 100 - mainRefutationParams.qb) / mainRefutationParams.a = 13 / 50 := by
    dsimp [mainRefutationParams]; norm_num
  rw [newellCharCount_apply]
  by_cases hs0 : s ≤ 0
  · have hN : repairedCumInflow mainRefutationParams (17 / 100) s = (1 / 25) * s := by
      rw [repairedCumInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs0 h]
      dsimp [mainRefutationParams]
    rw [hN, greenshieldsLegendreFlux_of_le_one ((div_le_one hu_pos).mpr (by linarith))]
    set u : ℝ := 41 / 25 - s
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have hdiff : (1 / 25 : ℝ) * s + u * ((1 - 1 / u) ^ 2 / 4) - 513 / 10000 =
        (210000 * s ^ 2 - 203100 * s + 18268) / (40000 * (41 - 25 * s)) := by
      rw [eq_div_iff (by linarith)]; field_simp [hu_ne]; dsimp [u]; ring
    have hnum : 0 ≤ 210000 * s ^ 2 - 203100 * s + 18268 := by nlinarith
    have hden : (0 : ℝ) < 40000 * (41 - 25 * s) := by linarith
    linarith [div_nonneg hnum hden.le]
  · push Not at hs0
    by_cases hs13 : s ≤ 13 / 50
    · have hN : repairedCumInflow mainRefutationParams (17 / 100) s =
          (1 / 25) * s + (1 / 4) * s ^ 2 := by
        rw [repairedCumInflow_apply, hbp1,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs0),
          ite_eq_left_iff.mpr fun h ↦ absurd hs13 h]
        dsimp [mainRefutationParams]; ring
      rw [hN, greenshieldsLegendreFlux_of_le_one ((div_le_one hu_pos).mpr (by linarith))]
      set u : ℝ := 41 / 25 - s
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have hdiff : (1 / 25 : ℝ) * s + (1 / 4) * s ^ 2 + u * ((1 - 1 / u) ^ 2 / 4) - 513 / 10000 =
          ((s - 9 / 50) ^ 2 * (20000 - 250000 * (s - 9 / 50)) +
            465000 * (s - 9 / 50 - 7 / 1550) ^ 2 + 10246 / 31) /
            (40000 * (41 - 25 * s)) := by
        rw [eq_div_iff (by linarith)]; field_simp [hu_ne]; dsimp [u]; ring
      have hcubic : 0 ≤ (s - 9 / 50) ^ 2 * (20000 - 250000 * (s - 9 / 50)) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      have hsq : 0 ≤ 465000 * (s - 9 / 50 - 7 / 1550) ^ 2 := by positivity
      have hden : (0 : ℝ) < 40000 * (41 - 25 * s) := by linarith
      linarith [div_nonneg (by linarith : (0 : ℝ) ≤
        (s - 9 / 50) ^ 2 * (20000 - 250000 * (s - 9 / 50)) +
          465000 * (s - 9 / 50 - 7 / 1550) ^ 2 + 10246 / 31) hden.le]
    · push Not at hs13
      have hs2 : s ≤ 2 := by linarith
      have htpe_eq : mainRefutationParams.tpe = 2 := rfl
      have hN : repairedCumInflow mainRefutationParams (17 / 100) s =
          273 / 10000 + (17 / 100) * (s - 13 / 50) := by
        rw [repairedCumInflow_apply, hbp1, htpe_eq,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs0),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs13),
          ite_eq_left_iff.mpr fun h ↦ absurd hs2 h]
        dsimp [mainRefutationParams]; ring
      rw [hN]
      by_cases hs16 : s ≤ 16 / 25
      · rw [greenshieldsLegendreFlux_of_le_one ((div_le_one hu_pos).mpr (by linarith))]
        set u : ℝ := 41 / 25 - s
        have hu_ne : u ≠ 0 := hu_pos.ne'
        have hdiff : (273 / 10000 : ℝ) + (17 / 100) * (s - 13 / 50) +
            u * ((1 - 1 / u) ^ 2 / 4) - 513 / 10000 =
            (800 * (s - 13 / 50) ^ 2 + 686 * (s - 13 / 50) + 149 / 5) /
              (400 * (41 - 25 * s)) := by
          rw [eq_div_iff (by linarith)]; field_simp [hu_ne]; dsimp [u]; ring
        have hnum : 0 ≤ 800 * (s - 13 / 50) ^ 2 + 686 * (s - 13 / 50) + 149 / 5 := by
          nlinarith [sq_nonneg (s - 13 / 50)]
        have hden : (0 : ℝ) < 400 * (41 - 25 * s) := by linarith
        linarith [div_nonneg hnum hden.le]
      · rw [greenshieldsLegendreFlux_of_one_lt ((one_lt_div hu_pos).mpr (by linarith)),
          mul_zero, add_zero]
        linarith

private lemma tau_t1_q1_lt :
    vehicleTravelTime (repairedCumInflow mainRefutationParams (17 / 100))
      (newellVariationalCount (repairedCumInflow mainRefutationParams (17 / 100)) 1)
        (2 / 5) < 5 / 4 := by
  have hN_t1 : repairedCumInflow mainRefutationParams (17 / 100) (2 / 5) = 511 / 10000 := by
    rw [repairedCumInflow_apply]; dsimp [mainRefutationParams]; split_ifs <;> norm_num at *
  have hmem : 62 / 50 ∈ { T : ℝ | 0 ≤ T ∧
      repairedCumInflow mainRefutationParams (17 / 100) (2 / 5) <
        newellVariationalCount (repairedCumInflow mainRefutationParams (17 / 100)) 1 (2 / 5 +
          T) } := by
    refine ⟨by norm_num, ?_⟩
    have hsum : (2 / 5 + 62 / 50 : ℝ) = 41 / 25 := by norm_num
    rw [hsum, hN_t1]
    have hle : (513 / 10000 : ℝ) ≤
        newellVariationalCount (repairedCumInflow mainRefutationParams (17 / 100)) 1 (41 / 25) :=
      le_csInf ⟨newellCharCount (repairedCumInflow mainRefutationParams (17 / 100)) 1 (41 / 25) 0,
          0, by norm_num, rfl⟩
        fun y ⟨s, hs, hy⟩ ↦ hy ▸ q1_char_ge_at_t1 s hs
    linarith
  have hbdd : BddBelow { T : ℝ | 0 ≤ T ∧
      repairedCumInflow mainRefutationParams (17 / 100) (2 / 5) <
        newellVariationalCount (repairedCumInflow mainRefutationParams (17 / 100)) 1
          (2 / 5 + T) } :=
    ⟨0, fun _ h ↦ h.1⟩
  exact (csInf_le hbdd hmem).trans_lt (by norm_num)

private lemma tau_t1_q2_gt :
    (5 / 4 : ℝ) < vehicleTravelTime (repairedCumInflow mainRefutationParams (6 / 25))
      (newellVariationalCount (repairedCumInflow mainRefutationParams (6 / 25)) 1) (2 / 5) := by
  have hN2_t1 : repairedCumInflow mainRefutationParams (6 / 25) (2 / 5) = 7 / 125 := by
    rw [repairedCumInflow_apply]; dsimp [mainRefutationParams]; split_ifs <;> norm_num at *
  have hmono_N2 : Monotone (repairedCumInflow mainRefutationParams (6 / 25)) := by
    refine repairedCumInflow_mono ?_ ?_ ?_ <;> dsimp [mainRefutationParams] <;> norm_num
  have hbdd_N2 : ∀ t, BddBelow
      { y : ℝ | ∃ s < t, y =
        newellCharCount (repairedCumInflow mainRefutationParams (6 / 25)) 1 t s } := by
    refine repairedCumInflow_bddBelow ?_ ?_ ?_ ?_ <;> dsimp [mainRefutationParams] <;> norm_num
  have hne : { T : ℝ | 0 ≤ T ∧
      repairedCumInflow mainRefutationParams (6 / 25) (2 / 5) <
        newellVariationalCount (repairedCumInflow mainRefutationParams (6 / 25)) 1 (2 / 5 +
          T) }.Nonempty := by
    refine ⟨10, by norm_num, ?_⟩
    have hsum : (2 / 5 + 10 : ℝ) = 52 / 5 := by norm_num
    rw [hsum, hN2_t1]
    have hle : (11 / 25 : ℝ) ≤
        newellVariationalCount (repairedCumInflow mainRefutationParams (6 / 25)) 1 (52 / 5) := by
      refine le_csInf
        ⟨newellCharCount (repairedCumInflow mainRefutationParams (6 / 25)) 1 (52 / 5) 0,
          0, by norm_num, rfl⟩ ?_
      rintro y ⟨s, hs, rfl⟩
      rw [newellCharCount_apply]
      by_cases hs2 : 2 ≤ s
      · have hN2_2 : repairedCumInflow mainRefutationParams (6 / 25) 2 = 11 / 25 := by
          rw [repairedCumInflow_apply]; dsimp [mainRefutationParams]; split_ifs <;> norm_num at *
        have hN_ge : (11 / 25 : ℝ) ≤ repairedCumInflow mainRefutationParams (6 / 25) s :=
          hN2_2 ▸ hmono_N2 hs2
        have hR_nn : 0 ≤ (52 / 5 - s) * greenshieldsLegendreFlux (1 / (52 / 5 - s)) :=
          mul_nonneg (sub_pos.mpr hs).le (greenshieldsLegendreFlux_nonneg _)
        linarith
      · have hquad := greenshieldsCharTerm_ge_linear (sub_pos.mpr hs)
        by_cases hs0 : 0 ≤ s
        · have h0 : repairedCumInflow mainRefutationParams (6 / 25) 0 = 0 := by
            rw [repairedCumInflow_apply]; dsimp [mainRefutationParams]; split_ifs <;> norm_num at *
          have hN_nn : 0 ≤ repairedCumInflow mainRefutationParams (6 / 25) s := h0 ▸ hmono_N2 hs0
          linarith
        · have hN_eq : repairedCumInflow mainRefutationParams (6 / 25) s = (1 / 25) * s := by
            rw [repairedCumInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd (le_of_not_ge hs0) h]
            dsimp [mainRefutationParams]
          linarith
    linarith
  have hwit :
      newellCharCount (repairedCumInflow mainRefutationParams (6 / 25)) 1 (83 / 50) (1 / 5) =
        3959 / 73000 := by
    have hN_15 : repairedCumInflow mainRefutationParams (6 / 25) (1 / 5) = 9 / 500 := by
      rw [repairedCumInflow_apply]; dsimp [mainRefutationParams]; split_ifs <;> norm_num at *
    rw [newellCharCount_apply, hN_15, greenshieldsLegendreFlux_of_le_one (by norm_num)]
    norm_num
  have hle_tau :
      (63 / 50 : ℝ) ≤ vehicleTravelTime (repairedCumInflow mainRefutationParams (6 / 25))
        (newellVariationalCount (repairedCumInflow mainRefutationParams (6 / 25)) 1) (2 / 5) := by
    refine le_csInf hne ?_
    rintro T ⟨_, hlt⟩
    by_contra! hT
    have h1 := newellVariationalCount_mono hmono_N2 hbdd_N2 (by linarith : 2 / 5 + T ≤ 83 / 50)
    have h2 :
        newellVariationalCount (repairedCumInflow mainRefutationParams (6 / 25)) 1 (83 / 50) ≤
          newellCharCount (repairedCumInflow mainRefutationParams (6 / 25)) 1 (83 / 50) (1 / 5) :=
      csInf_le (hbdd_N2 (83 / 50)) ⟨1 / 5, by norm_num, rfl⟩
    rw [hwit] at h2
    rw [hN2_t1] at hlt
    linarith
  linarith

private lemma tail_varCount_eq {qp : ℝ} (hqe : (4 / 25 : ℝ) ≤ qp) (hqp : qp ≤ 6 / 25)
    (hN20 : repairedCumInflow mainRefutationParams qp 20 ≤ 79 / 20)
    {T : ℝ} (hT : 0 ≤ T) :
    newellVariationalCount (repairedCumInflow mainRefutationParams qp) 1 (20 + T) =
      repairedCumInflow mainRefutationParams qp 20 + (4 / 25) * (T - 5 / 4) := by
  have hbp1_le : (qp - mainRefutationParams.qb) / mainRefutationParams.a ≤
      mainRefutationParams.tpe := by dsimp [mainRefutationParams]; linarith
  have hmono : Monotone (repairedCumInflow mainRefutationParams qp) :=
    repairedCumInflow_mono (by dsimp [mainRefutationParams]; linarith)
      (by dsimp [mainRefutationParams]; linarith) hbp1_le
  have hbdd : BddBelow
      { y : ℝ | ∃ s < 20 + T,
        y = newellCharCount (repairedCumInflow mainRefutationParams qp) 1 (20 + T) s } :=
    repairedCumInflow_bddBelow (by dsimp [mainRefutationParams]; norm_num)
      (by dsimp [mainRefutationParams]; linarith) (by dsimp [mainRefutationParams]; linarith)
      hbp1_le (20 + T)
  have htail_eq : ∀ s ≥ (3 : ℝ),
      repairedCumInflow mainRefutationParams qp s =
        repairedCumInflow mainRefutationParams qp 20 + (4 / 25) * (s - 20) := by
    intro s hs
    have hbp1_eq : (qp - mainRefutationParams.qb) / mainRefutationParams.a = 2 * qp - 2 / 25 := by
      dsimp [mainRefutationParams]; ring
    have hbp2_eq :
        mainRefutationParams.tpe + (qp - mainRefutationParams.qe) / mainRefutationParams.b =
          2 + 2 * qp - 8 / 25 := by
      dsimp [mainRefutationParams]; ring
    have htpe_eq : mainRefutationParams.tpe = 2 := rfl
    have h1 : ¬ s ≤ 0 := by linarith
    have h2 : ¬ s ≤ 2 * qp - 2 / 25 := by linarith
    have h3 : ¬ s ≤ 2 := by linarith
    have h4 : ¬ s ≤ 2 + 2 * qp - 8 / 25 := by linarith
    have h20_1 : ¬ (20 : ℝ) ≤ 0 := by norm_num
    have h20_2 : ¬ (20 : ℝ) ≤ 2 * qp - 2 / 25 := by linarith
    have h20_3 : ¬ (20 : ℝ) ≤ 2 := by norm_num
    have h20_4 : ¬ (20 : ℝ) ≤ 2 + 2 * qp - 8 / 25 := by linarith
    rw [repairedCumInflow_apply, repairedCumInflow_apply, hbp1_eq, hbp2_eq, htpe_eq,
      ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
      ite_eq_right_iff.mpr fun h ↦ absurd h h3, ite_eq_right_iff.mpr fun h ↦ absurd h h4,
      ite_eq_right_iff.mpr fun h ↦ absurd h h20_1, ite_eq_right_iff.mpr fun h ↦ absurd h h20_2,
      ite_eq_right_iff.mpr fun h ↦ absurd h h20_3, ite_eq_right_iff.mpr fun h ↦ absurd h h20_4]
    dsimp [mainRefutationParams]; ring
  set sStar : ℝ := 20 + T - 5 / 3
  have hsStar_lt : sStar < 20 + T := by dsimp [sStar]; linarith
  have hchar_star :
      newellCharCount (repairedCumInflow mainRefutationParams qp) 1 (20 + T) sStar =
        repairedCumInflow mainRefutationParams qp 20 + (4 / 25) * (T - 5 / 4) := by
    have hu : 20 + T - sStar = 5 / 3 := by dsimp [sStar]; ring
    rw [newellCharCount_apply, hu, greenshieldsLegendreFlux_of_le_one (by norm_num),
      htail_eq sStar (by dsimp [sStar]; linarith)]
    dsimp [sStar]; ring
  refine le_antisymm (hchar_star ▸ csInf_le hbdd ⟨sStar, hsStar_lt, rfl⟩) ?_
  refine le_csInf ⟨newellCharCount (repairedCumInflow mainRefutationParams qp) 1 (20 + T) sStar,
    sStar, hsStar_lt, rfl⟩ ?_
  rintro y ⟨s, hs, rfl⟩
  rw [newellCharCount_apply]
  set u : ℝ := 20 + T - s
  have hu_pos : 0 < u := sub_pos.mpr hs
  by_cases hs3 : 3 ≤ s
  · rw [htail_eq s hs3, (by dsimp [u]; ring : s - 20 = T - u)]
    by_cases hw : 1 / u ≤ 1
    · rw [greenshieldsLegendreFlux_of_le_one hw]
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have hid : (4 / 25 : ℝ) * (T - u) + u * ((1 - 1 / u) ^ 2 / 4) - (4 / 25) * (T - 5 / 4) =
          (3 * u - 5) ^ 2 / (100 * u) := by
        rw [eq_div_iff (by positivity)]; field_simp [hu_ne]; ring
      have hsq : 0 ≤ (3 * u - 5) ^ 2 / (100 * u) := by positivity
      linarith
    · rw [greenshieldsLegendreFlux_of_one_lt (not_le.mp hw), mul_zero, add_zero]
      have hu_lt : u < 1 := (one_lt_div hu_pos).mp (not_le.mp hw)
      linarith
  · push Not at hs3
    have hquad := greenshieldsCharTerm_ge_linear hu_pos
    have hu_eq : u = 20 + T - s := rfl
    by_cases hs0 : 0 ≤ s
    · have h0 : repairedCumInflow mainRefutationParams qp 0 = 0 := by
        rw [repairedCumInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, mul_zero]
      have hN_nn : 0 ≤ repairedCumInflow mainRefutationParams qp s := h0 ▸ hmono hs0
      linarith
    · have hN_eq : repairedCumInflow mainRefutationParams qp s = (1 / 25) * s := by
        rw [repairedCumInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd (le_of_not_ge hs0) h]
        dsimp [mainRefutationParams]
      linarith

private lemma tau_t2_eq {qp : ℝ} (hqe : (4 / 25 : ℝ) ≤ qp) (hqp : qp ≤ 6 / 25)
    (hN20 : repairedCumInflow mainRefutationParams qp 20 ≤ 79 / 20) :
    vehicleTravelTime (repairedCumInflow mainRefutationParams qp)
      (newellVariationalCount (repairedCumInflow mainRefutationParams qp) 1) 20 = 5 / 4 := by
  have hset : { T : ℝ | 0 ≤ T ∧
      repairedCumInflow mainRefutationParams qp 20 <
        newellVariationalCount (repairedCumInflow mainRefutationParams qp) 1 (20 + T) } =
      Set.Ioi (5 / 4) := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    refine ⟨fun ⟨hT, hlt⟩ ↦ ?_, fun hT ↦ ⟨by linarith, ?_⟩⟩
    · rw [tail_varCount_eq hqe hqp hN20 hT] at hlt; linarith
    · rw [tail_varCount_eq hqe hqp hN20 (by linarith)]; linarith
  rw [vehicleTravelTime_apply, hset, csInf_Ioi]

private lemma concaveLegendreFlux_greenshields_eq {w : ℝ} (hw0 : 0 ≤ w) :
    concaveLegendreFlux (TrafficNetwork.greenshieldsFlux 1 1) 1 w =
      greenshieldsLegendreFlux w := by
  rw [concaveLegendreFlux_apply, greenshieldsLegendreFlux_apply]
  by_cases hw : w ≤ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, 0, ⟨le_rfl, zero_le_one⟩, by
        simp [TrafficNetwork.greenshieldsFlux_apply]⟩ ?_
      rintro y ⟨k, hk, rfl⟩
      simp only [TrafficNetwork.greenshieldsFlux_apply, one_mul, div_one]
      nlinarith [sq_nonneg (k - (1 - w) / 2)]
    · refine le_csSup ?_ ⟨(1 - w) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      · refine ⟨(1 - w) ^ 2 / 4, ?_⟩
        rintro y ⟨k, _, rfl⟩
        simp only [TrafficNetwork.greenshieldsFlux_apply, one_mul, div_one]
        nlinarith [sq_nonneg (k - (1 - w) / 2)]
      · simp only [TrafficNetwork.greenshieldsFlux_apply, one_mul, div_one]
        ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
    have hw1 : 1 < w := not_le.mp hw
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, 0, ⟨le_rfl, zero_le_one⟩, by
        simp [TrafficNetwork.greenshieldsFlux_apply]⟩ ?_
      rintro y ⟨k, hk, rfl⟩
      simp only [TrafficNetwork.greenshieldsFlux_apply, one_mul, div_one]
      nlinarith [hk.1, hk.2]
    · refine le_csSup ?_ ⟨0, ⟨le_rfl, zero_le_one⟩, by
        simp [TrafficNetwork.greenshieldsFlux_apply]⟩
      refine ⟨0, ?_⟩
      rintro y ⟨k, hk, rfl⟩
      simp only [TrafficNetwork.greenshieldsFlux_apply, one_mul, div_one]
      nlinarith [hk.1, hk.2]

private lemma concaveNewellVariationalCount_greenshields_eq {N0 : ℝ → ℝ} {x t : ℝ} (hx : 0 < x) :
    concaveNewellVariationalCount (TrafficNetwork.greenshieldsFlux 1 1) 1 N0 x t =
      newellVariationalCount N0 x t := by
  rw [concaveNewellVariationalCount_apply, newellVariationalCount_apply]
  congr 1
  ext y
  constructor <;> rintro ⟨s, hs, rfl⟩
  · refine ⟨s, hs, ?_⟩
    rw [concaveNewellCharCount_apply, newellCharCount_apply,
      concaveLegendreFlux_greenshields_eq (div_pos hx (sub_pos.mpr hs)).le]
  · refine ⟨s, hs, ?_⟩
    rw [concaveNewellCharCount_apply, newellCharCount_apply,
      concaveLegendreFlux_greenshields_eq (div_pos hx (sub_pos.mpr hs)).le]

private lemma tau_ge_one_of_mono {N0 : ℝ → ℝ}
    (hmono : Monotone N0)
    (hbdd : ∀ t, BddBelow { y : ℝ | ∃ s < t, y = newellCharCount N0 1 t s })
    (t : ℝ)
    (hne : { T : ℝ | 0 ≤ T ∧ N0 t < newellVariationalCount N0 1 (t + T) }.Nonempty) :
    1 ≤ vehicleTravelTime N0 (newellVariationalCount N0 1) t := by
  rw [vehicleTravelTime_apply]
  refine le_csInf hne ?_
  rintro T ⟨_, hlt⟩
  by_contra! hT
  have hs : t + T - 1 < t + T := by linarith
  have hle_inf : newellVariationalCount N0 1 (t + T) ≤
      newellCharCount N0 1 (t + T) (t + T - 1) :=
    csInf_le (hbdd (t + T)) ⟨t + T - 1, hs, rfl⟩
  have hchar : newellCharCount N0 1 (t + T) (t + T - 1) = N0 (t + T - 1) := by
    rw [newellCharCount_apply]
    have h1 : t + T - (t + T - 1) = 1 := by ring
    rw [h1, div_one, greenshieldsLegendreFlux_of_le_one le_rfl]
    ring
  have hN_le : N0 (t + T - 1) ≤ N0 t := hmono (by linarith)
  linarith

private lemma two_point_prob_measure_props {q₁ q₂ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let μ : MeasureTheory.Measure ℝ :=
      ENNReal.ofReal p • MeasureTheory.Measure.dirac q₁ +
        ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac q₂
    MeasureTheory.IsProbabilityMeasure μ ∧
      μ (({q₁, q₂} : Set ℝ)ᶜ) = 0 ∧
      (∀ f : ℝ → ℝ, MeasureTheory.Integrable f μ) ∧
      (∀ f : ℝ → ℝ, MeasureTheory.MemLp f 2 μ) ∧
      (∀ f : ℝ → ℝ, ∫ q, f q ∂μ = p * f q₁ + (1 - p) * f q₂) ∧
      (∀ f : ℝ → ℝ, ProbabilityTheory.variance f μ = p * (1 - p) * (f q₁ - f q₂) ^ 2) := by
  intro μ
  have huniv : μ Set.univ = 1 := by
    dsimp [μ]
    rw [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
    norm_num
  have hprob : MeasureTheory.IsProbabilityMeasure μ := ⟨huniv⟩
  have hsupp : μ (({q₁, q₂} : Set ℝ)ᶜ) = 0 := by
    have hs_meas : MeasurableSet ({q₁, q₂} : Set ℝ)ᶜ :=
      (measurableSet_singleton q₂ |>.insert q₁).compl
    dsimp [μ]
    rw [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply' _ hs_meas,
      MeasureTheory.Measure.dirac_apply' _ hs_meas]
    simp
  have hint : ∀ f : ℝ → ℝ, MeasureTheory.Integrable f μ := fun f ↦
    (MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure (@ENNReal.ofReal_ne_top p)
      |>.add_measure
        ((MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure (@ENNReal.ofReal_ne_top (1 -
          p)))
  have hmemLp : ∀ f : ℝ → ℝ, MeasureTheory.MemLp f 2 μ := by
    intro f
    refine MeasureTheory.MemLp.of_bound (hint f).aestronglyMeasurable (max ‖f q₁‖ ‖f q₂‖) ?_
    rw [MeasureTheory.ae_iff]
    have hsub : { q : ℝ | ¬ ‖f q‖ ≤ max ‖f q₁‖ ‖f q₂‖ } ⊆ ({q₁, q₂} : Set ℝ)ᶜ := by
      intro q hq_mem hq_pair
      rcases hq_pair with rfl | rfl
      · exact hq_mem (le_max_left _ _)
      · exact hq_mem (le_max_right _ _)
    exact MeasureTheory.measure_mono_null hsub hsupp
  have hint_eq : ∀ f : ℝ → ℝ, ∫ q, f q ∂μ = p * f q₁ + (1 - p) * f q₂ := by
    intro f
    have h1 := (MeasureTheory.integrable_dirac eNorm_lt_top (a := q₁) (f := f)).smul_measure
      (@ENNReal.ofReal_ne_top p)
    have h2 := (MeasureTheory.integrable_dirac eNorm_lt_top (a := q₂) (f := f)).smul_measure
      (@ENNReal.ofReal_ne_top (1 - p))
    dsimp [μ]
    rw [MeasureTheory.integral_add_measure h1 h2, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
      MeasureTheory.integral_dirac, ENNReal.toReal_ofReal hp0,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), smul_eq_mul, smul_eq_mul]
  have hvar_eq : ∀ f : ℝ → ℝ,
      ProbabilityTheory.variance f μ = p * (1 - p) * (f q₁ - f q₂) ^ 2 := by
    intro f
    rw [ProbabilityTheory.variance_eq_integral (hint f).aemeasurable, hint_eq, hint_eq]
    ring
  exact ⟨hprob, hsupp, hint, hmemLp, hint_eq, hvar_eq⟩

/-- Direct formal refutation of Theorem 1 (`Reliability_KinematicFlow.tex:244-247`): on the
normalized Greenshields corridor `Q(k) = k(1 - k)` (`IsAggressiveDriving`, `l = 1`) with
`q_{bn} = 49/200 < 1/4 = q_{max}`, repaired continuous trapezoidal inflow parameters
`(q_b, q_e, t_{pe}, a, b) = (1/25, 4/25, 2, 1/2, 1/2)`, departure times
`0 < t₁ = 2/5 < t_{pe} = 2 < t₂ = 20`, and a non-degenerate two-point peak-flow distribution `μ`
supported on `{17/100, 6/25}`, the expected travel times coincide (`𝔼[τ(t₁)] = 𝔼[τ(t₂)] = 5/4`)
yet `Var[τ(t₂)] = 0 < Var[τ(t₁)]` (and `τ(t₁, q₁) < τ(t₂, q₁)` while `τ(t₂, q₂) < τ(t₁, q₂)`). -/
theorem refutation_theorem_1_main :
    ∃ (D : FundamentalDiagramData) (P : TrapezoidalDemandParams)
      (q₁ q₂ t₁ t₂ : ℝ) (μ : MeasureTheory.Measure ℝ),
      let tau : ℝ → ℝ → ℝ := fun t qp ↦
        vehicleTravelTime (repairedCumInflow P qp)
          (concaveNewellVariationalCount D.q D.kj (repairedCumInflow P qp) D.l) t
      IsAggressiveDriving D ∧
        D.kj = 1 ∧ D.q = TrafficNetwork.greenshieldsFlux 1 1 ∧ D.l = 1 ∧
        0 < P.qb ∧ P.qb < P.qe ∧ P.qe < q₁ ∧ q₁ < q₂ ∧ q₂ < D.qbn ∧ D.qbn < D.qMax ∧
        (q₂ - P.qb) / P.a < P.tpe ∧
        0 < t₁ ∧ t₁ < P.tpe ∧ P.tpe < t₂ ∧
        MeasureTheory.IsProbabilityMeasure μ ∧
        μ (({q₁, q₂} : Set ℝ)ᶜ) = 0 ∧
        0 < ProbabilityTheory.variance (fun q : ℝ ↦ q) μ ∧
        (∀ t ∈ ({t₁, t₂} : Set ℝ), ∀ qp ∈ ({q₁, q₂} : Set ℝ),
          { T : ℝ | 0 ≤ T ∧
            repairedCumInflow P qp t <
              concaveNewellVariationalCount D.q D.kj
                (repairedCumInflow P qp) D.l (t + T) }.Nonempty) ∧
        MeasureTheory.MemLp (tau t₁) 2 μ ∧
        MeasureTheory.MemLp (tau t₂) 2 μ ∧
        (∫ qp, tau t₁ qp ∂μ = ∫ qp, tau t₂ qp ∂μ) ∧
        ProbabilityTheory.variance (tau t₂) μ < ProbabilityTheory.variance (tau t₁) μ ∧
        0 < tau t₁ q₁ ∧ tau t₂ q₁ = 5 / 4 ∧ tau t₂ q₂ = 5 / 4 ∧
        tau t₁ q₁ < tau t₂ q₁ ∧ tau t₂ q₂ < tau t₁ q₂ := by
  set D := mainRefutationDiagram
  set P := mainRefutationParams
  set q₁ : ℝ := 17 / 100
  set q₂ : ℝ := 6 / 25
  set t₁ : ℝ := 2 / 5
  set t₂ : ℝ := 20
  let tau : ℝ → ℝ → ℝ := fun t qp ↦
    vehicleTravelTime (repairedCumInflow P qp)
      (concaveNewellVariationalCount D.q D.kj (repairedCumInflow P qp) D.l) t
  have hDkj : D.kj = 1 := rfl
  have hDq : D.q = TrafficNetwork.greenshieldsFlux 1 1 := rfl
  have hDl : D.l = 1 := rfl
  have hcount_eq : ∀ qp t,
      concaveNewellVariationalCount D.q D.kj (repairedCumInflow P qp) D.l t =
        newellVariationalCount (repairedCumInflow P qp) 1 t := fun qp t ↦ by
    rw [hDq, hDkj, hDl, concaveNewellVariationalCount_greenshields_eq zero_lt_one]
  have htau_eq : ∀ t qp,
      tau t qp =
        vehicleTravelTime (repairedCumInflow P qp)
          (newellVariationalCount (repairedCumInflow P qp) 1) t := fun t qp ↦ by
    dsimp only [tau]
    rw [funext (hcount_eq qp)]
  have htau_q1_t1 : tau t₁ q₁ < 5 / 4 := by
    rw [htau_eq]; exact tau_t1_q1_lt
  have htau_q2_t1 : (5 / 4 : ℝ) < tau t₁ q₂ := by
    rw [htau_eq]; exact tau_t1_q2_gt
  have hN1_20 : repairedCumInflow mainRefutationParams (17 / 100) 20 ≤ 79 / 20 := by
    rw [repairedCumInflow_apply]; dsimp [mainRefutationParams]; split_ifs <;> norm_num at *
  have hN2_20 : repairedCumInflow mainRefutationParams (6 / 25) 20 ≤ 79 / 20 := by
    rw [repairedCumInflow_apply]; dsimp [mainRefutationParams]; split_ifs <;> norm_num at *
  have htau_q1_t2 : tau t₂ q₁ = 5 / 4 := by
    rw [htau_eq]; dsimp only [t₂]; exact tau_t2_eq (by norm_num) (by norm_num) hN1_20
  have htau_q2_t2 : tau t₂ q₂ = 5 / 4 := by
    rw [htau_eq]; dsimp only [t₂]; exact tau_t2_eq (by norm_num) (by norm_num) hN2_20
  have hne_t1_q1 : { T : ℝ | 0 ≤ T ∧
      repairedCumInflow P q₁ t₁ <
        newellVariationalCount (repairedCumInflow P q₁) 1 (t₁ + T) }.Nonempty := by
    refine ⟨62 / 50, by norm_num, ?_⟩
    have hN_t1 : repairedCumInflow mainRefutationParams (17 / 100) (2 / 5) = 511 / 10000 := by
      rw [repairedCumInflow_apply]; dsimp [mainRefutationParams]; split_ifs <;> norm_num at *
    have hsum : (2 / 5 + 62 / 50 : ℝ) = 41 / 25 := by norm_num
    dsimp only [P, q₁, t₁]
    rw [hsum, hN_t1]
    have hle : (513 / 10000 : ℝ) ≤
        newellVariationalCount (repairedCumInflow mainRefutationParams (17 / 100)) 1 (41 / 25) :=
      le_csInf ⟨newellCharCount (repairedCumInflow mainRefutationParams (17 / 100)) 1 (41 / 25) 0,
          0, by norm_num, rfl⟩
        fun y ⟨s, hs, hy⟩ ↦ hy ▸ q1_char_ge_at_t1 s hs
    linarith
  have htau_q1_t1_pos : 0 < tau t₁ q₁ := by
    rw [htau_eq]
    have hmono : Monotone (repairedCumInflow P q₁) :=
      repairedCumInflow_mono (by dsimp [P, mainRefutationParams, q₁]; norm_num)
        (by dsimp [P, mainRefutationParams, q₁]; norm_num)
        (by dsimp [P, mainRefutationParams, q₁]; norm_num)
    have hbdd : ∀ t, BddBelow
        { y : ℝ | ∃ s < t, y = newellCharCount (repairedCumInflow P q₁) 1 t s } :=
      repairedCumInflow_bddBelow (by dsimp [P, mainRefutationParams]; norm_num)
        (by dsimp [P, mainRefutationParams, q₁]; norm_num)
        (by dsimp [P, mainRefutationParams, q₁]; norm_num)
        (by dsimp [P, mainRefutationParams, q₁]; norm_num)
    exact lt_of_lt_of_le zero_lt_one (tau_ge_one_of_mono hmono hbdd t₁ hne_t1_q1)
  have hne_all : ∀ t ∈ ({t₁, t₂} : Set ℝ), ∀ qp ∈ ({q₁, q₂} : Set ℝ),
      { T : ℝ | 0 ≤ T ∧
        repairedCumInflow P qp t <
          concaveNewellVariationalCount D.q D.kj
            (repairedCumInflow P qp) D.l (t + T) }.Nonempty := by
    intro t ht qp hqp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht hqp
    have hconv : ∀ T : ℝ,
        concaveNewellVariationalCount D.q D.kj (repairedCumInflow P qp) D.l (t + T) =
          newellVariationalCount (repairedCumInflow P qp) 1 (t + T) := fun T ↦ hcount_eq qp (t + T)
    rcases ht with rfl | rfl <;> rcases hqp with rfl | rfl
    · simpa only [hconv] using hne_t1_q1
    · refine ⟨10, by norm_num, ?_⟩
      rw [hconv]
      have hN2_t1 : repairedCumInflow mainRefutationParams (6 / 25) (2 / 5) = 7 / 125 := by
        rw [repairedCumInflow_apply]; dsimp [mainRefutationParams]; split_ifs <;> norm_num at *
      have hmono_N2 : Monotone (repairedCumInflow mainRefutationParams (6 / 25)) := by
        refine repairedCumInflow_mono ?_ ?_ ?_ <;> dsimp [mainRefutationParams] <;> norm_num
      have hsum : (2 / 5 + 10 : ℝ) = 52 / 5 := by norm_num
      dsimp only [P, q₂, t₁]
      rw [hsum, hN2_t1]
      have hle : (11 / 25 : ℝ) ≤
          newellVariationalCount (repairedCumInflow mainRefutationParams (6 / 25)) 1 (52 / 5) := by
        refine le_csInf
          ⟨newellCharCount (repairedCumInflow mainRefutationParams (6 / 25)) 1 (52 / 5) 0,
            0, by norm_num, rfl⟩ ?_
        rintro y ⟨s, hs, rfl⟩
        rw [newellCharCount_apply]
        by_cases hs2 : 2 ≤ s
        · have hN2_2 : repairedCumInflow mainRefutationParams (6 / 25) 2 = 11 / 25 := by
            rw [repairedCumInflow_apply]; dsimp [mainRefutationParams]; split_ifs <;> norm_num at *
          have hN_ge : (11 / 25 : ℝ) ≤ repairedCumInflow mainRefutationParams (6 / 25) s :=
            hN2_2 ▸ hmono_N2 hs2
          have hR_nn : 0 ≤ (52 / 5 - s) * greenshieldsLegendreFlux (1 / (52 / 5 - s)) :=
            mul_nonneg (sub_pos.mpr hs).le (greenshieldsLegendreFlux_nonneg _)
          linarith
        · have hquad := greenshieldsCharTerm_ge_linear (sub_pos.mpr hs)
          by_cases hs0 : 0 ≤ s
          · have h0 : repairedCumInflow mainRefutationParams (6 / 25) 0 = 0 := by
              rw [repairedCumInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
              dsimp [mainRefutationParams]
              norm_num
            have hN_nn : 0 ≤ repairedCumInflow mainRefutationParams (6 / 25) s :=
              h0 ▸ hmono_N2 hs0
            linarith
          · have hN_eq : repairedCumInflow mainRefutationParams (6 / 25) s = (1 / 25) * s := by
              rw [repairedCumInflow_apply,
                ite_eq_left_iff.mpr fun h ↦ absurd (le_of_not_ge hs0) h]
              dsimp [mainRefutationParams]
            linarith
      linarith
    · refine ⟨2, by norm_num, ?_⟩
      rw [hconv]
      dsimp only [P, q₁, t₂]
      rw [tail_varCount_eq (by norm_num) (by norm_num) hN1_20 (by norm_num)]
      linarith
    · refine ⟨2, by norm_num, ?_⟩
      rw [hconv]
      dsimp only [P, q₂, t₂]
      rw [tail_varCount_eq (by norm_num) (by norm_num) hN2_20 (by norm_num)]
      linarith
  set a₁ : ℝ := tau t₁ q₁
  set a₂ : ℝ := tau t₁ q₂
  have ha12 : a₁ < a₂ := htau_q1_t1.trans htau_q2_t1
  set p : ℝ := (a₂ - 5 / 4) / (a₂ - a₁)
  have hp_pos : 0 < p := div_pos (sub_pos.mpr htau_q2_t1) (sub_pos.mpr ha12)
  have hp_lt_one : p < 1 := (div_lt_one (sub_pos.mpr ha12)).mpr (by linarith)
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  set μ : MeasureTheory.Measure ℝ :=
    ENNReal.ofReal p • MeasureTheory.Measure.dirac q₁ +
      ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac q₂
  obtain ⟨hprob, hsupp, _, hmemLp, hint_eq, hvar_eq⟩ :=
    two_point_prob_measure_props hp_pos.le hp_lt_one.le
  refine ⟨D, P, q₁, q₂, t₁, t₂, μ, mainRefutationDiagram_isAggressive, hDkj, hDq, hDl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hprob, hsupp, ?_, hne_all,
    hmemLp _, hmemLp _, ?_, ?_, htau_q1_t1_pos, htau_q1_t2, htau_q2_t2, ?_, ?_⟩
  · dsimp [P, mainRefutationParams]; norm_num
  · dsimp [P, mainRefutationParams]; norm_num
  · dsimp [P, mainRefutationParams, q₁]; norm_num
  · dsimp [q₁, q₂]; norm_num
  · dsimp [D, mainRefutationDiagram, q₂]; norm_num
  · rw [mainRefutationDiagram_qMax]; dsimp [D, mainRefutationDiagram]; norm_num
  · dsimp [P, mainRefutationParams, q₂]; norm_num
  · dsimp [t₁]; norm_num
  · dsimp [P, mainRefutationParams, t₁]; norm_num
  · dsimp [P, mainRefutationParams, t₂]; norm_num
  · rw [hvar_eq (fun q : ℝ ↦ q)]
    have hq_sq : 0 < (q₁ - q₂) ^ 2 := sq_pos_of_ne_zero (by norm_num [q₁, q₂])
    positivity
  · rw [hint_eq (tau t₁), hint_eq (tau t₂), htau_q1_t2, htau_q2_t2]
    change p * a₁ + (1 - p) * a₂ = p * (5 / 4) + (1 - p) * (5 / 4)
    have hne : a₂ - a₁ ≠ 0 := (sub_pos.mpr ha12).ne'
    dsimp [p]; field_simp [hne]; ring
  · rw [hvar_eq (tau t₂), hvar_eq (tau t₁), htau_q1_t2, htau_q2_t2, sub_self, sq, mul_zero,
      mul_zero]
    have ha_sq : 0 < (a₁ - a₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ha12.ne)
    positivity
  · change tau t₁ q₁ < tau t₂ q₁
    rw [htau_q1_t2]; exact htau_q1_t1
  · change tau t₂ q₂ < tau t₁ q₂
    rw [htau_q2_t2]; exact htau_q2_t1

/-! ### Part 3: Direct Formal Refutation of Lemma 3.4(1) -/

/-- Shock-free monotone ascending-plus-plateau trapezoidal upstream inflow (`t_{pe} = 6`):
`0` for `t ≤ 0`, `(5/36) t` on `[0, 1]`, and `5/36` for `t ≥ 1`. -/
def ascendingPlateauInflow (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then (5 / 36) * t else 5 / 36

@[simp]
theorem ascendingPlateauInflow_apply (t : ℝ) :
    ascendingPlateauInflow t =
      if t ≤ 0 then 0 else if t ≤ 1 then (5 / 36) * t else 5 / 36 := by
  rfl

/-- Exact cumulative inflow primitive `N₀(t) = ∫₀ᵗ q₀(s) ds` for `ascendingPlateauInflow`:
`0` for `t ≤ 0`, `(5/72) t²` on `[0, 1]`, and `5/72 + (5/36)(t - 1)` for `t ≥ 1`. -/
def ascendingPlateauCumInflow (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then (5 / 72) * t ^ 2 else 5 / 72 + (5 / 36) * (t - 1)

@[simp]
theorem ascendingPlateauCumInflow_apply (t : ℝ) :
    ascendingPlateauCumInflow t =
      if t ≤ 0 then 0 else if t ≤ 1 then (5 / 72) * t ^ 2 else 5 / 72 + (5 / 36) * (t - 1) := by
  rfl

private lemma ascendingPlateau_char_ge_at_15_2 (s : ℝ) (hs : s < 15 / 2) :
    (29 / 36 : ℝ) ≤ newellCharCount ascendingPlateauCumInflow 1 (15 / 2) s := by
  have hu_pos : 0 < 15 / 2 - s := sub_pos.mpr hs
  rw [newellCharCount_apply]
  by_cases hs0 : s ≤ 0
  · have hN : ascendingPlateauCumInflow s = 0 := by
      rw [ascendingPlateauCumInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs0 h]
    rw [hN, greenshieldsLegendreFlux_of_le_one ((div_le_one hu_pos).mpr (by linarith)), zero_add]
    set u : ℝ := 15 / 2 - s
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have hdiff : u * ((1 - 1 / u) ^ 2 / 4) - 29 / 36 = (9 * u ^ 2 - 47 * u + 9) / (36 * u) := by
      rw [eq_div_iff (by positivity)]; field_simp [hu_ne]; ring
    have hu_ge : 15 / 2 ≤ u := by dsimp [u]; linarith
    have hnum : 0 ≤ 9 * u ^ 2 - 47 * u + 9 := by nlinarith
    linarith [div_nonneg hnum (by positivity : (0 : ℝ) ≤ 36 * u)]
  · push Not at hs0
    by_cases hs1 : s ≤ 1
    · have hN : ascendingPlateauCumInflow s = (5 / 72) * s ^ 2 := by
        rw [ascendingPlateauCumInflow_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs0),
          ite_eq_left_iff.mpr fun h ↦ absurd hs1 h]
      rw [hN, greenshieldsLegendreFlux_of_le_one ((div_le_one hu_pos).mpr (by linarith))]
      set u : ℝ := 15 / 2 - s
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have hdiff : u * ((1 - 1 / u) ^ 2 / 4) - 29 / 36 =
          (9 * u ^ 2 - 47 * u + 9) / (36 * u) := by
        rw [eq_div_iff (by positivity)]; field_simp [hu_ne]; ring
      have hu_ge : 13 / 2 ≤ u := by dsimp [u]; linarith
      have hnum : 0 ≤ 9 * u ^ 2 - 47 * u + 9 := by nlinarith
      have hsq : 0 ≤ (5 / 72 : ℝ) * s ^ 2 := by positivity
      linarith [div_nonneg hnum (by positivity : (0 : ℝ) ≤ 36 * u)]
    · push Not at hs1
      have hN : ascendingPlateauCumInflow s = 5 / 72 + (5 / 36) * (s - 1) := by
        rw [ascendingPlateauCumInflow_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs1)]
      rw [hN]
      set u : ℝ := 15 / 2 - s
      rw [(by dsimp [u]; ring : s = 15 / 2 - u)]
      by_cases hw : 1 / u ≤ 1
      · rw [greenshieldsLegendreFlux_of_le_one hw]
        have hu_ne : u ≠ 0 := hu_pos.ne'
        have hdiff : 5 / 72 + (5 / 36) * (15 / 2 - u - 1) +
            u * ((1 - 1 / u) ^ 2 / 4) - 29 / 36 = (2 * u - 3) ^ 2 / (36 * u) := by
          rw [eq_div_iff (by positivity)]; field_simp [hu_ne]; ring
        have hsq : 0 ≤ (2 * u - 3) ^ 2 / (36 * u) := by positivity
        linarith
      · rw [greenshieldsLegendreFlux_of_one_lt (not_le.mp hw), mul_zero, add_zero]
        have hu_lt : u < 1 := (one_lt_div hu_pos).mp (not_le.mp hw)
        linarith

/-- Direct formal refutation of Lemma 3.4(1) (`Reliability_KinematicFlow.tex:373-376`): on the
shock-free monotone ascending-plus-plateau trapezoidal inflow `ascendingPlateauInflow`
(`t_{pe} = 6`), for `t₁ᵈ = 0 < t₂ᵈ = 6` with characteristic arrival times `t₁ᵃ = 1 < t₂ᵃ = 15/2`,
the exact Newell variational counts satisfy `N(1, 1) = 0` and `N(1, 15/2) = 29/36`, yielding
downstream average flow `29/234 < 55/432` (upstream average flow). -/
theorem refutation_lemma_3_4_part1_avgflow :
    Monotone ascendingPlateauInflow ∧
      (0 : ℝ) + 1 / (1 - 2 * (0 : ℝ)) = 1 ∧
      (6 : ℝ) + 1 / (1 - 2 * (1 / 6 : ℝ)) = 15 / 2 ∧
      newellVariationalCount ascendingPlateauCumInflow 1 1 = 0 ∧
      newellVariationalCount ascendingPlateauCumInflow 1 (15 / 2) = 29 / 36 ∧
      (newellVariationalCount ascendingPlateauCumInflow 1 (15 / 2) -
          newellVariationalCount ascendingPlateauCumInflow 1 1) / (15 / 2 - 1) <
        (ascendingPlateauCumInflow 6 - ascendingPlateauCumInflow 0) / (6 - 0) ∧
      ¬ ((ascendingPlateauCumInflow 6 - ascendingPlateauCumInflow 0) / (6 - 0) ≤
          (newellVariationalCount ascendingPlateauCumInflow 1 (15 / 2) -
            newellVariationalCount ascendingPlateauCumInflow 1 1) / (15 / 2 - 1)) := by
  have hmono : Monotone ascendingPlateauInflow := fun t₁ t₂ hle ↦ by
    rw [ascendingPlateauInflow_apply, ascendingPlateauInflow_apply]
    split_ifs <;> linarith
  have hN0 : ascendingPlateauCumInflow 0 = 0 := by
    rw [ascendingPlateauCumInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  have hN6 : ascendingPlateauCumInflow 6 = 55 / 72 := by
    rw [ascendingPlateauCumInflow_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
    norm_num
  have hc0 : newellCharCount ascendingPlateauCumInflow 1 1 0 = 0 := by
    rw [newellCharCount_apply, hN0, greenshieldsLegendreFlux_of_le_one (by norm_num)]; norm_num
  have hc6 : newellCharCount ascendingPlateauCumInflow 1 (15 / 2) 6 = 29 / 36 := by
    rw [newellCharCount_apply, hN6, greenshieldsLegendreFlux_of_le_one (by norm_num)]; norm_num
  have hge1 : ∀ s < (1 : ℝ), 0 ≤ newellCharCount ascendingPlateauCumInflow 1 1 s := by
    intro s hs
    rw [newellCharCount_apply]
    have hN_nn : 0 ≤ ascendingPlateauCumInflow s := by
      rw [ascendingPlateauCumInflow_apply]
      split_ifs with h1 h2
      · exact le_rfl
      · positivity
      · have hs1 : 1 < s := not_le.mp h2
        positivity
    have hR_nn : 0 ≤ (1 - s) * greenshieldsLegendreFlux (1 / (1 - s)) :=
      mul_nonneg (sub_pos.mpr hs).le (greenshieldsLegendreFlux_nonneg _)
    linarith
  have hv1 : newellVariationalCount ascendingPlateauCumInflow 1 1 = 0 :=
    le_antisymm
      (csInf_le ⟨0, fun y ⟨s, hs, hy⟩ ↦ hy ▸ hge1 s hs⟩ ⟨0, zero_lt_one, hc0.symm⟩)
      (le_csInf ⟨0, ⟨0, zero_lt_one, hc0.symm⟩⟩ fun y ⟨s, hs, hy⟩ ↦ hy ▸ hge1 s hs)
  have hv2 : newellVariationalCount ascendingPlateauCumInflow 1 (15 / 2) = 29 / 36 :=
    le_antisymm
      (csInf_le ⟨29 / 36, fun y ⟨s, hs, hy⟩ ↦ hy ▸ ascendingPlateau_char_ge_at_15_2 s hs⟩
        ⟨6, by norm_num, hc6.symm⟩)
      (le_csInf ⟨29 / 36, ⟨6, by norm_num, hc6.symm⟩⟩
        fun y ⟨s, hs, hy⟩ ↦ hy ▸ ascendingPlateau_char_ge_at_15_2 s hs)
  have hlt :
      (newellVariationalCount ascendingPlateauCumInflow 1 (15 / 2) -
          newellVariationalCount ascendingPlateauCumInflow 1 1) / (15 / 2 - 1) <
        (ascendingPlateauCumInflow 6 - ascendingPlateauCumInflow 0) / (6 - 0) := by
    rw [hv1, hv2, hN0, hN6]; norm_num
  exact ⟨hmono, by norm_num, by norm_num, hv1, hv2, hlt, not_le.mpr hlt⟩

/-! ### Part 4: Variational Latest-Characteristic Strengthening of Lemma 2.2 -/

private lemma shockPriority_char_ge_at_3_2 (s : ℝ) (hs : s < 3 / 2) :
    (1 / 24 : ℝ) ≤ newellCharCount shockPriorityCounterexampleCumInflow 1 (3 / 2) s := by
  have hu_pos : 0 < 3 / 2 - s := sub_pos.mpr hs
  rw [newellCharCount_apply]
  by_cases hs0 : s ≤ 0
  · have hN : shockPriorityCounterexampleCumInflow s = (5 / 36) * s := by
      rw [shockPriorityCounterexampleCumInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs0 h]
    rw [hN, greenshieldsLegendreFlux_of_le_one ((div_le_one hu_pos).mpr (by linarith))]
    set u : ℝ := 3 / 2 - s
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have hdiff : (5 / 36 : ℝ) * s + u * ((1 - 1 / u) ^ 2 / 4) - 1 / 24 = s ^ 2 / (9 * u) := by
      rw [eq_div_iff (by positivity)]; field_simp [hu_ne]; dsimp [u]; ring
    have hsq : 0 ≤ s ^ 2 / (9 * u) := by positivity
    linarith
  · push Not at hs0
    by_cases hs49 : s ≤ 49 / 100
    · have hN : shockPriorityCounterexampleCumInflow s = (5 / 36) * s + (25 / 504) * s ^ 2 := by
        rw [shockPriorityCounterexampleCumInflow_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs0),
          ite_eq_left_iff.mpr fun h ↦ absurd hs49 h]
      rw [hN, greenshieldsLegendreFlux_of_le_one ((div_le_one hu_pos).mpr (by linarith))]
      set u : ℝ := 3 / 2 - s
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have hdiff : (5 / 36 : ℝ) * s + (25 / 504) * s ^ 2 + u * ((1 - 1 / u) ^ 2 / 4) - 1 / 24 =
          s ^ 2 * (187 - 50 * s) / (1008 * u) := by
        rw [eq_div_iff (by positivity)]; field_simp [hu_ne]; dsimp [u]; ring
      have hnum : 0 ≤ s ^ 2 * (187 - 50 * s) := mul_nonneg (sq_nonneg s) (by linarith)
      linarith [div_nonneg hnum (by positivity : (0 : ℝ) ≤ 1008 * u)]
    · push Not at hs49
      have hR_nn : 0 ≤ (3 / 2 - s) * greenshieldsLegendreFlux (1 / (3 / 2 - s)) :=
        mul_nonneg hu_pos.le (greenshieldsLegendreFlux_nonneg _)
      by_cases hs50 : s ≤ 1 / 2
      · have hN : shockPriorityCounterexampleCumInflow s =
            233 / 2880 - (75 / 8) * (1 / 2 - s) ^ 2 := by
          rw [shockPriorityCounterexampleCumInflow_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs49),
            ite_eq_left_iff.mpr fun h ↦ absurd hs50 h]
        have hsq : (1 / 2 - s) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith
        linarith
      · push Not at hs50
        have hN : shockPriorityCounterexampleCumInflow s = 233 / 2880 := by
          rw [shockPriorityCounterexampleCumInflow_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
            ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs50)]
        linarith

/-- Variational latest-characteristic strengthening of Lemma 2.2
(`Reliability_KinematicFlow.tex:161-164`): at `(x, t) = (1, 3/2)`, the exact Newell variational
count is `N(1, 3/2) = 1/24` (attained by the earlier characteristic `s = 0`), while no free-flow
characteristic starting at `s > 1/2` reaches `(1, 3/2)` (`q(0, s) = 0`, wave speed `1`, arrival
time `s + 1 > 3/2`), making `s = 1/2` the latest characteristic reaching `(1, 3/2)` despite its
strictly larger candidate count `233/2880 > 1/24`. -/
theorem refutation_lemma_2_2_shockpriority_variational :
    newellVariationalCount shockPriorityCounterexampleCumInflow 1 (3 / 2) = 1 / 24 ∧
      newellCharCount shockPriorityCounterexampleCumInflow 1 (3 / 2) 0 = 1 / 24 ∧
      newellCharCount shockPriorityCounterexampleCumInflow 1 (3 / 2) (1 / 2) = 233 / 2880 ∧
      (1 / 24 : ℝ) < 233 / 2880 ∧
      ¬ (newellVariationalCount shockPriorityCounterexampleCumInflow 1 (3 / 2) =
          newellCharCount shockPriorityCounterexampleCumInflow 1 (3 / 2) (1 / 2)) ∧
      ∀ s > (1 / 2 : ℝ),
        shockPriorityCounterexampleInflow s = 0 ∧
          s + 1 / (1 - 2 * (0 : ℝ)) > 3 / 2 := by
  have hc0 : newellCharCount shockPriorityCounterexampleCumInflow 1 (3 / 2) 0 = 1 / 24 :=
    refutation_lemma_2_2_shockpriority.2.2.2.2.1
  have hc50 :
      newellCharCount shockPriorityCounterexampleCumInflow 1 (3 / 2) (1 / 2) = 233 / 2880 := by
    have hN50 : shockPriorityCounterexampleCumInflow (1 / 2) = 233 / 2880 := by
      rw [shockPriorityCounterexampleCumInflow_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      norm_num
    rw [newellCharCount_apply, hN50, greenshieldsLegendreFlux_of_le_one (by norm_num)]
    norm_num
  have hvar : newellVariationalCount shockPriorityCounterexampleCumInflow 1 (3 / 2) = 1 / 24 :=
    le_antisymm
      (csInf_le ⟨1 / 24, fun y ⟨s, hs, hy⟩ ↦ hy ▸ shockPriority_char_ge_at_3_2 s hs⟩
        ⟨0, by norm_num, hc0.symm⟩)
      (le_csInf ⟨1 / 24, ⟨0, by norm_num, hc0.symm⟩⟩
        fun y ⟨s, hs, hy⟩ ↦ hy ▸ shockPriority_char_ge_at_3_2 s hs)
  have hne : ¬ (newellVariationalCount shockPriorityCounterexampleCumInflow 1 (3 / 2) =
      newellCharCount shockPriorityCounterexampleCumInflow 1 (3 / 2) (1 / 2)) := by
    rw [hvar, hc50]; norm_num
  refine ⟨hvar, hc0, hc50, by norm_num, hne, fun s hs ↦ ⟨?_, by linarith⟩⟩
  rw [shockPriorityCounterexampleInflow_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs)]

end

end

end Papers.arxiv_2502_17359

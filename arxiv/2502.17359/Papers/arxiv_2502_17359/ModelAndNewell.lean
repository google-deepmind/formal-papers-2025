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
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fundamental Diagram, Repaired Trapezoidal Inflow, and Newell Variational Principle

Formalization of the normalized Greenshields fundamental diagram, aggressive-driving curvature
verification, Rankine-Hugoniot shock speed (Eq. (6)), repaired continuous
trapezoidal upstream boundary demand and its cumulative count antiderivative, Legendre-Fenchel
rate identity, Newell-Lax-Hopf variational characterization (Lemma 2.1) including envelope
derivatives, literal Eq. (1) integral conservation law, classical PDE conservation law
Eqs. (2)-(4), a non-constant rarefaction witness, and non-vacuity of the standing hypotheses from
Alexander Hammerl, Ravi Seshadri, Thomas Kjær Rasmussen, and Otto Anker Nielsen,
*Travel Time Reliability in Stochastic Kinematic Wave Models* (`arXiv:2502.17359v2`).

All results are proved with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2502_17359

noncomputable section

public section

open MeasureTheory ProbabilityTheory

/-! ## Normalized Greenshields Fundamental Diagram -/

/-- Normalized Greenshields fundamental diagram `Q(k) = k(1 - k)` on `[0, 1]` with corridor
length `l > 0` and bottleneck capacity `qbn > 0`. -/
def greenshieldsDiagram (l qbn : ℝ) (hl : 0 < l) (hqbn : 0 < qbn) : FundamentalDiagramData where
  kj := 1
  q := TrafficNetwork.greenshieldsFlux 1 1
  hk := isConcaveDiagramFlux_of_isConcaveTrafficFlux
    (TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux zero_lt_one zero_lt_one)
  l := l
  hl := hl
  qbn := qbn
  hqbn := hqbn

/-- The critical density of the normalized Greenshields diagram is `1 / 2`. -/
theorem greenshieldsDiagram_kCrit (l qbn : ℝ) (hl : 0 < l) (hqbn : 0 < qbn) :
    (greenshieldsDiagram l qbn hl hqbn).kCrit = 1 / 2 :=
  ((greenshieldsDiagram l qbn hl hqbn).kCrit_eq_fluxMaximizer
    (TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux zero_lt_one zero_lt_one)).trans
    (TrafficNetwork.fluxMaximizer_greenshieldsFlux zero_lt_one zero_lt_one)

/-- The maximum capacity flow of the normalized Greenshields diagram is `1 / 4`. -/
theorem greenshieldsDiagram_qMax (l qbn : ℝ) (hl : 0 < l) (hqbn : 0 < qbn) :
    (greenshieldsDiagram l qbn hl hqbn).qMax = 1 / 4 := by
  rw [FundamentalDiagramData.qMax_def, greenshieldsDiagram_kCrit]
  simp [greenshieldsDiagram, TrafficNetwork.greenshieldsFlux_apply]
  norm_num

private lemma greenshieldsDiagram_avgSpeed_eqOn (l qbn : ℝ) (hl : 0 < l) (hqbn : 0 < qbn) :
    Set.EqOn (greenshieldsDiagram l qbn hl hqbn).avgSpeed (fun k : ℝ ↦ 1 - k)
      (Set.Ioo 0 (1 / 2)) := by
  intro k hk
  simp only [FundamentalDiagramData.avgSpeed_def, greenshieldsDiagram,
    TrafficNetwork.greenshieldsFlux_apply]
  have hk_ne : k ≠ 0 := hk.1.ne'
  field_simp [hk_ne]

private lemma iteratedDeriv_two_one_sub (k : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ 1 - x) k = 0 := by
  have h1 : deriv (fun x : ℝ ↦ 1 - x) = fun _ : ℝ ↦ (-1 : ℝ) := by
    ext x
    simp
  rw [iteratedDeriv_succ', iteratedDeriv_one, h1, deriv_const]

/-- The normalized Greenshields diagram satisfies the aggressive-driving condition `v''(k) ≤ 0`
on `(0, k_crit)` since `v(k) = 1 - k` has vanishing second derivative. -/
theorem greenshieldsDiagram_isAggressiveDriving (l qbn : ℝ) (hl : 0 < l) (hqbn : 0 < qbn) :
    IsAggressiveDriving (greenshieldsDiagram l qbn hl hqbn) := by
  rw [isAggressiveDriving_iff, greenshieldsDiagram_kCrit]
  have heq := greenshieldsDiagram_avgSpeed_eqOn l qbn hl hqbn
  refine ⟨(contDiff_const.sub contDiff_id).contDiffOn.congr heq, ?_⟩
  intro k hk
  have hev : (greenshieldsDiagram l qbn hl hqbn).avgSpeed =ᶠ[nhds k] fun x : ℝ ↦ 1 - x :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hk) heq
  rw [hev.iteratedDeriv_eq, iteratedDeriv_two_one_sub]

/-- On the uncongested flow range `[0, 1 / 4]`, the free-flow inverse density of the normalized
Greenshields diagram is `k(q) = (1 - √(1 - 4q)) / 2`. -/
theorem greenshieldsDiagram_freeFlowDensity (l qbn : ℝ) (hl : 0 < l) (hqbn : 0 < qbn)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    (greenshieldsDiagram l qbn hl hqbn).freeFlowDensity q =
      (1 - Real.sqrt (1 - 4 * q)) / 2 := by
  have hdisc_nonneg : 0 ≤ 1 - 4 * q := by linarith [hq.2]
  have hdisc_le_one : 1 - 4 * q ≤ 1 := by linarith [hq.1]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - 4 * q) := Real.sqrt_nonneg _
  have hsqrt_le_one : Real.sqrt (1 - 4 * q) ≤ 1 := by
    calc
      Real.sqrt (1 - 4 * q) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hdisc_le_one
      _ = 1 := Real.sqrt_one
  let k : ℝ := (1 - Real.sqrt (1 - 4 * q)) / 2
  have hk_mem : k ∈ Set.Icc 0 (greenshieldsDiagram l qbn hl hqbn).kCrit := by
    rw [greenshieldsDiagram_kCrit]
    exact ⟨by dsimp [k]; linarith, by dsimp [k]; linarith⟩
  have hfk : (greenshieldsDiagram l qbn hl hqbn).q k = q := by
    change TrafficNetwork.greenshieldsFlux 1 1 k = q
    simp only [TrafficNetwork.greenshieldsFlux_apply, k]
    have hsq : Real.sqrt (1 - 4 * q) ^ 2 = 1 - 4 * q := Real.sq_sqrt hdisc_nonneg
    calc
      1 * ((1 - Real.sqrt (1 - 4 * q)) / 2) *
          (1 - (1 - Real.sqrt (1 - 4 * q)) / 2 / 1)
        = (1 - Real.sqrt (1 - 4 * q) ^ 2) / 4 := by ring
      _ = (1 - (1 - 4 * q)) / 4 := by rw [hsq]
      _ = q := by ring
  have happ := (greenshieldsDiagram l qbn hl hqbn).freeFlowDensity_apply hk_mem
  rwa [hfk] at happ

/-- Piecewise-linear triangular fundamental diagram from Section 4
(`Reliability_KinematicFlow.tex:820`: free-flow speed `1`, critical density `k_c = 60`, jam density
`k_j = 240`, corridor length `l = 40`, bottleneck capacity `q_{bn} = 25`), demonstrating that
`FundamentalDiagramData` encompasses non-strictly-concave triangular diagrams. -/
@[expose] def triangularSection4Diagram : FundamentalDiagramData where
  kj := 240
  q := fun k ↦ min k ((240 - k) / 3)
  hk := by
    refine ⟨by norm_num, ?_, ?_, by norm_num, by norm_num, 60, ⟨by norm_num, by norm_num⟩,
      by norm_num⟩
    · exact (continuous_id.min ((continuous_const.sub continuous_id).div_const 3)).continuousOn
    · refine ⟨convex_Icc 0 240, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      refine le_min ?_ ?_
      · have hx : min x ((240 - x) / 3) ≤ x := min_le_left _ _
        have hy : min y ((240 - y) / 3) ≤ y := min_le_left _ _
        nlinarith
      · have hx : min x ((240 - x) / 3) ≤ (240 - x) / 3 := min_le_right _ _
        have hy : min y ((240 - y) / 3) ≤ (240 - y) / 3 := min_le_right _ _
        nlinarith
  l := 40
  hl := by norm_num
  qbn := 25
  hqbn := by norm_num

@[simp]
theorem triangularSection4Diagram_kj : triangularSection4Diagram.kj = 240 := by rfl

@[simp]
theorem triangularSection4Diagram_q (k : ℝ) :
    triangularSection4Diagram.q k = min k ((240 - k) / 3) := by rfl

@[simp]
theorem triangularSection4Diagram_l : triangularSection4Diagram.l = 40 := by rfl

@[simp]
theorem triangularSection4Diagram_qbn : triangularSection4Diagram.qbn = 25 := by rfl

/-- Critical density `k_c = 60` and maximum flow `q_max = 60` for `triangularSection4Diagram`. -/
theorem triangularSection4Diagram_kCrit_qMax :
    triangularSection4Diagram.kCrit = 60 ∧ triangularSection4Diagram.qMax = 60 := by
  have hkj : triangularSection4Diagram.kj = 240 := rfl
  have hmax60 : IsMaxOn triangularSection4Diagram.q (Set.Icc 0 240) 60 := by
    intro k _
    change min k ((240 - k) / 3) ≤ min (60 : ℝ) ((240 - 60) / 3)
    have hval : min (60 : ℝ) ((240 - 60) / 3) = 60 := by norm_num
    rw [hval]
    rcases le_or_gt k 60 with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have huniq : ∀ σ ∈ Set.Icc (0 : ℝ) 240,
      IsMaxOn triangularSection4Diagram.q (Set.Icc 0 240) σ → σ = 60 := by
    intro σ _ hmax
    have h60 := hmax (⟨by norm_num, by norm_num⟩ : (60 : ℝ) ∈ Set.Icc (0 : ℝ) 240)
    change min (60 : ℝ) ((240 - 60) / 3) ≤ min σ ((240 - σ) / 3) at h60
    have hval : min (60 : ℝ) ((240 - 60) / 3) = 60 := by norm_num
    rw [hval, le_min_iff] at h60
    linarith
  have hkcrit : triangularSection4Diagram.kCrit = 60 := by
    rw [FundamentalDiagramData.kCrit_def, hkj]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨by norm_num, by norm_num⟩, hmax60⟩
    · refine le_csInf ⟨60, ⟨by norm_num, by norm_num⟩, hmax60⟩ ?_
      rintro σ ⟨hmem, hmax⟩
      exact (huniq σ hmem hmax).ge
  refine ⟨hkcrit, ?_⟩
  rw [FundamentalDiagramData.qMax_def, hkcrit]
  change min (60 : ℝ) ((240 - 60) / 3) = 60
  norm_num

/-- Characteristic cumulative count gradient `dN/dx = q / q'(k(q)) - k(q)` along the free-flow
branch of the normalized Greenshields diagram. -/
theorem greenshieldsDiagram_charFluxChange (q : ℝ) :
    charFluxChange q ((1 - Real.sqrt (1 - 4 * q)) / 2) (Real.sqrt (1 - 4 * q)) =
      q / Real.sqrt (1 - 4 * q) - (1 - Real.sqrt (1 - 4 * q)) / 2 := by
  simp [charFluxChange_apply]

/-! ## Rankine-Hugoniot Shock Speed -/

/-- Shock propagation speed `s = 1 - (k₁ + k₂)` between upstream density `k₁` and downstream
density `k₂ ≠ k₁` for the normalized Greenshields fundamental diagram. -/
theorem rankineHugoniotSpeed_greenshields {k₁ k₂ : ℝ} (hne : k₁ ≠ k₂) :
    TauCeti.PDE.rankineHugoniotSpeed (TrafficNetwork.greenshieldsFlux 1 1) k₁ k₂ =
      1 - (k₁ + k₂) := by
  rw [TauCeti.PDE.rankineHugoniotSpeed_apply]
  simp only [TrafficNetwork.greenshieldsFlux_apply]
  have hsub : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hsub]
  ring

/-! ## Repaired Trapezoidal Upstream Inflow and Cumulative Count -/

private lemma t1_nonneg {P : TrapezoidalDemandParams} {qp : ℝ} (hqb_le : P.qb ≤ qp) :
    0 ≤ (qp - P.qb) / P.a :=
  div_nonneg (sub_nonneg.mpr hqb_le) P.ha.le

private lemma tpe_le_t2 {P : TrapezoidalDemandParams} {qp : ℝ} (hqe_le : P.qe ≤ qp) :
    P.tpe ≤ P.tpe + (qp - P.qe) / P.b :=
  le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hqe_le) P.hb.le)

private lemma repairedInflow_eqOn_Iic {P : TrapezoidalDemandParams} (qp : ℝ) :
    Set.EqOn (repairedTrapezoidalInflow P qp) (fun _ ↦ P.qb) (Set.Iic 0) := by
  intro t ht
  rw [repairedTrapezoidalInflow_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp ht) h]

private lemma repairedInflow_eqOn_rampUp {P : TrapezoidalDemandParams} (qp : ℝ) :
    Set.EqOn (repairedTrapezoidalInflow P qp) (fun t ↦ P.qb + P.a * t)
      (Set.Icc 0 ((qp - P.qb) / P.a)) := by
  intro t ht
  rw [repairedTrapezoidalInflow_apply]
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht0),
      ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]

private lemma repairedInflow_eqOn_plateau {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb_le : P.qb ≤ qp) :
    Set.EqOn (repairedTrapezoidalInflow P qp) (fun _ ↦ qp)
      (Set.Icc ((qp - P.qb) / P.a) P.tpe) := by
  intro t ht
  have ht1_nn : 0 ≤ (qp - P.qb) / P.a := t1_nonneg hqb_le
  rw [repairedTrapezoidalInflow_apply]
  split_ifs with h0 h1 hpe
  · have ht1_eq : (qp - P.qb) / P.a = 0 := le_antisymm (ht.1.trans h0) ht1_nn
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp ht1_eq).resolve_right P.ha.ne')).symm
  · have ht_eq : t = (qp - P.qb) / P.a := le_antisymm h1 ht.1
    rw [ht_eq, mul_div_cancel₀ _ P.ha.ne', add_sub_cancel]
  · rfl
  · exact absurd ht.2 hpe
  · exact absurd ht.2 hpe

private lemma repairedInflow_eqOn_rampDown {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb_le : P.qb ≤ qp) (ht1_le : (qp - P.qb) / P.a ≤ P.tpe) :
    Set.EqOn (repairedTrapezoidalInflow P qp) (fun t ↦ qp - P.b * (t - P.tpe))
      (Set.Icc P.tpe (P.tpe + (qp - P.qe) / P.b)) := by
  intro t ht
  have ht1_nn : 0 ≤ (qp - P.qb) / P.a := t1_nonneg hqb_le
  rw [repairedTrapezoidalInflow_apply]
  split_ifs with h0 h1 hpe h2
  · have htpe0 : P.tpe = 0 := le_antisymm (ht.1.trans h0) (ht1_nn.trans ht1_le)
    have ht10 : (qp - P.qb) / P.a = 0 := le_antisymm (ht1_le.trans htpe0.le) ht1_nn
    have hqp : qp = P.qb := sub_eq_zero.mp ((div_eq_zero_iff.mp ht10).resolve_right P.ha.ne')
    have ht0 : t = 0 := le_antisymm h0 (ht1_nn.trans (ht1_le.trans ht.1))
    rw [ht0, htpe0, hqp]; ring
  · have htpe_eq : P.tpe = (qp - P.qb) / P.a := le_antisymm (ht.1.trans h1) ht1_le
    have ht_eq : t = (qp - P.qb) / P.a := le_antisymm h1 (ht1_le.trans ht.1)
    rw [ht_eq, htpe_eq, mul_div_cancel₀ _ P.ha.ne']; ring
  · have ht_eq : t = P.tpe := le_antisymm hpe ht.1
    rw [ht_eq]; ring
  · rfl
  · exact absurd ht.2 h2

private lemma repairedInflow_eqOn_Ici {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb_le : P.qb ≤ qp) (ht1_le : (qp - P.qb) / P.a ≤ P.tpe) (hqe_le : P.qe ≤ qp) :
    Set.EqOn (repairedTrapezoidalInflow P qp) (fun _ ↦ P.qe)
      (Set.Ici (P.tpe + (qp - P.qe) / P.b)) := by
  intro t ht
  have ht1_nn : 0 ≤ (qp - P.qb) / P.a := t1_nonneg hqb_le
  have htpe_le : P.tpe ≤ P.tpe + (qp - P.qe) / P.b := tpe_le_t2 hqe_le
  rw [repairedTrapezoidalInflow_apply]
  split_ifs with h0 h1 hpe h2
  · have ht20 : P.tpe + (qp - P.qe) / P.b = 0 :=
      le_antisymm (ht.trans h0) (ht1_nn.trans (ht1_le.trans htpe_le))
    have htpe0 : P.tpe = 0 := le_antisymm (htpe_le.trans ht20.le) (ht1_nn.trans ht1_le)
    have ht10 : (qp - P.qb) / P.a = 0 := le_antisymm (ht1_le.trans htpe0.le) ht1_nn
    have hdiv0 : (qp - P.qe) / P.b = 0 := by linarith
    have hqp_qb : qp = P.qb := sub_eq_zero.mp ((div_eq_zero_iff.mp ht10).resolve_right P.ha.ne')
    have hqp_qe : qp = P.qe := sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv0).resolve_right P.hb.ne')
    linarith
  · have ht2_eq : P.tpe + (qp - P.qe) / P.b = (qp - P.qb) / P.a :=
      le_antisymm (ht.trans h1) (ht1_le.trans htpe_le)
    have htpe_eq : P.tpe = (qp - P.qb) / P.a := le_antisymm (htpe_le.trans ht2_eq.le) ht1_le
    have hdiv0 : (qp - P.qe) / P.b = 0 := by linarith
    have hqp_qe : qp = P.qe := sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv0).resolve_right P.hb.ne')
    have ht_eq : t = (qp - P.qb) / P.a := le_antisymm h1 (ht1_le.trans (htpe_le.trans ht))
    rw [ht_eq, hqp_qe, mul_div_cancel₀ _ P.ha.ne']; ring
  · have ht2_eq : P.tpe + (qp - P.qe) / P.b = P.tpe := le_antisymm (ht.trans hpe) htpe_le
    have hdiv0 : (qp - P.qe) / P.b = 0 := by linarith
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv0).resolve_right P.hb.ne')
  · have ht_eq : t = P.tpe + (qp - P.qe) / P.b := le_antisymm h2 ht
    rw [ht_eq, add_sub_cancel_left, mul_div_cancel₀ _ P.hb.ne']; ring
  · rfl

/-- The repaired trapezoidal upstream inflow profile `t ↦ q(0, t)` is continuous on `ℝ`
whenever the trapezoidal breakpoints are ordered (`q_b ≤ q_p`, `(q_p - q_b) / a ≤ t_{pe}`,
and `q_e ≤ q_p`). -/
theorem repairedTrapezoidalInflow_continuous {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb_le : P.qb ≤ qp) (ht1_le : (qp - P.qb) / P.a ≤ P.tpe) (hqe_le : P.qe ≤ qp) :
    Continuous (repairedTrapezoidalInflow P qp) := by
  let t1 : ℝ := (qp - P.qb) / P.a
  let t2 : ℝ := P.tpe + (qp - P.qe) / P.b
  have h1 : ContinuousOn (repairedTrapezoidalInflow P qp) (Set.Iic 0) :=
    continuousOn_const.congr (repairedInflow_eqOn_Iic qp)
  have h2 : ContinuousOn (repairedTrapezoidalInflow P qp) (Set.Icc 0 t1) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.congr
      (repairedInflow_eqOn_rampUp qp)
  have h3 : ContinuousOn (repairedTrapezoidalInflow P qp) (Set.Icc t1 P.tpe) :=
    continuousOn_const.congr (repairedInflow_eqOn_plateau hqb_le)
  have h4 : ContinuousOn (repairedTrapezoidalInflow P qp) (Set.Icc P.tpe t2) :=
    (continuous_const.sub
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.congr
      (repairedInflow_eqOn_rampDown hqb_le ht1_le)
  have h5 : ContinuousOn (repairedTrapezoidalInflow P qp) (Set.Ici t2) :=
    continuousOn_const.congr (repairedInflow_eqOn_Ici hqb_le ht1_le hqe_le)
  have h12 : ContinuousOn (repairedTrapezoidalInflow P qp) (Set.Iic 0 ∪ Set.Icc 0 t1) :=
    h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
  have h123 : ContinuousOn (repairedTrapezoidalInflow P qp)
      (Set.Iic 0 ∪ Set.Icc 0 t1 ∪ Set.Icc t1 P.tpe) :=
    h12.union_of_isClosed h3 (isClosed_Iic.union isClosed_Icc) isClosed_Icc
  have h1234 : ContinuousOn (repairedTrapezoidalInflow P qp)
      (Set.Iic 0 ∪ Set.Icc 0 t1 ∪ Set.Icc t1 P.tpe ∪ Set.Icc P.tpe t2) :=
    h123.union_of_isClosed h4
      ((isClosed_Iic.union isClosed_Icc).union isClosed_Icc) isClosed_Icc
  have hall : ContinuousOn (repairedTrapezoidalInflow P qp)
      (Set.Iic 0 ∪ Set.Icc 0 t1 ∪ Set.Icc t1 P.tpe ∪ Set.Icc P.tpe t2 ∪ Set.Ici t2) :=
    h1234.union_of_isClosed h5
      (((isClosed_Iic.union isClosed_Icc).union isClosed_Icc).union isClosed_Icc) isClosed_Ici
  have huniv :
      Set.Iic 0 ∪ Set.Icc 0 t1 ∪ Set.Icc t1 P.tpe ∪ Set.Icc P.tpe t2 ∪ Set.Ici t2 = Set.univ := by
    have ht1_nn : 0 ≤ t1 := t1_nonneg hqb_le
    have htpe_le : P.tpe ≤ t2 := tpe_le_t2 hqe_le
    ext t
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    by_cases h0 : t ≤ 0
    · exact Or.inl (Or.inl (Or.inl (Or.inl h0)))
    · push Not at h0
      by_cases h_1 : t ≤ t1
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h0.le, h_1⟩)))
      · push Not at h_1
        by_cases h_pe : t ≤ P.tpe
        · exact Or.inl (Or.inl (Or.inr ⟨h_1.le, h_pe⟩))
        · push Not at h_pe
          by_cases h_2 : t ≤ t2
          · exact Or.inl (Or.inr ⟨h_pe.le, h_2⟩)
          · push Not at h_2
            exact Or.inr h_2.le
  rw [huniv] at hall
  exact continuousOn_univ.mp hall

/-- The repaired trapezoidal upstream inflow `q(0, t)` is everywhere non-negative when
`q_b ≤ q_p`. -/
theorem repairedTrapezoidalInflow_nonneg {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb_le : P.qb ≤ qp) (t : ℝ) :
    0 ≤ repairedTrapezoidalInflow P qp t := by
  have hqp_nn : 0 ≤ qp := P.hqb.trans hqb_le
  simp only [repairedTrapezoidalInflow_apply]
  split_ifs with h0 h1 hpe h2
  · exact P.hqb
  · have ht_nn : 0 ≤ t := le_of_not_ge h0
    have ha_nn : 0 ≤ P.a * t := mul_nonneg P.ha.le ht_nn
    linarith [P.hqb]
  · exact hqp_nn
  · have htpe_lt : P.tpe < t := lt_of_not_ge hpe
    have hb_le : P.b * (t - P.tpe) ≤ qp - P.qe := by
      have hsub : t - P.tpe ≤ (qp - P.qe) / P.b := by linarith
      exact (le_div_iff₀' P.hb).mp hsub
    linarith [P.hqe]
  · exact P.hqe

/-- Normalization `N(0, 0) = 0` of the cumulative upstream inflow. -/
theorem repairedCumInflow_zero (P : TrapezoidalDemandParams) (qp : ℝ) :
    repairedCumInflow P qp 0 = 0 := by
  simp [repairedCumInflow_apply]

private lemma repairedCumInflow_eqOn_Iic {P : TrapezoidalDemandParams} (qp : ℝ) :
    Set.EqOn (repairedCumInflow P qp) (fun t ↦ P.qb * t) (Set.Iic 0) := by
  intro t ht
  rw [repairedCumInflow_apply]
  dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp ht) h]

private lemma repairedCumInflow_eqOn_rampUp {P : TrapezoidalDemandParams} (qp : ℝ) :
    Set.EqOn (repairedCumInflow P qp) (fun t ↦ P.qb * t + P.a * t ^ 2 / 2)
      (Set.Icc 0 ((qp - P.qb) / P.a)) := by
  intro t ht
  rw [repairedCumInflow_apply]
  dsimp only
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht0),
      ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]

private lemma repairedCumInflow_eqOn_plateau {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb_le : P.qb ≤ qp) :
    Set.EqOn (repairedCumInflow P qp)
      (fun t ↦
        let t1 := (qp - P.qb) / P.a
        P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (t - t1))
      (Set.Icc ((qp - P.qb) / P.a) P.tpe) := by
  intro t ht
  have ht1_nn : 0 ≤ (qp - P.qb) / P.a := t1_nonneg hqb_le
  rw [repairedCumInflow_apply]
  dsimp only
  split_ifs with h0 h1 hpe
  · have ht1_eq : (qp - P.qb) / P.a = 0 := le_antisymm (ht.1.trans h0) ht1_nn
    have ht0 : t = 0 := le_antisymm h0 (ht1_nn.trans ht.1)
    simp [ht0, ht1_eq]
  · have ht_eq : t = (qp - P.qb) / P.a := le_antisymm h1 ht.1
    simp [ht_eq]
  · rfl
  · exact absurd ht.2 hpe
  · exact absurd ht.2 hpe

private lemma repairedCumInflow_eqOn_rampDown {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb_le : P.qb ≤ qp) (ht1_le : (qp - P.qb) / P.a ≤ P.tpe) :
    Set.EqOn (repairedCumInflow P qp)
      (fun t ↦
        let t1 := (qp - P.qb) / P.a
        P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (P.tpe - t1) +
          qp * (t - P.tpe) - P.b * (t - P.tpe) ^ 2 / 2)
      (Set.Icc P.tpe (P.tpe + (qp - P.qe) / P.b)) := by
  intro t ht
  have ht1_nn : 0 ≤ (qp - P.qb) / P.a := t1_nonneg hqb_le
  rw [repairedCumInflow_apply]
  dsimp only
  split_ifs with h0 h1 hpe h2
  · have htpe0 : P.tpe = 0 := le_antisymm (ht.1.trans h0) (ht1_nn.trans ht1_le)
    have ht10 : (qp - P.qb) / P.a = 0 := le_antisymm (ht1_le.trans htpe0.le) ht1_nn
    have ht0 : t = 0 := le_antisymm h0 (ht1_nn.trans (ht1_le.trans ht.1))
    simp [ht0, htpe0, ht10]
  · have htpe_eq : P.tpe = (qp - P.qb) / P.a := le_antisymm (ht.1.trans h1) ht1_le
    have ht_eq : t = (qp - P.qb) / P.a := le_antisymm h1 (ht1_le.trans ht.1)
    simp [ht_eq, htpe_eq]
  · have ht_eq : t = P.tpe := le_antisymm hpe ht.1
    simp [ht_eq]
  · rfl
  · exact absurd ht.2 h2

private lemma repairedCumInflow_eqOn_Ici {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb_le : P.qb ≤ qp) (ht1_le : (qp - P.qb) / P.a ≤ P.tpe) (hqe_le : P.qe ≤ qp) :
    Set.EqOn (repairedCumInflow P qp)
      (fun t ↦
        let t1 := (qp - P.qb) / P.a
        let t2 := P.tpe + (qp - P.qe) / P.b
        P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (P.tpe - t1) +
          qp * (t2 - P.tpe) - P.b * (t2 - P.tpe) ^ 2 / 2 + P.qe * (t - t2))
      (Set.Ici (P.tpe + (qp - P.qe) / P.b)) := by
  intro t ht
  have ht1_nn : 0 ≤ (qp - P.qb) / P.a := t1_nonneg hqb_le
  have htpe_le : P.tpe ≤ P.tpe + (qp - P.qe) / P.b := tpe_le_t2 hqe_le
  rw [repairedCumInflow_apply]
  dsimp only
  split_ifs with h0 h1 hpe h2
  · have ht20 : P.tpe + (qp - P.qe) / P.b = 0 :=
      le_antisymm (ht.trans h0) (ht1_nn.trans (ht1_le.trans htpe_le))
    have htpe0 : P.tpe = 0 := le_antisymm (htpe_le.trans ht20.le) (ht1_nn.trans ht1_le)
    have ht10 : (qp - P.qb) / P.a = 0 := le_antisymm (ht1_le.trans htpe0.le) ht1_nn
    have hdiv0 : (qp - P.qe) / P.b = 0 := by linarith
    have ht0 : t = 0 := le_antisymm h0 (ht1_nn.trans (ht1_le.trans (htpe_le.trans ht)))
    simp [ht0, htpe0, ht10, hdiv0]
  · have ht2_eq : P.tpe + (qp - P.qe) / P.b = (qp - P.qb) / P.a :=
      le_antisymm (ht.trans h1) (ht1_le.trans htpe_le)
    have htpe_eq : P.tpe = (qp - P.qb) / P.a := le_antisymm (htpe_le.trans ht2_eq.le) ht1_le
    have hdiv0 : (qp - P.qe) / P.b = 0 := by linarith
    have ht_eq : t = (qp - P.qb) / P.a := le_antisymm h1 (ht1_le.trans (htpe_le.trans ht))
    simp [ht_eq, htpe_eq, hdiv0]
  · have ht2_eq : P.tpe + (qp - P.qe) / P.b = P.tpe := le_antisymm (ht.trans hpe) htpe_le
    have hdiv0 : (qp - P.qe) / P.b = 0 := by linarith
    have ht_eq : t = P.tpe := le_antisymm hpe (htpe_le.trans ht)
    simp [ht_eq, hdiv0]
  · have ht_eq : t = P.tpe + (qp - P.qe) / P.b := le_antisymm h2 ht
    simp [ht_eq]
  · rfl

private lemma hasDerivWithinAt_Iic_of_Iic {f p : ℝ → ℝ} {d t b : ℝ}
    (ht : t ≤ b) (hp : HasDerivAt p d t) (heq : Set.EqOn f p (Set.Iic b)) :
    HasDerivWithinAt f d (Set.Iic t) t :=
  hp.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx ↦ heq (hx.trans ht)) (heq ht)

private lemma hasDerivWithinAt_Iic_of_Icc {f p : ℝ → ℝ} {d a b : ℝ}
    (hab : a < b) (hp : HasDerivAt p d b) (heq : Set.EqOn f p (Set.Icc a b)) :
    HasDerivWithinAt f d (Set.Iic b) b := by
  have hmem : Set.Icc a b ∈ nhdsWithin b (Set.Iic b) :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Iic b) (isOpen_Ioi.mem_nhds hab))
      fun _ hx ↦ ⟨hx.2.le, hx.1⟩
  exact hp.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hmem heq) (heq ⟨hab.le, le_rfl⟩)

private lemma hasDerivWithinAt_Iic_of_Ici {f p : ℝ → ℝ} {d c b : ℝ}
    (hcb : c < b) (hp : HasDerivAt p d b) (heq : Set.EqOn f p (Set.Ici c)) :
    HasDerivWithinAt f d (Set.Iic b) b := by
  have hmem : Set.Ici c ∈ nhdsWithin b (Set.Iic b) :=
    nhdsWithin_le_nhds
      (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hcb) fun _ hx ↦ hx.le)
  exact hp.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hmem heq) (heq hcb.le)

private lemma hasDerivWithinAt_Ici_of_Iic {f p : ℝ → ℝ} {d a c : ℝ}
    (hac : a < c) (hp : HasDerivAt p d a) (heq : Set.EqOn f p (Set.Iic c)) :
    HasDerivWithinAt f d (Set.Ici a) a := by
  have hmem : Set.Iic c ∈ nhdsWithin a (Set.Ici a) :=
    nhdsWithin_le_nhds
      (Filter.mem_of_superset (isOpen_Iio.mem_nhds hac) fun _ hx ↦ hx.le)
  exact hp.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hmem heq) (heq hac.le)

private lemma hasDerivWithinAt_Ici_of_Icc {f p : ℝ → ℝ} {d a b : ℝ}
    (hab : a < b) (hp : HasDerivAt p d a) (heq : Set.EqOn f p (Set.Icc a b)) :
    HasDerivWithinAt f d (Set.Ici a) a := by
  have hmem : Set.Icc a b ∈ nhdsWithin a (Set.Ici a) :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici a) (isOpen_Iio.mem_nhds hab))
      fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  exact hp.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hmem heq) (heq ⟨le_rfl, hab.le⟩)

private lemma hasDerivWithinAt_Ici_of_Ici {f p : ℝ → ℝ} {d c a : ℝ}
    (hca : c ≤ a) (hp : HasDerivAt p d a) (heq : Set.EqOn f p (Set.Ici c)) :
    HasDerivWithinAt f d (Set.Ici a) a :=
  hp.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx ↦ heq (hca.trans hx)) (heq hca)

/-- Fundamental-theorem-of-calculus derivative relation `d/dt N(0, t) = q(0, t)` everywhere on `ℝ`
for the repaired trapezoidal cumulative inflow. -/
theorem hasDerivAt_repairedCumInflow {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb_le : P.qb ≤ qp) (ht1_le : (qp - P.qb) / P.a ≤ P.tpe) (hqe_le : P.qe ≤ qp) (t : ℝ) :
    HasDerivAt (repairedCumInflow P qp) (repairedTrapezoidalInflow P qp t) t := by
  let t1 : ℝ := (qp - P.qb) / P.a
  let t2 : ℝ := P.tpe + (qp - P.qe) / P.b
  have hd1 : HasDerivAt (fun s : ℝ ↦ P.qb * s) P.qb t := by
    simpa using (hasDerivAt_id t).const_mul P.qb
  have hd2 : HasDerivAt (fun s : ℝ ↦ P.qb * s + P.a * s ^ 2 / 2) (P.qb + P.a * t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ P.qb * s) P.qb t := by
      simpa using (hasDerivAt_id t).const_mul P.qb
    have h2 : HasDerivAt (fun s : ℝ ↦ P.a * s ^ 2 / 2) (P.a * t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hdiv := (hsq.const_mul P.a).div_const (2 : ℝ)
      have hder : P.a * (2 * t) / 2 = P.a * t := by ring
      exact hder ▸ hdiv
    exact h1.add h2
  let c3 : ℝ := P.qb * t1 + P.a * t1 ^ 2 / 2
  have hd3 : HasDerivAt (fun s : ℝ ↦ c3 + qp * (s - t1)) qp t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - t1) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t1
    simpa using (hsub.const_mul qp).const_add c3
  let c4 : ℝ := P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (P.tpe - t1)
  have hd4 : HasDerivAt (fun s : ℝ ↦ c4 + qp * (s - P.tpe) - P.b * (s - P.tpe) ^ 2 / 2)
      (qp - P.b * (t - P.tpe)) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - P.tpe) 1 t := by
      simpa using (hasDerivAt_id t).sub_const P.tpe
    have h1 : HasDerivAt (fun s : ℝ ↦ c4 + qp * (s - P.tpe)) qp t := by
      simpa using (hsub.const_mul qp).const_add c4
    have h2 : HasDerivAt (fun s : ℝ ↦ P.b * (s - P.tpe) ^ 2 / 2) (P.b * (t - P.tpe)) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ (s - P.tpe) ^ 2) (2 * (t - P.tpe)) t := by
        have h := (hasDerivAt_pow 2 (t - P.tpe)).comp t hsub
        have hder : (2 : ℕ) * (t - P.tpe) ^ (2 - 1) * 1 = 2 * (t - P.tpe) := by norm_num
        exact hder ▸ h
      have hdiv := (hsq.const_mul P.b).div_const (2 : ℝ)
      have hder : P.b * (2 * (t - P.tpe)) / 2 = P.b * (t - P.tpe) := by ring
      exact hder ▸ hdiv
    exact h1.sub h2
  let c5 : ℝ := P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (P.tpe - t1) +
    qp * (t2 - P.tpe) - P.b * (t2 - P.tpe) ^ 2 / 2
  have hd5 : HasDerivAt (fun s : ℝ ↦ c5 + P.qe * (s - t2)) P.qe t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - t2) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t2
    simpa using (hsub.const_mul P.qe).const_add c5
  have hLeft :
      HasDerivWithinAt (repairedCumInflow P qp) (repairedTrapezoidalInflow P qp t)
        (Set.Iic t) t := by
    by_cases h0 : t ≤ 0
    · rw [repairedInflow_eqOn_Iic qp h0]
      exact hasDerivWithinAt_Iic_of_Iic h0 hd1 (repairedCumInflow_eqOn_Iic qp)
    · push Not at h0
      by_cases h1 : t ≤ t1
      · rw [repairedInflow_eqOn_rampUp qp ⟨h0.le, h1⟩]
        exact hasDerivWithinAt_Iic_of_Icc h0 hd2
          ((repairedCumInflow_eqOn_rampUp qp).mono (Set.Icc_subset_Icc_right h1))
      · push Not at h1
        by_cases hpe : t ≤ P.tpe
        · rw [repairedInflow_eqOn_plateau hqb_le ⟨h1.le, hpe⟩]
          exact hasDerivWithinAt_Iic_of_Icc h1 hd3
            ((repairedCumInflow_eqOn_plateau hqb_le).mono (Set.Icc_subset_Icc_right hpe))
        · push Not at hpe
          by_cases h2 : t ≤ t2
          · rw [repairedInflow_eqOn_rampDown hqb_le ht1_le ⟨hpe.le, h2⟩]
            exact hasDerivWithinAt_Iic_of_Icc hpe hd4
              ((repairedCumInflow_eqOn_rampDown hqb_le ht1_le).mono
                (Set.Icc_subset_Icc_right h2))
          · push Not at h2
            rw [repairedInflow_eqOn_Ici hqb_le ht1_le hqe_le h2.le]
            exact hasDerivWithinAt_Iic_of_Ici h2 hd5
              (repairedCumInflow_eqOn_Ici hqb_le ht1_le hqe_le)
  have hRight :
      HasDerivWithinAt (repairedCumInflow P qp) (repairedTrapezoidalInflow P qp t)
        (Set.Ici t) t := by
    by_cases h0 : t < 0
    · rw [repairedInflow_eqOn_Iic qp h0.le]
      exact hasDerivWithinAt_Ici_of_Iic h0 hd1 (repairedCumInflow_eqOn_Iic qp)
    · push Not at h0
      by_cases h1 : t < t1
      · rw [repairedInflow_eqOn_rampUp qp ⟨h0, h1.le⟩]
        exact hasDerivWithinAt_Ici_of_Icc h1 hd2
          ((repairedCumInflow_eqOn_rampUp qp).mono (Set.Icc_subset_Icc_left h0))
      · push Not at h1
        by_cases hpe : t < P.tpe
        · rw [repairedInflow_eqOn_plateau hqb_le ⟨h1, hpe.le⟩]
          exact hasDerivWithinAt_Ici_of_Icc hpe hd3
            ((repairedCumInflow_eqOn_plateau hqb_le).mono (Set.Icc_subset_Icc_left h1))
        · push Not at hpe
          by_cases h2 : t < t2
          · rw [repairedInflow_eqOn_rampDown hqb_le ht1_le ⟨hpe, h2.le⟩]
            exact hasDerivWithinAt_Ici_of_Icc h2 hd4
              ((repairedCumInflow_eqOn_rampDown hqb_le ht1_le).mono
                (Set.Icc_subset_Icc_left hpe))
          · push Not at h2
            rw [repairedInflow_eqOn_Ici hqb_le ht1_le hqe_le h2]
            exact hasDerivWithinAt_Ici_of_Ici h2 hd5
              (repairedCumInflow_eqOn_Ici hqb_le ht1_le hqe_le)
  have hUniv :
      HasDerivWithinAt (repairedCumInflow P qp) (repairedTrapezoidalInflow P qp t)
        Set.univ t :=
    (Set.Iic_union_Ici (a := t)) ▸ hLeft.union hRight
  exact hasDerivWithinAt_univ.mp hUniv

/-- The repaired cumulative upstream inflow `t ↦ N(0, t)` is monotone non-decreasing on `ℝ`. -/
theorem repairedCumInflow_mono {P : TrapezoidalDemandParams} {qp : ℝ}
    (hqb_le : P.qb ≤ qp) (ht1_le : (qp - P.qb) / P.a ≤ P.tpe) (hqe_le : P.qe ≤ qp) :
    Monotone (repairedCumInflow P qp) :=
  monotone_of_deriv_nonneg
    (fun t ↦ (hasDerivAt_repairedCumInflow hqb_le ht1_le hqe_le t).differentiableAt)
    (fun t ↦ by
      rw [(hasDerivAt_repairedCumInflow hqb_le ht1_le hqe_le t).deriv]
      exact repairedTrapezoidalInflow_nonneg hqb_le t)

/-! ## Legendre-Fenchel Rate and Newell-Lax-Hopf Variational Principle -/

/-- Legendre-Fenchel rate identity `R(w) = sup_{k ∈ [0, 1]} (k(1 - k) - w k)` for wave speeds
`w ≥ -1` in the normalized Greenshields fundamental diagram. -/
theorem greenshieldsLegendreFlux_eq_sSup {w : ℝ} (hw : -1 ≤ w) :
    greenshieldsLegendreFlux w =
      sSup { y : ℝ | ∃ k ∈ Set.Icc (0 : ℝ) 1, y = k * (1 - k) - w * k } := by
  let S : Set ℝ := { y : ℝ | ∃ k ∈ Set.Icc (0 : ℝ) 1, y = k * (1 - k) - w * k }
  have hS_ne : S.Nonempty := ⟨0, 0, ⟨le_rfl, zero_le_one⟩, by ring⟩
  have hS_bdd : BddAbove S := by
    refine ⟨1 + |w|, ?_⟩
    rintro y ⟨k, hk, rfl⟩
    have h1 : k * (1 - k) ≤ 1 := by nlinarith [hk.1, hk.2]
    have h2 : -w * k ≤ |w| := by
      calc
        -w * k ≤ |-w * k| := le_abs_self _
        _ = |w| * |k| := by rw [abs_mul, abs_neg]
        _ ≤ |w| * 1 := mul_le_mul_of_nonneg_left
            (by rw [abs_of_nonneg hk.1]; exact hk.2) (abs_nonneg w)
        _ = |w| := mul_one _
    linarith
  simp only [greenshieldsLegendreFlux_apply]
  split_ifs with hw1
  · refine le_antisymm ?_ ?_
    · refine le_csSup hS_bdd ⟨(1 - w) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      ring
    · refine csSup_le hS_ne ?_
      rintro y ⟨k, _, rfl⟩
      have hsq : 0 ≤ (k - (1 - w) / 2) ^ 2 := sq_nonneg _
      linarith
  · push Not at hw1
    refine le_antisymm ?_ ?_
    · exact le_csSup hS_bdd ⟨0, ⟨le_rfl, zero_le_one⟩, by ring⟩
    · refine csSup_le hS_ne ?_
      rintro y ⟨k, hk, rfl⟩
      nlinarith [hk.1, hk.2]

/-- Supporting upper bound for Lemma 2.1 (`Reliability_KinematicFlow.tex:154-157`): the
Newell-Lax-Hopf variational cumulative count `N(x, t)` does not exceed the characteristic candidate
`N(0, s) + (t - s) R(x / (t - s))` for any `s < t`. Combined with characteristic attainment,
`lemma_2_1_newell_integral_conservation` establishes satisfaction of the integral conservation law
Eq. (1). -/
theorem lemma_2_1_newell_variational_le {N0 : ℝ → ℝ} {x t s : ℝ}
    (hbdd : BddBelow { y : ℝ | ∃ s' < t, y = newellCharCount N0 x t s' }) (hs : s < t) :
    newellVariationalCount N0 x t ≤ newellCharCount N0 x t s :=
  csInf_le hbdd ⟨s, hs, rfl⟩

/-- Supporting infimum attainment lemma for Lemma 2.1 (`Reliability_KinematicFlow.tex:154-157`):
if an upstream emission time `s₀ < t` attains the minimum candidate count over all `s < t`, then
`newellVariationalCount N0 x t` equals `newellCharCount N0 x t s₀`. See
`lemma_2_1_newell_integral_conservation` and `lemma_2_1_newell_classical_conservation` for the
conservation-law conclusions of Lemma 2.1. -/
theorem lemma_2_1_newell_characteristic_attains {N0 : ℝ → ℝ} {x t s₀ : ℝ} (hs₀ : s₀ < t)
    (hmin : ∀ s < t, newellCharCount N0 x t s₀ ≤ newellCharCount N0 x t s) :
    newellVariationalCount N0 x t = newellCharCount N0 x t s₀ := by
  have hne : { y : ℝ | ∃ s < t, y = newellCharCount N0 x t s }.Nonempty :=
    ⟨newellCharCount N0 x t s₀, s₀, hs₀, rfl⟩
  have hbdd : BddBelow { y : ℝ | ∃ s < t, y = newellCharCount N0 x t s } := by
    refine ⟨newellCharCount N0 x t s₀, ?_⟩
    rintro y ⟨s, hs, rfl⟩
    exact hmin s hs
  refine le_antisymm (csInf_le hbdd ⟨s₀, hs₀, rfl⟩) (le_csInf hne ?_)
  rintro y ⟨s, hs, rfl⟩
  exact hmin s hs

/-- Derivative of the normalized Greenshields Legendre-Fenchel rate `R(w) = (1 - w) ^ 2 / 4`
for wave speeds `w < 1`: `R'(w) = -(1 - w) / 2`. -/
theorem greenshieldsLegendreFlux_hasDerivAt {w : ℝ} (hw : w < 1) :
    HasDerivAt greenshieldsLegendreFlux (-(1 - w) / 2) w := by
  have hpoly : HasDerivAt (fun w' : ℝ ↦ (1 - w') ^ 2 / 4) (-(1 - w) / 2) w := by
    have hsub : HasDerivAt (fun w' : ℝ ↦ 1 - w') (-1) w := by
      simpa using (hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id' w)
    have hsq : HasDerivAt (fun w' : ℝ ↦ (1 - w') ^ 2) ((2 : ℝ) * (1 - w) ^ (2 - 1) * (-1)) w :=
      (hasDerivAt_pow 2 (1 - w)).comp w hsub
    have hdiv := hsq.div_const (4 : ℝ)
    have hder : (2 : ℝ) * (1 - w) ^ (2 - 1) * (-1) / 4 = -(1 - w) / 2 := by ring
    exact hder ▸ hdiv
  refine hpoly.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Iio.mem_nhds hw] with w' hw'
  rw [greenshieldsLegendreFlux_apply, ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hw') h]

/-- Legendre-Fenchel duality identity for the normalized Greenshields rate at `w < 1`:
with `k = (1 - w) / 2` and `R'(w) = -(1 - w) / 2`, `R(w) - w * R'(w) = Q(k)`. -/
theorem greenshieldsLegendreFlux_sub_mul_deriv {w : ℝ} (hw : w < 1) :
    greenshieldsLegendreFlux w - w * (-(1 - w) / 2) =
      TrafficNetwork.greenshieldsFlux 1 1 ((1 - w) / 2) := by
  rw [greenshieldsLegendreFlux_apply, ite_eq_left_iff.mpr fun h ↦ absurd hw.le h,
    TrafficNetwork.greenshieldsFlux_apply]
  ring

private lemma hasDerivAt_mul_greenshieldsLegendreFlux {x u : ℝ} (hu : 0 < u)
    (hw : x / u < 1) :
    HasDerivAt (fun u' ↦ u' * greenshieldsLegendreFlux (x / u'))
      (TrafficNetwork.greenshieldsFlux 1 1 ((1 - x / u) / 2)) u := by
  have hdiv : HasDerivAt (fun u' : ℝ ↦ x / u') (-x / u ^ 2) u := by
    have h := (hasDerivAt_const u x).fun_div (hasDerivAt_id' u) hu.ne'
    have hder : (0 * u - x * 1) / u ^ 2 = -x / u ^ 2 := by ring
    exact hder ▸ h
  have hR := (greenshieldsLegendreFlux_hasDerivAt hw).comp u hdiv
  have hprod := (hasDerivAt_id' u).mul hR
  have hder :
      1 * greenshieldsLegendreFlux (x / u) + u * (-(1 - x / u) / 2 * (-x / u ^ 2)) =
        TrafficNetwork.greenshieldsFlux 1 1 ((1 - x / u) / 2) := by
    rw [← greenshieldsLegendreFlux_sub_mul_deriv hw]
    have hne : u ≠ 0 := hu.ne'
    field_simp [hne]
    ring
  exact hder ▸ hprod

/-- Spatial partial derivative of the Newell-Lax-Hopf characteristic count along `s < t` with
`x / (t - s) < 1`: `∂/∂x [N(0, s) + (t - s) R(x / (t - s))] = -k₀`, where
`k₀ = (1 - x / (t - s)) / 2`. -/
theorem newellCharCount_hasDerivAt_x {N0 : ℝ → ℝ} {x t s : ℝ}
    (hs : s < t) (hw : x / (t - s) < 1) :
    HasDerivAt (fun x' ↦ newellCharCount N0 x' t s) (-((1 - x / (t - s)) / 2)) x := by
  have hts : t - s ≠ 0 := (sub_pos.mpr hs).ne'
  have hdiv : HasDerivAt (fun x' : ℝ ↦ x' / (t - s)) (1 / (t - s)) x := by
    simpa using (hasDerivAt_id x).div_const (t - s)
  have hR := ((greenshieldsLegendreFlux_hasDerivAt hw).comp x hdiv).const_mul (t - s)
  have hadd := hR.const_add (N0 s)
  have hder : (t - s) * (-(1 - x / (t - s)) / 2 * (1 / (t - s))) =
      -((1 - x / (t - s)) / 2) := by
    field_simp [hts]
  simpa only [newellCharCount_apply, Function.comp_apply] using hder ▸ hadd

/-- Temporal partial derivative of the Newell-Lax-Hopf characteristic count along `s < t` with
`x / (t - s) < 1`: `∂/∂t [N(0, s) + (t - s) R(x / (t - s))] = Q(k₀)`, where
`k₀ = (1 - x / (t - s)) / 2`. -/
theorem newellCharCount_hasDerivAt_t {N0 : ℝ → ℝ} {x t s : ℝ}
    (hs : s < t) (hw : x / (t - s) < 1) :
    HasDerivAt (fun t' ↦ newellCharCount N0 x t' s)
      (TrafficNetwork.greenshieldsFlux 1 1 ((1 - x / (t - s)) / 2)) t := by
  have hsub : HasDerivAt (fun t' : ℝ ↦ t' - s) 1 t := by
    simpa using (hasDerivAt_id t).sub_const s
  have hcomp := (hasDerivAt_mul_greenshieldsLegendreFlux (sub_pos.mpr hs) hw).comp t hsub
  have hadd := hcomp.const_add (N0 s)
  simpa only [newellCharCount_apply, Function.comp_apply, mul_one] using hadd

/-- Emission-time partial derivative of the Newell-Lax-Hopf characteristic count along `s < t`
with `x / (t - s) < 1`: if `N(0, ·)` has derivative `q₀` at `s`, then
`∂/∂s [N(0, s) + (t - s) R(x / (t - s))] = q₀ - Q(k₀)`, where `k₀ = (1 - x / (t - s)) / 2`. -/
theorem newellCharCount_hasDerivAt_s {N0 : ℝ → ℝ} {x t s q₀ : ℝ}
    (hs : s < t) (hw : x / (t - s) < 1) (hN0 : HasDerivAt N0 q₀ s) :
    HasDerivAt (fun s' ↦ newellCharCount N0 x t s')
      (q₀ - TrafficNetwork.greenshieldsFlux 1 1 ((1 - x / (t - s)) / 2)) s := by
  have hsub : HasDerivAt (fun s' : ℝ ↦ t - s') (-1) s := by
    simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id' s)
  have hcomp := (hasDerivAt_mul_greenshieldsLegendreFlux (sub_pos.mpr hs) hw).comp s hsub
  have hadd := hN0.add hcomp
  have hder : q₀ + TrafficNetwork.greenshieldsFlux 1 1 ((1 - x / (t - s)) / 2) * (-1) =
      q₀ - TrafficNetwork.greenshieldsFlux 1 1 ((1 - x / (t - s)) / 2) := by
    ring
  simpa only [newellCharCount_apply, Function.comp_apply] using hder ▸ hadd

private lemma newell_hasDerivAt_x_of_differentiable {N0 : ℝ → ℝ} {x t s₀ : ℝ}
    (hs₀ : s₀ < t) (hw : x / (t - s₀) < 1)
    (hatt : newellVariationalCount N0 x t = newellCharCount N0 x t s₀)
    (hbdd : ∀ᶠ x' in nhds x,
      BddBelow { y : ℝ | ∃ s < t, y = newellCharCount N0 x' t s })
    (hdx : DifferentiableAt ℝ (fun x' ↦ newellVariationalCount N0 x' t) x) :
    HasDerivAt (fun x' ↦ newellVariationalCount N0 x' t) (-((1 - x / (t - s₀)) / 2)) x := by
  let g : ℝ → ℝ := fun x' ↦ newellCharCount N0 x' t s₀ - newellVariationalCount N0 x' t
  have hmin : IsLocalMin g x := by
    refine Filter.Eventually.mono hbdd fun x' hx' ↦ ?_
    change newellCharCount N0 x t s₀ - newellVariationalCount N0 x t ≤
      newellCharCount N0 x' t s₀ - newellVariationalCount N0 x' t
    rw [hatt, sub_self]
    exact sub_nonneg.mpr (lemma_2_1_newell_variational_le hx' hs₀)
  have hchar := newellCharCount_hasDerivAt_x (N0 := N0) hs₀ hw
  have hg := hchar.sub hdx.hasDerivAt
  have hzero : -((1 - x / (t - s₀)) / 2) - deriv (fun x' ↦ newellVariationalCount N0 x' t) x = 0 :=
    hmin.hasDerivAt_eq_zero hg
  have hdeq : deriv (fun x' ↦ newellVariationalCount N0 x' t) x = -((1 - x / (t - s₀)) / 2) := by
    linarith
  exact hdeq ▸ hdx.hasDerivAt

private lemma newell_hasDerivAt_t_of_differentiable {N0 : ℝ → ℝ} {x t s₀ : ℝ}
    (hs₀ : s₀ < t) (hw : x / (t - s₀) < 1)
    (hatt : newellVariationalCount N0 x t = newellCharCount N0 x t s₀)
    (hbdd : ∀ᶠ t' in nhds t,
      BddBelow { y : ℝ | ∃ s < t', y = newellCharCount N0 x t' s })
    (hdt : DifferentiableAt ℝ (fun t' ↦ newellVariationalCount N0 x t') t) :
    HasDerivAt (fun t' ↦ newellVariationalCount N0 x t')
      (TrafficNetwork.greenshieldsFlux 1 1 ((1 - x / (t - s₀)) / 2)) t := by
  let g : ℝ → ℝ := fun t' ↦ newellCharCount N0 x t' s₀ - newellVariationalCount N0 x t'
  have hmin : IsLocalMin g t := by
    refine Filter.Eventually.mono (hbdd.and (isOpen_Ioi.mem_nhds hs₀)) fun t' ht' ↦ ?_
    change newellCharCount N0 x t s₀ - newellVariationalCount N0 x t ≤
      newellCharCount N0 x t' s₀ - newellVariationalCount N0 x t'
    rw [hatt, sub_self]
    exact sub_nonneg.mpr (lemma_2_1_newell_variational_le ht'.1 ht'.2)
  have hchar := newellCharCount_hasDerivAt_t (N0 := N0) hs₀ hw
  have hg := hchar.sub hdt.hasDerivAt
  have hzero : TrafficNetwork.greenshieldsFlux 1 1 ((1 - x / (t - s₀)) / 2) -
      deriv (fun t' ↦ newellVariationalCount N0 x t') t = 0 :=
    hmin.hasDerivAt_eq_zero hg
  have hdeq : deriv (fun t' ↦ newellVariationalCount N0 x t') t =
      TrafficNetwork.greenshieldsFlux 1 1 ((1 - x / (t - s₀)) / 2) := by
    linarith
  exact hdeq ▸ hdt.hasDerivAt

/-- Spatial and temporal partial derivatives of the Newell-Lax-Hopf variational count `N(x, t)`
(`Reliability_KinematicFlow.tex:154-157`) at a differentiability point
attained by characteristic `s₀ < t` with `x / (t - s₀) < 1`: comparing with
`newellCharCount N0 · · s₀` via `IsLocalMin` forces `∂N/∂x = -k₀` and `∂N/∂t = Q(k₀)` for
`k₀ = (1 - x / (t - s₀)) / 2`. -/
theorem lemma_2_1_newell_derivs_of_differentiable {N0 : ℝ → ℝ} {x t s₀ : ℝ}
    (hs₀ : s₀ < t) (hw : x / (t - s₀) < 1)
    (hatt : newellVariationalCount N0 x t = newellCharCount N0 x t s₀)
    (hbdd : ∀ᶠ p : ℝ × ℝ in nhds (x, t),
      BddBelow { y : ℝ | ∃ s < p.2, y = newellCharCount N0 p.1 p.2 s })
    (hdx : DifferentiableAt ℝ (fun x' ↦ newellVariationalCount N0 x' t) x)
    (hdt : DifferentiableAt ℝ (fun t' ↦ newellVariationalCount N0 x t') t) :
    HasDerivAt (fun x' ↦ newellVariationalCount N0 x' t) (-((1 - x / (t - s₀)) / 2)) x ∧
      HasDerivAt (fun t' ↦ newellVariationalCount N0 x t')
        (TrafficNetwork.greenshieldsFlux 1 1 ((1 - x / (t - s₀)) / 2)) t := by
  have hbdd_x : ∀ᶠ x' in nhds x,
      BddBelow { y : ℝ | ∃ s < t, y = newellCharCount N0 x' t s } :=
    ((continuous_id.prodMk continuous_const).tendsto x).eventually hbdd
  have hbdd_t : ∀ᶠ t' in nhds t,
      BddBelow { y : ℝ | ∃ s < t', y = newellCharCount N0 x t' s } :=
    ((continuous_const.prodMk continuous_id).tendsto t).eventually hbdd
  exact ⟨newell_hasDerivAt_x_of_differentiable hs₀ hw hatt hbdd_x hdx,
    newell_hasDerivAt_t_of_differentiable hs₀ hw hatt hbdd_t hdt⟩

/-- Envelope-theorem derivative formula for the Newell-Lax-Hopf variational count `N(x, t)`
(`Reliability_KinematicFlow.tex:154-157`): if a differentiable
characteristic selector `sStar x' t'` attains `N(x', t')` near `(x, t)`, `N0` has derivative
`q₀` at `s₀ = sStar x t`, `s₀ < t`, `x / (t - s₀) < 1`, and the candidate set at `(x, t)` is
bounded below, then optimality of `s₀` annihilates the `∂/∂s` term (`q₀ = Q(k₀)`) and yields
`∂N/∂x(x, t) = -k₀` and `∂N/∂t(x, t) = Q(k₀)` for `k₀ = (1 - x / (t - s₀)) / 2`. -/
theorem lemma_2_1_newell_envelope_derivs {N0 : ℝ → ℝ} {sStar : ℝ → ℝ → ℝ} {x t q₀ : ℝ}
    (hs₀ : sStar x t < t) (hw : x / (t - sStar x t) < 1)
    (hbdd : BddBelow { y : ℝ | ∃ s < t, y = newellCharCount N0 x t s })
    (hatt_x : ∀ᶠ x' in nhds x,
      newellVariationalCount N0 x' t = newellCharCount N0 x' t (sStar x' t))
    (hatt_t : ∀ᶠ t' in nhds t,
      newellVariationalCount N0 x t' = newellCharCount N0 x t' (sStar x t'))
    (hN0 : HasDerivAt N0 q₀ (sStar x t))
    (hdx : DifferentiableAt ℝ (fun x' ↦ sStar x' t) x)
    (hdt : DifferentiableAt ℝ (fun t' ↦ sStar x t') t) :
    HasDerivAt (fun x' ↦ newellVariationalCount N0 x' t)
        (-((1 - x / (t - sStar x t)) / 2)) x ∧
      HasDerivAt (fun t' ↦ newellVariationalCount N0 x t')
        (TrafficNetwork.greenshieldsFlux 1 1 ((1 - x / (t - sStar x t)) / 2)) t := by
  let s₀ := sStar x t
  let k₀ := (1 - x / (t - s₀)) / 2
  let qChar := TrafficNetwork.greenshieldsFlux 1 1 k₀
  have hatt₀ : newellVariationalCount N0 x t = newellCharCount N0 x t s₀ := hatt_x.self_of_nhds
  have hmin_s : IsLocalMin (fun s ↦ newellCharCount N0 x t s) s₀ := by
    refine Filter.Eventually.mono (isOpen_Iio.mem_nhds hs₀) fun s hs ↦ ?_
    change newellCharCount N0 x t s₀ ≤ newellCharCount N0 x t s
    rw [← hatt₀]
    exact lemma_2_1_newell_variational_le hbdd hs
  have hds_char := newellCharCount_hasDerivAt_s (N0 := N0) hs₀ hw hN0
  have hq0 : q₀ - qChar = 0 := hmin_s.hasDerivAt_eq_zero hds_char
  have hts₀ : t - s₀ ≠ 0 := (sub_pos.mpr hs₀).ne'
  have hUx_open : IsOpen { p : ℝ × ℝ | p.2 < t ∧ p.1 < t - p.2 } :=
    (isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt continuous_fst (continuous_const.sub continuous_snd))
  have hUx_mem : (x, s₀) ∈ { p : ℝ × ℝ | p.2 < t ∧ p.1 < t - p.2 } :=
    ⟨hs₀, (div_lt_one (sub_pos.mpr hs₀)).mp hw⟩
  let Fx : ℝ × ℝ → ℝ := fun p ↦ newellCharCount N0 p.1 t p.2
  have hFx_ev : Fx =ᶠ[nhds (x, s₀)]
      fun p ↦ N0 p.2 + (t - p.2) * ((1 - p.1 / (t - p.2)) ^ 2 / 4) := by
    filter_upwards [hUx_open.mem_nhds hUx_mem] with p hp
    have hpw : p.1 / (t - p.2) ≤ 1 := ((div_lt_one (sub_pos.mpr hp.1)).mpr hp.2).le
    dsimp only [Fx]
    rw [newellCharCount_apply, greenshieldsLegendreFlux_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hpw h]
  have hFx_diff : DifferentiableAt ℝ Fx (x, s₀) := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hFx_ev
    have hN0d : DifferentiableAt ℝ N0 s₀ := hN0.differentiableAt
    fun_prop (disch := exact hts₀)
  have hDFx := hFx_diff.hasFDerivAt
  have hDFx_10 : fderiv ℝ Fx (x, s₀) (1, 0) = -k₀ := by
    have h1 := hDFx.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x s₀))
    exact h1.unique (newellCharCount_hasDerivAt_x (N0 := N0) hs₀ hw)
  have hDFx_01 : fderiv ℝ Fx (x, s₀) (0, 1) = 0 := by
    have h1 := hDFx.comp_hasDerivAt s₀ ((hasDerivAt_const s₀ x).prodMk (hasDerivAt_id' s₀))
    exact (h1.unique hds_char).trans hq0
  have hcomp_x : HasDerivAt (fun x' ↦ Fx (x', sStar x' t)) (-k₀) x := by
    have h1 := hDFx.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk hdx.hasDerivAt)
    have hdec : (1, deriv (fun x' ↦ sStar x' t) x) =
        (1, (0 : ℝ)) + deriv (fun x' ↦ sStar x' t) x • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hval : fderiv ℝ Fx (x, s₀) (1, deriv (fun x' ↦ sStar x' t) x) = -k₀ := by
      rw [hdec, map_add, map_smul, smul_eq_mul, hDFx_10, hDFx_01, mul_zero, add_zero]
    simpa only [Function.comp_apply] using hval ▸ h1
  have hNx : HasDerivAt (fun x' ↦ newellVariationalCount N0 x' t) (-k₀) x :=
    hcomp_x.congr_of_eventuallyEq hatt_x
  have hVt_open : IsOpen { p : ℝ × ℝ | p.2 < p.1 ∧ x < p.1 - p.2 } :=
    (isOpen_lt continuous_snd continuous_fst).inter
      (isOpen_lt continuous_const (continuous_fst.sub continuous_snd))
  have hVt_mem : (t, s₀) ∈ { p : ℝ × ℝ | p.2 < p.1 ∧ x < p.1 - p.2 } :=
    ⟨hs₀, (div_lt_one (sub_pos.mpr hs₀)).mp hw⟩
  let Ft : ℝ × ℝ → ℝ := fun p ↦ newellCharCount N0 x p.1 p.2
  have hFt_ev : Ft =ᶠ[nhds (t, s₀)]
      fun p ↦ N0 p.2 + (p.1 - p.2) * ((1 - x / (p.1 - p.2)) ^ 2 / 4) := by
    filter_upwards [hVt_open.mem_nhds hVt_mem] with p hp
    have hpw : x / (p.1 - p.2) ≤ 1 := ((div_lt_one (sub_pos.mpr hp.1)).mpr hp.2).le
    dsimp only [Ft]
    rw [newellCharCount_apply, greenshieldsLegendreFlux_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hpw h]
  have hFt_diff : DifferentiableAt ℝ Ft (t, s₀) := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hFt_ev
    have hN0d : DifferentiableAt ℝ N0 s₀ := hN0.differentiableAt
    fun_prop (disch := exact hts₀)
  have hDFt := hFt_diff.hasFDerivAt
  have hDFt_10 : fderiv ℝ Ft (t, s₀) (1, 0) = qChar := by
    have h1 := hDFt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s₀))
    exact h1.unique (newellCharCount_hasDerivAt_t (N0 := N0) hs₀ hw)
  have hDFt_01 : fderiv ℝ Ft (t, s₀) (0, 1) = 0 := by
    have h1 := hDFt.comp_hasDerivAt s₀ ((hasDerivAt_const s₀ t).prodMk (hasDerivAt_id' s₀))
    exact (h1.unique hds_char).trans hq0
  have hcomp_t : HasDerivAt (fun t' ↦ Ft (t', sStar x t')) qChar t := by
    have h1 := hDFt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hdt.hasDerivAt)
    have hdec : (1, deriv (fun t' ↦ sStar x t') t) =
        (1, (0 : ℝ)) + deriv (fun t' ↦ sStar x t') t • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hval : fderiv ℝ Ft (t, s₀) (1, deriv (fun t' ↦ sStar x t') t) = qChar := by
      rw [hdec, map_add, map_smul, smul_eq_mul, hDFt_10, hDFt_01, mul_zero, add_zero]
    simpa only [Function.comp_apply] using hval ▸ h1
  have hNt : HasDerivAt (fun t' ↦ newellVariationalCount N0 x t') qChar t :=
    hcomp_t.congr_of_eventuallyEq hatt_t
  exact ⟨hNx, hNt⟩

/-- Normalized Greenshields integral conservation law (Eq. (1),
`Reliability_KinematicFlow.tex:78-81`) for Lemma 2.1 (lines 154-157):
if `k t' x' = -∂N/∂x(x', t')` is spatially continuous on `[x₁, x₂]` for `t'` near `t`, and
lowest-`N` characteristics `s₁, s₂ < t` attain `N(x₁, t)` and `N(x₂, t)` with `xᵢ / (t - sᵢ) < 1`,
local lower-boundedness, and temporal differentiability of `N(xᵢ, ·)` at `t`, then
`d/dt ∫_{x₁}^{x₂} k(t, x') dx' = -(q₂ - q₁)` where `qᵢ = Q(k(t, xᵢ))` and
`k(t, xᵢ) = (1 - xᵢ / (t - sᵢ)) / 2`. -/
theorem lemma_2_1_newell_integral_conservation
    {N0 : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {x₁ x₂ t s₁ s₂ : ℝ}
    (hx : x₁ ≤ x₂)
    (hs₁ : s₁ < t) (hw₁ : x₁ / (t - s₁) < 1)
    (hs₂ : s₂ < t) (hw₂ : x₂ / (t - s₂) < 1)
    (hspatial : ∀ᶠ t' in nhds t,
      (∀ x' ∈ Set.Icc x₁ x₂,
        HasDerivAt (fun y ↦ newellVariationalCount N0 y t') (-k t' x') x') ∧
        ContinuousOn (k t') (Set.Icc x₁ x₂))
    (hatt₁ : newellVariationalCount N0 x₁ t = newellCharCount N0 x₁ t s₁)
    (hatt₂ : newellVariationalCount N0 x₂ t = newellCharCount N0 x₂ t s₂)
    (hbdd₁ : ∀ᶠ p : ℝ × ℝ in nhds (x₁, t),
      BddBelow { y : ℝ | ∃ s < p.2, y = newellCharCount N0 p.1 p.2 s })
    (hbdd₂ : ∀ᶠ p : ℝ × ℝ in nhds (x₂, t),
      BddBelow { y : ℝ | ∃ s < p.2, y = newellCharCount N0 p.1 p.2 s })
    (hdt₁ : DifferentiableAt ℝ (fun t' ↦ newellVariationalCount N0 x₁ t') t)
    (hdt₂ : DifferentiableAt ℝ (fun t' ↦ newellVariationalCount N0 x₂ t') t) :
    HasDerivAt (fun t' ↦ ∫ x' in x₁..x₂, k t' x')
        (-(TrafficNetwork.greenshieldsFlux 1 1 ((1 - x₂ / (t - s₂)) / 2) -
          TrafficNetwork.greenshieldsFlux 1 1 ((1 - x₁ / (t - s₁)) / 2))) t ∧
      k t x₁ = (1 - x₁ / (t - s₁)) / 2 ∧
      k t x₂ = (1 - x₂ / (t - s₂)) / 2 := by
  have hsp_t := hspatial.self_of_nhds
  have hdx₁_k := hsp_t.1 x₁ (Set.left_mem_Icc.mpr hx)
  have hdx₂_k := hsp_t.1 x₂ (Set.right_mem_Icc.mpr hx)
  obtain ⟨hdx₁_c, hdt₁_c⟩ := lemma_2_1_newell_derivs_of_differentiable
    hs₁ hw₁ hatt₁ hbdd₁ hdx₁_k.differentiableAt hdt₁
  obtain ⟨hdx₂_c, hdt₂_c⟩ := lemma_2_1_newell_derivs_of_differentiable
    hs₂ hw₂ hatt₂ hbdd₂ hdx₂_k.differentiableAt hdt₂
  have hk₁ : k t x₁ = (1 - x₁ / (t - s₁)) / 2 := by
    have heq := hdx₁_k.unique hdx₁_c
    linarith
  have hk₂ : k t x₂ = (1 - x₂ / (t - s₂)) / 2 := by
    have heq := hdx₂_k.unique hdx₂_c
    linarith
  have hdiff_t : HasDerivAt (fun t' ↦ newellVariationalCount N0 x₁ t' -
      newellVariationalCount N0 x₂ t')
      (-(TrafficNetwork.greenshieldsFlux 1 1 ((1 - x₂ / (t - s₂)) / 2) -
        TrafficNetwork.greenshieldsFlux 1 1 ((1 - x₁ / (t - s₁)) / 2))) t := by
    have hsub := hdt₁_c.sub hdt₂_c
    have hval : TrafficNetwork.greenshieldsFlux 1 1 ((1 - x₁ / (t - s₁)) / 2) -
        TrafficNetwork.greenshieldsFlux 1 1 ((1 - x₂ / (t - s₂)) / 2) =
        -(TrafficNetwork.greenshieldsFlux 1 1 ((1 - x₂ / (t - s₂)) / 2) -
          TrafficNetwork.greenshieldsFlux 1 1 ((1 - x₁ / (t - s₁)) / 2)) := by
      ring
    exact hval ▸ hsub
  have hev_int : (fun t' ↦ ∫ x' in x₁..x₂, k t' x') =ᶠ[nhds t]
      fun t' ↦ newellVariationalCount N0 x₁ t' - newellVariationalCount N0 x₂ t' := by
    filter_upwards [hspatial] with t' ht'
    have hu : Set.uIcc x₁ x₂ = Set.Icc x₁ x₂ := Set.uIcc_of_le hx
    have hint : IntervalIntegrable (k t') volume x₁ x₂ :=
      (hu ▸ ht'.2).intervalIntegrable
    have hder : ∀ x' ∈ Set.uIcc x₁ x₂,
        HasDerivAt (fun y ↦ -newellVariationalCount N0 y t') (k t' x') x' := by
      intro x' hx'
      rw [hu] at hx'
      have hfn := (ht'.1 x' hx').fun_neg
      rw [neg_neg] at hfn
      exact hfn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
    ring
  exact ⟨hdiff_t.congr_of_eventuallyEq hev_int, hk₁, hk₂⟩

/-- Normalized Greenshields differential conservation law (Eqs. (2)–(4),
`Reliability_KinematicFlow.tex:88-107`) for Lemma 2.1: if `N(x, t)` is
`C²` on an open spacetime rectangle `Ω ×ˢ I`, attains its Newell-Lax-Hopf minimum at a
characteristic `s₀ < t` with `x / (t - s₀) < 1` at every `(t, x) ∈ I ×ˢ Ω`, has candidate sets
bounded below on `Ω ×ˢ I`, and `k t x = -∂N/∂x(x, t)`, then `k` is a classical solution of
`∂ₜ k + ∂ₓ (Q(k)) = 0` on `I × Ω` with `Q(k) = k(1 - k)`. -/
theorem lemma_2_1_newell_classical_conservation
    {N0 : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {I Ω : Set ℝ}
    (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hN : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ newellVariationalCount N0 q.1 q.2) (Ω ×ˢ I))
    (hbdd : ∀ t ∈ I, ∀ x ∈ Ω,
      BddBelow { y : ℝ | ∃ s < t, y = newellCharCount N0 x t s })
    (hatt : ∀ t ∈ I, ∀ x ∈ Ω,
      ∃ s₀ < t, x / (t - s₀) < 1 ∧ newellVariationalCount N0 x t = newellCharCount N0 x t s₀)
    (hk : ∀ t ∈ I, ∀ x ∈ Ω,
      HasDerivAt (fun y ↦ newellVariationalCount N0 y t) (-k t x) x) :
    TauCeti.PDE.IsClassicalConservationSolution (TrafficNetwork.greenshieldsFlux 1 1) I Ω
      (fun p ↦ k p.1 p.2) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ newellVariationalCount N0 p.2 p.1
  have hF_on : ContDiffOn ℝ 2 F (I ×ˢ Ω) :=
    hN.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨hp.2, hp.1⟩
  have hpart : ∀ t' ∈ I, ∀ x' ∈ Ω,
      fderiv ℝ F (t', x') (0, 1) = -k t' x' ∧
        fderiv ℝ F (t', x') (1, 0) = TrafficNetwork.greenshieldsFlux 1 1 (k t' x') := by
    intro t' ht' x' hx'
    have hF_at : ContDiffAt ℝ 2 F (t', x') :=
      hF_on.contDiffAt ((hI.prod hΩ).mem_nhds (Set.mk_mem_prod ht' hx'))
    have hDF : HasFDerivAt F (fderiv ℝ F (t', x')) (t', x') :=
      (hF_at.differentiableAt (by simp)).hasFDerivAt
    have hslice_x := hDF.comp_hasDerivAt x' ((hasDerivAt_const x' t').prodMk (hasDerivAt_id' x'))
    have hslice_t := hDF.comp_hasDerivAt t' ((hasDerivAt_id' t').prodMk (hasDerivAt_const t' x'))
    obtain ⟨s₀, hs₀, hw, hatt₀⟩ := hatt t' ht' x' hx'
    have hbdd_at : ∀ᶠ q : ℝ × ℝ in nhds (x', t'),
        BddBelow { y : ℝ | ∃ s < q.2, y = newellCharCount N0 q.1 q.2 s } := by
      filter_upwards [(hΩ.prod hI).mem_nhds (Set.mk_mem_prod hx' ht')] with q hq
      exact hbdd q.2 hq.2 q.1 hq.1
    obtain ⟨hdx_c, hdt_c⟩ := lemma_2_1_newell_derivs_of_differentiable hs₀ hw hatt₀ hbdd_at
      hslice_x.differentiableAt hslice_t.differentiableAt
    have hk_eq : k t' x' = (1 - x' / (t' - s₀)) / 2 := by
      have heq := (hk t' ht' x' hx').unique hdx_c
      linarith
    exact ⟨hslice_x.unique (hk t' ht' x' hx'),
      (hslice_t.unique hdt_c).trans (by rw [hk_eq])⟩
  rw [TauCeti.PDE.isClassicalConservationSolution_iff]
  intro t ht x hx
  have hF_at : ContDiffAt ℝ 2 F (t, x) :=
    hF_on.contDiffAt ((hI.prod hΩ).mem_nhds (Set.mk_mem_prod ht hx))
  have hsymm : fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ F) (t, x) (0, 1) (1, 0) :=
    (hF_at.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have hDF_fderiv : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (t, x)) (t, x) :=
    ((hF_at.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by simp)).hasFDerivAt
  have hkt_raw : HasDerivAt (fun s ↦ fderiv ℝ F (s, x) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, 1)) t := by
    have hclm := hDF_fderiv.clm_apply (hasFDerivAt_const (0, 1) (t, x))
    have hc := hclm.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    refine hc.congr_deriv ?_
    simp [ContinuousLinearMap.flip_apply]
  have hkt : HasDerivAt (fun s ↦ k s x) (-(fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, 1))) t := by
    refine hkt_raw.fun_neg.congr_of_eventuallyEq ?_
    filter_upwards [hI.mem_nhds ht] with s hs
    rw [(hpart s hs x hx).1, neg_neg]
  have hqx_raw : HasDerivAt (fun y ↦ fderiv ℝ F (t, y) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (t, x) (0, 1) (1, 0)) x := by
    have hclm := hDF_fderiv.clm_apply (hasFDerivAt_const (1, 0) (t, x))
    have hc := hclm.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
    refine hc.congr_deriv ?_
    simp [ContinuousLinearMap.flip_apply]
  have hqx : HasDerivAt (fun y ↦ TrafficNetwork.greenshieldsFlux 1 1 (k t y))
      (fderiv ℝ (fderiv ℝ F) (t, x) (0, 1) (1, 0)) x := by
    refine hqx_raw.congr_of_eventuallyEq ?_
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact (hpart t ht y hy).2.symm
  refine ⟨hkt.differentiableAt, hqx.differentiableAt, ?_⟩
  rw [hkt.deriv, hqx.deriv, hsymm]
  ring

private lemma rarefactionCharCount_min {x t s : ℝ} (hx : 0 < x) (hxt : x < t) (hs : s < t) :
    newellCharCount (fun r ↦ if r ≤ 0 then 0 else (1 / 4 : ℝ) * r) x t 0 ≤
      newellCharCount (fun r ↦ if r ≤ 0 then 0 else (1 / 4 : ℝ) * r) x t s := by
  have ht : 0 < t := hx.trans hxt
  have hts : 0 < t - s := sub_pos.mpr hs
  have hw0 : x / t ≤ 1 := (div_le_one ht).mpr hxt.le
  rw [newellCharCount_apply, newellCharCount_apply, sub_zero,
    ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, zero_add, greenshieldsLegendreFlux_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hw0 h]
  by_cases hs0 : s ≤ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h, zero_add]
    have hws : x / (t - s) ≤ 1 := (div_le_one hts).mpr (by linarith)
    rw [greenshieldsLegendreFlux_apply, ite_eq_left_iff.mpr fun h ↦ absurd hws h]
    have hdiff : (t - s) * ((1 - x / (t - s)) ^ 2 / 4) - t * ((1 - x / t) ^ 2 / 4) =
        (-s) * ((t - s) * t - x ^ 2) / (4 * (t - s) * t) := by
      have htne : t ≠ 0 := ht.ne'
      have htsne : t - s ≠ 0 := hts.ne'
      field_simp [htne, htsne]
      ring
    have hnum : 0 ≤ (-s) * ((t - s) * t - x ^ 2) := by
      have hx2 : x ^ 2 < (t - s) * t := by nlinarith
      exact mul_nonneg (neg_nonneg.mpr hs0) (sub_nonneg.mpr hx2.le)
    linarith [div_nonneg hnum (by positivity : 0 ≤ 4 * (t - s) * t)]
  · push Not at hs0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs0)]
    by_cases hws : x / (t - s) ≤ 1
    · rw [greenshieldsLegendreFlux_apply, ite_eq_left_iff.mpr fun h ↦ absurd hws h]
      have hdiff : (1 / 4 : ℝ) * s + (t - s) * ((1 - x / (t - s)) ^ 2 / 4) -
          t * ((1 - x / t) ^ 2 / 4) =
          s * x ^ 2 / (4 * (t - s) * t) := by
        have htne : t ≠ 0 := ht.ne'
        have htsne : t - s ≠ 0 := hts.ne'
        field_simp [htne, htsne]
        ring
      linarith [show 0 ≤ s * x ^ 2 / (4 * (t - s) * t) by positivity]
    · push Not at hws
      rw [greenshieldsLegendreFlux_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hws),
        mul_zero, add_zero]
      have hxt_lt_s : t - x < s := by
        have := (one_lt_div hts).mp hws
        linarith
      have h1 : t * ((1 - x / t) ^ 2 / 4) = (t - x) ^ 2 / (4 * t) := by
        have htne : t ≠ 0 := ht.ne'
        field_simp [htne]
      have h2 : (t - x) ^ 2 / (4 * t) ≤ (1 / 4 : ℝ) * (t - x) := by
        rw [div_le_iff₀ (by positivity : 0 < 4 * t)]
        nlinarith
      linarith

/-- Non-trivial Greenshields centered-rarefaction witness for Lemma 2.1:
for `N0 s = if s ≤ 0 then 0 else (1/4) s` and `k(t, x) = (1 - x / t) / 2` on `(1, ∞) × (0, 1)`,
characteristic `s₀ = 0` uniquely attains `N(x, t) = (t - x)^2 / (4 t)`, `k` satisfies the
classical conservation law `∂ₜ k + ∂ₓ(Q(k)) = 0` on `(1, ∞) × (0, 1)`, and literal Eq. (1) holds
on `[1/4, 3/4]` at `t = 2` with distinct boundary fluxes `q₁ = 63 / 256 ≠ 55 / 256 = q₂`. -/
theorem lemma_2_1_greenshields_witness :
    ∃ (N0 : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (q₁ q₂ : ℝ),
      Monotone N0 ∧
      (∀ t ∈ Set.Ioi (1 : ℝ), ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        k t x ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
          newellVariationalCount N0 x t = newellCharCount N0 x t 0 ∧
          newellVariationalCount N0 x t = (t - x) ^ 2 / (4 * t)) ∧
      TauCeti.PDE.IsClassicalConservationSolution (TrafficNetwork.greenshieldsFlux 1 1)
        (Set.Ioi 1) (Set.Ioo 0 1) (fun p ↦ k p.1 p.2) ∧
      HasDerivAt (fun t' ↦ ∫ x' in (1 / 4 : ℝ)..(3 / 4 : ℝ), k t' x') (-(q₂ - q₁)) 2 ∧
      q₁ = TrafficNetwork.greenshieldsFlux 1 1 (k 2 (1 / 4)) ∧
      q₂ = TrafficNetwork.greenshieldsFlux 1 1 (k 2 (3 / 4)) ∧
      q₁ ≠ q₂ := by
  let N0 : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else (1 / 4 : ℝ) * s
  let k : ℝ → ℝ → ℝ := fun t x ↦ (1 - x / t) / 2
  let q₁ : ℝ := TrafficNetwork.greenshieldsFlux 1 1 (k 2 (1 / 4))
  let q₂ : ℝ := TrafficNetwork.greenshieldsFlux 1 1 (k 2 (3 / 4))
  have hN0_mono : Monotone N0 := by
    intro a b hab
    simp only [N0]
    split_ifs with ha hb hb <;> linarith
  have hN0_nn : ∀ s, 0 ≤ N0 s := fun s ↦ by
    simp only [N0]
    split_ifs <;> linarith
  have hbdd_all : ∀ x' t', BddBelow { y : ℝ | ∃ s < t', y = newellCharCount N0 x' t' s } := by
    intro x' t'
    refine ⟨0, ?_⟩
    rintro y ⟨s, hs, rfl⟩
    rw [newellCharCount_apply]
    refine add_nonneg (hN0_nn s) (mul_nonneg (sub_pos.mpr hs).le ?_)
    rw [greenshieldsLegendreFlux_apply]
    split_ifs <;> positivity
  have hatt_pt : ∀ {t' x' : ℝ}, 0 < x' → x' < t' →
      newellVariationalCount N0 x' t' = newellCharCount N0 x' t' 0 ∧
        newellVariationalCount N0 x' t' = (t' - x') ^ 2 / (4 * t') := by
    intro t' x' hx' hxt'
    have ht' : 0 < t' := hx'.trans hxt'
    have hatt0 : newellVariationalCount N0 x' t' = newellCharCount N0 x' t' 0 :=
      lemma_2_1_newell_characteristic_attains ht' fun s hs ↦ rarefactionCharCount_min hx' hxt' hs
    have hw : x' / t' ≤ 1 := (div_le_one ht').mpr hxt'.le
    have hval : newellCharCount N0 x' t' 0 = (t' - x') ^ 2 / (4 * t') := by
      rw [newellCharCount_apply, sub_zero]
      dsimp only [N0]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, zero_add,
        greenshieldsLegendreFlux_apply, ite_eq_left_iff.mpr fun h ↦ absurd hw h]
      have htne : t' ≠ 0 := ht'.ne'
      field_simp [htne]
    exact ⟨hatt0, hatt0.trans hval⟩
  have hk_deriv : ∀ t' ∈ Set.Ioi (1 : ℝ), ∀ x' ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun y ↦ newellVariationalCount N0 y t') (-k t' x') x' := by
    intro t' ht' x' hx'
    have hxt' : x' < t' := hx'.2.trans ht'
    have ht0 : 0 < t' := zero_lt_one.trans ht'
    have hpoly : HasDerivAt (fun y : ℝ ↦ (t' - y) ^ 2 / (4 * t')) (-k t' x') x' := by
      have hsub : HasDerivAt (fun y : ℝ ↦ t' - y) (-1) x' := by
        simpa using (hasDerivAt_const x' t').fun_sub (hasDerivAt_id' x')
      have hsq : HasDerivAt (fun y : ℝ ↦ (t' - y) ^ 2)
          ((2 : ℝ) * (t' - x') ^ (2 - 1) * (-1)) x' :=
        (hasDerivAt_pow 2 (t' - x')).comp x' hsub
      have hdiv := hsq.div_const (4 * t')
      have hder : (2 : ℝ) * (t' - x') ^ (2 - 1) * (-1) / (4 * t') = -k t' x' := by
        dsimp [k]
        have htne : t' ≠ 0 := ht0.ne'
        field_simp [htne]
        ring
      exact hder ▸ hdiv
    refine hpoly.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx'] with y hy
    exact (hatt_pt hy.1 (hy.2.trans ht')).2
  have hN_c2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ newellVariationalCount N0 q.1 q.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (1 : ℝ)) := by
    have hnum : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ 2)
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (1 : ℝ)) :=
      ((contDiff_snd.sub contDiff_fst).pow 2).contDiffOn
    have hden : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ (4 : ℝ) * q.2)
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (1 : ℝ)) :=
      (contDiff_const.mul contDiff_snd).contDiffOn
    have hdiv : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ 2 / (4 * q.2))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (1 : ℝ)) :=
      hnum.div hden fun q hq ↦ mul_ne_zero (by norm_num) (by linarith [Set.mem_Ioi.mp hq.2])
    refine hdiv.congr fun q hq ↦ ?_
    exact (hatt_pt hq.1.1 (hq.1.2.trans hq.2)).2
  have hclass : TauCeti.PDE.IsClassicalConservationSolution
      (TrafficNetwork.greenshieldsFlux 1 1) (Set.Ioi 1) (Set.Ioo 0 1) (fun p ↦ k p.1 p.2) :=
    lemma_2_1_newell_classical_conservation isOpen_Ioi isOpen_Ioo hN_c2
      (fun t _ x _ ↦ hbdd_all x t)
      (fun t ht x hx ↦ ⟨0, zero_lt_one.trans ht,
        by rw [sub_zero]; exact (div_lt_one (zero_lt_one.trans ht)).mpr (hx.2.trans ht),
        (hatt_pt hx.1 (hx.2.trans ht)).1⟩)
      hk_deriv
  have hint_t : HasDerivAt (fun t' ↦ ∫ x' in (1 / 4 : ℝ)..(3 / 4 : ℝ), k t' x')
      (-(q₂ - q₁)) 2 := by
    have hspatial : ∀ᶠ t' in nhds (2 : ℝ),
        (∀ x' ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ),
          HasDerivAt (fun y ↦ newellVariationalCount N0 y t') (-k t' x') x') ∧
          ContinuousOn (k t') (Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2)] with t' ht'
      have htne : t' ≠ 0 := by linarith [Set.mem_Ioi.mp ht']
      refine ⟨fun x' hx' ↦ hk_deriv t' ht' x' ⟨by linarith [hx'.1], by linarith [hx'.2]⟩, ?_⟩
      exact ((continuousOn_const.sub (continuousOn_id.div_const t')).div_const 2)
    have hdt_at : ∀ x' ∈ Set.Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (fun t' ↦ newellVariationalCount N0 x' t') 2 := by
      intro x' hx'
      have hev : (fun t' ↦ newellVariationalCount N0 x' t') =ᶠ[nhds (2 : ℝ)]
          fun t' ↦ (t' - x') ^ 2 / (4 * t') := by
        filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2)] with t' ht'
        exact (hatt_pt hx'.1 (hx'.2.trans ht')).2
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      fun_prop (disch := norm_num)
    have hcons := lemma_2_1_newell_integral_conservation (N0 := N0) (k := k)
      (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (1 / 4 : ℝ) / (2 - 0) < 1)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (3 / 4 : ℝ) / (2 - 0) < 1)
      hspatial
      (hatt_pt (by norm_num) (by norm_num)).1
      (hatt_pt (by norm_num) (by norm_num)).1
      (Filter.Eventually.of_forall fun p ↦ hbdd_all p.1 p.2)
      (Filter.Eventually.of_forall fun p ↦ hbdd_all p.1 p.2)
      (hdt_at (1 / 4) (by norm_num))
      (hdt_at (3 / 4) (by norm_num))
    simpa only [q₁, q₂, k, sub_zero] using hcons.1
  refine ⟨N0, k, q₁, q₂, hN0_mono, fun t ht x hx ↦ ?_, hclass, hint_t, rfl, rfl, ?_⟩
  · have hpos : 0 < x / t := div_pos hx.1 (zero_lt_one.trans ht)
    have hlt : x / t < 1 := (div_lt_one (zero_lt_one.trans ht)).mpr (hx.2.trans ht)
    exact ⟨⟨by dsimp [k]; linarith, by dsimp [k]; linarith⟩, hatt_pt hx.1 (hx.2.trans ht)⟩
  · simp only [q₁, q₂, k, TrafficNetwork.greenshieldsFlux_apply]
    norm_num

/-! ## Non-Vacuity of Standing Hypotheses -/

/-- Unconditional non-vacuity of the standing model hypotheses: exhibits a concrete
aggressive-driving Greenshields corridor `D`, a concrete trapezoidal demand parameter record `P`
whose repaired inflow is continuous and strictly positive for both support points of a
non-degenerate two-point peak flow probability distribution `μ` on `{3 / 16, 1 / 4}` with weights
`(1 / 2, 1 / 2)` having strictly positive mean and variance. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (D : FundamentalDiagramData) (P : TrapezoidalDemandParams) (μ : Measure ℝ),
      IsAggressiveDriving D ∧
      D.qbn < D.qMax ∧
      IsProbabilityMeasure μ ∧
      μ (({3 / 16, 1 / 4} : Set ℝ)ᶜ) = 0 ∧
      (0 < ∫ q, q ∂μ) ∧
      (0 < variance (fun q : ℝ ↦ q) μ) ∧
      (∀ qp ∈ ({3 / 16, 1 / 4} : Set ℝ),
        qp ≤ D.qMax ∧
        P.qe < D.qbn ∧
        Continuous (repairedTrapezoidalInflow P qp) ∧
        ∀ t : ℝ, 0 < repairedTrapezoidalInflow P qp t) := by
  let D : FundamentalDiagramData := greenshieldsDiagram 1 (1 / 8) zero_lt_one (by norm_num)
  let P : TrapezoidalDemandParams :=
    { qb := 1 / 16
      hqb := by norm_num
      qe := 1 / 16
      hqe := by norm_num
      tpe := 2
      htpe := by norm_num
      te := 3
      a := 1 / 4
      ha := by norm_num
      b := 1 / 4
      hb := by norm_num }
  let μ : Measure ℝ :=
    (1 / 2 : ENNReal) • Measure.dirac (3 / 16 : ℝ) +
      (1 / 2 : ENNReal) • Measure.dirac (1 / 4 : ℝ)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ, ENNReal.inv_two_add_inv_two]
  have hsupp : μ (({3 / 16, 1 / 4} : Set ℝ)ᶜ) = 0 := by
    have hs : MeasurableSet (({3 / 16, 1 / 4} : Set ℝ)ᶜ) :=
      (measurableSet_singleton (1 / 4 : ℝ) |>.insert (3 / 16 : ℝ)).compl
    dsimp [μ]
    rw [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ hs]
    simp
  have hint_id : Integrable (fun q : ℝ ↦ q) μ :=
    ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by norm_num))
  have hmean : ∫ q, q ∂μ = 7 / 32 := by
    have h1 : Integrable (fun q : ℝ ↦ q) ((1 / 2 : ENNReal) • Measure.dirac (3 / 16 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have h2 : Integrable (fun q : ℝ ↦ q) ((1 / 2 : ENNReal) • Measure.dirac (1 / 4 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num
  have hvar : 0 < variance (fun q : ℝ ↦ q) μ := by
    have hae : AEMeasurable (fun q : ℝ ↦ q) μ := hint_id.aemeasurable
    have h1 : Integrable (fun ω : ℝ ↦ (ω - 7 / 32) ^ 2)
        ((1 / 2 : ENNReal) • Measure.dirac (3 / 16 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have h2 : Integrable (fun ω : ℝ ↦ (ω - 7 / 32) ^ 2)
        ((1 / 2 : ENNReal) • Measure.dirac (1 / 4 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    rw [variance_eq_integral hae, hmean, integral_add_measure h1 h2,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
  have hqmax : D.qMax = 1 / 4 := greenshieldsDiagram_qMax 1 (1 / 8) zero_lt_one (by norm_num)
  have hqbn : D.qbn = 1 / 8 := rfl
  refine ⟨D, P, μ, greenshieldsDiagram_isAggressiveDriving 1 (1 / 8) zero_lt_one (by norm_num),
    ?_, hprob, hsupp, ?_, hvar, ?_⟩
  · rw [hqmax, hqbn]
    norm_num
  · rw [hmean]
    norm_num
  · intro qp hqp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hqp
    rcases hqp with rfl | rfl
    · refine ⟨by rw [hqmax]; norm_num, by rw [hqbn]; dsimp [P]; norm_num,
        repairedTrapezoidalInflow_continuous (by dsimp [P]; norm_num) (by dsimp [P]; norm_num)
          (by dsimp [P]; norm_num),
        fun t ↦ ?_⟩
      simp only [repairedTrapezoidalInflow_apply, P]
      split_ifs <;> linarith
    · refine ⟨by rw [hqmax], by rw [hqbn]; dsimp [P]; norm_num,
        repairedTrapezoidalInflow_continuous (by dsimp [P]; norm_num) (by dsimp [P]; norm_num)
          (by dsimp [P]; norm_num),
        fun t ↦ ?_⟩
      simp only [repairedTrapezoidalInflow_apply, P]
      split_ifs <;> linarith

end

end

end Papers.arxiv_2502_17359

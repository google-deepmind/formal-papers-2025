module

/-
  Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry of
  Decompression Schedules",
  arXiv:2510.17551 (v5), https://arxiv.org/abs/2510.17551.
  Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
  https://creativecommons.org/licenses/by/4.0/legalcode).
  Modifications: mathematical statements and proofs translated and formalized in Lean 4;
  no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2510_17551.DwellClarke
public import Papers.arxiv_2510_17551.DwellSchedules
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.MultiSpecies

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Multi-Species Fixed-Stop Dwell Optimization and Clarke KKT Conditions

Section 11 (`prop:multi-structure` lifting `prop:polish`, `main.tex:2318`) of Benjamin Marsh,
*The Algorithmic Geometry of Decompression Schedules* (`arXiv:2510.17551`), under standard Lean
axioms.

## Main declarations

* `MultiSpeciesFixedStops`, `msTransitFlow`, `msTransitRisk`, `msHoldFlow`, `msHoldRisk`,
  `msTransitSuffixRisk`, `msDwellRisk`, `msDwellScalarCost`: fixed-stop decompression schedules
  on the enlarged multi-species state space `EuclideanSpace ℝ (Fin m.n × InertSpecies)`.
* `locallyLipschitz_msDwellRisk`, `locallyLipschitz_msDwellScalarCost`,
  `norm_le_msDwellScalarCost`, `exists_globalMin_msDwellScalarCost`: local Lipschitz regularity,
  coercivity, and existence of optimal dwell vectors (`prop:multi-structure`, `prop:polish`).
* `clarkeKKT_of_isLocalMinOn_msDwellScalarCost`,
  `nonneg_liminf_right_msDwellScalarCost_of_isLocalMinOn`: Clarke subdifferential KKT necessary
  conditions and unconditional lower right Dini directional stationarity at local minimizers
  (`prop:multi-structure`, `prop:polish`).

## Source correspondence

* `main.tex`: Section 11, lines 2317–2319 (`prop:multi-structure`,
  lifting Section 4.5 `prop:polish` to the enlarged `(compartment, species)` state).

## Formalization notes

See `DwellPolishErratum.lean` and `README.md#formalization-notes` regarding right directional
derivatives of `dwellScalarCost` in `prop:polish`; here we state both the Clarke KKT inclusion and
the unconditional lower right Dini stationarity inequality on the multi-species state space.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology RealInnerProductSpace NNReal

namespace Papers.arxiv_2510_17551

private lemma msdp_tissueCoord_eq (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

/-! ## Multi-Species Fixed-Stop Schedules -/

/-- Fixed sequence of constant-depth decompression stops `(z_j, g_j)` and transit gas policies in
the multi-species model (`prop:multi-structure`, `prop:polish`). -/
structure MultiSpeciesFixedStops {G : Type*} [MeasurableSpace G] (m : MultiSpeciesModel G)
    (kStops : ℕ) extends FixedStopSequence m.toDecompressionModel kStops

namespace MultiSpeciesFixedStops
section Defs
variable {G : Type*} [MeasurableSpace G] {m : MultiSpeciesModel G} {kStops : ℕ}
  (seq : MultiSpeciesFixedStops m kStops)

/-- Species-`sp` inspired inert partial pressure along transit arc `r` at local time `s`. -/
def msTransitInput (r : Fin (kStops + 1)) (sp : InertSpecies) (s : ℝ) : ℝ :=
  m.inspiredSpecies sp (seq.gTrans r (seq.transitDepth r s)) (seq.transitDepth r s)

theorem msTransitInput_def (r : Fin (kStops + 1)) (sp : InertSpecies) (s : ℝ) :
    seq.msTransitInput r sp s =
      m.inspiredSpecies sp (seq.gTrans r (seq.transitDepth r s)) (seq.transitDepth r s) := by rfl

/-- Enlarged species-pressure flow along transit arc `r` at local time `s` from entry state `P`. -/
noncomputable def msTransitFlow (r : Fin (kStops + 1)) (s : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    EuclideanSpace ℝ (Fin m.n × InertSpecies) :=
  WithLp.toLp 2 fun idx =>
    tissueCoord (m.rateSpecies idx.1 idx.2) (P idx) (seq.msTransitInput r idx.2) s

@[simp, grind =] theorem msTransitFlow_apply (r : Fin (kStops + 1)) (s : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) (idx : Fin m.n × InertSpecies) :
    seq.msTransitFlow r s P idx =
      tissueCoord (m.rateSpecies idx.1 idx.2) (P idx) (seq.msTransitInput r idx.2) s := by rfl

/-- Enlarged species-pressure exit state of transit arc `r` from entry state `P`. -/
noncomputable def msTransitExit (r : Fin (kStops + 1))
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    EuclideanSpace ℝ (Fin m.n × InertSpecies) :=
  seq.msTransitFlow r (seq.transitDur r) P

theorem msTransitExit_def (r : Fin (kStops + 1))
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    seq.msTransitExit r P = seq.msTransitFlow r (seq.transitDur r) P := by rfl

/-- Integrated oversaturation risk accrued along transit arc `r` from entry state `P`. -/
noncomputable def msTransitRisk (r : Fin (kStops + 1))
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) : ℝ :=
  ∫ s in (0 : ℝ)..seq.transitDur r,
    m.runningPenalty (seq.transitDepth r s) (m.totalInertPressure (seq.msTransitFlow r s P))

theorem msTransitRisk_def (r : Fin (kStops + 1))
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    seq.msTransitRisk r P = ∫ s in (0 : ℝ)..seq.transitDur r,
      m.runningPenalty (seq.transitDepth r s) (m.totalInertPressure (seq.msTransitFlow r s P)) := by
  rfl

/-- Constant species-`sp` inspired inert pressure during hold `j`. -/
def msHoldInspired (j : Fin kStops) (sp : InertSpecies) : ℝ :=
  m.inspiredSpecies sp (seq.gStop j) (seq.zStop j)

theorem msHoldInspired_def (j : Fin kStops) (sp : InertSpecies) :
    seq.msHoldInspired j sp = m.inspiredSpecies sp (seq.gStop j) (seq.zStop j) := by rfl

/-- Exact multi-species tissue flow during hold `j` of duration `t` from entry state `P`. -/
noncomputable def msHoldFlow (j : Fin kStops) (t : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    EuclideanSpace ℝ (Fin m.n × InertSpecies) :=
  WithLp.toLp 2 fun idx =>
    seq.msHoldInspired j idx.2 +
      (P idx - seq.msHoldInspired j idx.2) * Real.exp (-m.rateSpecies idx.1 idx.2 * t)

@[simp, grind =] theorem msHoldFlow_apply (j : Fin kStops) (t : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) (idx : Fin m.n × InertSpecies) :
    seq.msHoldFlow j t P idx =
      seq.msHoldInspired j idx.2 +
        (P idx - seq.msHoldInspired j idx.2) * Real.exp (-m.rateSpecies idx.1 idx.2 * t) := by rfl

/-- Integrated oversaturation risk during hold `j` of duration `t` from entry state `P`. -/
noncomputable def msHoldRisk (j : Fin kStops) (t : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    m.runningPenalty (seq.zStop j) (m.totalInertPressure (seq.msHoldFlow j s P))

theorem msHoldRisk_def (j : Fin kStops) (t : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    seq.msHoldRisk j t P =
      ∫ s in (0 : ℝ)..t,
        m.runningPenalty (seq.zStop j) (m.totalInertPressure (seq.msHoldFlow j s P)) := by rfl

theorem msTransitInput_intervalIntegrable [Finite G] [MeasurableSingletonClass G]
    (r : Fin (kStops + 1)) (sp : InertSpecies) :
    IntervalIntegrable (seq.msTransitInput r sp) volume 0 (seq.transitDur r) := by
  have hmeas_z : Measurable (seq.transitDepth r) :=
    measurable_const.sub (measurable_const.mul measurable_id)
  have hmeas : AEStronglyMeasurable (seq.msTransitInput r sp)
      (volume.restrict (Set.Ioc 0 (seq.transitDur r))) := by
    have hfun : seq.msTransitInput r sp = fun s =>
        m.speciesFrac sp (seq.gTrans r (seq.transitDepth r s)) *
          (m.ambientPressure (seq.transitDepth r s) - m.w) :=
      funext fun s => m.inspiredSpecies_def sp _ _
    rw [hfun]
    exact (((Measurable.of_discrete : Measurable (m.speciesFrac sp)).comp
      ((seq.hgTrans_meas r).comp hmeas_z)).aestronglyMeasurable).mul
      (((continuous_const.add (continuous_const.mul
        (continuous_const.sub (continuous_const.mul continuous_id)))).sub
        continuous_const).continuousOn.aestronglyMeasurable measurableSet_Ioc)
  refine intervalIntegrable_iff.mpr (Set.uIoc_of_le (seq.transitDur_nonneg r) ▸
    MeasureTheory.Integrable.mono'
      (integrableOn_const (C := m.ambientPressure m.zMax - m.w) (by simp)) hmeas ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hm := seq.transitDepth_mem_zMax ⟨hs.1.le, hs.2⟩
  simpa only [msTransitInput, Real.norm_of_nonneg (m.inspiredSpecies_nonneg sp _ hm.1)] using
    m.inspiredSpecies_le sp hm.1 hm.2

theorem continuousOn_msTransitFlow [Finite G] [MeasurableSingletonClass G]
    (r : Fin (kStops + 1)) (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    ContinuousOn (fun s => seq.msTransitFlow r s P) (Set.Icc 0 (seq.transitDur r)) := by
  rw [← Set.uIcc_of_le (seq.transitDur_nonneg r)]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m.n × InertSpecies => ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun idx =>
      continuousOn_tissueCoord (seq.msTransitInput_intervalIntegrable r idx.2))

theorem continuousOn_msTransitIntegrand [Finite G] [MeasurableSingletonClass G]
    (r : Fin (kStops + 1)) (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    ContinuousOn (fun s =>
        m.runningPenalty (seq.transitDepth r s) (m.totalInertPressure (seq.msTransitFlow r s P)))
      (Set.Icc 0 (seq.transitDur r)) := by
  have hdepth : ContinuousOn (fun s => seq.transitDepth r s) (Set.Icc 0 (seq.transitDur r)) := by
    rw [show (fun s => seq.transitDepth r s) = fun s => seq.arcTop r - m.zDotMax * s from
      funext (seq.transitDepth_def r)]
    exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  exact m.runningPenalty_continuousOn.comp
    (hdepth.prodMk (m.continuous_totalInertPressure.comp_continuousOn
      (seq.continuousOn_msTransitFlow r P)))
    fun s hs => ⟨(seq.transitDepth_mem_zMax hs).1, trivial⟩

theorem msTransitIntegrand_intervalIntegrable [Finite G] [MeasurableSingletonClass G]
    (r : Fin (kStops + 1)) (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    IntervalIntegrable (fun s =>
        m.runningPenalty (seq.transitDepth r s) (m.totalInertPressure (seq.msTransitFlow r s P)))
      volume 0 (seq.transitDur r) :=
  ((seq.continuousOn_msTransitIntegrand r P).mono
    (Set.uIcc_of_le (seq.transitDur_nonneg r)).subset).intervalIntegrable

theorem continuous_msHoldFlow (j : Fin kStops)
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    Continuous (fun s => seq.msHoldFlow j s P) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin m.n × InertSpecies => ℝ)).comp
    (continuous_pi fun _ => continuous_const.add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))))

theorem continuous_msHoldIntegrand (j : Fin kStops)
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    Continuous (fun s =>
      m.runningPenalty (seq.zStop j) (m.totalInertPressure (seq.msHoldFlow j s P))) :=
  m.runningPenalty_continuousOn.comp_continuous
    (continuous_const.prodMk (m.continuous_totalInertPressure.comp (seq.continuous_msHoldFlow j P)))
    fun _ => ⟨seq.hzStop_nonneg j, trivial⟩

theorem msTransitRisk_nonneg (r : Fin (kStops + 1))
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    0 ≤ seq.msTransitRisk r P :=
  intervalIntegral.integral_nonneg (seq.transitDur_nonneg r) fun _ _ => m.runningPenalty_nonneg _ _

theorem msHoldRisk_nonneg (j : Fin kStops) {t : ℝ} (ht : 0 ≤ t)
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    0 ≤ seq.msHoldRisk j t P :=
  intervalIntegral.integral_nonneg ht fun _ _ => m.runningPenalty_nonneg _ _

end Defs
end MultiSpeciesFixedStops

/-! ## Multi-Species Suffix Risk, Dwell Objective, and Clarke KKT (`prop:polish`) -/

section DwellOptimization
variable {G : Type*} [MeasurableSpace G] {m : MultiSpeciesModel G} {kStops : ℕ}

/-- Suffix risk starting at entry of transit arc `r` with incoming multi-species state `P`. -/
noncomputable def msTransitSuffixRisk (seq : MultiSpeciesFixedStops m kStops)
    (τ : EuclideanSpace ℝ (Fin kStops)) (r : ℕ)
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) : ℝ :=
  if hr : r < kStops then
    let j : Fin kStops := ⟨r, hr⟩
    let xHold := seq.msTransitExit j.castSucc P
    seq.msTransitRisk j.castSucc P + seq.msHoldRisk j (τ j) xHold +
      msTransitSuffixRisk seq τ (r + 1) (seq.msHoldFlow j (τ j) xHold)
  else if r = kStops then
    let rFin : Fin (kStops + 1) := ⟨kStops, Nat.lt_succ_self kStops⟩
    seq.msTransitRisk rFin P +
      m.psi (clampNonneg (m.totalInertPressure (seq.msTransitExit rFin P)))
  else 0
termination_by kStops - r

theorem msTransitSuffixRisk_lt (seq : MultiSpeciesFixedStops m kStops)
    (τ : EuclideanSpace ℝ (Fin kStops)) {r : ℕ} (hr : r < kStops)
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    msTransitSuffixRisk seq τ r P =
      let j : Fin kStops := ⟨r, hr⟩
      let xHold := seq.msTransitExit j.castSucc P
      seq.msTransitRisk j.castSucc P + seq.msHoldRisk j (τ j) xHold +
        msTransitSuffixRisk seq τ (r + 1) (seq.msHoldFlow j (τ j) xHold) := by
  rw [msTransitSuffixRisk]; simp only [hr, dite_true]

theorem msTransitSuffixRisk_eq (seq : MultiSpeciesFixedStops m kStops)
    (τ : EuclideanSpace ℝ (Fin kStops)) (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    msTransitSuffixRisk seq τ kStops P =
      let rFin : Fin (kStops + 1) := ⟨kStops, Nat.lt_succ_self kStops⟩
      seq.msTransitRisk rFin P +
        m.psi (clampNonneg (m.totalInertPressure (seq.msTransitExit rFin P))) := by
  rw [msTransitSuffixRisk]; simp only [lt_irrefl, dite_false, ite_true]

theorem msTransitSuffixRisk_gt (seq : MultiSpeciesFixedStops m kStops)
    (τ : EuclideanSpace ℝ (Fin kStops)) {r : ℕ} (hr : kStops < r)
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    msTransitSuffixRisk seq τ r P = 0 := by
  rw [msTransitSuffixRisk]; simp only [not_lt_of_gt hr, dite_false, hr.ne', ite_false]

/-- Total multi-species risk `R(τ)` of the fixed-stop schedule with dwell vector `τ`. -/
noncomputable def msDwellRisk (seq : MultiSpeciesFixedStops m kStops)
    (τ : EuclideanSpace ℝ (Fin kStops)) : ℝ :=
  msTransitSuffixRisk seq τ 0 m.pInitSpecies

theorem msDwellRisk_def (seq : MultiSpeciesFixedStops m kStops)
    (τ : EuclideanSpace ℝ (Fin kStops)) :
    msDwellRisk seq τ = msTransitSuffixRisk seq τ 0 m.pInitSpecies := by rfl

/-- Scalarized fixed-stop dwell objective `J_λ(τ) = ∑_j τ_j + T_trans + λ R(τ)` in the
multi-species model (`prop:multi-structure`, `prop:polish`). -/
noncomputable def msDwellScalarCost (seq : MultiSpeciesFixedStops m kStops) (lam : ℝ)
    (τ : EuclideanSpace ℝ (Fin kStops)) : ℝ :=
  (∑ j : Fin kStops, τ j) + seq.fixedTransitTime + lam * msDwellRisk seq τ

theorem msDwellScalarCost_def (seq : MultiSpeciesFixedStops m kStops) (lam : ℝ)
    (τ : EuclideanSpace ℝ (Fin kStops)) :
    msDwellScalarCost seq lam τ =
      (∑ j : Fin kStops, τ j) + seq.fixedTransitTime + lam * msDwellRisk seq τ := by rfl

theorem msDwellRisk_nonneg (seq : MultiSpeciesFixedStops m kStops)
    {τ : EuclideanSpace ℝ (Fin kStops)} (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops)) :
    0 ≤ msDwellRisk seq τ := by
  have haux : ∀ d r (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)), r + d = kStops + 1 →
      0 ≤ msTransitSuffixRisk seq τ r P := by
    intro d; induction d with
    | zero =>
      intro r P hdr
      rw [msTransitSuffixRisk_gt seq τ (by omega) P]
    | succ d ih =>
      intro r P hdr
      rcases lt_trichotomy r kStops with hrk | rfl | hrk
      · rw [msTransitSuffixRisk_lt seq τ hrk P]
        exact add_nonneg (add_nonneg (seq.msTransitRisk_nonneg _ _)
          (seq.msHoldRisk_nonneg ⟨r, hrk⟩ (hτ ⟨r, hrk⟩) _)) (ih (r + 1) _ (by omega))
      · rw [msTransitSuffixRisk_eq seq τ P]
        exact add_nonneg (seq.msTransitRisk_nonneg _ _) (m.hpsi_nonneg _ (clampNonneg_mem _))
      · rw [msTransitSuffixRisk_gt seq τ hrk P]
  exact haux (kStops + 1) 0 m.pInitSpecies (by omega)

/-- `P ↦ seq.msTransitFlow r s P` is `1`-Lipschitz for `0 ≤ s`. -/
theorem lipschitzWith_one_msTransitFlow (seq : MultiSpeciesFixedStops m kStops)
    (r : Fin (kStops + 1)) {s : ℝ} (hs : 0 ≤ s) :
    LipschitzWith 1 (seq.msTransitFlow r s) := by
  refine LipschitzWith.of_dist_le_mul fun P Q => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun idx _ => ?_
  simp only [PiLp.sub_apply, MultiSpeciesFixedStops.msTransitFlow_apply, msdp_tissueCoord_eq,
    add_sub_add_right_eq_sub, ← mul_sub, mul_pow]
  have hexp : Real.exp (-m.rateSpecies idx.1 idx.2 * s) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (m.rateSpecies_pos idx.1 idx.2).le) hs
  exact mul_le_of_le_one_left (sq_nonneg _) hexp

private lemma locallyLipschitz_msHoldFlow (seq : MultiSpeciesFixedStops m kStops)
    (j : Fin kStops) :
    LocallyLipschitz
      (fun p : ℝ × EuclideanSpace ℝ (Fin m.n × InertSpecies) => seq.msHoldFlow j p.1 p.2) := by
  have hcoord : ∀ idx : Fin m.n × InertSpecies,
      ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin m.n × InertSpecies) =>
        seq.msHoldInspired j idx.2 +
          (p.2 idx - seq.msHoldInspired j idx.2) *
            Real.exp (-m.rateSpecies idx.1 idx.2 * p.1)) :=
    fun idx => contDiff_const.add
      ((((EuclideanSpace.proj (𝕜 := ℝ) idx).contDiff.comp contDiff_snd).sub contDiff_const).mul
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)))
  exact ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin m.n × InertSpecies => ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr hcoord)).locallyLipschitz

private lemma locallyLipschitz_msHoldRisk (seq : MultiSpeciesFixedStops m kStops)
    (j : Fin kStops) :
    LocallyLipschitz
      (fun p : ℝ × EuclideanSpace ℝ (Fin m.n × InertSpecies) => seq.msHoldRisk j p.1 p.2) := by
  intro ⟨t₀, P₀⟩
  let T : ℝ := |t₀| + 1
  let K_box : Set (ℝ × EuclideanSpace ℝ (Fin m.n × InertSpecies)) :=
    Set.Icc (-T) T ×ˢ Metric.closedBall P₀ 1
  let F : ℝ × EuclideanSpace ℝ (Fin m.n × InertSpecies) → ℝ :=
    fun p => m.runningPenalty (seq.zStop j) (m.totalInertPressure (seq.msHoldFlow j p.1 p.2))
  have hF_lip : LocallyLipschitz F :=
    ((convexOn_runningPenalty m.toDecompressionModel (seq.hzStop_nonneg j)).locallyLipschitz.comp
      m.lipschitzWith_totalInertPressure.locallyLipschitz).comp (locallyLipschitz_msHoldFlow seq j)
  have hK_comp : IsCompact K_box := isCompact_Icc.prod (isCompact_closedBall P₀ 1)
  obtain ⟨K_F, hKF⟩ := hF_lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK_comp
  obtain ⟨p_max, _, hp_max⟩ := hK_comp.exists_isMaxOn
    ⟨(0, P₀), ⟨by linarith [abs_nonneg t₀], by linarith [abs_nonneg t₀]⟩,
      Metric.mem_closedBall_self zero_le_one⟩ hF_lip.continuous.continuousOn
  set M_f : ℝ := F p_max
  have hMf : 0 ≤ M_f := m.runningPenalty_nonneg _ _
  refine ⟨(T * K_F + M_f).toNNReal, Metric.closedBall (t₀, P₀) 1,
    Metric.closedBall_mem_nhds (t₀, P₀) zero_lt_one,
    LipschitzOnWith.of_dist_le_mul fun ⟨t, P⟩ hp ⟨t', P'⟩ hp' => ?_⟩
  simp only [Metric.mem_closedBall, dist_eq_norm] at hp hp'
  have htp : |t - t₀| ≤ 1 := (le_max_left _ _).trans hp
  have htp' : |t' - t₀| ≤ 1 := (le_max_left _ _).trans hp'
  have ht_mem : t ∈ Set.Icc (-T) T :=
    ⟨by linarith [(abs_le.mp htp).1, neg_abs_le t₀],
      by linarith [(abs_le.mp htp).2, le_abs_self t₀]⟩
  have ht'_mem : t' ∈ Set.Icc (-T) T :=
    ⟨by linarith [(abs_le.mp htp').1, neg_abs_le t₀],
      by linarith [(abs_le.mp htp').2, le_abs_self t₀]⟩
  have hP_mem : P ∈ Metric.closedBall P₀ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact show ‖((t, P) - (t₀, P₀)).2‖ ≤ 1 from (le_max_right _ _).trans hp
  have hP'_mem : P' ∈ Metric.closedBall P₀ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact show ‖((t', P') - (t₀, P₀)).2‖ ≤ 1 from (le_max_right _ _).trans hp'
  have hint (a b : ℝ) (R : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
      IntervalIntegrable (fun s =>
        m.runningPenalty (seq.zStop j) (m.totalInertPressure (seq.msHoldFlow j s R)))
        volume a b :=
    (seq.continuous_msHoldIntegrand j R).intervalIntegrable a b
  rw [Real.dist_eq, MultiSpeciesFixedStops.msHoldRisk_def, MultiSpeciesFixedStops.msHoldRisk_def]
  have hsplit : (∫ s in (0 : ℝ)..t, F (s, P)) - (∫ s in (0 : ℝ)..t', F (s, P')) =
      (∫ s in (0 : ℝ)..t, (F (s, P) - F (s, P'))) + ∫ s in t'..t, F (s, P') := by
    rw [intervalIntegral.integral_sub (hint 0 t P) (hint 0 t P')]
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint 0 t' P') (hint t' t P')]
  have hI1 : |∫ s in (0 : ℝ)..t, (F (s, P) - F (s, P'))| ≤ (T * (K_F : ℝ)) * ‖P - P'‖ := by
    have hnorm : ‖∫ s in (0 : ℝ)..t, (F (s, P) - F (s, P'))‖ ≤
        ((K_F : ℝ) * ‖P - P'‖) * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
        have hsT : s ∈ Set.Icc (-T) T := by
          rcases Set.mem_uIoc.mp hs with ⟨_, _⟩ | ⟨_, _⟩ <;>
            exact ⟨by linarith [ht_mem.1, ht_mem.2], by linarith [ht_mem.1, ht_mem.2]⟩
        simpa [Real.norm_eq_abs, Real.dist_eq, Prod.dist_eq, dist_eq_norm] using
          hKF.dist_le_mul (s, P) ⟨hsT, hP_mem⟩ (s, P') ⟨hsT, hP'_mem⟩
    rw [Real.norm_eq_abs, sub_zero] at hnorm
    have hmul := mul_le_mul_of_nonneg_left (abs_le.mpr ht_mem)
      (mul_nonneg K_F.2 (norm_nonneg (P - P')))
    rw [show (T * (K_F : ℝ)) * ‖P - P'‖ = (K_F : ℝ) * ‖P - P'‖ * T by ring]
    exact hnorm.trans hmul
  have hI2 : |∫ s in t'..t, F (s, P')| ≤ M_f * |t - t'| := by
    have hnorm : ‖∫ s in t'..t, F (s, P')‖ ≤ M_f * |t - t'| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
        have hsT : s ∈ Set.Icc (-T) T := by
          rcases Set.mem_uIoc.mp hs with ⟨_, _⟩ | ⟨_, _⟩ <;>
            exact ⟨by linarith [ht_mem.1, ht'_mem.1], by linarith [ht_mem.2, ht'_mem.2]⟩
        rw [Real.norm_of_nonneg (m.runningPenalty_nonneg _ _)]; exact hp_max ⟨hsT, hP'_mem⟩
    simpa [Real.norm_eq_abs] using hnorm
  have hdist_prod : |t - t'| ≤ dist (t, P) (t', P') ∧ ‖P - P'‖ ≤ dist (t, P) (t', P') := by
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]; exact ⟨le_max_left _ _, le_max_right _ _⟩
  rw [show ((T * (K_F : ℝ) + M_f).toNNReal : ℝ) = T * (K_F : ℝ) + M_f from
    Real.coe_toNNReal _ (by positivity)]
  change |(∫ s in (0 : ℝ)..t, F (s, P)) - (∫ s in (0 : ℝ)..t', F (s, P'))| ≤ _
  rw [hsplit]
  calc |(∫ s in (0 : ℝ)..t, (F (s, P) - F (s, P'))) + ∫ s in t'..t, F (s, P')|
      ≤ |∫ s in (0 : ℝ)..t, (F (s, P) - F (s, P'))| + |∫ s in t'..t, F (s, P')| := abs_add_le _ _
    _ ≤ (T * (K_F : ℝ)) * dist (t, P) (t', P') + M_f * dist (t, P) (t', P') :=
        add_le_add (hI1.trans (mul_le_mul_of_nonneg_left hdist_prod.2 (by positivity)))
          (hI2.trans (mul_le_mul_of_nonneg_left hdist_prod.1 hMf))
    _ = (T * (K_F : ℝ) + M_f) * dist (t, P) (t', P') := by ring

section LipschitzMS
variable [Finite G] [MeasurableSingletonClass G]

private lemma locallyLipschitz_msTransitRisk (seq : MultiSpeciesFixedStops m kStops)
    (r : Fin (kStops + 1)) : LocallyLipschitz (seq.msTransitRisk r) := by
  intro P₀
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, ⟨le_rfl, seq.transitDur_nonneg r⟩⟩
    (continuous_norm.comp_continuousOn (seq.continuousOn_msTransitFlow r P₀))
  let R_sp : ℝ := ‖seq.msTransitFlow r s_max P₀‖ + 1
  have hRsp : 0 ≤ R_sp := by positivity
  obtain ⟨K, hK⟩ := lipschitzOnWith_runningPenalty_ball (m := m.toDecompressionModel)
    (0 : EuclideanSpace ℝ (Fin m.n)) (mul_nonneg (Real.sqrt_nonneg 2) hRsp)
  have htot0 : m.totalInertPressure 0 = 0 := by ext i; simp
  refine ⟨K * (Real.sqrt 2).toNNReal * (seq.transitDur r).toNNReal, Metric.closedBall P₀ 1,
    Metric.closedBall_mem_nhds P₀ zero_lt_one, LipschitzOnWith.of_dist_le_mul fun P hP Q hQ => ?_⟩
  rw [Real.dist_eq, MultiSpeciesFixedStops.msTransitRisk_def,
    MultiSpeciesFixedStops.msTransitRisk_def,
    ← intervalIntegral.integral_sub (seq.msTransitIntegrand_intervalIntegrable r P)
      (seq.msTransitIntegrand_intervalIntegrable r Q)]
  have hle : ‖∫ s in (0 : ℝ)..seq.transitDur r,
      (m.runningPenalty (seq.transitDepth r s) (m.totalInertPressure (seq.msTransitFlow r s P)) -
       m.runningPenalty (seq.transitDepth r s) (m.totalInertPressure (seq.msTransitFlow r s Q)))‖ ≤
      ((K : ℝ) * Real.sqrt 2 * ‖P - Q‖) * |seq.transitDur r - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le (seq.transitDur_nonneg r)] at hs
    have hsm : s ∈ Set.Icc 0 (seq.transitDur r) := ⟨hs.1.le, hs.2⟩
    have hmem : ∀ R ∈ Metric.closedBall P₀ 1,
        m.totalInertPressure (seq.msTransitFlow r s R) ∈
          Metric.closedBall 0 (Real.sqrt 2 * R_sp) := fun R hR => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htl := m.lipschitzWith_totalInertPressure.dist_le_mul (seq.msTransitFlow r s R) 0
      rw [htot0, dist_zero_right, dist_zero_right, Real.coe_toNNReal _ (Real.sqrt_nonneg 2)] at htl
      have hfl := (lipschitzWith_one_msTransitFlow seq r hsm.1).dist_le_mul R P₀
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hfl
      have hR' : ‖R - P₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR
      have htri := norm_add_le (seq.msTransitFlow r s R - seq.msTransitFlow r s P₀)
        (seq.msTransitFlow r s P₀)
      rw [sub_add_cancel] at htri
      have hmax : ‖seq.msTransitFlow r s P₀‖ ≤ ‖seq.msTransitFlow r s_max P₀‖ := hs_max hsm
      have hnorm_le : ‖seq.msTransitFlow r s R‖ ≤ R_sp := by dsimp only [R_sp]; linarith
      exact htl.trans (mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg 2))
    have hpen := (hK _ (seq.transitDepth_mem_zMax hsm)).dist_le_mul _ (hmem P hP) _ (hmem Q hQ)
    have htl := m.lipschitzWith_totalInertPressure.dist_le_mul
      (seq.msTransitFlow r s P) (seq.msTransitFlow r s Q)
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 2)] at htl
    have hfl := (lipschitzWith_one_msTransitFlow seq r hsm.1).dist_le_mul P Q
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hpen htl hfl
    have h1 := htl.trans (mul_le_mul_of_nonneg_left hfl (Real.sqrt_nonneg 2))
    exact hpen.trans
      ((mul_le_mul_of_nonneg_left h1 K.2).trans_eq (mul_assoc (K : ℝ) (Real.sqrt 2) ‖P - Q‖).symm)
  rw [sub_zero, abs_of_nonneg (seq.transitDur_nonneg r), Real.norm_eq_abs] at hle
  calc |∫ s in (0 : ℝ)..seq.transitDur r,
        (m.runningPenalty (seq.transitDepth r s) (m.totalInertPressure (seq.msTransitFlow r s P)) -
         m.runningPenalty (seq.transitDepth r s) (m.totalInertPressure (seq.msTransitFlow r s Q)))|
      ≤ (K : ℝ) * Real.sqrt 2 * ‖P - Q‖ * seq.transitDur r := hle
    _ = ↑(K * (Real.sqrt 2).toNNReal * (seq.transitDur r).toNNReal) * dist P Q := by
        rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg 2),
          Real.coe_toNNReal _ (seq.transitDur_nonneg r), dist_eq_norm]; ring

private lemma locallyLipschitz_msTransitSuffixRisk_prod (seq : MultiSpeciesFixedStops m kStops) :
    ∀ d r, r + d = kStops + 1 →
      LocallyLipschitz (fun p : EuclideanSpace ℝ (Fin kStops) ×
          EuclideanSpace ℝ (Fin m.n × InertSpecies) =>
        msTransitSuffixRisk seq p.1 r p.2) := by
  let fstL : LocallyLipschitz (Prod.fst : EuclideanSpace ℝ (Fin kStops) ×
      EuclideanSpace ℝ (Fin m.n × InertSpecies) → _) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin kStops))
      (EuclideanSpace ℝ (Fin m.n × InertSpecies))).lipschitzWith.locallyLipschitz
  let sndL : LocallyLipschitz (Prod.snd : EuclideanSpace ℝ (Fin kStops) ×
      EuclideanSpace ℝ (Fin m.n × InertSpecies) → _) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin kStops))
      (EuclideanSpace ℝ (Fin m.n × InertSpecies))).lipschitzWith.locallyLipschitz
  intro d; induction d with
  | zero =>
    intro r hdr
    rw [show (fun p : EuclideanSpace ℝ (Fin kStops) ×
        EuclideanSpace ℝ (Fin m.n × InertSpecies) => msTransitSuffixRisk seq p.1 r p.2) =
      fun _ => (0 : ℝ) from funext fun p => msTransitSuffixRisk_gt seq p.1 (by omega) p.2]
    exact (LipschitzWith.const 0).locallyLipschitz
  | succ d ih =>
    intro r hdr
    rcases lt_trichotomy r kStops with hrk | hr_eq | hrk
    · let j : Fin kStops := ⟨r, hrk⟩
      have hxHold : LocallyLipschitz (fun p : EuclideanSpace ℝ (Fin kStops) ×
          EuclideanSpace ℝ (Fin m.n × InertSpecies) => seq.msTransitExit j.castSucc p.2) :=
        (lipschitzWith_one_msTransitFlow seq j.castSucc
          (seq.transitDur_nonneg j.castSucc)).locallyLipschitz.comp sndL
      have hτj : LocallyLipschitz (fun p : EuclideanSpace ℝ (Fin kStops) ×
          EuclideanSpace ℝ (Fin m.n × InertSpecies) => p.1 j) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).lipschitzWith.locallyLipschitz.comp fstL
      have hyHold := (locallyLipschitz_msHoldFlow seq j).comp (hτj.prodMk hxHold)
      have h1 := (locallyLipschitz_msTransitRisk seq j.castSucc).comp sndL
      have h2 := (locallyLipschitz_msHoldRisk seq j).comp (hτj.prodMk hxHold)
      have h3 := (ih (r + 1) (by omega)).comp (fstL.prodMk hyHold)
      rw [show (fun p : EuclideanSpace ℝ (Fin kStops) ×
          EuclideanSpace ℝ (Fin m.n × InertSpecies) => msTransitSuffixRisk seq p.1 r p.2) =
        fun p =>
          (seq.msTransitRisk j.castSucc p.2 +
            seq.msHoldRisk j (p.1 j) (seq.msTransitExit j.castSucc p.2)) +
            msTransitSuffixRisk seq p.1 (r + 1)
              (seq.msHoldFlow j (p.1 j) (seq.msTransitExit j.castSucc p.2)) from
        funext fun p => msTransitSuffixRisk_lt seq p.1 hrk p.2]
      exact locallyLipschitz_add_real (locallyLipschitz_add_real h1 h2) h3
    · rw [hr_eq]
      let rFin : Fin (kStops + 1) := ⟨kStops, Nat.lt_succ_self kStops⟩
      have h1 := (locallyLipschitz_msTransitRisk seq rFin).comp sndL
      have h2 := ((locallyLipschitz_psi_clampNonneg m.toDecompressionModel).comp
        m.lipschitzWith_totalInertPressure.locallyLipschitz).comp
        ((lipschitzWith_one_msTransitFlow seq rFin
          (seq.transitDur_nonneg rFin)).locallyLipschitz.comp sndL)
      rw [show (fun p : EuclideanSpace ℝ (Fin kStops) ×
          EuclideanSpace ℝ (Fin m.n × InertSpecies) => msTransitSuffixRisk seq p.1 kStops p.2) =
        fun p => seq.msTransitRisk rFin p.2 +
          m.psi (clampNonneg (m.totalInertPressure (seq.msTransitExit rFin p.2))) from
        funext fun p => msTransitSuffixRisk_eq seq p.1 p.2]
      exact locallyLipschitz_add_real h1 h2
    · rw [show (fun p : EuclideanSpace ℝ (Fin kStops) ×
          EuclideanSpace ℝ (Fin m.n × InertSpecies) => msTransitSuffixRisk seq p.1 r p.2) =
        fun _ => (0 : ℝ) from funext fun p => msTransitSuffixRisk_gt seq p.1 hrk p.2]
      exact (LipschitzWith.const 0).locallyLipschitz

/-- `msDwellRisk seq` is locally Lipschitz on `EuclideanSpace ℝ (Fin kStops)`
(`prop:multi-structure`, `prop:polish`). -/
theorem locallyLipschitz_msDwellRisk (seq : MultiSpeciesFixedStops m kStops) :
    LocallyLipschitz (msDwellRisk seq) :=
  (locallyLipschitz_msTransitSuffixRisk_prod seq (kStops + 1) 0 (by omega)).comp
    (LocallyLipschitz.id.prodMk (LipschitzWith.const m.pInitSpecies).locallyLipschitz)

/-- `msDwellScalarCost seq lam` is locally Lipschitz on `EuclideanSpace ℝ (Fin kStops)`
(`prop:multi-structure`, `prop:polish`). -/
theorem locallyLipschitz_msDwellScalarCost (seq : MultiSpeciesFixedStops m kStops) (lam : ℝ) :
    LocallyLipschitz (msDwellScalarCost seq lam) := by
  have hsum : LipschitzWith (kStops : ℝ≥0) (fun τ : EuclideanSpace ℝ (Fin kStops) =>
      ∑ j : Fin kStops, τ j) := by
    refine LipschitzWith.of_dist_le_mul fun τ₁ τ₂ => ?_
    rw [Real.dist_eq, ← Finset.sum_sub_distrib, dist_eq_norm]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => PiLp.norm_apply_le (τ₁ - τ₂) j)).trans_eq
      (by simp [Finset.sum_const])
  have hmul : LocallyLipschitz (fun y : ℝ => lam * y) :=
    (LipschitzWith.of_dist_le_mul (K := ‖lam‖₊) fun a b => by
      simp [Real.dist_eq, ← mul_sub, abs_mul]).locallyLipschitz
  exact locallyLipschitz_add_real (locallyLipschitz_add_real hsum.locallyLipschitz
    (LipschitzWith.const seq.fixedTransitTime).locallyLipschitz)
    (hmul.comp (locallyLipschitz_msDwellRisk seq))

omit [Finite G] [MeasurableSingletonClass G] in
/-- Coercive lower bound `‖τ‖ ≤ msDwellScalarCost seq lam τ` on `ODE.nonnegOrthant (Fin kStops)`
for `0 ≤ lam` (`prop:multi-structure`, `prop:polish`). -/
theorem norm_le_msDwellScalarCost (seq : MultiSpeciesFixedStops m kStops) {lam : ℝ}
    (hlam : 0 ≤ lam) {τ : EuclideanSpace ℝ (Fin kStops)}
    (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops)) :
    ‖τ‖ ≤ msDwellScalarCost seq lam τ := by
  have hnorm_sum : ‖τ‖ ≤ ∑ j : Fin kStops, τ j := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun j _ => hτ j),
      EuclideanSpace.real_norm_sq_eq]
    simpa only [sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (f := fun j => τ j) fun j _ => hτ j
  linarith [mul_nonneg hlam (msDwellRisk_nonneg seq hτ), seq.fixedTransitTime_nonneg,
    msDwellScalarCost_def seq lam τ]

/-- Existence of a global minimizer of `msDwellScalarCost seq lam` over
`ODE.nonnegOrthant (Fin kStops)` when `0 ≤ lam` (`prop:multi-structure`, `prop:polish`). -/
theorem exists_globalMin_msDwellScalarCost (seq : MultiSpeciesFixedStops m kStops) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ∃ τStar ∈ ODE.nonnegOrthant (Fin kStops),
      IsMinOn (msDwellScalarCost seq lam) (ODE.nonnegOrthant (Fin kStops)) τStar := by
  let S := ODE.nonnegOrthant (Fin kStops)
  let R₀ : ℝ := msDwellScalarCost seq lam 0
  let K₀ : Set (EuclideanSpace ℝ (Fin kStops)) := S ∩ Metric.closedBall 0 R₀
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin kStops)) R₀).of_isClosed_subset
      ((ODE.isClosed_nonnegOrthant (Fin kStops)).inter Metric.isClosed_closedBall)
      Set.inter_subset_right
  have h0S : (0 : EuclideanSpace ℝ (Fin kStops)) ∈ S := ODE.zero_mem_nonnegOrthant (Fin kStops)
  have h0R : 0 ≤ R₀ := (norm_zero : ‖(0 : EuclideanSpace ℝ (Fin kStops))‖ = 0) ▸
    norm_le_msDwellScalarCost seq hlam h0S
  obtain ⟨τStar, hτK, hτmin⟩ := hK₀_comp.exists_isMinOn ⟨0, h0S, Metric.mem_closedBall_self h0R⟩
    (locallyLipschitz_msDwellScalarCost seq lam).continuous.continuousOn
  refine ⟨τStar, hτK.1, fun τ hτ => ?_⟩
  by_cases hball : τ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin kStops)) R₀
  · exact hτmin ⟨hτ, hball⟩
  · have hlt : R₀ < ‖τ‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hball
    exact (hτmin ⟨h0S, Metric.mem_closedBall_self h0R⟩).trans
      (hlt.le.trans (norm_le_msDwellScalarCost seq hlam hτ))

/-- Clarke KKT necessary optimality conditions (vector and coordinate forms) for any local
minimizer of `msDwellScalarCost seq lam` over `ODE.nonnegOrthant (Fin kStops)`
(`prop:multi-structure`, `prop:polish`). -/
theorem clarkeKKT_of_isLocalMinOn_msDwellScalarCost (seq : MultiSpeciesFixedStops m kStops)
    (lam : ℝ) {τStar : EuclideanSpace ℝ (Fin kStops)}
    (hτ : τStar ∈ ODE.nonnegOrthant (Fin kStops))
    (hmin : IsLocalMinOn (msDwellScalarCost seq lam) (ODE.nonnegOrthant (Fin kStops)) τStar) :
    ∃ ξ ∈ VariationalAnalysis.clarkeGradSubdiff (msDwellRisk seq) τStar,
      -(WithLp.toLp 2 (fun _ : Fin kStops => (1 : ℝ)) + lam • ξ) ∈
        VariationalAnalysis.clarkeNormalCone (ODE.nonnegOrthant (Fin kStops)) τStar ∧
      (∀ j : Fin kStops, 0 < τStar j → 1 + lam * ξ j = 0) ∧
      (∀ j : Fin kStops, τStar j = 0 → 0 ≤ 1 + lam * ξ j) := by
  have hlip_cost := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp
    (locallyLipschitz_msDwellScalarCost seq lam) τStar
  have hlip_risk := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp
    (locallyLipschitz_msDwellRisk seq) τStar
  have h0 := VariationalAnalysis.zero_mem_clarkeGradSubdiff_add_convexNormalCone_of_isLocalMinOn
    (ODE.convex_nonnegOrthant (Fin kStops)) hτ hlip_cost hmin
  let onesVec : EuclideanSpace ℝ (Fin kStops) := WithLp.toLp 2 fun _ => 1
  let linFn : EuclideanSpace ℝ (Fin kStops) → ℝ := fun τ => (∑ j, τ j) + seq.fixedTransitTime
  have hlin_strict : HasStrictFDerivAt linFn (innerSL ℝ onesVec) τStar := by
    have hL : HasStrictFDerivAt (fun τ : EuclideanSpace ℝ (Fin kStops) =>
        inner ℝ onesVec τ + seq.fixedTransitTime) (innerSL ℝ onesVec) τStar := by
      simpa using ((innerSL ℝ onesVec).hasStrictFDerivAt).add_const seq.fixedTransitTime
    convert hL using 1; ext τ; simp [linFn, PiLp.inner_apply, onesVec]
  have hdecomp : msDwellScalarCost seq lam = (lam • msDwellRisk seq) + linFn := by
    ext τ; simp [msDwellScalarCost_def, linFn, add_comm, add_left_comm]
  rw [hdecomp, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hlin_strict,
    VariationalAnalysis.clarkeGradSubdiff_smul hlip_risk lam] at h0
  obtain ⟨u, hu, n, hn, hun⟩ := Set.mem_add.mp h0
  obtain ⟨g, ⟨ξ, hξ, rfl⟩, w, hw_sing, rfl⟩ := Set.mem_add.mp hu
  rw [Set.mem_singleton_iff] at hw_sing; subst hw_sing
  rw [show n = -(onesVec + lam • ξ) from by
    rw [add_comm (lam • ξ) onesVec] at hun; exact eq_neg_of_add_eq_zero_right hun] at hn
  have hcoord := (mem_convexNormalCone_nonnegOrthant_iff hτ).mp hn
  have hclarke := (VariationalAnalysis.clarkeNormalCone_eq_convexNormalCone
    (ODE.convex_nonnegOrthant (Fin kStops)) hτ).symm ▸ hn
  refine ⟨ξ, hξ, hclarke, fun j hj => ?_, fun j _ => ?_⟩
  · simpa only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec,
      neg_eq_zero] using (hcoord j).2 hj
  · simpa only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec,
      neg_nonpos] using (hcoord j).1

/-- Unconditional lower right Dini directional derivative stationarity at any local minimizer
of `msDwellScalarCost seq lam` over `ODE.nonnegOrthant (Fin kStops)` (`prop:multi-structure`,
`prop:polish` repair). -/
theorem nonneg_liminf_right_msDwellScalarCost_of_isLocalMinOn
    (seq : MultiSpeciesFixedStops m kStops) (lam : ℝ) {τStar : EuclideanSpace ℝ (Fin kStops)}
    (hτ : τStar ∈ ODE.nonnegOrthant (Fin kStops))
    (hmin : IsLocalMinOn (msDwellScalarCost seq lam) (ODE.nonnegOrthant (Fin kStops)) τStar)
    (j : Fin kStops) :
    0 ≤ Filter.liminf (fun h : ℝ =>
      (msDwellScalarCost seq lam (τStar + h • EuclideanSpace.single j (1 : ℝ)) -
        msDwellScalarCost seq lam τStar) / h) (𝓝[>] 0) := by
  classical
  have hpath := tendsto_add_single_nhdsWithin τStar hτ j
  have hq_nonneg : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤
      (msDwellScalarCost seq lam (τStar + h • EuclideanSpace.single j (1 : ℝ)) -
        msDwellScalarCost seq lam τStar) / h := by
    filter_upwards [hpath.eventually hmin, self_mem_nhdsWithin] with h hm (hh : 0 < h)
    exact div_nonneg (sub_nonneg.mpr hm) hh.le
  obtain ⟨K, U, hU, hKU⟩ := locallyLipschitz_msDwellScalarCost seq lam τStar
  have hnorm_single : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
    have hsq : ‖EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    nlinarith [norm_nonneg (EuclideanSpace.single j (1 : ℝ))]
  have hq_bddAbove : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun h : ℝ =>
      (msDwellScalarCost seq lam (τStar + h • EuclideanSpace.single j (1 : ℝ)) -
        msDwellScalarCost seq lam τStar) / h) := by
    refine ⟨K, eventually_map.mpr ?_⟩
    filter_upwards [(hpath.mono_right nhdsWithin_le_nhds).eventually hU, self_mem_nhdsWithin] with
      h h1 (hh : 0 < h)
    have hd := hKU.dist_le_mul _ h1 _ (mem_of_mem_nhds hU)
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le,
      hnorm_single, mul_one] at hd
    exact (div_le_iff₀ hh).mpr ((le_abs_self _).trans hd)
  exact Filter.le_liminf_of_le hq_bddAbove.isCoboundedUnder_ge hq_nonneg

end LipschitzMS
end DwellOptimization

end Papers.arxiv_2510_17551

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2510_17551.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Fixed-Stop Decompression Schedules and Recursive Suffix Risk

Section 4.5 of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `stageTop`, `stageBot`, `clampNonneg`, `lipschitzWith_one_clampNonneg`: transit depth bounds
  and `1`-Lipschitz clamping retraction onto `ODE.nonnegOrthant`.
* `FixedStopSequence`, `FixedStopSequence.transitFlow`, `FixedStopSequence.transitRisk`,
  `FixedStopSequence.holdFlow`, `FixedStopSequence.holdRisk`: fixed-stop staged decompression
  schedules, exact transit/hold tissue flows, and stagewise oversaturation risks.
* `updateDwell`, `hasDerivAt_updateDwell`, `segmentEntry`, `holdEntry`, `holdExit`,
  `terminalState`, `prefixRisk`, `transitSuffixRisk`, `holdEntrySuffixRisk`, `postHoldSuffix`,
  `dwellRisk`, `dwellScalarCost`, `forwardTerminalState`: schedule recursions and monotonicity.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2510_17551

/-! ## Staged Fixed-Stop Schedules -/

/-- Upper depth of transit stage `r : Fin (kStops + 1)` given initial depth `zStart` and stop
depths `zStop`. -/
@[expose] def stageTop {kStops : ℕ} (zStart : ℝ) (zStop : Fin kStops → ℝ) (r : Fin (kStops + 1)) :
    ℝ :=
  if hr : r.val = 0 then zStart else zStop ⟨r.val - 1, by omega⟩
theorem stageTop_def {kStops : ℕ} (zStart : ℝ) (zStop : Fin kStops → ℝ) (r : Fin (kStops + 1)) :
    stageTop zStart zStop r =
      if hr : r.val = 0 then zStart else zStop ⟨r.val - 1, by omega⟩ := rfl

/-- Lower depth of transit stage `r : Fin (kStops + 1)` given stop depths `zStop`. -/
@[expose] def stageBot {kStops : ℕ} (zStop : Fin kStops → ℝ) (r : Fin (kStops + 1)) : ℝ :=
  if hr : r.val < kStops then zStop ⟨r.val, hr⟩ else 0
theorem stageBot_def {kStops : ℕ} (zStop : Fin kStops → ℝ) (r : Fin (kStops + 1)) :
    stageBot zStop r = if hr : r.val < kStops then zStop ⟨r.val, hr⟩ else 0 := rfl

/-- Componentwise clamping retraction onto `ODE.nonnegOrthant ι`, mapping `P i` to `max 0 (P i)`. -/
@[expose] noncomputable def clampNonneg {ι : Type*} (P : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => max 0 (P i)
@[simp, grind =] theorem clampNonneg_apply {ι : Type*} (P : EuclideanSpace ℝ ι) (i : ι) :
    clampNonneg P i = max 0 (P i) := rfl
/-- `clampNonneg P` always lies in `ODE.nonnegOrthant ι`. -/
theorem clampNonneg_mem {ι : Type*} (P : EuclideanSpace ℝ ι) :
    clampNonneg P ∈ ODE.nonnegOrthant ι := fun i => le_max_left 0 (P i)
/-- `clampNonneg` fixes every vector in `ODE.nonnegOrthant ι`. -/
theorem clampNonneg_eq_self {ι : Type*} {P : EuclideanSpace ℝ ι}
    (hP : P ∈ ODE.nonnegOrthant ι) : clampNonneg P = P := by
  ext i; exact max_eq_right (hP i)
/-- Componentwise monotonicity of `clampNonneg`. -/
theorem clampNonneg_mono {ι : Type*} {P Q : EuclideanSpace ℝ ι} (hPQ : ∀ i, P i ≤ Q i) (i : ι) :
    clampNonneg P i ≤ clampNonneg Q i := max_le_max_left 0 (hPQ i)
/-- `clampNonneg` is `1`-Lipschitz on `EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_one_clampNonneg (ι : Type*) [Fintype ι] :
    LipschitzWith 1 (clampNonneg (ι := ι)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : |max 0 (x i) - max 0 (y i)| ≤ |x i - y i| :=
    (abs_max_sub_max_le_max 0 (x i) 0 (y i)).trans_eq (by simp)
  simpa only [PiLp.sub_apply, clampNonneg_apply, sq_abs] using sq_le_sq.mpr h1

/-- Fixed sequence of constant-depth decompression stops `(z_j, g_j)` with nonincreasing depths
and measurable feasible max-rate transit gas policies. -/
structure FixedStopSequence {G : Type*} [MeasurableSpace G] (m : DecompressionModel G)
    (kStops : ℕ) where
  /-- Constant stop depths `z_j ∈ [z_exit, z_start]`. -/
  zStop : Fin kStops → ℝ
  hzStop_ge_exit : ∀ j, m.zExit ≤ zStop j
  hzStop_le_start : ∀ j, zStop j ≤ m.zStart
  hzStop_anti : Antitone zStop
  /-- Constant breathing gas `g_j` held at stop `j`. -/
  gStop : Fin kStops → G
  hgStop_feas : ∀ j, m.IsFeasibleGas (zStop j) (gStop j)
  /-- Measurable depth-indexed breathing gas rule `g_trans r z` on transit arc `r`. -/
  gTrans : Fin (kStops + 1) → ℝ → G
  hgTrans_meas : ∀ r, Measurable (gTrans r)
  hgTrans_feas : ∀ r, ∀ z ∈ Set.Icc (stageBot zStop r) (stageTop m.zStart zStop r),
    m.IsFeasibleGas z (gTrans r z)

namespace FixedStopSequence
variable {G : Type*} [MeasurableSpace G] {m : DecompressionModel G} {kStops : ℕ}
  (seq : FixedStopSequence m kStops)

/-- Every stop depth is nonnegative (`0 < z_exit ≤ z_j`). -/
theorem hzStop_nonneg (j : Fin kStops) : 0 ≤ seq.zStop j :=
  m.hzExit_pos.le.trans (seq.hzStop_ge_exit j)

/-- Upper depth of transit arc `r`. -/
@[expose] def arcTop (r : Fin (kStops + 1)) : ℝ := stageTop m.zStart seq.zStop r
theorem arcTop_def (r : Fin (kStops + 1)) : seq.arcTop r = stageTop m.zStart seq.zStop r := rfl
/-- Lower depth of transit arc `r`. -/
@[expose] def arcBot (r : Fin (kStops + 1)) : ℝ := stageBot seq.zStop r
theorem arcBot_def (r : Fin (kStops + 1)) : seq.arcBot r = stageBot seq.zStop r := rfl
/-- Duration of max-rate transit arc `r`. -/
@[expose] noncomputable def transitDur (r : Fin (kStops + 1)) : ℝ :=
  (seq.arcTop r - seq.arcBot r) / m.zDotMax
theorem transitDur_def (r : Fin (kStops + 1)) :
    seq.transitDur r = (seq.arcTop r - seq.arcBot r) / m.zDotMax := rfl
/-- Sum of all fixed max-rate transit durations. -/
@[expose] noncomputable def fixedTransitTime : ℝ := ∑ r : Fin (kStops + 1), seq.transitDur r
theorem fixedTransitTime_def :
    seq.fixedTransitTime = ∑ r : Fin (kStops + 1), seq.transitDur r := rfl
/-- Depth along transit arc `r` at local elapsed time `s`. -/
@[expose] def transitDepth (r : Fin (kStops + 1)) (s : ℝ) : ℝ := seq.arcTop r - m.zDotMax * s
theorem transitDepth_def (r : Fin (kStops + 1)) (s : ℝ) :
    seq.transitDepth r s = seq.arcTop r - m.zDotMax * s := rfl
/-- Inspired inert gas partial pressure along transit arc `r` at local time `s`. -/
@[expose] def transitInput (r : Fin (kStops + 1)) (s : ℝ) : ℝ :=
  m.inspiredInert (seq.gTrans r (seq.transitDepth r s)) (seq.transitDepth r s)
theorem transitInput_def (r : Fin (kStops + 1)) (s : ℝ) :
    seq.transitInput r s =
      m.inspiredInert (seq.gTrans r (seq.transitDepth r s)) (seq.transitDepth r s) := rfl
/-- Tissue state along transit arc `r` at local time `s` from entry state `P`. -/
@[expose] noncomputable def transitFlow (r : Fin (kStops + 1)) (s : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) : EuclideanSpace ℝ (Fin m.n) :=
  WithLp.toLp 2 fun i => tissueCoord (m.rateConst i) (P i) (seq.transitInput r) s
@[simp, grind =] theorem transitFlow_apply (r : Fin (kStops + 1)) (s : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (i : Fin m.n) :
    seq.transitFlow r s P i = tissueCoord (m.rateConst i) (P i) (seq.transitInput r) s := rfl
/-- Tissue exit state of transit arc `r` from entry state `P`. -/
@[expose] noncomputable def transitExit (r : Fin (kStops + 1)) (P : EuclideanSpace ℝ (Fin m.n)) :
    EuclideanSpace ℝ (Fin m.n) := seq.transitFlow r (seq.transitDur r) P
theorem transitExit_def (r : Fin (kStops + 1)) (P : EuclideanSpace ℝ (Fin m.n)) :
    seq.transitExit r P = seq.transitFlow r (seq.transitDur r) P := rfl
/-- Integrated oversaturation risk accrued along transit arc `r` from entry state `P`. -/
@[expose] noncomputable def transitRisk (r : Fin (kStops + 1)) (P : EuclideanSpace ℝ (Fin m.n)) :
    ℝ :=
  ∫ s in (0 : ℝ)..seq.transitDur r, m.runningPenalty (seq.transitDepth r s) (seq.transitFlow r s P)
theorem transitRisk_def (r : Fin (kStops + 1)) (P : EuclideanSpace ℝ (Fin m.n)) :
    seq.transitRisk r P = ∫ s in (0 : ℝ)..seq.transitDur r,
      m.runningPenalty (seq.transitDepth r s) (seq.transitFlow r s P) := rfl
/-- Constant inspired inert pressure `q_j` during hold `j`. -/
@[expose] def holdInspired (j : Fin kStops) : ℝ := m.inspiredInert (seq.gStop j) (seq.zStop j)
theorem holdInspired_def (j : Fin kStops) :
    seq.holdInspired j = m.inspiredInert (seq.gStop j) (seq.zStop j) := rfl
/-- Affine tissue ODE vector field `f_j(P) = K (q_j 1 - P)` during hold `j`. -/
@[expose] noncomputable def holdField (j : Fin kStops) (P : EuclideanSpace ℝ (Fin m.n)) :
    EuclideanSpace ℝ (Fin m.n) :=
  WithLp.toLp 2 fun i => m.rateConst i * (seq.holdInspired j - P i)
@[simp, grind =] theorem holdField_apply (j : Fin kStops) (P : EuclideanSpace ℝ (Fin m.n))
    (i : Fin m.n) : seq.holdField j P i = m.rateConst i * (seq.holdInspired j - P i) := rfl
/-- Exact tissue flow `Φ_j^t(P)` during hold `j` of duration `t`. -/
@[expose] noncomputable def holdFlow (j : Fin kStops) (t : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) :
    EuclideanSpace ℝ (Fin m.n) :=
  WithLp.toLp 2 fun i =>
    seq.holdInspired j + (P i - seq.holdInspired j) * Real.exp (-m.rateConst i * t)
@[simp, grind =] theorem holdFlow_apply (j : Fin kStops) (t : ℝ) (P : EuclideanSpace ℝ (Fin m.n))
    (i : Fin m.n) : seq.holdFlow j t P i =
      seq.holdInspired j + (P i - seq.holdInspired j) * Real.exp (-m.rateConst i * t) := rfl
@[simp] theorem holdFlow_zero (j : Fin kStops) (P : EuclideanSpace ℝ (Fin m.n)) :
    seq.holdFlow j 0 P = P := by ext i; simp
/-- Integrated oversaturation risk during hold `j` of duration `t` from entry state `P`. -/
@[expose] noncomputable def holdRisk (j : Fin kStops) (t : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) :
    ℝ :=
  ∫ s in (0 : ℝ)..t, m.runningPenalty (seq.zStop j) (seq.holdFlow j s P)
theorem holdRisk_def (j : Fin kStops) (t : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) :
    seq.holdRisk j t P =
      ∫ s in (0 : ℝ)..t, m.runningPenalty (seq.zStop j) (seq.holdFlow j s P) := rfl

/-- Lower depth of every transit arc is bounded above by its upper depth. -/
theorem arcBot_le_arcTop (r : Fin (kStops + 1)) : seq.arcBot r ≤ seq.arcTop r := by
  dsimp only [arcBot, arcTop, stageBot, stageTop]; split_ifs
  · exact seq.hzStop_le_start _
  · exact seq.hzStop_anti (Fin.mk_le_mk.mpr (by omega))
  · exact m.hzStart.1
  · exact seq.hzStop_nonneg _
/-- Lower endpoint of transit arc `r` is nonnegative. -/
theorem arcBot_nonneg (r : Fin (kStops + 1)) : 0 ≤ seq.arcBot r := by
  dsimp only [arcBot, stageBot]; split_ifs; exacts [seq.hzStop_nonneg _, le_rfl]
/-- Upper endpoint of transit arc `r` lies in `[0, m.zStart]`. -/
theorem arcTop_le_zStart (r : Fin (kStops + 1)) : seq.arcTop r ≤ m.zStart := by
  dsimp only [arcTop, stageTop]; split_ifs; exacts [le_rfl, seq.hzStop_le_start _]
/-- Duration of every transit arc `r` is nonnegative. -/
theorem transitDur_nonneg (r : Fin (kStops + 1)) : 0 ≤ seq.transitDur r :=
  div_nonneg (sub_nonneg.mpr (seq.arcBot_le_arcTop r)) m.hzDotMax.le

/-- Total fixed transit time equals `m.zStart / m.zDotMax`. -/
theorem fixedTransitTime_eq : seq.fixedTransitTime = m.zStart / m.zDotMax := by
  dsimp only [fixedTransitTime, transitDur]; rw [← Finset.sum_div]; congr 1
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have htop0 : seq.arcTop 0 = m.zStart := by simp [arcTop, stageTop]
  have hbotlast : seq.arcBot (Fin.last kStops) = 0 := by simp [arcBot, stageBot]
  have hcongr : (∑ j : Fin kStops, seq.arcTop j.succ) =
      ∑ j : Fin kStops, seq.arcBot j.castSucc :=
    Finset.sum_congr rfl fun j _ => by simp [arcTop, arcBot, stageTop, stageBot]
  rw [htop0, hbotlast, hcongr]; ring
/-- Total fixed transit time is nonnegative. -/
theorem fixedTransitTime_nonneg : 0 ≤ seq.fixedTransitTime :=
  seq.fixedTransitTime_eq ▸ div_nonneg m.hzStart.1 m.hzDotMax.le

/-- Depth along transit arc `r` at time `s ∈ [0, transitDur r]` lies in `[arcBot r, arcTop r]`. -/
theorem transitDepth_mem_Icc {r : Fin (kStops + 1)} {s : ℝ}
    (hs : s ∈ Set.Icc 0 (seq.transitDur r)) :
    seq.transitDepth r s ∈ Set.Icc (seq.arcBot r) (seq.arcTop r) := by
  have hmul : m.zDotMax * s ≤ seq.arcTop r - seq.arcBot r := (le_div_iff₀' m.hzDotMax).mp hs.2
  exact ⟨by rw [transitDepth]; linarith,
    by rw [transitDepth]; linarith [mul_nonneg m.hzDotMax.le hs.1]⟩
/-- Transit depth on `[0, transitDur r]` stays inside `[0, m.zMax]`. -/
theorem transitDepth_mem_zMax {r : Fin (kStops + 1)} {s : ℝ}
    (hs : s ∈ Set.Icc 0 (seq.transitDur r)) :
    seq.transitDepth r s ∈ Set.Icc 0 m.zMax :=
  let h := seq.transitDepth_mem_Icc hs
  ⟨(seq.arcBot_nonneg r).trans h.1, h.2.trans ((seq.arcTop_le_zStart r).trans m.hzStart.2)⟩

/-- Inspired inert pressure `transitInput r` is interval integrable on `[0, transitDur r]`. -/
theorem transitInput_intervalIntegrable [Finite G] [MeasurableSingletonClass G]
    (r : Fin (kStops + 1)) :
    IntervalIntegrable (seq.transitInput r) volume 0 (seq.transitDur r) := by
  have hmeas_z : Measurable (seq.transitDepth r) :=
    measurable_const.sub (measurable_const.mul measurable_id)
  have hmeas : AEStronglyMeasurable (seq.transitInput r)
      (volume.restrict (Set.Ioc 0 (seq.transitDur r))) :=
    (((Measurable.of_discrete : Measurable m.inertFrac).comp
      ((seq.hgTrans_meas r).comp hmeas_z)).aestronglyMeasurable).mul
      (((continuous_const.add (continuous_const.mul
        (continuous_const.sub (continuous_const.mul continuous_id)))).sub
        continuous_const).continuousOn.aestronglyMeasurable measurableSet_Ioc)
  refine intervalIntegrable_iff.mpr (Set.uIoc_of_le (seq.transitDur_nonneg r) ▸
    MeasureTheory.Integrable.mono'
      (integrableOn_const (C := m.ambientPressure m.zMax - m.w) (by simp)) hmeas ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hm := seq.transitDepth_mem_zMax ⟨hs.1.le, hs.2⟩
  simpa only [transitInput, Real.norm_of_nonneg (m.inspiredInert_nonneg _ hm.1)] using
    m.inspiredInert_le hm.1 hm.2
/-- Nonnegativity of `transitInput` on `[0, transitDur r]`. -/
theorem transitInput_nonneg {r : Fin (kStops + 1)} {s : ℝ}
    (hs : s ∈ Set.Icc 0 (seq.transitDur r)) : 0 ≤ seq.transitInput r s :=
  m.inspiredInert_nonneg _ (seq.transitDepth_mem_zMax hs).1

/-- `transitFlow r s` preserves `ODE.nonnegOrthant (Fin m.n)` for `s ∈ [0, transitDur r]`. -/
theorem transitFlow_mem_nonnegOrthant
    {r : Fin (kStops + 1)} {s : ℝ} (hs : s ∈ Set.Icc 0 (seq.transitDur r))
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) :
    seq.transitFlow r s P ∈ ODE.nonnegOrthant (Fin m.n) := fun i =>
  tissueCoord_nonneg hs.1 (m.rateConst_pos i).le (hP i)
    ((ae_restrict_mem measurableSet_Icc).mono fun _ ht =>
      seq.transitInput_nonneg ⟨ht.1, ht.2.trans hs.2⟩)
/-- `transitFlow r s` is componentwise monotone in `P` for `0 ≤ s ≤ transitDur r`. -/
theorem transitFlow_mono [Finite G] [MeasurableSingletonClass G]
    {r : Fin (kStops + 1)} {s : ℝ} (hs : 0 ≤ s) (hsd : s ≤ seq.transitDur r)
    {P Q : EuclideanSpace ℝ (Fin m.n)} (hPQ : ∀ i, P i ≤ Q i) (i : Fin m.n) :
    seq.transitFlow r s P i ≤ seq.transitFlow r s Q i :=
  have hsub : Set.uIcc 0 s ⊆ Set.uIcc 0 (seq.transitDur r) := by
    rw [Set.uIcc_of_le hs, Set.uIcc_of_le (seq.transitDur_nonneg r)]
    exact Set.Icc_subset_Icc_right hsd
  tissueCoord_mono hs (m.rateConst_pos i).le ((seq.transitInput_intervalIntegrable r).mono_set hsub)
    ((seq.transitInput_intervalIntegrable r).mono_set hsub) (hPQ i)
    (Eventually.of_forall fun _ => le_rfl)
/-- Continuity of `s ↦ seq.transitFlow r s P` on `[0, transitDur r]`. -/
theorem continuousOn_transitFlow [Finite G] [MeasurableSingletonClass G] (r : Fin (kStops + 1))
    (P : EuclideanSpace ℝ (Fin m.n)) :
    ContinuousOn (fun s => seq.transitFlow r s P) (Set.Icc 0 (seq.transitDur r)) := by
  have hint := seq.transitInput_intervalIntegrable r
  rw [← Set.uIcc_of_le (seq.transitDur_nonneg r)]
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.mpr fun _ => continuousOn_tissueCoord hint)
/-- Continuity of `s ↦ m.runningPenalty (seq.transitDepth r s) (seq.transitFlow r s P)` on
`[0, transitDur r]`. -/
theorem continuousOn_transitIntegrand [Finite G] [MeasurableSingletonClass G]
    (r : Fin (kStops + 1)) (P : EuclideanSpace ℝ (Fin m.n)) :
    ContinuousOn (fun s => m.runningPenalty (seq.transitDepth r s) (seq.transitFlow r s P))
      (Set.Icc 0 (seq.transitDur r)) := by
  have hdepth : ContinuousOn (fun s => seq.transitDepth r s) (Set.Icc 0 (seq.transitDur r)) := by
    rw [show (fun s => seq.transitDepth r s) = fun s => seq.arcTop r - m.zDotMax * s from
      funext (seq.transitDepth_def r)]
    exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hres := m.runningPenalty_continuousOn.comp (hdepth.prodMk (seq.continuousOn_transitFlow r P))
    fun s hs => ⟨(seq.transitDepth_mem_zMax hs).1, trivial⟩
  exact hres

/-- The transit running-penalty integrand is interval integrable on `[0, transitDur r]`. -/
theorem transitIntegrand_intervalIntegrable [Finite G] [MeasurableSingletonClass G]
    (r : Fin (kStops + 1)) (P : EuclideanSpace ℝ (Fin m.n)) :
    IntervalIntegrable (fun s => m.runningPenalty (seq.transitDepth r s) (seq.transitFlow r s P))
      volume 0 (seq.transitDur r) :=
  ((seq.continuousOn_transitIntegrand r P).mono
    (Set.uIcc_of_le (seq.transitDur_nonneg r)).subset).intervalIntegrable
/-- Nonnegativity of `transitRisk`. -/
theorem transitRisk_nonneg (r : Fin (kStops + 1)) (P : EuclideanSpace ℝ (Fin m.n)) :
    0 ≤ seq.transitRisk r P :=
  intervalIntegral.integral_nonneg (seq.transitDur_nonneg r) fun _ _ => m.runningPenalty_nonneg _ _
/-- Componentwise monotonicity of `transitRisk`. -/
theorem transitRisk_mono [Finite G] [MeasurableSingletonClass G] (r : Fin (kStops + 1))
    {P Q : EuclideanSpace ℝ (Fin m.n)} (hPQ : ∀ i, P i ≤ Q i) :
    seq.transitRisk r P ≤ seq.transitRisk r Q :=
  intervalIntegral.integral_mono_on (seq.transitDur_nonneg r)
    (seq.transitIntegrand_intervalIntegrable r P) (seq.transitIntegrand_intervalIntegrable r Q)
    fun _ hs => m.runningPenalty_mono_pressure (seq.transitDepth_mem_zMax hs).1
      fun i => seq.transitFlow_mono hs.1 hs.2 hPQ i

/-- `holdInspired` is nonnegative. -/
theorem holdInspired_nonneg (j : Fin kStops) : 0 ≤ seq.holdInspired j :=
  m.inspiredInert_nonneg _ (seq.hzStop_nonneg j)
/-- `holdFlow` preserves `ODE.nonnegOrthant (Fin m.n)` for nonnegative hold durations. -/
theorem holdFlow_mem_nonnegOrthant (j : Fin kStops) {t : ℝ} (ht : 0 ≤ t)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) :
    seq.holdFlow j t P ∈ ODE.nonnegOrthant (Fin m.n) := fun i => by
  have h2 : seq.holdInspired j * (1 - Real.exp (-m.rateConst i * t)) +
      P i * Real.exp (-m.rateConst i * t) = seq.holdFlow j t P i := by
    simp only [holdFlow_apply]; ring
  rw [← h2]
  exact add_nonneg (mul_nonneg (seq.holdInspired_nonneg j) (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by nlinarith [m.rateConst_pos i]))))
    (mul_nonneg (hP i) (Real.exp_pos _).le)
/-- Continuity of `s ↦ seq.holdFlow j s P`. -/
theorem continuous_holdFlow (j : Fin kStops) (P : EuclideanSpace ℝ (Fin m.n)) :
    Continuous (fun s => seq.holdFlow j s P) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_const.add
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
/-- Continuity of the hold running-penalty integrand `s ↦ r_j(Φ_j^s(P))`. -/
theorem continuous_holdIntegrand (j : Fin kStops) (P : EuclideanSpace ℝ (Fin m.n)) :
    Continuous (fun s => m.runningPenalty (seq.zStop j) (seq.holdFlow j s P)) :=
  m.runningPenalty_continuousOn.comp_continuous
    (continuous_const.prodMk (seq.continuous_holdFlow j P)) fun _ => ⟨seq.hzStop_nonneg j, trivial⟩
/-- Componentwise monotonicity of `holdFlow j t` in `P`. -/
theorem holdFlow_mono (j : Fin kStops) (t : ℝ) {P Q : EuclideanSpace ℝ (Fin m.n)}
    (hPQ : ∀ i, P i ≤ Q i) (i : Fin m.n) : seq.holdFlow j t P i ≤ seq.holdFlow j t Q i :=
  add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_right (hPQ i) _) (Real.exp_pos _).le) _
/-- Nonnegativity of `holdRisk j t P` for `0 ≤ t`. -/
theorem holdRisk_nonneg (j : Fin kStops) {t : ℝ} (ht : 0 ≤ t) (P : EuclideanSpace ℝ (Fin m.n)) :
    0 ≤ seq.holdRisk j t P :=
  intervalIntegral.integral_nonneg ht fun _ _ => m.runningPenalty_nonneg _ _
/-- Componentwise monotonicity of `holdRisk j t` in `P` for `0 ≤ t`. -/
theorem holdRisk_mono (j : Fin kStops) {t : ℝ} (ht : 0 ≤ t)
    {P Q : EuclideanSpace ℝ (Fin m.n)} (hPQ : ∀ i, P i ≤ Q i) :
    seq.holdRisk j t P ≤ seq.holdRisk j t Q :=
  intervalIntegral.integral_mono ht ((seq.continuous_holdIntegrand j P).intervalIntegrable 0 t)
    ((seq.continuous_holdIntegrand j Q).intervalIntegrable 0 t)
    fun _ => m.runningPenalty_mono_pressure (seq.hzStop_nonneg j) (seq.holdFlow_mono j _ hPQ)
end FixedStopSequence

/-- Coordinate update on `EuclideanSpace ℝ (Fin kStops)` replacing entry `j` by `t`. -/
@[expose] noncomputable def updateDwell {kStops : ℕ} (τ : EuclideanSpace ℝ (Fin kStops))
    (j : Fin kStops) (t : ℝ) : EuclideanSpace ℝ (Fin kStops) :=
  WithLp.toLp 2 (Function.update τ j t)
@[simp, grind =] theorem updateDwell_apply {kStops : ℕ} (τ : EuclideanSpace ℝ (Fin kStops))
    (j i : Fin kStops) (t : ℝ) : updateDwell τ j t i = Function.update τ j t i := rfl
@[simp] theorem updateDwell_self {kStops : ℕ} (τ : EuclideanSpace ℝ (Fin kStops)) (j : Fin kStops) :
    updateDwell τ j (τ j) = τ := by ext i; by_cases h : i = j <;> simp [h]
/-- Affine single-coordinate ray formula for `updateDwell`. -/
theorem updateDwell_eq_add {kStops : ℕ} (τ : EuclideanSpace ℝ (Fin kStops)) (j : Fin kStops)
    (t : ℝ) : updateDwell τ j t = τ + (t - τ j) • EuclideanSpace.single j (1 : ℝ) := by
  classical
  ext i; by_cases h : i = j <;> simp [h]
/-- Derivative of `t ↦ updateDwell τ j t` is the coordinate basis vector `e_j`. -/
theorem hasDerivAt_updateDwell {kStops : ℕ} (τ : EuclideanSpace ℝ (Fin kStops)) (j : Fin kStops)
    (t : ℝ) : HasDerivAt (fun u => updateDwell τ j u) (EuclideanSpace.single j (1 : ℝ)) t := by
  rw [show (fun u => updateDwell τ j u) =
      fun u => τ + (u - τ j) • EuclideanSpace.single j (1 : ℝ) from
    funext fun u => updateDwell_eq_add τ j u]
  convert (hasDerivAt_const t τ).add
    (((hasDerivAt_id' t).sub_const (τ j)).smul_const (EuclideanSpace.single j (1 : ℝ))) using 1
  simp

section DwellRecursion
variable {G : Type*} [MeasurableSpace G] {m : DecompressionModel G} {kStops : ℕ}
  (seq : FixedStopSequence m kStops)

/-- Tissue state entering transit arc `r : ℕ`. -/
@[expose] noncomputable def segmentEntry (τ : EuclideanSpace ℝ (Fin kStops)) :
    ℕ → EuclideanSpace ℝ (Fin m.n)
  | 0 => m.pInit
  | r + 1 =>
    if hr : r < kStops then
      let j : Fin kStops := ⟨r, hr⟩
      seq.holdFlow j (τ j) (seq.transitExit j.castSucc (segmentEntry τ r))
    else segmentEntry τ r
theorem segmentEntry_zero (τ : EuclideanSpace ℝ (Fin kStops)) :
    segmentEntry seq τ 0 = m.pInit := rfl
theorem segmentEntry_succ (τ : EuclideanSpace ℝ (Fin kStops)) (r : ℕ) :
    segmentEntry seq τ (r + 1) =
      if hr : r < kStops then
        let j : Fin kStops := ⟨r, hr⟩
        seq.holdFlow j (τ j) (seq.transitExit j.castSucc (segmentEntry seq τ r))
      else segmentEntry seq τ r := rfl
/-- Tissue state entering hold `j : Fin kStops`. -/
@[expose] noncomputable def holdEntry (τ : EuclideanSpace ℝ (Fin kStops)) (j : Fin kStops) :
    EuclideanSpace ℝ (Fin m.n) := seq.transitExit j.castSucc (segmentEntry seq τ j.val)
theorem holdEntry_def (τ : EuclideanSpace ℝ (Fin kStops)) (j : Fin kStops) :
    holdEntry seq τ j = seq.transitExit j.castSucc (segmentEntry seq τ j.val) := rfl
/-- Tissue state exiting hold `j : Fin kStops`. -/
@[expose] noncomputable def holdExit (τ : EuclideanSpace ℝ (Fin kStops)) (j : Fin kStops) :
    EuclideanSpace ℝ (Fin m.n) := seq.holdFlow j (τ j) (holdEntry seq τ j)
theorem holdExit_def (τ : EuclideanSpace ℝ (Fin kStops)) (j : Fin kStops) :
    holdExit seq τ j = seq.holdFlow j (τ j) (holdEntry seq τ j) := rfl
/-- Terminal tissue state at surface arrival (`z = 0`). -/
@[expose] noncomputable def terminalState (τ : EuclideanSpace ℝ (Fin kStops)) :
    EuclideanSpace ℝ (Fin m.n) :=
  seq.transitExit ⟨kStops, Nat.lt_succ_self kStops⟩ (segmentEntry seq τ kStops)
theorem terminalState_def (τ : EuclideanSpace ℝ (Fin kStops)) : terminalState seq τ =
    seq.transitExit ⟨kStops, Nat.lt_succ_self kStops⟩ (segmentEntry seq τ kStops) := rfl
/-- Forward risk accumulated before transit arc `r : ℕ`. -/
@[expose] noncomputable def prefixRiskAux (τ : EuclideanSpace ℝ (Fin kStops)) : ℕ → ℝ
  | 0 => 0
  | r + 1 =>
    if hr : r < kStops then
      let j : Fin kStops := ⟨r, hr⟩
      prefixRiskAux τ r + seq.transitRisk j.castSucc (segmentEntry seq τ r) +
        seq.holdRisk j (τ j) (holdEntry seq τ j)
    else prefixRiskAux τ r
/-- Forward risk accumulated prior to hold `j : Fin kStops` (including transit arc `j`). -/
@[expose] noncomputable def prefixRisk (τ : EuclideanSpace ℝ (Fin kStops)) (j : Fin kStops) : ℝ :=
  prefixRiskAux seq τ j.val + seq.transitRisk j.castSucc (segmentEntry seq τ j.val)
theorem prefixRisk_def (τ : EuclideanSpace ℝ (Fin kStops)) (j : Fin kStops) :
    prefixRisk seq τ j =
      prefixRiskAux seq τ j.val + seq.transitRisk j.castSucc (segmentEntry seq τ j.val) := rfl
/-- Suffix risk starting at entry of transit arc `r` with incoming tissue state `P`. -/
@[expose] noncomputable def transitSuffixRisk (τ : EuclideanSpace ℝ (Fin kStops)) (r : ℕ)
    (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  if hr : r < kStops then
    let j : Fin kStops := ⟨r, hr⟩
    let xHold := seq.transitExit j.castSucc P
    seq.transitRisk j.castSucc P + seq.holdRisk j (τ j) xHold +
      transitSuffixRisk τ (r + 1) (seq.holdFlow j (τ j) xHold)
  else if r = kStops then
    let rFin : Fin (kStops + 1) := ⟨kStops, Nat.lt_succ_self kStops⟩
    seq.transitRisk rFin P + m.psi (clampNonneg (seq.transitExit rFin P))
  else 0
termination_by kStops - r
/-- Suffix risk starting at entry of hold `j` with incoming tissue state `P`. -/
@[expose] noncomputable def holdEntrySuffixRisk (τ : EuclideanSpace ℝ (Fin kStops))
    (j : Fin kStops) (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  seq.holdRisk j (τ j) P + transitSuffixRisk seq τ (j.val + 1) (seq.holdFlow j (τ j) P)
theorem holdEntrySuffixRisk_def (τ : EuclideanSpace ℝ (Fin kStops)) (j : Fin kStops)
    (P : EuclideanSpace ℝ (Fin m.n)) : holdEntrySuffixRisk seq τ j P =
      seq.holdRisk j (τ j) P + transitSuffixRisk seq τ (j.val + 1) (seq.holdFlow j (τ j) P) := rfl
/-- Suffix risk `W_{j+1}(y)` starting immediately after hold `j` with exit state `y`. -/
@[expose] noncomputable def postHoldSuffix (τ : EuclideanSpace ℝ (Fin kStops)) (j : Fin kStops)
    (y : EuclideanSpace ℝ (Fin m.n)) : ℝ := transitSuffixRisk seq τ (j.val + 1) y
theorem postHoldSuffix_def (τ : EuclideanSpace ℝ (Fin kStops)) (j : Fin kStops)
    (y : EuclideanSpace ℝ (Fin m.n)) :
    postHoldSuffix seq τ j y = transitSuffixRisk seq τ (j.val + 1) y := rfl
/-- Total risk `R(τ)` of the fixed-stop schedule with dwell vector `τ`. -/
@[expose] noncomputable def dwellRisk (τ : EuclideanSpace ℝ (Fin kStops)) : ℝ :=
  transitSuffixRisk seq τ 0 m.pInit
theorem dwellRisk_def (τ : EuclideanSpace ℝ (Fin kStops)) :
    dwellRisk seq τ = transitSuffixRisk seq τ 0 m.pInit := rfl
/-- Scalarized objective `J_λ(τ) = ∑ j, τ j + fixedTransitTime + λ * R(τ)`. -/
@[expose] noncomputable def dwellScalarCost (lam : ℝ) (τ : EuclideanSpace ℝ (Fin kStops)) : ℝ :=
  (∑ j : Fin kStops, τ j) + seq.fixedTransitTime + lam * dwellRisk seq τ
theorem dwellScalarCost_def (lam : ℝ) (τ : EuclideanSpace ℝ (Fin kStops)) :
    dwellScalarCost seq lam τ =
      (∑ j : Fin kStops, τ j) + seq.fixedTransitTime + lam * dwellRisk seq τ := rfl
/-- Forward terminal state starting from transit arc `r` with incoming state `P`. -/
@[expose] noncomputable def forwardTerminalState (τ : EuclideanSpace ℝ (Fin kStops)) (r : ℕ)
    (P : EuclideanSpace ℝ (Fin m.n)) : EuclideanSpace ℝ (Fin m.n) :=
  if hr : r < kStops then
    let j : Fin kStops := ⟨r, hr⟩
    forwardTerminalState τ (r + 1) (seq.holdFlow j (τ j) (seq.transitExit j.castSucc P))
  else if r = kStops then seq.transitExit ⟨kStops, Nat.lt_succ_self kStops⟩ P else P
termination_by kStops - r

/-- Recursion step for `transitSuffixRisk` when `r < kStops`. -/
theorem transitSuffixRisk_lt (τ : EuclideanSpace ℝ (Fin kStops)) {r : ℕ} (hr : r < kStops)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    transitSuffixRisk seq τ r P =
      let j : Fin kStops := ⟨r, hr⟩
      let xHold := seq.transitExit j.castSucc P
      seq.transitRisk j.castSucc P + seq.holdRisk j (τ j) xHold +
        transitSuffixRisk seq τ (r + 1) (seq.holdFlow j (τ j) xHold) := by
  rw [transitSuffixRisk]; simp only [hr, dite_true]
/-- Base step for `transitSuffixRisk` at `r = kStops`. -/
theorem transitSuffixRisk_eq (τ : EuclideanSpace ℝ (Fin kStops))
    (P : EuclideanSpace ℝ (Fin m.n)) :
    transitSuffixRisk seq τ kStops P =
      let rFin : Fin (kStops + 1) := ⟨kStops, Nat.lt_succ_self kStops⟩
      seq.transitRisk rFin P + m.psi (clampNonneg (seq.transitExit rFin P)) := by
  rw [transitSuffixRisk]; simp only [lt_irrefl, dite_false, ite_true]
/-- Vanishing of `transitSuffixRisk` for `kStops < r`. -/
theorem transitSuffixRisk_gt (τ : EuclideanSpace ℝ (Fin kStops)) {r : ℕ} (hr : kStops < r)
    (P : EuclideanSpace ℝ (Fin m.n)) : transitSuffixRisk seq τ r P = 0 := by
  rw [transitSuffixRisk]; simp only [not_lt_of_gt hr, dite_false, hr.ne', ite_false]
/-- Recursion step for `forwardTerminalState` when `r < kStops`. -/
theorem forwardTerminalState_lt (τ : EuclideanSpace ℝ (Fin kStops)) {r : ℕ} (hr : r < kStops)
    (P : EuclideanSpace ℝ (Fin m.n)) : forwardTerminalState seq τ r P =
      let j : Fin kStops := ⟨r, hr⟩
      forwardTerminalState seq τ (r + 1) (seq.holdFlow j (τ j) (seq.transitExit j.castSucc P)) := by
  rw [forwardTerminalState]; simp only [hr, dite_true]
/-- Base step for `forwardTerminalState` at `r = kStops`. -/
theorem forwardTerminalState_eq (τ : EuclideanSpace ℝ (Fin kStops))
    (P : EuclideanSpace ℝ (Fin m.n)) :
    forwardTerminalState seq τ kStops P = seq.transitExit ⟨kStops, Nat.lt_succ_self kStops⟩ P := by
  rw [forwardTerminalState]; simp only [lt_irrefl, dite_false, ite_true]

private lemma segmentEntry_updateDwell_of_le (τ : EuclideanSpace ℝ (Fin kStops))
    (j : Fin kStops) (t : ℝ) :
    ∀ r ≤ j.val, segmentEntry seq (updateDwell τ j t) r = segmentEntry seq τ r := by
  intro r hr; induction r with
  | zero => rfl
  | succ r ih =>
    have hrk : r < kStops := lt_of_lt_of_le (Nat.lt_succ_self r) (hr.trans j.isLt.le)
    have hne : (⟨r, hrk⟩ : Fin kStops) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
    simp only [segmentEntry, hrk, dite_true, ih (Nat.le_of_succ_le hr), updateDwell_apply,
      Function.update_of_ne hne]

private lemma prefixRiskAux_updateDwell_of_le (τ : EuclideanSpace ℝ (Fin kStops))
    (j : Fin kStops) (t : ℝ) :
    ∀ r ≤ j.val, prefixRiskAux seq (updateDwell τ j t) r = prefixRiskAux seq τ r := by
  intro r hr; induction r with
  | zero => rfl
  | succ r ih =>
    have hrk : r < kStops := lt_of_lt_of_le (Nat.lt_succ_self r) (hr.trans j.isLt.le)
    have hne : (⟨r, hrk⟩ : Fin kStops) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
    simp only [prefixRiskAux, hrk, dite_true, ih (Nat.le_of_succ_le hr), holdEntry,
      segmentEntry_updateDwell_of_le seq τ j t r (Nat.le_of_succ_le hr), updateDwell_apply,
      Function.update_of_ne hne]

private lemma transitSuffixRisk_updateDwell_of_gt (τ : EuclideanSpace ℝ (Fin kStops))
    (j : Fin kStops) (t : ℝ) :
    ∀ d r (P : EuclideanSpace ℝ (Fin m.n)), r + d = kStops + 1 → j.val < r →
      transitSuffixRisk seq (updateDwell τ j t) r P = transitSuffixRisk seq τ r P := by
  intro d; induction d with
  | zero =>
    intro r P hdr _; have hrk : kStops < r := by omega
    rw [transitSuffixRisk_gt seq _ hrk, transitSuffixRisk_gt seq _ hrk]
  | succ d ih =>
    intro r P hdr hr; rcases lt_trichotomy r kStops with hrk | hr_eq | hrk
    · have hne : (⟨r, hrk⟩ : Fin kStops) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
      rw [transitSuffixRisk_lt seq _ hrk, transitSuffixRisk_lt seq _ hrk]
      simp only [updateDwell_apply, Function.update_of_ne hne]
      rw [ih (r + 1) _ (by omega) (by omega)]
    · rw [hr_eq, transitSuffixRisk_eq, transitSuffixRisk_eq]
    · rw [transitSuffixRisk_gt seq _ hrk, transitSuffixRisk_gt seq _ hrk]

private lemma forwardTerminalState_updateDwell_of_gt (τ : EuclideanSpace ℝ (Fin kStops))
    (j : Fin kStops) (t : ℝ) :
    ∀ d r (P : EuclideanSpace ℝ (Fin m.n)), r + d = kStops → j.val < r →
      forwardTerminalState seq (updateDwell τ j t) r P = forwardTerminalState seq τ r P := by
  intro d; induction d with
  | zero =>
    intro r P hdr _; have hr_eq : r = kStops := by omega
    rw [hr_eq, forwardTerminalState_eq, forwardTerminalState_eq]
  | succ d ih =>
    intro r P hdr hr; have hrk : r < kStops := by omega
    have hne : (⟨r, hrk⟩ : Fin kStops) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
    rw [forwardTerminalState_lt seq _ hrk, forwardTerminalState_lt seq _ hrk]
    simp only [updateDwell_apply, Function.update_of_ne hne]
    exact ih (r + 1) _ (by omega) (by omega)

private lemma dwellRisk_split (τ : EuclideanSpace ℝ (Fin kStops)) : ∀ r ≤ kStops,
    dwellRisk seq τ = prefixRiskAux seq τ r + transitSuffixRisk seq τ r (segmentEntry seq τ r) := by
  intro r hr; induction r with
  | zero => simp [dwellRisk, prefixRiskAux, segmentEntry]
  | succ r ih =>
    have hrk : r < kStops := hr; rw [ih (Nat.le_of_succ_le hr), transitSuffixRisk_lt seq τ hrk]
    simp only [prefixRiskAux, hrk, dite_true, holdEntry, segmentEntry]; ring

/-- Prefix-hold-suffix decomposition of `dwellRisk` isolating dwell `j`. -/
theorem dwellRisk_eq_prefix_add_hold_add_postHold (τ : EuclideanSpace ℝ (Fin kStops))
    (j : Fin kStops) (t : ℝ) : dwellRisk seq (updateDwell τ j t) =
      prefixRisk seq τ j + seq.holdRisk j t (holdEntry seq τ j) +
        postHoldSuffix seq τ j (seq.holdFlow j t (holdEntry seq τ j)) := by
  rw [dwellRisk_split seq (updateDwell τ j t) j.val j.isLt.le,
    transitSuffixRisk_lt seq (updateDwell τ j t) j.isLt]
  have hsuf : ∀ P, transitSuffixRisk seq (updateDwell τ j t) (j.val + 1) P =
      postHoldSuffix seq τ j P := fun P =>
    transitSuffixRisk_updateDwell_of_gt seq τ j t (kStops - j.val) (j.val + 1) P
      (by omega) (Nat.lt_succ_self _)
  simp only [prefixRisk, holdEntry, segmentEntry_updateDwell_of_le seq τ j t j.val le_rfl,
    prefixRiskAux_updateDwell_of_le seq τ j t j.val le_rfl, updateDwell_apply, Function.update_self]
  rw [hsuf]; ring

/-- Splitting identity for `forwardTerminalState` along `r ≤ kStops`. -/
theorem terminalState_eq_forwardTerminalState (τ : EuclideanSpace ℝ (Fin kStops)) : ∀ r ≤ kStops,
    terminalState seq τ = forwardTerminalState seq τ r (segmentEntry seq τ r) := by
  intro r hr
  suffices ∀ d s, s + d = kStops →
      terminalState seq τ = forwardTerminalState seq τ s (segmentEntry seq τ s) from
    this (kStops - r) r (Nat.add_sub_of_le hr)
  intro d; induction d with
  | zero =>
    intro s hs; have hs_eq : s = kStops := by omega
    rw [hs_eq, forwardTerminalState_eq, terminalState_def]
  | succ d ih =>
    intro s hs; have hsk : s < kStops := by omega
    rw [ih (s + 1) (by omega), forwardTerminalState_lt seq τ hsk]
    simp only [segmentEntry, hsk, dite_true]

/-- Terminal state as a function of dwell `t` at stop `j`. -/
theorem terminalState_updateDwell (τ : EuclideanSpace ℝ (Fin kStops)) (j : Fin kStops) (t : ℝ) :
    terminalState seq (updateDwell τ j t) =
      forwardTerminalState seq τ (j.val + 1) (seq.holdFlow j t (holdEntry seq τ j)) := by
  rw [terminalState_eq_forwardTerminalState seq (updateDwell τ j t) j.val j.isLt.le,
    forwardTerminalState_lt seq (updateDwell τ j t) j.isLt]
  simp only [holdEntry, segmentEntry_updateDwell_of_le seq τ j t j.val le_rfl,
    updateDwell_apply, Function.update_self]
  exact forwardTerminalState_updateDwell_of_gt seq τ j t (kStops - (j.val + 1)) (j.val + 1) _
    (by omega) (Nat.lt_succ_self _)

/-- For `τ ∈ ODE.nonnegOrthant (Fin kStops)`, every `segmentEntry` lies in `nonnegOrthant`. -/
theorem segmentEntry_mem_nonnegOrthant
    {τ : EuclideanSpace ℝ (Fin kStops)} (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops)) (r : ℕ) :
    segmentEntry seq τ r ∈ ODE.nonnegOrthant (Fin m.n) := by
  induction r with
  | zero => exact m.hpInit_nonneg
  | succ r ih =>
    by_cases hr : r < kStops
    · simp only [segmentEntry, hr, dite_true]
      exact seq.holdFlow_mem_nonnegOrthant ⟨r, hr⟩ (hτ _)
        (seq.transitFlow_mem_nonnegOrthant ⟨seq.transitDur_nonneg _, le_rfl⟩ ih)
    · simp only [segmentEntry, hr, dite_false]; exact ih

/-- For `τ ∈ ODE.nonnegOrthant (Fin kStops)`, every `holdEntry` lies in `nonnegOrthant`. -/
theorem holdEntry_mem_nonnegOrthant
    {τ : EuclideanSpace ℝ (Fin kStops)} (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops))
    (j : Fin kStops) : holdEntry seq τ j ∈ ODE.nonnegOrthant (Fin m.n) :=
  seq.transitFlow_mem_nonnegOrthant ⟨seq.transitDur_nonneg _, le_rfl⟩
    (segmentEntry_mem_nonnegOrthant seq hτ j.val)

/-- For `τ ∈ ODE.nonnegOrthant (Fin kStops)`, `terminalState` lies in `nonnegOrthant`. -/
theorem terminalState_mem_nonnegOrthant
    {τ : EuclideanSpace ℝ (Fin kStops)} (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops)) :
    terminalState seq τ ∈ ODE.nonnegOrthant (Fin m.n) :=
  seq.transitFlow_mem_nonnegOrthant ⟨seq.transitDur_nonneg _, le_rfl⟩
    (segmentEntry_mem_nonnegOrthant seq hτ kStops)

/-- Nonnegativity of `transitSuffixRisk` for `τ ∈ ODE.nonnegOrthant` and `P ∈ nonnegOrthant`. -/
theorem transitSuffixRisk_nonneg
    {τ : EuclideanSpace ℝ (Fin kStops)} (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops))
    (r : ℕ) {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) :
    0 ≤ transitSuffixRisk seq τ r P := by
  suffices ∀ d r P, r + d = kStops + 1 → P ∈ ODE.nonnegOrthant (Fin m.n) →
      0 ≤ transitSuffixRisk seq τ r P by
    by_cases hr : r ≤ kStops
    · exact this (kStops + 1 - r) r P (by omega) hP
    · rw [transitSuffixRisk_gt seq τ (by omega)]
  intro d; induction d with
  | zero => intro r P hdr _; rw [transitSuffixRisk_gt seq τ (by omega)]
  | succ d ih =>
    intro r P hdr hP; rcases lt_trichotomy r kStops with hrk | hr_eq | hrk
    · rw [transitSuffixRisk_lt seq τ hrk]
      have hx := seq.transitFlow_mem_nonnegOrthant
        (r := (⟨r, hrk⟩ : Fin kStops).castSucc) ⟨seq.transitDur_nonneg _, le_rfl⟩ hP
      have hy := seq.holdFlow_mem_nonnegOrthant ⟨r, hrk⟩ (hτ ⟨r, hrk⟩) hx
      exact add_nonneg (add_nonneg (seq.transitRisk_nonneg _ P) (seq.holdRisk_nonneg _ (hτ _) _))
        (ih (r + 1) _ (by omega) hy)
    · rw [hr_eq, transitSuffixRisk_eq]; dsimp only
      have hx := seq.transitFlow_mem_nonnegOrthant (r := ⟨kStops, Nat.lt_succ_self kStops⟩)
        ⟨seq.transitDur_nonneg _, le_rfl⟩ hP
      rw [FixedStopSequence.transitExit_def, clampNonneg_eq_self hx]
      exact add_nonneg (seq.transitRisk_nonneg _ P) (m.hpsi_nonneg _ hx)
    · rw [transitSuffixRisk_gt seq τ hrk]

/-- Nonnegativity of `dwellRisk` on `ODE.nonnegOrthant (Fin kStops)`. -/
theorem dwellRisk_nonneg
    {τ : EuclideanSpace ℝ (Fin kStops)} (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops)) :
    0 ≤ dwellRisk seq τ := transitSuffixRisk_nonneg seq hτ 0 m.hpInit_nonneg

/-- Componentwise monotonicity of `transitSuffixRisk` in `P` for `τ ∈ ODE.nonnegOrthant`. -/
theorem transitSuffixRisk_mono [Finite G] [MeasurableSingletonClass G]
    {τ : EuclideanSpace ℝ (Fin kStops)} (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops))
    (r : ℕ) {P Q : EuclideanSpace ℝ (Fin m.n)} (hPQ : ∀ i, P i ≤ Q i) :
    transitSuffixRisk seq τ r P ≤ transitSuffixRisk seq τ r Q := by
  suffices ∀ d r P Q, r + d = kStops + 1 → (∀ i, P i ≤ Q i) →
      transitSuffixRisk seq τ r P ≤ transitSuffixRisk seq τ r Q by
    by_cases hr : r ≤ kStops
    · exact this (kStops + 1 - r) r P Q (by omega) hPQ
    · rw [transitSuffixRisk_gt seq τ (by omega), transitSuffixRisk_gt seq τ (by omega)]
  intro d; induction d with
  | zero =>
    intro r P Q hdr _
    rw [transitSuffixRisk_gt seq τ (by omega), transitSuffixRisk_gt seq τ (by omega)]
  | succ d ih =>
    intro r P Q hdr hPQ; rcases lt_trichotomy r kStops with hrk | hr_eq | hrk
    · rw [transitSuffixRisk_lt seq τ hrk, transitSuffixRisk_lt seq τ hrk]
      have hx : ∀ i, seq.transitExit (⟨r, hrk⟩ : Fin kStops).castSucc P i ≤
          seq.transitExit (⟨r, hrk⟩ : Fin kStops).castSucc Q i :=
        fun i => seq.transitFlow_mono (seq.transitDur_nonneg _) le_rfl hPQ i
      have hy : ∀ i, seq.holdFlow ⟨r, hrk⟩ (τ ⟨r, hrk⟩)
            (seq.transitExit (⟨r, hrk⟩ : Fin kStops).castSucc P) i ≤
          seq.holdFlow ⟨r, hrk⟩ (τ ⟨r, hrk⟩)
            (seq.transitExit (⟨r, hrk⟩ : Fin kStops).castSucc Q) i :=
        fun i => seq.holdFlow_mono ⟨r, hrk⟩ (τ ⟨r, hrk⟩) hx i
      exact add_le_add (add_le_add (seq.transitRisk_mono _ hPQ) (seq.holdRisk_mono _ (hτ _) hx))
        (ih (r + 1) _ _ (by omega) hy)
    · rw [hr_eq, transitSuffixRisk_eq, transitSuffixRisk_eq]
      exact add_le_add (seq.transitRisk_mono _ hPQ) (m.hpsi_mono _ _ (clampNonneg_mem _) fun i =>
        clampNonneg_mono (fun k => seq.transitFlow_mono (seq.transitDur_nonneg _) le_rfl hPQ k) i)
    · rw [transitSuffixRisk_gt seq τ hrk, transitSuffixRisk_gt seq τ hrk]

/-- Componentwise monotonicity of the suffix risk `W_{j+1}` (`postHoldSuffix`) for
`τ ∈ ODE.nonnegOrthant (Fin kStops)`. -/
theorem postHoldSuffix_mono [Finite G] [MeasurableSingletonClass G]
    {τ : EuclideanSpace ℝ (Fin kStops)} (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops))
    (j : Fin kStops) {y y' : EuclideanSpace ℝ (Fin m.n)} (hy : ∀ i, y i ≤ y' i) :
    postHoldSuffix seq τ j y ≤ postHoldSuffix seq τ j y' :=
  transitSuffixRisk_mono seq hτ (j.val + 1) hy

end DwellRecursion

end Papers.arxiv_2510_17551

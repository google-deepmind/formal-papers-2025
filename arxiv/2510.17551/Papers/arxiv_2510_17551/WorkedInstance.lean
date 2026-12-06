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

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.GasEnvelope
public import Papers.arxiv_2510_17551.GasPruning
public import Papers.arxiv_2510_17551.OxygenBudget
public import Papers.arxiv_2510_17551.BangBangAndGrid
public import Papers.arxiv_2510_17551.DwellSchedules
public import Papers.arxiv_2510_17551.DwellMarginals

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worked Three-Compartment Bounce Instance and Zero-Inert Consolidation

Section 8 (`sec:worked-example`, `tab:worked-compartments`, gas-envelope thresholds underlying
`fig:worked-instance`(a), and zero-inert consolidation underlying `fig:worked-instance`(b)) of
Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules* (`arXiv:2510.17551`), under
standard Lean axioms. The companion realized nonconvex frontier witness (`fig:worked-instance`(c))
is proved in `WorkedInstanceFrontier.lean`.

## Main declarations

* `WorkedGas`, `workedStopDepths`, `workedModel`, `worked_bounce_ordering`, `worked_pInit_bounds`:
  three-compartment, three-gas 25-minute square bounce model (`sec:worked-example`,
  `tab:worked-compartments`).
* `workedEnvGas`, `worked_gasEnvelope`, `worked_envelopeSelector_eq`: exact piecewise
  minimum-inert gas envelope across `(22.627, 30]`, `(6.627, 22.627]`, and `[0, 6.627]`
  (the gas-switching profile underlying `fig:worked-instance`(a)).
* `worked_qMax_eq`, `worked_pBar_eq`, `worked_noStopTransitHorizon_eq`,
  `workedQMaxPaper`, `worked_qMaxPaper_bounds`, `workedBfPaper`, `worked_noStopBf_bounds`,
  `workedNoStopLr`, `workedNoStopLr_bounds`, `workedNoStopLr_valid`, `workedNoStopLrBox`,
  `workedNoStopLrBox_valid`, `workedNoStopBPaper0`, `worked_noStopB_h0_bounds`,
  `workedNoStopLpsi30`, `workedNoStopLpsi30_bounds`, `workedNoStopLpsi30_valid`,
  `workedNoStopBPaper30`, `worked_noStopB_h30_bounds`: evaluation of the sufficient no-stop
  certificate (`thm:no-stop`).
* `workedFixedStops`, `workedScheduleTime`, `worked_oxygen_3m_dominated`:
  six-stop schedule at `(18, 15, 12, 9, 6, 3)` m and zero-inert 3 m hold consolidation
  (`thm:zero-inert`, qualitative consolidation mechanism for `fig:worked-instance`(b)).

## Source correspondence

* `main.tex`: Section 8, lines 1711–1918 (`sec:worked-example`,
  `tab:worked-compartments`).

## Formalization notes

The external numerical optimizer outputs in `tab:worked-solutions` (`main.tex:1778–1812`,
`H_surf = 0` and `H_surf = 30` continuous dwell vectors, solution diagnostics, and centered
differences) and the plotted optimized profile coordinates in `fig:worked-instance`(a)–(b)
(`main.tex:1833–1879`) are not certified in Lean; this module formalizes the analytical model
parameters, initial tissue tensions, exact gas-switching envelope, no-stop threshold constants, and
zero-inert 3 m hold consolidation theorem.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

/-! ## Local Access Bridges for Imported Exposed Definitions -/

section AccessHelpers
variable {G : Type*} (m : DecompressionModel G)

private lemma ambientPressure_val (z : ℝ) : m.ambientPressure z = m.pSurf + m.gamma * z := rfl
private lemma inertFrac_val (g : G) : m.inertFrac g = m.fN2 g + m.fHe g := rfl
private lemma inspiredInert_val (g : G) (z : ℝ) :
    m.inspiredInert g z = m.inertFrac g * (m.ambientPressure z - m.w) := rfl
private lemma ppO2_val (g : G) (z : ℝ) :
    m.ppO2 g z = m.fO2 g * (m.ambientPressure z - m.w) := rfl
private lemma narFrac_val (g : G) : m.narFrac g = m.fN2 g + m.eta * m.fO2 g := rfl
private lemma endDepth_val (g : G) (z : ℝ) : m.endDepth g z =
    (m.narFrac g / (79 / 100 : ℝ) * (m.ambientPressure z - m.w) + m.w - m.pSurf) / m.gamma := rfl
private lemma isFeasibleGas_iff (z : ℝ) (g : G) : m.IsFeasibleGas z g ↔
    m.pMin ≤ m.ppO2 g z ∧ m.ppO2 g z ≤ m.pMax ∧ m.endDepth g z ≤ m.endMax := Iff.rfl
private lemma rateConst_val (i : Fin m.n) : m.rateConst i = Real.log 2 / m.tau i := rfl
private lemma ceiling_val (i : Fin m.n) (z : ℝ) :
    m.ceiling i z = m.a i + m.b i * m.ambientPressure z := rfl
private lemma normOversat_val (i : Fin m.n) (z p : ℝ) :
    m.normOversat i z p = max 0 ((p - m.ceiling i z) / m.ceiling i z) := rfl
private lemma runningPenalty_val (z : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) :
    m.runningPenalty z P = ∑ i : Fin m.n, m.phi i (m.normOversat i z (P i)) := rfl
private lemma surfaceTailCoord_val (gSurf : G) (i : Fin m.n) (s p : ℝ) :
    m.surfaceTailCoord gSurf i s p =
      m.inspiredInert gSurf 0 + (p - m.inspiredInert gSurf 0) * Real.exp (-m.rateConst i * s) :=
  rfl
private lemma surfaceTailPsi_val (gSurf : G) (hSurf : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) :
    m.surfaceTailPsi gSurf hSurf P =
      ∑ i : Fin m.n, ∫ s in (0 : ℝ)..hSurf,
        m.phi i (m.normOversat i 0 (m.surfaceTailState gSurf s P i)) := rfl
private lemma stagedAscentTime_nil (t : ℝ) : stagedAscentTime [] t = 0 := rfl
private lemma stagedAscentTime_cons (h a : ℝ) (rest : List (ℝ × ℝ)) (t : ℝ) :
    stagedAscentTime ((h, a) :: rest) t =
      min a (max 0 (t - h)) + stagedAscentTime rest (t - (h + a)) := rfl
private lemma sub_totalHoldTime_val (sub : StagedZeroInertSubprofile G m) :
    sub.totalHoldTime = (sub.stages.map Prod.fst).sum := rfl
private lemma sub_accumRisk_val (sub : StagedZeroInertSubprofile G m) :
    sub.accumRisk = ∫ t in (0 : ℝ)..sub.duration, m.runningPenalty (sub.depth t)
      (sub.tissueState t) := rfl
private lemma sub_depth_val (sub : StagedZeroInertSubprofile G m) (t : ℝ) :
    sub.depth t = sub.zHigh - m.zDotMax * stagedAscentTime sub.stages t := rfl
private lemma suffixRiskFrom_val (T_suf : ℝ) (zSuf qSuf : ℝ → ℝ)
    (pEntry : EuclideanSpace ℝ (Fin m.n)) :
    suffixRiskFrom m T_suf zSuf qSuf pEntry =
      (∫ t in (0 : ℝ)..T_suf, m.runningPenalty (zSuf t)
        (WithLp.toLp 2 fun i => tissueCoord (m.rateConst i) (pEntry i) qSuf t)) +
      m.psi (WithLp.toLp 2 fun i => tissueCoord (m.rateConst i) (pEntry i) qSuf T_suf) := rfl

end AccessHelpers

/-! ## Worked Three-Compartment Bounce Model (`sec:worked-example`, `tab:worked-compartments`) -/

/-- Three-gas alphabet `{air, EAN50, oxygen}` for the worked multi-compartment instance. -/
inductive WorkedGas : Type
  | air
  | ean50
  | oxygen
  deriving DecidableEq

instance : Fintype WorkedGas where
  elems := {.air, .ean50, .oxygen}
  complete g := by cases g <;> simp

instance : MeasurableSpace WorkedGas := ⊤
instance : MeasurableSingletonClass WorkedGas := ⟨fun _ => trivial⟩

/-- Allowed decompression stop depths `(18, 15, 12, 9, 6, 3)` m. -/
def workedStopDepths : Fin 6 → ℝ := ![18, 15, 12, 9, 6, 3]

/-- Definitional formula for `workedStopDepths`. -/
theorem workedStopDepths_def : workedStopDepths = ![18, 15, 12, 9, 6, 3] := by rfl

/-- Surface equilibrium inspired inert pressure `q_0 = 0.79 * (1 - w) = 0.740467` bar. -/
@[expose] noncomputable def workedQ0 : ℝ := 79 / 100 * (1 - 627 / 10000)

/-- Definitional formula for `workedQ0`. -/
theorem workedQ0_def : workedQ0 = 79 / 100 * (1 - 627 / 10000) := by rfl

/-- Bottom air inspired inert pressure `q_30 = 0.79 * (4 - w) = 3.110467` bar. -/
@[expose] noncomputable def workedQ30 : ℝ := 79 / 100 * (4 - 627 / 10000)

/-- Definitional formula for `workedQ30`. -/
theorem workedQ30_def : workedQ30 = 79 / 100 * (4 - 627 / 10000) := by rfl

private lemma workedQ0_val : workedQ0 = 740467 / 1000000 := by
  rw [workedQ0_def]; norm_num

private lemma workedQ30_val : workedQ30 = 3110467 / 1000000 := by
  rw [workedQ30_def]; norm_num

private def workedTau : Fin 3 → ℝ := ![5, 20, 80]
private noncomputable def workedA : Fin 3 → ℝ := ![95 / 100, 8 / 10, 65 / 100]
private noncomputable def workedB : Fin 3 → ℝ := ![6 / 10, 55 / 100, 5 / 10]
private def workedC : Fin 3 → ℝ := ![1, 2, 4]
private noncomputable def workedFO2 : WorkedGas → ℝ
  | .air => 21 / 100
  | .ean50 => 50 / 100
  | .oxygen => 1
private noncomputable def workedFN2 : WorkedGas → ℝ
  | .air => 79 / 100
  | .ean50 => 50 / 100
  | .oxygen => 0

private noncomputable def workedPInit : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i =>
    workedQ30 + (workedQ0 - workedQ30) * Real.exp (-25 * (Real.log 2 / workedTau i))

private lemma workedPInit_lt_q30 (i : Fin 3) : workedPInit i < workedQ30 := by
  change workedQ30 + (workedQ0 - workedQ30) * Real.exp (-25 * (Real.log 2 / workedTau i)) <
    workedQ30
  have hdiff : workedQ0 - workedQ30 < 0 := by norm_num [workedQ0_val, workedQ30_val]
  have hexp : 0 < Real.exp (-25 * (Real.log 2 / workedTau i)) := Real.exp_pos _
  linarith [mul_neg_of_neg_of_pos hdiff hexp]

/-- Auxiliary zero-tail (`H_surf = 0`) three-compartment decompression model used to construct
`workedModel` for general surface observation horizons `hSurf ≥ 0`. -/
@[expose, reducible] noncomputable def workedNoTailModel : DecompressionModel WorkedGas where
  pSurf := 1
  hpSurf := by norm_num
  gamma := 1 / 10
  hgamma := by norm_num
  w := 627 / 10000
  hw_pos := by norm_num
  hw_lt := by norm_num
  zMax := 30
  hzMax := by norm_num
  fO2 | .air => 21 / 100 | .ean50 => 50 / 100 | .oxygen => 1
  fN2 | .air => 79 / 100 | .ean50 => 50 / 100 | .oxygen => 0
  fHe _ := 0
  hfO2_nonneg g := by cases g <;> norm_num
  hfN2_nonneg g := by cases g <;> norm_num
  hfHe_nonneg _ := le_rfl
  hfrac_sum g := by cases g <;> norm_num
  pMin := 16 / 100
  pMax := 16 / 10
  hpMin := by norm_num
  hpMin_le := by norm_num
  eta := 0
  heta := by norm_num
  endMax := 30
  hendMax := by norm_num
  hfeasible_nonempty z hz := ⟨.air, by
    have hz0 : 0 ≤ z := hz.1
    have hz30 : z ≤ 30 := hz.2
    refine ⟨by nlinarith, by nlinarith, by linarith⟩⟩
  n := 3
  tau := ![5, 20, 80]
  htau_pos i := by fin_cases i <;> norm_num
  a := ![95 / 100, 8 / 10, 65 / 100]
  b := ![6 / 10, 55 / 100, 5 / 10]
  ha_pos i := by fin_cases i <;> norm_num
  hb_pos i := by fin_cases i <;> norm_num
  hb_le i := by fin_cases i <;> norm_num
  pInit := WithLp.toLp 2 fun i =>
    workedQ30 + (workedQ0 - workedQ30) *
      Real.exp (-25 * (Real.log 2 / (![5, 20, 80] : Fin 3 → ℝ) i))
  hpInit_nonneg i := by
    change 0 ≤ workedQ30 + (workedQ0 - workedQ30) *
      Real.exp (-25 * (Real.log 2 / (![5, 20, 80] : Fin 3 → ℝ) i))
    have htau : 0 < (![5, 20, 80] : Fin 3 → ℝ) i := by fin_cases i <;> norm_num
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexp_lt : Real.exp (-25 * (Real.log 2 / (![5, 20, 80] : Fin 3 → ℝ) i)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [div_pos hlog htau])
    have hdiff : 0 ≤ workedQ30 - workedQ0 := by norm_num [workedQ0_def, workedQ30_def]
    have hq0 : 0 ≤ workedQ0 := by norm_num [workedQ0_def]
    nlinarith
  zStart := 30
  hzStart := by norm_num
  zExit := 1
  hzExit_pos := by norm_num
  hzExit_le := by norm_num
  zDotMax := 9
  hzDotMax := by norm_num
  phi i s := (![1, 2, 4] : Fin 3 → ℝ) i * s ^ 2
  hphi_nonneg i s _ := mul_nonneg (by fin_cases i <;> norm_num) (sq_nonneg s)
  hphi_convex i :=
    ((Even.convexOn_pow (by decide : Even 2)).smul
      (by fin_cases i <;> norm_num : (0 : ℝ) ≤ (![1, 2, 4] : Fin 3 → ℝ) i)).subset
      (Set.subset_univ _) (convex_Ici 0)
  hphi_mono i x hx y hy hxy :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) (by fin_cases i <;> norm_num)
  hphi_lip i :=
    (ConvexOn.locallyLipschitz
      ((Even.convexOn_pow (by decide : Even 2)).smul
        (by fin_cases i <;> norm_num :
          (0 : ℝ) ≤ (![1, 2, 4] : Fin 3 → ℝ) i))).locallyLipschitzOn
  hphi_zero i := by ring
  psi _ := 0
  hpsi_nonneg _ _ := le_rfl
  hpsi_cont := continuousOn_const
  hpsi_lip := (LipschitzWith.const 0).locallyLipschitz.locallyLipschitzOn
  hpsi_mono _ _ _ _ := le_rfl

/-- Exact three-compartment bounce decompression model (`sec:worked-example`,
`tab:worked-compartments`) parameterized by surface observation horizon `hSurf ≥ 0` on
surface air (`prop:surface-tail`). -/
@[expose, reducible] noncomputable def workedModel (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    DecompressionModel WorkedGas where
  pSurf := 1
  hpSurf := by norm_num
  gamma := 1 / 10
  hgamma := by norm_num
  w := 627 / 10000
  hw_pos := by norm_num
  hw_lt := by norm_num
  zMax := 30
  hzMax := by norm_num
  fO2 := workedNoTailModel.fO2
  fN2 := workedNoTailModel.fN2
  fHe := workedNoTailModel.fHe
  hfO2_nonneg := workedNoTailModel.hfO2_nonneg
  hfN2_nonneg := workedNoTailModel.hfN2_nonneg
  hfHe_nonneg := workedNoTailModel.hfHe_nonneg
  hfrac_sum := workedNoTailModel.hfrac_sum
  pMin := 16 / 100
  pMax := 16 / 10
  hpMin := by norm_num
  hpMin_le := by norm_num
  eta := 0
  heta := by norm_num
  endMax := 30
  hendMax := by norm_num
  hfeasible_nonempty := workedNoTailModel.hfeasible_nonempty
  n := 3
  tau := workedNoTailModel.tau
  htau_pos := workedNoTailModel.htau_pos
  a := workedNoTailModel.a
  b := workedNoTailModel.b
  ha_pos := workedNoTailModel.ha_pos
  hb_pos := workedNoTailModel.hb_pos
  hb_le := workedNoTailModel.hb_le
  pInit := workedNoTailModel.pInit
  hpInit_nonneg := workedNoTailModel.hpInit_nonneg
  zStart := 30
  hzStart := by norm_num
  zExit := 1
  hzExit_pos := by norm_num
  hzExit_le := by norm_num
  zDotMax := 9
  hzDotMax := by norm_num
  phi := workedNoTailModel.phi
  hphi_nonneg := workedNoTailModel.hphi_nonneg
  hphi_convex := workedNoTailModel.hphi_convex
  hphi_mono := workedNoTailModel.hphi_mono
  hphi_lip := workedNoTailModel.hphi_lip
  hphi_zero := workedNoTailModel.hphi_zero
  psi := if hSurf = 0 then (fun _ => 0) else workedNoTailModel.surfaceTailPsi .air hSurf
  hpsi_nonneg P hP := by
    by_cases h0 : hSurf = 0
    · simp only [h0, ↓reduceIte, le_rfl]
    · simp only [h0, ↓reduceIte]
      exact workedNoTailModel.surfaceTailPsi_nonneg .air hhSurf P
  hpsi_cont := by
    by_cases h0 : hSurf = 0
    · simp only [h0, ↓reduceIte]; exact continuousOn_const
    · simp only [h0, ↓reduceIte]
      exact workedNoTailModel.surfaceTailPsi_continuousOn .air hhSurf
  hpsi_lip := by
    by_cases h0 : hSurf = 0
    · simp only [h0, ↓reduceIte]
      exact (LipschitzWith.const 0).locallyLipschitz.locallyLipschitzOn
    · simp only [h0, ↓reduceIte]
      exact workedNoTailModel.surfaceTailPsi_locallyLipschitzOn .air hhSurf
  hpsi_mono P Q hP hPQ := by
    by_cases h0 : hSurf = 0
    · simp only [h0, ↓reduceIte, le_rfl]
    · simp only [h0, ↓reduceIte]
      exact workedNoTailModel.surfaceTailPsi_mono .air hhSurf hPQ

private lemma workedModel_fields (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    (workedModel hSurf hhSurf).pSurf = 1 ∧
    (workedModel hSurf hhSurf).gamma = 1 / 10 ∧
    (workedModel hSurf hhSurf).w = 627 / 10000 ∧
    (workedModel hSurf hhSurf).zMax = 30 ∧
    (workedModel hSurf hhSurf).pMin = 16 / 100 ∧
    (workedModel hSurf hhSurf).pMax = 16 / 10 ∧
    (workedModel hSurf hhSurf).eta = 0 ∧
    (workedModel hSurf hhSurf).endMax = 30 ∧
    (workedModel hSurf hhSurf).n = 3 ∧
    (workedModel hSurf hhSurf).zStart = 30 ∧
    (workedModel hSurf hhSurf).zExit = 1 ∧
    (workedModel hSurf hhSurf).zDotMax = 9 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma workedModel_pInit_eq (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) (i : Fin 3) :
    (workedModel hSurf hhSurf).pInit i = workedPInit i := by fin_cases i <;> rfl
private lemma workedModel_a_eq (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) (i : Fin 3) :
    (workedModel hSurf hhSurf).a i = workedA i := by fin_cases i <;> rfl
private lemma workedModel_b_eq (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) (i : Fin 3) :
    (workedModel hSurf hhSurf).b i = workedB i := by fin_cases i <;> rfl
private lemma workedModel_fO2_eq (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) (g : WorkedGas) :
    (workedModel hSurf hhSurf).fO2 g = workedFO2 g := by cases g <;> rfl
private lemma workedModel_fN2_eq (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) (g : WorkedGas) :
    (workedModel hSurf hhSurf).fN2 g = workedFN2 g := by cases g <;> rfl

/-- Bounce ordering (`main.tex:1727`): every compartment starts strictly below bottom air
saturation `q_30 = 3.110467` bar, placing the worked instance outside `thm:robust-endpoint`. -/
theorem worked_bounce_ordering (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    ∀ i : Fin 3, (workedModel hSurf hhSurf).pInit i < workedQ30 :=
  fun i => workedPInit_lt_q30 i

private lemma exp_neg_five_log_div_bounds {k : ℕ} (hk : k ≠ 0) {lo hi : ℝ}
    (hlo_pos : 0 < lo) (hhi_pos : 0 ≤ hi) (hlo : lo ^ k < 32) (hhi : 32 < hi ^ k) :
    hi⁻¹ < Real.exp (-((5 : ℝ) * Real.log 2 / k)) ∧
      Real.exp (-((5 : ℝ) * Real.log 2 / k)) < lo⁻¹ := by
  let u : ℝ := Real.exp (5 * Real.log 2 / k)
  have hu_pos : 0 < u := Real.exp_pos _
  have huk : u ^ k = 32 := by
    dsimp [u]; rw [← Real.exp_nat_mul]
    have harg : (k : ℝ) * (5 * Real.log 2 / k) = Real.log ((2 : ℝ) ^ 5) := by
      rw [Real.log_pow]; field_simp [Nat.cast_ne_zero.mpr hk]; ring
    rw [harg, Real.exp_log (by norm_num)]; norm_num
  have hu_lo : lo < u := (pow_lt_pow_iff_left₀ hlo_pos.le hu_pos.le hk).mp (huk ▸ hlo)
  have hu_hi : u < hi :=
    (pow_lt_pow_iff_left₀ hu_pos.le hhi_pos hk).mp (by rw [huk]; exact hhi)
  rw [Real.exp_neg]
  exact ⟨(inv_lt_inv₀ (hlo_pos.trans (hu_lo.trans hu_hi)) hu_pos).mpr hu_hi,
    (inv_lt_inv₀ hu_pos hlo_pos).mpr hu_lo⟩

/-- Exact compartment 0 value and tight `5e-8` decimal enclosures on `workedModel.pInit`
matching `tab:worked-compartments` (`3.03640450`, `2.11400475`, `1.20203596`). -/
theorem worked_pInit_bounds (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    (workedModel hSurf hhSurf).pInit 0 = 303640450 / 100000000 ∧
    |(workedModel hSurf hhSurf).pInit 0 - 303640450 / 100000000| < 5 / 10 ^ 8 ∧
    |(workedModel hSurf hhSurf).pInit 1 - 211400475 / 100000000| < 5 / 10 ^ 8 ∧
    |(workedModel hSurf hhSurf).pInit 2 - 120203596 / 100000000| < 5 / 10 ^ 8 := by
  have hp0_eq : (workedModel hSurf hhSurf).pInit 0 = 303640450 / 100000000 := by
    rw [workedModel_pInit_eq]
    change workedQ30 + (workedQ0 - workedQ30) * Real.exp (-25 * (Real.log 2 / workedTau 0)) =
      303640450 / 100000000
    have hexp0 : Real.exp (-25 * (Real.log 2 / workedTau 0)) = 1 / 32 := by
      have harg : -25 * (Real.log 2 / workedTau 0) = -Real.log ((2 : ℝ) ^ 5) := by
        rw [Real.log_pow]; norm_num [workedTau]; ring
      rw [harg, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [hexp0, workedQ0_val, workedQ30_val]; norm_num
  have hp0_bd : |(workedModel hSurf hhSurf).pInit 0 - 303640450 / 100000000| < 5 / 10 ^ 8 := by
    rw [hp0_eq]; norm_num
  have hp1_bd : |(workedModel hSurf hhSurf).pInit 1 - 211400475 / 100000000| < 5 / 10 ^ 8 := by
    rw [workedModel_pInit_eq]
    change |workedQ30 + (workedQ0 - workedQ30) *
      Real.exp (-25 * (Real.log 2 / workedTau 1)) - 211400475 / 100000000| < 5 / 10 ^ 8
    have ⟨hlo, hhi⟩ := exp_neg_five_log_div_bounds (k := 4) (by decide)
      (lo := 23784142 / 10000000) (hi := 23784143 / 10000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show -25 * (Real.log 2 / workedTau 1) = -(5 * Real.log 2 / (4 : ℕ)) by
      norm_num [workedTau]; ring, workedQ0_val, workedQ30_val, abs_lt]
    constructor <;> linarith
  have hp2_bd : |(workedModel hSurf hhSurf).pInit 2 - 120203596 / 100000000| < 5 / 10 ^ 8 := by
    rw [workedModel_pInit_eq]
    change |workedQ30 + (workedQ0 - workedQ30) *
      Real.exp (-25 * (Real.log 2 / workedTau 2)) - 120203596 / 100000000| < 5 / 10 ^ 8
    have ⟨hlo, hhi⟩ := exp_neg_five_log_div_bounds (k := 16) (by decide)
      (lo := 124185781 / 100000000) (hi := 124185782 / 100000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show -25 * (Real.log 2 / workedTau 2) = -(5 * Real.log 2 / (16 : ℕ)) by
      norm_num [workedTau]; ring, workedQ0_val, workedQ30_val, abs_lt]
    constructor <;> linarith
  exact ⟨hp0_eq, hp0_bd, hp1_bd, hp2_bd⟩

/-! ## Exact Minimum-Inert Gas Envelope (`fig:worked-instance`(a)) -/

/-- Exact piecewise minimum-inert breathing gas selector on `[0, 30]`. -/
noncomputable def workedEnvGas (z : ℝ) : WorkedGas :=
  if 22627 / 1000 < z then .air else if 6627 / 1000 < z then .ean50 else .oxygen

/-- Definitional formula for `workedEnvGas`. -/
theorem workedEnvGas_def (z : ℝ) :
    workedEnvGas z =
      if 22627 / 1000 < z then .air else if 6627 / 1000 < z then .ean50 else .oxygen := by rfl

private lemma worked_inertFrac_values (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    (workedModel hSurf hhSurf).inertFrac .air = 79 / 100 ∧
    (workedModel hSurf hhSurf).inertFrac .ean50 = 1 / 2 ∧
    (workedModel hSurf hhSurf).inertFrac .oxygen = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [DecompressionModel.inertFrac_eq_one_sub, workedModel_fO2_eq]; norm_num [workedFO2])

private lemma worked_isFeasibleGas_rewrite (hSurf : ℝ) (hhSurf : 0 ≤ hSurf)
    (g : WorkedGas) (z : ℝ) :
    (workedModel hSurf hhSurf).IsFeasibleGas z g ↔
      16 / 100 ≤ workedFO2 g * (1 + 1 / 10 * z - 627 / 10000) ∧
      workedFO2 g * (1 + 1 / 10 * z - 627 / 10000) ≤ 16 / 10 ∧
      (workedFN2 g / (79 / 100 : ℝ) * (1 + 1 / 10 * z - 627 / 10000) +
        627 / 10000 - 1) / (1 / 10) ≤ 30 := by
  rw [isFeasibleGas_iff, ppO2_val, endDepth_val, narFrac_val, ambientPressure_val]
  have hm := workedModel_fields hSurf hhSurf
  rw [workedModel_fO2_eq, workedModel_fN2_eq, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1,
    hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1]
  ring_nf

private lemma worked_isFeasibleGas_air (hSurf : ℝ) (hhSurf : 0 ≤ hSurf)
    {z : ℝ} (hz : z ∈ Set.Icc 0 30) :
    (workedModel hSurf hhSurf).IsFeasibleGas z .air := by
  rw [worked_isFeasibleGas_rewrite]
  dsimp [workedFO2, workedFN2]
  have hz0 : 0 ≤ z := hz.1; have hz30 : z ≤ 30 := hz.2
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma worked_isFeasibleGas_ean50_iff (hSurf : ℝ) (hhSurf : 0 ≤ hSurf)
    {z : ℝ} (hz : z ∈ Set.Icc 0 30) :
    (workedModel hSurf hhSurf).IsFeasibleGas z .ean50 ↔ z ≤ 22627 / 1000 := by
  rw [worked_isFeasibleGas_rewrite]
  dsimp [workedFO2, workedFN2]
  have hz0 : 0 ≤ z := hz.1; have hz30 : z ≤ 30 := hz.2
  exact ⟨fun h => by linarith [h.2.1], fun h => ⟨by linarith, by linarith, by linarith⟩⟩

private lemma worked_isFeasibleGas_oxygen_iff (hSurf : ℝ) (hhSurf : 0 ≤ hSurf)
    {z : ℝ} (hz : z ∈ Set.Icc 0 30) :
    (workedModel hSurf hhSurf).IsFeasibleGas z .oxygen ↔ z ≤ 6627 / 1000 := by
  rw [worked_isFeasibleGas_rewrite]
  dsimp [workedFO2, workedFN2]
  have hz0 : 0 ≤ z := hz.1; have hz30 : z ≤ 30 := hz.2
  exact ⟨fun h => by linarith [h.2.1], fun h => ⟨by linarith, by linarith, by linarith⟩⟩

/-- Exact minimum-inert gas envelope characterization (`main.tex:1747-1756`,
`fig:worked-instance`(a)): `.air` on `(22.627, 30]`, `.ean50` on `(6.627, 22.627]`, and
`.oxygen` (`F_I = 0`) on `[0, 6.627]`, uniquely attaining the minimum inert fraction everywhere. -/
theorem worked_gasEnvelope (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    (∀ z ∈ Set.Ioc (22627 / 1000) 30,
      (workedModel hSurf hhSurf).IsMinInertGas z .air ∧
        ∀ g, (workedModel hSurf hhSurf).IsMinInertGas z g → g = .air) ∧
    (∀ z ∈ Set.Ioc (6627 / 1000) (22627 / 1000),
      (workedModel hSurf hhSurf).IsMinInertGas z .ean50 ∧
        ∀ g, (workedModel hSurf hhSurf).IsMinInertGas z g → g = .ean50) ∧
    (∀ z ∈ Set.Icc 0 (6627 / 1000),
      (workedModel hSurf hhSurf).IsFeasibleGas z .oxygen ∧
        (workedModel hSurf hhSurf).inertFrac .oxygen = 0 ∧
        (workedModel hSurf hhSurf).IsMinInertGas z .oxygen ∧
        ∀ g, (workedModel hSurf hhSurf).IsMinInertGas z g → g = .oxygen) := by
  obtain ⟨hIa, hIe, hIo⟩ := worked_inertFrac_values hSurf hhSurf
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hz30 : z ∈ Set.Icc 0 30 := ⟨by linarith [hz.1], hz.2⟩
    have hnot : ∀ g, (workedModel hSurf hhSurf).IsFeasibleGas z g → g = .air := fun g hg => by
      cases g
      · rfl
      · exact absurd ((worked_isFeasibleGas_ean50_iff hSurf hhSurf hz30).mp hg) (not_le.mpr hz.1)
      · exact absurd ((worked_isFeasibleGas_oxygen_iff hSurf hhSurf hz30).mp hg)
          (not_le.mpr (by linarith [hz.1]))
    exact ⟨(DecompressionModel.isMinInertGas_def _ _ _).mpr
        ⟨worked_isFeasibleGas_air hSurf hhSurf hz30, fun g hg => by rw [hnot g hg]⟩,
      fun g hg => hnot g hg.1⟩
  · have hz30 : z ∈ Set.Icc 0 30 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hean := (worked_isFeasibleGas_ean50_iff hSurf hhSurf hz30).mpr hz.2
    have hno_ox : ¬(workedModel hSurf hhSurf).IsFeasibleGas z .oxygen := fun h =>
      absurd ((worked_isFeasibleGas_oxygen_iff hSurf hhSurf hz30).mp h) (not_le.mpr hz.1)
    refine ⟨(DecompressionModel.isMinInertGas_def _ _ _).mpr ⟨hean, fun g hg => by
        cases g <;> [linarith; exact le_rfl; exact absurd hg hno_ox]⟩,
      fun g hg => by cases g <;> [linarith [hg.2 .ean50 hean]; rfl; exact absurd hg.1 hno_ox]⟩
  · have hz30 : z ∈ Set.Icc 0 30 := ⟨hz.1, by linarith [hz.2]⟩
    have hox := (worked_isFeasibleGas_oxygen_iff hSurf hhSurf hz30).mpr hz.2
    exact ⟨hox, hIo, (DecompressionModel.isMinInertGas_def _ _ _).mpr
        ⟨hox, fun g _ => by cases g <;> linarith⟩,
      fun g hg => by cases g <;> [linarith [hg.2 .oxygen hox]; linarith [hg.2 .oxygen hox]; rfl]⟩

/-- On `[0, 30]`, the tie-broken `envelopeSelector` agrees pointwise with `workedEnvGas`. -/
theorem worked_envelopeSelector_eq (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) {z : ℝ}
    (hz : z ∈ Set.Icc 0 30) :
    (workedModel hSurf hhSurf).envelopeSelector z = workedEnvGas z := by
  have hmin := (workedModel hSurf hhSurf).envelopeSelector_isMinInertGas hz
  obtain ⟨h1, h2, h3⟩ := worked_gasEnvelope hSurf hhSurf
  rw [workedEnvGas_def]
  split_ifs with hgt1 hgt2
  · exact (h1 z ⟨hgt1, hz.2⟩).2 _ hmin
  · exact (h2 z ⟨hgt2, not_lt.mp hgt1⟩).2 _ hmin
  · exact (h3 z ⟨hz.1, not_lt.mp hgt2⟩).2.2.2 _ hmin

/-! ## Scale of the Sufficient No-Stop Certificate (`thm:no-stop`) -/

/-- Exact value `qMax (workedModel hSurf hhSurf) = P_a(30) - w = 3.9373` bar using the global
`F_I ≤ 1` bound of `BangBangAndGrid`. -/
theorem worked_qMax_eq (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    qMax (workedModel hSurf hhSurf) = 39373 / 10000 := by
  rw [qMax_def, ambientPressure_val]
  have hm := workedModel_fields hSurf hhSurf
  rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1]
  norm_num

/-- Exact value `pBar = qMax = 3.9373` bar (since `P^0_i < q_30 < 3.9373`). -/
theorem worked_pBar_eq (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    pBar (workedModel hSurf hhSurf) = qMax (workedModel hSurf hhSurf) := by
  rw [pBar_def, max_eq_right_iff]
  refine ciSup_le fun i => ?_
  have h1 := worked_bounce_ordering hSurf hhSurf i
  have hq : workedQ30 ≤ qMax (workedModel hSurf hhSurf) := by
    rw [worked_qMax_eq, workedQ30_val]; norm_num
  linarith

/-- Exact no-stop minimum ascent horizon `Θ = 30 / 9 = 10 / 3` minutes. -/
theorem worked_noStopTransitHorizon_eq (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    noStopTransitHorizon (workedModel hSurf hhSurf) = 10 / 3 := by
  rw [noStopTransitHorizon_def]
  have hm := workedModel_fields hSurf hhSurf
  rw [hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2]
  norm_num

/-- Exact alphabet-tight maximum inspired inert pressure `q_max = max_{g,z} P_∞(g, z) = 3.110467`
bar from `main.tex:1761`. -/
noncomputable def workedQMaxPaper : ℝ := workedQ30

/-- Definitional value `workedQMaxPaper = 3.110467` bar, global upper bound on `(g, z)`, and
compact reachable pressure box invariance `[0, 3.110467]^3`. -/
theorem worked_qMaxPaper_bounds (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    workedQMaxPaper = 3110467 / 1000000 ∧
    (workedModel hSurf hhSurf).inspiredInert .air 30 = workedQMaxPaper ∧
    (∀ z ∈ Set.Icc 0 30, ∀ g : WorkedGas,
      (workedModel hSurf hhSurf).inspiredInert g z ≤ workedQMaxPaper) := by
  have hair : (workedModel hSurf hhSurf).inspiredInert .air 30 = workedQMaxPaper := by
    rw [inspiredInert_val, (worked_inertFrac_values hSurf hhSurf).1, ambientPressure_val]
    have hm := workedModel_fields hSurf hhSurf
    rw [hm.1, hm.2.1, hm.2.2.1]
    change _ = workedQ30
    rw [workedQ30_val]; norm_num
  refine ⟨workedQ30_val, hair, fun z hz g => ?_⟩
  rw [inspiredInert_val, ambientPressure_val]
  have hm := workedModel_fields hSurf hhSurf
  rw [hm.1, hm.2.1, hm.2.2.1]
  have hfi : (workedModel hSurf hhSurf).inertFrac g ≤ 79 / 100 := by
    obtain ⟨h1, h2, h3⟩ := worked_inertFrac_values hSurf hhSurf
    cases g <;> linarith
  have hpa : 1 + 1 / 10 * z - 627 / 10000 ≤ 4 - 627 / 10000 := by linarith [hz.2]
  have hpa0 : 0 ≤ 1 + 1 / 10 * z - 627 / 10000 := by linarith [hz.1]
  change _ ≤ workedQ30
  rw [workedQ30_def]
  exact mul_le_mul hfi hpa hpa0 (by norm_num)

/-- Exact paper drift bound `B_f = 2 * 3.110467 * log 2 * (1/5 + 1/20 + 1/80) ≈ 1.131906`
(`main.tex:1762-1763`). -/
noncomputable def workedBfPaper : ℝ :=
  2 * workedQMaxPaper * Real.log 2 * (1 / 5 + 1 / 20 + 1 / 80)

/-- Exact closed form and verified enclosures for `workedBfPaper` (`≈ 1.131906`) and upstream
`noStopBf` (`≈ 1.432792`). -/
theorem worked_noStopBf_bounds (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    |workedBfPaper - 1131906 / 1000000| < 1 / 10 ^ 6 ∧
    noStopBf (workedModel hSurf hhSurf) =
      2 * (39373 / 10000 : ℝ) * Real.log 2 * (1 / 5 + 1 / 20 + 1 / 80) ∧
    |noStopBf (workedModel hSurf hhSurf) - 1432792 / 1000000| < 1 / 10 ^ 6 := by
  have hpaper : |workedBfPaper - 1131906 / 1000000| < 1 / 10 ^ 6 := by
    dsimp [workedBfPaper, workedQMaxPaper]
    rw [workedQ30_val, abs_lt]
    have hl1 := Real.log_two_gt_d9
    have hl2 := Real.log_two_lt_d9
    constructor <;> linarith
  have heq : noStopBf (workedModel hSurf hhSurf) =
      2 * (39373 / 10000 : ℝ) * Real.log 2 * (1 / 5 + 1 / 20 + 1 / 80) := by
    rw [noStopBf_def, worked_pBar_eq, worked_qMax_eq]
    rw [Fin.sum_univ_three]
    simp only [rateConst_val]
    norm_num [workedTau]
    ring
  refine ⟨hpaper, heq, ?_⟩
  rw [heq, abs_lt]
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  constructor <;> linarith

/-- Explicit `ℓ₁` running-penalty Lipschitz constant
`L_r = max_i 2 c_i (q_max - M_i(0))_+ / M_i(0)^2 ≈ 11.859158` on `[0, 3.110467]^3`
(`main.tex:1765-1769`). -/
noncomputable def workedNoStopLr : ℝ :=
  2 * 4 * (3110467 / 1000000 - 115 / 100) / (115 / 100) ^ 2

/-- Valid `ℓ₁` running-penalty Lipschitz constant on `reachablePressureBox` (`[0, 3.9373]^3`). -/
noncomputable def workedNoStopLrBox : ℝ :=
  2 * 4 * (39373 / 10000 - 115 / 100) / (115 / 100) ^ 2

/-- Definitional formula and enclosure `L_r ≈ 11.859158` for `workedNoStopLr`. -/
theorem workedNoStopLr_bounds :
    workedNoStopLr = 3920934 / 330625 ∧
    |workedNoStopLr - 11859158 / 1000000| < 1 / 10 ^ 6 := by
  have heq : workedNoStopLr = 3920934 / 330625 := by norm_num [workedNoStopLr]
  refine ⟨heq, ?_⟩
  rw [heq, abs_lt]
  constructor <;> norm_num

private lemma quad_oversat_diff_le {c M0 Mz sMax p q dPQ : ℝ}
    (hc : 0 ≤ c) (hM0 : 0 < M0) (hMz : 0 < Mz) (hM_le : M0 ≤ Mz)
    (hp_le : max 0 ((p - Mz) / Mz) ≤ sMax / M0)
    (hq_le : max 0 ((q - Mz) / Mz) ≤ sMax / M0)
    (hd : |p - q| ≤ dPQ) :
    |c * max 0 ((p - Mz) / Mz) ^ 2 - c * max 0 ((q - Mz) / Mz) ^ 2| ≤
      2 * c * sMax / M0 ^ 2 * dPQ := by
  have hp_nn : 0 ≤ max 0 ((p - Mz) / Mz) := le_max_left _ _
  have hq_nn : 0 ≤ max 0 ((q - Mz) / Mz) := le_max_left _ _
  have hs_nn : 0 ≤ sMax / M0 := hp_nn.trans hp_le
  have hS_lip : |max 0 ((p - Mz) / Mz) - max 0 ((q - Mz) / Mz)| ≤ dPQ / M0 := by
    have hmax : |max 0 ((p - Mz) / Mz) - max 0 ((q - Mz) / Mz)| ≤
        |(p - Mz) / Mz - (q - Mz) / Mz| := by
      simpa using abs_max_sub_max_le_max 0 ((p - Mz) / Mz) 0 ((q - Mz) / Mz)
    refine hmax.trans ?_
    rw [show (p - Mz) / Mz - (q - Mz) / Mz = (p - q) / Mz by ring, abs_div, abs_of_pos hMz]
    exact (div_le_div_of_nonneg_right hd hMz.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hd) hM0 hM_le)
  rw [show c * _ ^ 2 - c * _ ^ 2 = c * (max 0 ((p - Mz) / Mz) + max 0 ((q - Mz) / Mz)) *
      (max 0 ((p - Mz) / Mz) - max 0 ((q - Mz) / Mz)) by ring,
    abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg (add_nonneg hp_nn hq_nn)]
  calc c * (max 0 ((p - Mz) / Mz) + max 0 ((q - Mz) / Mz)) *
        |max 0 ((p - Mz) / Mz) - max 0 ((q - Mz) / Mz)|
      ≤ c * (2 * (sMax / M0)) * (dPQ / M0) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hc) hS_lip (abs_nonneg _)
          (mul_nonneg hc (by linarith))
    _ = 2 * c * sMax / M0 ^ 2 * dPQ := by ring

private lemma worked_runningPenalty_lip_box (hSurf : ℝ) (hhSurf : 0 ≤ hSurf)
    (qHi : ℝ) (hqHi : 3110467 / 1000000 ≤ qHi) (L : ℝ)
    (hL : ∀ j : Fin 3,
      2 * workedC j * (qHi - (workedA j + workedB j)) / (workedA j + workedB j) ^ 2 ≤ L) :
    ∀ z ∈ Set.Icc 0 (workedModel hSurf hhSurf).zMax,
      ∀ P ∈ ODE.boxCube (Fin 3) 0 qHi,
      ∀ Q ∈ ODE.boxCube (Fin 3) 0 qHi,
        |(workedModel hSurf hhSurf).runningPenalty z P -
            (workedModel hSurf hhSurf).runningPenalty z Q| ≤
          L * ∑ i : Fin 3, |P i - Q i| := by
  let m := workedModel hSurf hhSurf
  intro z hz P hP Q hQ
  rw [ODE.mem_boxCube_iff] at hP hQ
  rw [runningPenalty_val, runningPenalty_val, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hj_phi : ∀ s, m.phi i s = workedC i * s ^ 2 := fun _ => rfl
  have hM0 : m.ceiling i 0 = workedA i + workedB i := by
    rw [ceiling_val, ambientPressure_val, workedModel_a_eq, workedModel_b_eq]
    have hm := workedModel_fields hSurf hhSurf
    rw [hm.1, hm.2.1]; ring
  have hM0_le : m.ceiling i 0 ≤ m.ceiling i z := m.ceiling_mono i hz.1
  have hM0_pos : 0 < m.ceiling i 0 := m.ceiling_pos i le_rfl
  have hMz_pos : 0 < m.ceiling i z := m.ceiling_pos i hz.1
  have hq_ge_M0 : m.ceiling i 0 ≤ qHi := by
    refine le_trans ?_ hqHi; rw [hM0]; fin_cases i <;> norm_num [workedA, workedB]
  have hS_bnd : ∀ R : EuclideanSpace ℝ (Fin 3), (∀ k, 0 ≤ R k ∧ R k ≤ qHi) →
      max 0 ((R i - m.ceiling i z) / m.ceiling i z) ≤ (qHi - m.ceiling i 0) / m.ceiling i 0 := by
    intro R hR
    refine max_le (div_nonneg (sub_nonneg.mpr hq_ge_M0) hM0_pos.le) ?_
    rw [sub_div, div_self hMz_pos.ne', sub_div, div_self hM0_pos.ne']
    exact sub_le_sub_right ((div_le_div_of_nonneg_right (hR i).2 hMz_pos.le).trans
      (div_le_div_of_nonneg_left (by linarith [hM0_pos, hq_ge_M0]) hM0_pos hM0_le)) 1
  have hc_nn : 0 ≤ workedC i := by fin_cases i <;> norm_num [workedC]
  rw [hj_phi, hj_phi, normOversat_val, normOversat_val]
  refine (quad_oversat_diff_le hc_nn hM0_pos hMz_pos hM0_le (hS_bnd P hP) (hS_bnd Q hQ)
    le_rfl).trans (mul_le_mul_of_nonneg_right (by rw [hM0]; exact hL i) (abs_nonneg _))

/-- `workedNoStopLr` satisfies the `ℓ₁` running-penalty Lipschitz condition on
`[0, 30] × [0, q_max]^3` (`main.tex:1765-1769`). -/
theorem workedNoStopLr_valid (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    ∀ z ∈ Set.Icc 0 (workedModel hSurf hhSurf).zMax,
      ∀ P ∈ ODE.boxCube (Fin 3) 0 workedQMaxPaper,
      ∀ Q ∈ ODE.boxCube (Fin 3) 0 workedQMaxPaper,
        |(workedModel hSurf hhSurf).runningPenalty z P -
            (workedModel hSurf hhSurf).runningPenalty z Q| ≤
          workedNoStopLr * ∑ i : Fin 3, |P i - Q i| := by
  have hq : workedQMaxPaper = 3110467 / 1000000 := (worked_qMaxPaper_bounds hSurf hhSurf).1
  rw [hq]
  exact worked_runningPenalty_lip_box hSurf hhSurf (3110467 / 1000000) le_rfl workedNoStopLr
    fun j => by fin_cases j <;> norm_num [workedC, workedA, workedB, workedNoStopLr]

/-- `workedNoStopLrBox` satisfies the `ℓ₁` running-penalty Lipschitz hypothesis of
`exists_noStop_lipschitzConstants` / `noStop_cost_bound` on `reachablePressureBox`. -/
theorem workedNoStopLrBox_valid (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    ∀ z ∈ Set.Icc 0 (workedModel hSurf hhSurf).zMax,
      ∀ P ∈ reachablePressureBox (workedModel hSurf hhSurf),
      ∀ Q ∈ reachablePressureBox (workedModel hSurf hhSurf),
        |(workedModel hSurf hhSurf).runningPenalty z P -
            (workedModel hSurf hhSurf).runningPenalty z Q| ≤
          workedNoStopLrBox * ∑ i : Fin 3, |P i - Q i| := by
  have hbox : reachablePressureBox (workedModel hSurf hhSurf) =
      ODE.boxCube (Fin 3) 0 (39373 / 10000) := by
    rw [reachablePressureBox_def, worked_pBar_eq, worked_qMax_eq]
  rw [hbox]
  exact worked_runningPenalty_lip_box hSurf hhSurf (39373 / 10000) (by norm_num)
    workedNoStopLrBox fun j => by fin_cases j <;> norm_num [workedC, workedA, workedB,
      workedNoStopLrBox]

/-- Exact paper no-stop threshold `B = B_f * L_r * Θ ≈ 44.744839` for `H_surf = 0`. -/
noncomputable def workedNoStopBPaper0 : ℝ := workedBfPaper * (workedNoStopLr * (10 / 3))

/-- Evaluation of `noStopB` for `H_surf = 0` (`Ψ ≡ 0`): paper `B ≈ 44.744839`, and both
`workedNoStopBPaper0 > 44` and `noStopB > 44` (with `100 * B > 1`). -/
theorem worked_noStopB_h0_bounds :
    |workedNoStopBPaper0 - 44744839 / 1000000| < 1 / 10 ^ 5 ∧
    44 < workedNoStopBPaper0 ∧
    1 < 100 * workedNoStopBPaper0 ∧
    44 < noStopB (workedModel 0 le_rfl) workedNoStopLrBox 0 ∧
    1 < 100 * noStopB (workedModel 0 le_rfl) workedNoStopLrBox 0 := by
  have hpaper : |workedNoStopBPaper0 - 44744839 / 1000000| < 1 / 10 ^ 5 := by
    dsimp [workedNoStopBPaper0, workedBfPaper, workedQMaxPaper]
    rw [workedQ30_val, workedNoStopLr_bounds.1, abs_lt]
    have hl1 := Real.log_two_gt_d9
    have hl2 := Real.log_two_lt_d9
    constructor <;> linarith
  have hp_gt : 44 < workedNoStopBPaper0 := by rw [abs_lt] at hpaper; linarith
  have hB : noStopB (workedModel 0 le_rfl) workedNoStopLrBox 0 =
      noStopBf (workedModel 0 le_rfl) * (workedNoStopLrBox * (10 / 3) + 0) := by
    rw [noStopB_def, worked_noStopTransitHorizon_eq]
  have hBf_eq := (worked_noStopBf_bounds 0 le_rfl).2.1
  have hl1 := Real.log_two_gt_d9
  have hB_gt : 44 < noStopB (workedModel 0 le_rfl) workedNoStopLrBox 0 := by
    rw [hB, hBf_eq]; dsimp [workedNoStopLrBox]; nlinarith
  exact ⟨hpaper, hp_gt, by linarith, hB_gt, by linarith⟩

/-- Exact `ℓ₁` surface-tail Lipschitz constant `L_Ψ` for `H_surf = 30` (`main.tex:1771-1776`),
attained by compartment 2 (`≈ 269.949388`). -/
noncomputable def workedNoStopLpsi30 : ℝ :=
  2 * 4 / (Real.log 2 / 80 * (115 / 100) ^ 2) *
    ((3110467 / 1000000 - workedQ0) * (1 - Real.exp (-30 * (Real.log 2 / 80)) ^ 2) / 2 -
      (115 / 100 - workedQ0) * (1 - Real.exp (-30 * (Real.log 2 / 80))))

private lemma exp_neg_three_eighths_log2_bounds :
    (100000000 / 129683956 : ℝ) < Real.exp (-30 * (Real.log 2 / 80)) ∧
      Real.exp (-30 * (Real.log 2 / 80)) < (100000000 / 129683955 : ℝ) := by
  let u : ℝ := Real.exp (3 * Real.log 2 / 8)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu8 : u ^ 8 = 8 := by
    dsimp [u]; rw [← Real.exp_nat_mul]
    have harg : (8 : ℕ) * (3 * Real.log 2 / 8) = Real.log ((2 : ℝ) ^ 3) := by
      rw [Real.log_pow]; push_cast; ring
    rw [harg, Real.exp_log (by norm_num)]; norm_num
  have hu_lo : (129683955 / 100000000 : ℝ) < u :=
    (pow_lt_pow_iff_left₀ (by norm_num) hu_pos.le (by norm_num : 8 ≠ 0)).mp (by rw [hu8]; norm_num)
  have hu_hi : u < (129683956 / 100000000 : ℝ) :=
    (pow_lt_pow_iff_left₀ (b := (129683956 / 100000000 : ℝ)) hu_pos.le (by norm_num)
      (by norm_num : 8 ≠ 0)).mp (by rw [hu8]; norm_num)
  rw [show -30 * (Real.log 2 / 80) = -(3 * Real.log 2 / 8) by ring, Real.exp_neg]
  exact ⟨by
      rw [show (100000000 / 129683956 : ℝ) = (129683956 / 100000000 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (by norm_num) hu_pos).mpr hu_hi,
    by
      rw [show (100000000 / 129683955 : ℝ) = (129683955 / 100000000 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ hu_pos (by norm_num)).mpr hu_lo⟩

/-- Verified enclosure `L_Ψ ≈ 269.949388` for `H_surf = 30`. -/
theorem workedNoStopLpsi30_bounds :
    0 ≤ workedNoStopLpsi30 ∧
    |workedNoStopLpsi30 - 269949388 / 1000000| < 1 / 10 ^ 4 := by
  obtain ⟨he_lo, he_hi⟩ := exp_neg_three_eighths_log2_bounds
  have hsq_lo : (100000000 / 129683956 : ℝ) ^ 2 < Real.exp (-30 * (Real.log 2 / 80)) ^ 2 := by
    nlinarith [Real.exp_pos (-30 * (Real.log 2 / 80))]
  have hsq_hi : Real.exp (-30 * (Real.log 2 / 80)) ^ 2 < (100000000 / 129683955 : ℝ) ^ 2 := by
    nlinarith [Real.exp_pos (-30 * (Real.log 2 / 80))]
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hnum_lo : (3866548 / 10000000 : ℝ) <
      (3110467 / 1000000 - workedQ0) * (1 - Real.exp (-30 * (Real.log 2 / 80)) ^ 2) / 2 -
        (115 / 100 - workedQ0) * (1 - Real.exp (-30 * (Real.log 2 / 80))) := by
    rw [workedQ0_val]; nlinarith
  have hnum_hi : (3110467 / 1000000 - workedQ0) *
        (1 - Real.exp (-30 * (Real.log 2 / 80)) ^ 2) / 2 -
      (115 / 100 - workedQ0) * (1 - Real.exp (-30 * (Real.log 2 / 80))) <
      (3866550 / 10000000 : ℝ) := by
    rw [workedQ0_val]; nlinarith
  have hden_pos : 0 < Real.log 2 / 80 * (115 / 100 : ℝ) ^ 2 := by positivity
  have hL_lo : 269.9493 < workedNoStopLpsi30 := by
    dsimp [workedNoStopLpsi30]; rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos]; nlinarith
  have hL_hi : workedNoStopLpsi30 < 269.94948 := by
    dsimp [workedNoStopLpsi30]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]; nlinarith
  refine ⟨by linarith, ?_⟩
  rw [abs_lt]; constructor <;> linarith

private lemma integral_exp_neg_mul (r T : ℝ) (hr : 0 < r) :
    ∫ s in (0 : ℝ)..T, Real.exp (-r * s) = (1 - Real.exp (-r * T)) / r := by
  have hcont : Continuous (fun s => Real.exp (-r * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => -Real.exp (-r * s) / r)
    (fun s _ => by
      have hd : HasDerivAt (fun x => -r * x) (-r) s := by
        simpa using (hasDerivAt_id' s).const_mul (-r)
      convert (hd.exp.neg.div_const r) using 1
      field_simp [hr.ne'])
    (hcont.intervalIntegrable 0 T)
  rw [hftc, mul_zero, Real.exp_zero]
  field_simp [hr.ne']; ring

private noncomputable def tailTerm (i : Fin 3) (R : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  workedNoTailModel.phi i
    (workedNoTailModel.normOversat i 0 (workedNoTailModel.surfaceTailState .air s R i))

private lemma workedLpsi_crude_bound (P Q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
    (M0 c r : ℝ) (hm0 : workedNoTailModel.ceiling i 0 = M0)
    (hk0 : workedNoTailModel.rateConst i = r) (hc0 : workedC i = c)
    (hm0_pos : 0 < M0) (hr : 0 < r) (hc_nn : 0 ≤ c) (hM0_le : M0 ≤ 3110467 / 1000000)
    (hbnd : 2 * c / M0 ^ 2 * (3110467 / 1000000 - M0) / r ≤ workedNoStopLpsi30)
    (h_pt : ∀ s ∈ Set.Icc (0 : ℝ) 30, |tailTerm i P s - tailTerm i Q s| ≤
      (2 * workedC i / workedNoTailModel.ceiling i 0 ^ 2 *
        (max 0 (workedQ0 + (3110467 / 1000000 - workedQ0) *
          Real.exp (-workedNoTailModel.rateConst i * s) - workedNoTailModel.ceiling i 0)) *
        Real.exp (-workedNoTailModel.rateConst i * s)) * |P i - Q i|)
    (h_int : IntervalIntegrable (fun s => |tailTerm i P s - tailTerm i Q s|) volume 0 30) :
    (∫ s in (0 : ℝ)..30, |tailTerm i P s - tailTerm i Q s|) ≤ workedNoStopLpsi30 * |P i - Q i| := by
  have h_crude : ∀ s ∈ Set.Icc (0 : ℝ) 30, |tailTerm i P s - tailTerm i Q s| ≤
      (2 * c / M0 ^ 2 * (3110467 / 1000000 - M0) * Real.exp (-r * s)) * |P i - Q i| := by
    intro s hs; refine (h_pt s hs).trans ?_; rw [hm0, hk0, hc0]
    have hexp_le : Real.exp (-r * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    have hq_pos : 0 < 3110467 / 1000000 - workedQ0 := by rw [workedQ0_val]; norm_num
    have hmax_le := max_le (sub_nonneg.mpr hM0_le)
      (by nlinarith : workedQ0 + (3110467 / 1000000 - workedQ0) * Real.exp (-r * s) - M0 ≤ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmax_le (by positivity)) (Real.exp_pos _).le) (abs_nonneg _)
  have hint_r : IntervalIntegrable (fun s => (2 * c / M0 ^ 2 * (3110467 / 1000000 - M0) *
      Real.exp (-r * s)) * |P i - Q i|) volume 0 30 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _ |>.mul
      continuous_const).intervalIntegrable 0 30
  refine (intervalIntegral.integral_mono_on (by norm_num) h_int hint_r h_crude).trans ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_exp_neg_mul r 30 hr]
  have hexp_nn : 0 ≤ Real.exp (-r * 30) := (Real.exp_pos _).le
  have hpre_nn : 0 ≤ 2 * c / M0 ^ 2 * (3110467 / 1000000 - M0) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hM0_le)
  have h1 : 2 * c / M0 ^ 2 * (3110467 / 1000000 - M0) * ((1 - Real.exp (-r * 30)) / r) ≤
      2 * c / M0 ^ 2 * (3110467 / 1000000 - M0) / r := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hr]; nlinarith
  exact mul_le_mul_of_nonneg_right (h1.trans hbnd) (abs_nonneg _)

/-- `workedNoStopLpsi30` satisfies the `ℓ₁` surface-tail Lipschitz condition on `[0, q_max]^3`
(`main.tex:1771-1776`). -/
theorem workedNoStopLpsi30_valid :
    ∀ P ∈ ODE.boxCube (Fin 3) 0 workedQMaxPaper,
    ∀ Q ∈ ODE.boxCube (Fin 3) 0 workedQMaxPaper,
      |(workedModel 30 (by norm_num)).psi P - (workedModel 30 (by norm_num)).psi Q| ≤
        workedNoStopLpsi30 * ∑ i : Fin 3, |P i - Q i| := by
  let m := workedModel 30 (by norm_num)
  have hq : workedQMaxPaper = 3110467 / 1000000 := (worked_qMaxPaper_bounds 30 (by norm_num)).1
  have hpsi_eq : ∀ R, m.psi R = workedNoTailModel.surfaceTailPsi .air 30 R := fun R => by
    dsimp [m]; rw [ite_eq_right_iff.mpr fun h => absurd h (by norm_num)]
  intro P hP Q hQ
  rw [ODE.mem_boxCube_iff] at hP hQ
  rw [hpsi_eq, hpsi_eq, surfaceTailPsi_val, surfaceTailPsi_val, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change |(∫ s in (0 : ℝ)..30, tailTerm i P s) - (∫ s in (0 : ℝ)..30, tailTerm i Q s)| ≤ _
  have hm0_eq : workedNoTailModel.ceiling i 0 = workedA i + workedB i := by
    rw [ceiling_val, ambientPressure_val]
    change workedA i + workedB i * (1 + (1 / 10 : ℝ) * 0) = workedA i + workedB i; ring
  have hm0_pos : 0 < workedNoTailModel.ceiling i 0 := workedNoTailModel.ceiling_pos i le_rfl
  have hq0_eq : workedNoTailModel.inspiredInert .air 0 = workedQ0 := by
    rw [inspiredInert_val, inertFrac_val, ambientPressure_val]
    change (79 / 100 + 0) * (1 + 1 / 10 * 0 - 627 / 10000) = workedQ0
    rw [workedQ0_val]; norm_num
  have htail_eq : ∀ R s, workedNoTailModel.surfaceTailState .air s R i =
      workedQ0 + (R i - workedQ0) * Real.exp (-workedNoTailModel.rateConst i * s) :=
    fun R s => by rw [DecompressionModel.surfaceTailState_apply, surfaceTailCoord_val, hq0_eq]
  have hcont : ∀ R, Continuous (tailTerm i R) := fun R =>
    ((workedNoTailModel.hphi_lip i).continuousOn).comp_continuous
      (continuous_const.max (((continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).sub
        continuous_const).div_const _)) fun _ => workedNoTailModel.normOversat_nonneg i 0 _
  rw [← intervalIntegral.integral_sub ((hcont P).intervalIntegrable 0 30)
    ((hcont Q).intervalIntegrable 0 30)]
  have h_pt : ∀ s ∈ Set.Icc (0 : ℝ) 30, |tailTerm i P s - tailTerm i Q s| ≤
      (2 * workedC i / workedNoTailModel.ceiling i 0 ^ 2 *
        (max 0 (workedQ0 + (3110467 / 1000000 - workedQ0) *
          Real.exp (-workedNoTailModel.rateConst i * s) - workedNoTailModel.ceiling i 0)) *
        Real.exp (-workedNoTailModel.rateConst i * s)) * |P i - Q i| := by
    intro s _
    have hc_nn : 0 ≤ workedC i := by fin_cases i <;> norm_num [workedC]
    have hexp_pos : 0 < Real.exp (-workedNoTailModel.rateConst i * s) := Real.exp_pos _
    have hs_bnd : ∀ R : EuclideanSpace ℝ (Fin 3), (∀ k, 0 ≤ R k ∧ R k ≤ workedQMaxPaper) →
        max 0 ((workedNoTailModel.surfaceTailState .air s R i - workedNoTailModel.ceiling i 0) /
          workedNoTailModel.ceiling i 0) ≤
          max 0 (workedQ0 + (3110467 / 1000000 - workedQ0) *
            Real.exp (-workedNoTailModel.rateConst i * s) - workedNoTailModel.ceiling i 0) /
          workedNoTailModel.ceiling i 0 := fun R hR => by
      rw [htail_eq]; have hRi : R i ≤ 3110467 / 1000000 := hq ▸ (hR i).2
      exact max_le (div_nonneg (le_max_left _ _) hm0_pos.le) (div_le_div_of_nonneg_right
        ((by nlinarith [hexp_pos] : workedQ0 + (R i - workedQ0) * _ - _ ≤
          workedQ0 + (3110467 / 1000000 - workedQ0) * _ - _).trans (le_max_right _ _))
        hm0_pos.le)
    have hd : |workedNoTailModel.surfaceTailState .air s P i -
        workedNoTailModel.surfaceTailState .air s Q i| ≤
        Real.exp (-workedNoTailModel.rateConst i * s) * |P i - Q i| := by
      rw [htail_eq, htail_eq, show workedQ0 + (P i - workedQ0) * _ -
          (workedQ0 + (Q i - workedQ0) * _) = (P i - Q i) *
          Real.exp (-workedNoTailModel.rateConst i * s) by ring, abs_mul, abs_of_pos hexp_pos]
      exact le_of_eq (mul_comm _ _)
    have hphi_eq : ∀ x, workedNoTailModel.phi i x = workedC i * x ^ 2 := fun _ =>
      by fin_cases i <;> rfl
    change |workedNoTailModel.phi i _ - workedNoTailModel.phi i _| ≤ _
    rw [hphi_eq, hphi_eq, normOversat_val, normOversat_val]
    exact (quad_oversat_diff_le hc_nn hm0_pos hm0_pos le_rfl (hs_bnd P hP) (hs_bnd Q hQ)
      hd).trans_eq (by ring)
  have hk_eq : workedNoTailModel.rateConst i = Real.log 2 / workedTau i := by
    rw [rateConst_val]; fin_cases i <;> rfl
  have h_abs_int : IntervalIntegrable (fun s => |tailTerm i P s - tailTerm i Q s|) volume 0 30 :=
    ((hcont P).sub (hcont Q)).abs.intervalIntegrable 0 30
  have hbound_int : (∫ s in (0 : ℝ)..30, |tailTerm i P s - tailTerm i Q s|) ≤
      workedNoStopLpsi30 * |P i - Q i| := by
    have hL_gt := (abs_lt.mp workedNoStopLpsi30_bounds.2).1
    have hl1 := Real.log_two_gt_d9
    have hi : (i : Fin 3) = 0 ∨ (i : Fin 3) = 1 ∨ (i : Fin 3) = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · refine workedLpsi_crude_bound P Q 0 (155 / 100) 1 (Real.log 2 / 5)
        (by rw [hm0_eq]; norm_num [workedA, workedB]) (by rw [hk_eq]; norm_num [workedTau]) rfl
        (by norm_num) (by positivity) zero_le_one (by norm_num) ?_ h_pt h_abs_int
      have hden : (0 : ℝ) < Real.log 2 / 5 := by positivity
      have h1 : 2 * 1 / (155 / 100 : ℝ) ^ 2 * (3110467 / 1000000 - 155 / 100) /
          (Real.log 2 / 5) < 20 := by rw [div_lt_iff₀ hden]; linarith
      linarith
    · refine workedLpsi_crude_bound P Q 1 (135 / 100) 2 (Real.log 2 / 20)
        (by rw [hm0_eq]; norm_num [workedA, workedB]) (by rw [hk_eq]; norm_num [workedTau])
        (by norm_num [workedC]) (by norm_num) (by positivity) (by norm_num) (by norm_num)
        ?_ h_pt h_abs_int
      have hden : (0 : ℝ) < Real.log 2 / 20 := by positivity
      have h1 : 2 * 2 / (135 / 100 : ℝ) ^ 2 * (3110467 / 1000000 - 135 / 100) /
          (Real.log 2 / 20) < 200 := by rw [div_lt_iff₀ hden]; linarith
      linarith
    · have hm2 : workedNoTailModel.ceiling 2 0 = 115 / 100 := by
        rw [hm0_eq]; norm_num [workedA, workedB]
      have hk2 : workedNoTailModel.rateConst 2 = Real.log 2 / 80 := by
        rw [hk_eq]; norm_num [workedTau]
      have hce2 : workedC 2 = 4 := by norm_num [workedC]
      have hc1 : Continuous (fun s => Real.exp (-(Real.log 2 / 80) * s)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hint_r : IntervalIntegrable (fun s => (2 * 4 / (115 / 100 : ℝ) ^ 2 *
          ((3110467 / 1000000 - workedQ0) * Real.exp (-(Real.log 2 / 80) * s) -
            (115 / 100 - workedQ0)) * Real.exp (-(Real.log 2 / 80) * s)) *
          |P 2 - Q 2|) volume 0 30 :=
        ((((hc1.const_mul _).sub continuous_const).const_mul _ |>.mul hc1).mul
          continuous_const).intervalIntegrable 0 30
      have h_exact : ∀ s ∈ Set.Icc (0 : ℝ) 30, |tailTerm 2 P s - tailTerm 2 Q s| ≤
          (2 * 4 / (115 / 100 : ℝ) ^ 2 *
            ((3110467 / 1000000 - workedQ0) * Real.exp (-(Real.log 2 / 80) * s) -
              (115 / 100 - workedQ0)) * Real.exp (-(Real.log 2 / 80) * s)) * |P 2 - Q 2| := by
        intro s hs; refine (h_pt s hs).trans_eq ?_; rw [hm2, hk2, hce2]
        have hexp_ge : Real.exp (-(Real.log 2 / 80) * s) ≥ Real.exp (-30 * (Real.log 2 / 80)) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.log_pos one_lt_two, hs.2])
        have hexp_30 := exp_neg_three_eighths_log2_bounds.1
        have hpos_diff : 0 ≤ workedQ0 + (3110467 / 1000000 - workedQ0) *
            Real.exp (-(Real.log 2 / 80) * s) - 115 / 100 := by rw [workedQ0_val]; nlinarith
        rw [max_eq_right hpos_diff]; ring_nf
      refine (intervalIntegral.integral_mono_on (by norm_num) h_abs_int hint_r h_exact).trans_eq ?_
      rw [intervalIntegral.integral_mul_const]
      have he1 := integral_exp_neg_mul (Real.log 2 / 80) 30 (by positivity)
      have he2 : ∫ s in (0 : ℝ)..30, Real.exp (-(Real.log 2 / 80) * s) ^ 2 =
          (1 - Real.exp (-30 * (Real.log 2 / 80)) ^ 2) / (2 * (Real.log 2 / 80)) := by
        rw [show (fun s : ℝ => Real.exp (-(Real.log 2 / 80) * s) ^ 2) =
            fun s => Real.exp (-(2 * (Real.log 2 / 80)) * s) from
            funext fun s => by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring,
          integral_exp_neg_mul _ 30 (by positivity),
          show -(2 * (Real.log 2 / 80)) * 30 = (2 : ℕ) * (-30 * (Real.log 2 / 80)) by
            push_cast; ring, Real.exp_nat_mul]
      have hsplit : ∫ s in (0 : ℝ)..30, 2 * 4 / (115 / 100 : ℝ) ^ 2 *
            ((3110467 / 1000000 - workedQ0) * Real.exp (-(Real.log 2 / 80) * s) -
              (115 / 100 - workedQ0)) * Real.exp (-(Real.log 2 / 80) * s) =
          (2 * 4 / (115 / 100 : ℝ) ^ 2) * ((3110467 / 1000000 - workedQ0) *
              (∫ s in (0 : ℝ)..30, Real.exp (-(Real.log 2 / 80) * s) ^ 2) -
            (115 / 100 - workedQ0) *
              (∫ s in (0 : ℝ)..30, Real.exp (-(Real.log 2 / 80) * s))) := by
        rw [show (fun s => 2 * 4 / (115 / 100 : ℝ) ^ 2 * ((3110467 / 1000000 - workedQ0) *
              Real.exp (-(Real.log 2 / 80) * s) - (115 / 100 - workedQ0)) *
              Real.exp (-(Real.log 2 / 80) * s)) =
            fun s => (2 * 4 / (115 / 100 : ℝ) ^ 2) *
              ((3110467 / 1000000 - workedQ0) * Real.exp (-(Real.log 2 / 80) * s) ^ 2 -
              (115 / 100 - workedQ0) * Real.exp (-(Real.log 2 / 80) * s)) from
            funext fun s => by ring,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        · exact ((hc1.pow 2).const_mul _).intervalIntegrable 0 30
        · exact (hc1.const_mul _).intervalIntegrable 0 30
      rw [hsplit, he1, he2, show -(Real.log 2 / 80) * 30 = -30 * (Real.log 2 / 80) by ring]
      dsimp [workedNoStopLpsi30]
      have hne : Real.log 2 / 80 ≠ 0 := by positivity
      field_simp [hne]
  refine le_trans ?_ hbound_int
  rw [← Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_integral_norm
      (f := fun s => tailTerm i P s - tailTerm i Q s) (by norm_num)

/-- Exact paper no-stop threshold `B = B_f * (L_r * Θ + L_Ψ) ≈ 350.302172` for `H_surf = 30`. -/
noncomputable def workedNoStopBPaper30 : ℝ :=
  workedBfPaper * (workedNoStopLr * (10 / 3) + workedNoStopLpsi30)

/-- Evaluation of `noStopB` for `H_surf = 30` (`B ≈ 350.302172 > 44`, `100 * B > 1`, and for
every nonnegative `L_Ψ ≥ 0`, `noStopB > 44`). -/
theorem worked_noStopB_h30_bounds :
    |workedNoStopBPaper30 - 350302172 / 1000000| < 1 / 10 ^ 1 ∧
    44 < workedNoStopBPaper30 ∧
    1 < 100 * workedNoStopBPaper30 ∧
    (∀ {Lpsi : ℝ}, 0 ≤ Lpsi →
      44 < noStopB (workedModel 30 (by norm_num)) workedNoStopLrBox Lpsi ∧
      1 < 100 * noStopB (workedModel 30 (by norm_num)) workedNoStopLrBox Lpsi) := by
  have hBf_bd := (worked_noStopBf_bounds 30 (by norm_num)).1
  have hLr_eq := workedNoStopLr_bounds.1
  have hLpsi_bd := workedNoStopLpsi30_bounds.2
  have hpaper : |workedNoStopBPaper30 - 350302172 / 1000000| < 1 / 10 ^ 1 := by
    dsimp [workedNoStopBPaper30]
    rw [hLr_eq]
    rw [abs_lt] at hBf_bd hLpsi_bd ⊢
    constructor <;> nlinarith
  have hp_gt : 44 < workedNoStopBPaper30 := by rw [abs_lt] at hpaper; linarith
  refine ⟨hpaper, hp_gt, by linarith, fun {Lpsi} hLpsi => ?_⟩
  have hB_ge : noStopB (workedModel 30 (by norm_num)) workedNoStopLrBox 0 ≤
      noStopB (workedModel 30 (by norm_num)) workedNoStopLrBox Lpsi := by
    rw [noStopB_def, noStopB_def]
    exact mul_le_mul_of_nonneg_left (by linarith) (noStopBf_nonneg _)
  have hHor := worked_noStopTransitHorizon_eq 30 (by norm_num)
  have hBf_eq := (worked_noStopBf_bounds 30 (by norm_num)).2.1
  have hl1 := Real.log_two_gt_d9
  have hB0_gt : 44 < noStopB (workedModel 30 (by norm_num)) workedNoStopLrBox 0 := by
    rw [noStopB_def, hHor, hBf_eq]
    dsimp [workedNoStopLrBox]
    nlinarith
  have hgt : 44 < noStopB (workedModel 30 (by norm_num)) workedNoStopLrBox Lpsi :=
    lt_of_lt_of_le hB0_gt hB_ge
  exact ⟨hgt, by linarith⟩

/-! ## Zero-Inert 3 m Hold Consolidation (`thm:zero-inert`, `fig:worked-instance`(b)) -/

/-- Six-stop fixed-depth schedule at `(18, 15, 12, 9, 6, 3)` m using `EAN50` on `(18, 15, 12, 9)`
m, `oxygen` on `(6, 3)` m, and the exact minimum-inert envelope `workedEnvGas` on every transit
(`main.tex:1747-1756`). -/
noncomputable def workedFixedStops (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    FixedStopSequence (workedModel hSurf hhSurf) 6 where
  zStop := workedStopDepths
  hzStop_ge_exit j := by
    rw [(workedModel_fields hSurf hhSurf).2.2.2.2.2.2.2.2.2.2.1]
    fin_cases j <;> norm_num [workedStopDepths]
  hzStop_le_start j := by fin_cases j <;> norm_num [workedStopDepths]
  hzStop_anti a b hab := by
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | norm_num [workedStopDepths]
  gStop := ![.ean50, .ean50, .ean50, .ean50, .oxygen, .oxygen]
  hgStop_feas j := by
    fin_cases j <;> first
      | exact (worked_isFeasibleGas_ean50_iff hSurf hhSurf
          (by norm_num [workedStopDepths])).mpr (by norm_num [workedStopDepths])
      | exact (worked_isFeasibleGas_oxygen_iff hSurf hhSurf
          (by norm_num [workedStopDepths])).mpr (by norm_num [workedStopDepths])
  gTrans _ := workedEnvGas
  hgTrans_meas _ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const)
  hgTrans_feas r z hz := by
    rw [(workedModel_fields hSurf hhSurf).2.2.2.2.2.2.2.2.2.1] at hz
    have hbot : 0 ≤ stageBot workedStopDepths r := by
      fin_cases r <;> norm_num [stageBot_def, workedStopDepths]
    have htop : stageTop 30 workedStopDepths r ≤ 30 := by
      fin_cases r <;> norm_num [stageTop_def, workedStopDepths]
    have hz30 : z ∈ Set.Icc 0 30 := ⟨hbot.trans hz.1, hz.2.trans htop⟩
    obtain ⟨h1, h2, h3⟩ := worked_gasEnvelope hSurf hhSurf
    rw [workedEnvGas_def]; split_ifs with ha hb
    · exact (h1 z ⟨ha, hz30.2⟩).1.1
    · exact (h2 z ⟨hb, not_lt.mp ha⟩).1.1
    · exact (h3 z ⟨hz30.1, not_lt.mp hb⟩).1

/-- Stop depths of `workedFixedStops`. -/
theorem workedFixedStops_zStop (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    (workedFixedStops hSurf hhSurf).zStop = workedStopDepths := by rfl
/-- Stop breathing gases of `workedFixedStops`. -/
theorem workedFixedStops_gStop (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) :
    (workedFixedStops hSurf hhSurf).gStop =
      ![.ean50, .ean50, .ean50, .ean50, .oxygen, .oxygen] := by rfl
/-- Transit breathing gas policy of `workedFixedStops`. -/
theorem workedFixedStops_gTrans (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) (r : Fin 7) :
    (workedFixedStops hSurf hhSurf).gTrans r = workedEnvGas := by rfl

/-- Total decompression time `T(τ) = ∑ j, τ j + fixedTransitTime` of `workedFixedStops`. -/
noncomputable def workedScheduleTime (hSurf : ℝ) (hhSurf : 0 ≤ hSurf)
    (τ : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  (∑ j : Fin 6, τ j) + (workedFixedStops hSurf hhSurf).fixedTransitTime
/-- Exact schedule time formula `T(τ) = ∑ j, τ j + 10 / 3`. -/
theorem workedScheduleTime_eq (hSurf : ℝ) (hhSurf : 0 ≤ hSurf) (τ : EuclideanSpace ℝ (Fin 6)) :
    workedScheduleTime hSurf hhSurf τ = (∑ j : Fin 6, τ j) + 10 / 3 := by
  rw [workedScheduleTime, FixedStopSequence.fixedTransitTime_eq]; norm_num

private lemma tissueCoord_eq_exp_of_zero_on {k p0 t : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) {q : ℝ → ℝ}
    (hq_int : IntervalIntegrable q volume 0 t) (hq : ∀ s ∈ Set.Icc 0 t, q s = 0) :
    tissueCoord k p0 q t = Real.exp (-k * t) * p0 := by
  have hae : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), q s = 0 :=
    (ae_restrict_mem measurableSet_Icc).mono hq
  have hle := tissueCoord_mono (p0₁ := p0) (p0₂ := p0) ht hk hq_int intervalIntegrable_const
    le_rfl (hae.mono fun _ h => h.le)
  have hge := tissueCoord_mono (p0₁ := p0) (p0₂ := p0) ht hk intervalIntegrable_const hq_int
    le_rfl (hae.mono fun _ h => h.symm.le)
  rw [le_antisymm hle hge, tissueCoord_const]; ring

private lemma worked_transitDur_ox (hSurf : ℝ) (hhSurf : 0 ≤ hSurf)
    {r : Fin 7} (hr : 5 ≤ r.val) :
    (workedFixedStops hSurf hhSurf).transitDur r = 1 / 3 := by
  fin_cases r <;>
    first
    | exact absurd hr (by decide)
    | norm_num [FixedStopSequence.transitDur_def, FixedStopSequence.arcTop_def,
        FixedStopSequence.arcBot_def, stageTop_def, stageBot_def,
        workedFixedStops, workedStopDepths]

private lemma worked_transitInput_zero_of_ge5 (hSurf : ℝ) (hhSurf : 0 ≤ hSurf)
    {r : Fin 7} (hr : 5 ≤ r.val) {s : ℝ} (hs : s ∈ Set.Icc 0 (1 / 3 : ℝ)) :
    (workedFixedStops hSurf hhSurf).transitInput r s = 0 := by
  rw [FixedStopSequence.transitInput_def, FixedStopSequence.transitDepth_def]
  have htop : (workedFixedStops hSurf hhSurf).arcTop r = 6 ∨
      (workedFixedStops hSurf hhSurf).arcTop r = 3 := by
    rcases (by omega : r.val = 5 ∨ r.val = 6) with h5 | h6
    · left; rw [show r = 5 from Fin.ext h5]
      norm_num [FixedStopSequence.arcTop_def, stageTop_def, workedFixedStops, workedStopDepths]
    · right; rw [show r = 6 from Fin.ext h6]
      norm_num [FixedStopSequence.arcTop_def, stageTop_def, workedFixedStops, workedStopDepths]
  have hz_le : (workedFixedStops hSurf hhSurf).arcTop r - 9 * s ≤ 6627 / 1000 := by
    rcases htop with h | h <;> linarith [hs.1]
  have hg : (workedFixedStops hSurf hhSurf).gTrans r
      ((workedFixedStops hSurf hhSurf).arcTop r - 9 * s) = .oxygen := by
    change workedEnvGas ((workedFixedStops hSurf hhSurf).arcTop r - 9 * s) = .oxygen
    rw [workedEnvGas_def, ite_eq_right_iff.mpr (fun h => absurd h (by linarith)),
      ite_eq_right_iff.mpr (fun h => absurd h (by linarith))]
  rw [hg, inspiredInert_val, (worked_inertFrac_values hSurf hhSurf).2.2, zero_mul]

private lemma worked_transitFlow_ox (hSurf : ℝ) (hhSurf : 0 ≤ hSurf)
    {r : Fin 7} (hr : 5 ≤ r.val) {s : ℝ} (hs : s ∈ Set.Icc 0 (1 / 3 : ℝ))
    (P : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (workedFixedStops hSurf hhSurf).transitFlow r s P i =
      Real.exp (-(workedModel hSurf hhSurf).rateConst i * s) * P i := by
  rw [FixedStopSequence.transitFlow_apply]
  have hsub : Set.uIcc 0 s ⊆ Set.uIcc 0 ((workedFixedStops hSurf hhSurf).transitDur r) := by
    rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le ((workedFixedStops hSurf hhSurf).transitDur_nonneg r),
      worked_transitDur_ox hSurf hhSurf hr]
    exact Set.Icc_subset_Icc_right hs.2
  exact tissueCoord_eq_exp_of_zero_on hs.1 ((workedModel hSurf hhSurf).rateConst_pos i).le
    (((workedFixedStops hSurf hhSurf).transitInput_intervalIntegrable r).mono_set hsub)
    fun u hu => worked_transitInput_zero_of_ge5 hSurf hhSurf hr ⟨hu.1, hu.2.trans hs.2⟩

private lemma worked_holdFlow_ox (hSurf : ℝ) (hhSurf : 0 ≤ hSurf)
    {j : Fin 6} (hj : j = 4 ∨ j = 5) (t : ℝ) (P : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (workedFixedStops hSurf hhSurf).holdFlow j t P i =
      Real.exp (-(workedModel hSurf hhSurf).rateConst i * t) * P i := by
  have hi : (workedFixedStops hSurf hhSurf).holdInspired j = 0 := by
    rw [FixedStopSequence.holdInspired_def, inspiredInert_val]
    have hg : (workedFixedStops hSurf hhSurf).gStop j = .oxygen := by
      rcases hj with rfl | rfl <;> rfl
    rw [hg, (worked_inertFrac_values hSurf hhSurf).2.2, zero_mul]
  rw [FixedStopSequence.holdFlow_apply, hi]; ring

private lemma subprofile_continuous_integrand {G : Type*} (m : DecompressionModel G)
    (sub : StagedZeroInertSubprofile G m) :
    Continuous fun t => m.runningPenalty (sub.depth t) (sub.tissueState t) := by
  refine m.runningPenalty_continuousOn.comp_continuous (sub.depth_continuous.prodMk ?_)
    fun t => ⟨sub.hzLow_nonneg.trans (sub.depth_mem_Icc t).1, Set.mem_univ _⟩
  have hst : (fun t => WithLp.toLp 2 fun i => tissueCoord (m.rateConst i) (sub.pIn i)
      (fun s => m.inspiredInert sub.g0 (sub.depth s)) t) =
      fun t => WithLp.toLp 2 fun i => Real.exp (-m.rateConst i * t) * sub.pIn i :=
    funext fun t => by apply PiLp.ext; intro i; exact sub.tissueState_apply t i
  rw [hst]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const)

/-- Zero-inert 3 m hold consolidation (`thm:zero-inert`, `main.tex:1814`): moving any 3 m oxygen
dwell `τ 5 ≥ 0` to the deeper 6 m oxygen stop preserves feasibility on `ODE.nonnegOrthant`, total
decompression time `T`, and surface tissue state `terminalState`, while weakly lowering
`dwellRisk` and `dwellScalarCost seq lam` for every `lam ≥ 0` (covering both `H_surf = 0` and
`H_surf = 30`, e.g. `lam = 100`). -/
theorem worked_oxygen_3m_dominated (hSurf : ℝ) (hhSurf : 0 ≤ hSurf)
    {τ : EuclideanSpace ℝ (Fin 6)} (hτ : τ ∈ ODE.nonnegOrthant (Fin 6)) :
    let seq := workedFixedStops hSurf hhSurf
    let τ' := updateDwell (updateDwell τ 4 (τ 4 + τ 5)) 5 0
    τ' ∈ ODE.nonnegOrthant (Fin 6) ∧
    workedScheduleTime hSurf hhSurf τ' = workedScheduleTime hSurf hhSurf τ ∧
    terminalState seq τ' = terminalState seq τ ∧
    dwellRisk seq τ' ≤ dwellRisk seq τ ∧
    (∀ {lam : ℝ}, 0 ≤ lam → dwellScalarCost seq lam τ' ≤ dwellScalarCost seq lam τ) := by
  intro seq τ'
  have hτ' : τ' ∈ ODE.nonnegOrthant (Fin 6) := fun j => by
    fin_cases j <;> simp only [τ', updateDwell_apply, Function.update_apply] <;>
      first | exact hτ _ | exact add_nonneg (hτ 4) (hτ 5) | exact le_rfl
  have hT : workedScheduleTime hSurf hhSurf τ' = workedScheduleTime hSurf hhSurf τ := by
    rw [workedScheduleTime_eq, workedScheduleTime_eq, Fin.sum_univ_six, Fin.sum_univ_six]
    simp only [τ', updateDwell_apply, Function.update_apply]; norm_num; ring
  have hseg_eq : ∀ r ≤ 4, segmentEntry seq τ' r = segmentEntry seq τ r := by
    intro r hr; induction r with
    | zero => rfl
    | succ r ih =>
      have hτr : τ' ⟨r, by omega⟩ = τ ⟨r, by omega⟩ := by
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;>
          simp [τ', updateDwell_apply]
      rw [segmentEntry_succ, segmentEntry_succ, dite_eq_left (by omega), dite_eq_left (by omega)]
      dsimp only; rw [hτr, ih (by omega)]
  let pIn := holdEntry seq τ 4
  have hpIn_nn : pIn ∈ ODE.nonnegOrthant (Fin 3) := holdEntry_mem_nonnegOrthant seq hτ 4
  have hpIn_eq : holdEntry seq τ' 4 = pIn :=
    congrArg (seq.transitExit (4 : Fin 6).castSucc) (hseg_eq 4 le_rfl)
  let m := workedModel hSurf hhSurf
  let sub : StagedZeroInertSubprofile WorkedGas m :=
    { g0 := .oxygen, hg0_inert := (worked_inertFrac_values hSurf hhSurf).2.2
      zLow := 3, zHigh := 6, hzLow_nonneg := by norm_num, hz_lt := by norm_num
      hzHigh_le := by norm_num
      hg0_feas := fun z hz =>
        ((worked_gasEnvelope hSurf hhSurf).2.2 z ⟨by linarith [hz.1], by linarith [hz.2]⟩).1
      stages := [(τ 4, 1 / 3), (τ 5, 0)]
      hstages_nonneg := fun s hs => (List.mem_cons.mp hs).elim
        (fun h => h ▸ ⟨hτ 4, by norm_num⟩) (fun h => (List.mem_singleton.mp h) ▸ ⟨hτ 5, le_rfl⟩)
      htotal_drop := by norm_num, pIn := pIn, hpIn_nonneg := hpIn_nn }
  have hdur5 : seq.transitDur 5 = 1 / 3 := worked_transitDur_ox hSurf hhSurf (by decide)
  have hdur6 : seq.transitDur 6 = 1 / 3 := worked_transitDur_ox hSurf hhSurf (by decide)
  have hsum_hold : sub.totalHoldTime = τ 4 + τ 5 := by
    rw [sub_totalHoldTime_val]; dsimp [sub]; simp [List.map, List.sum]
  have hstep4 : ∀ u, segmentEntry seq u 5 = seq.holdFlow 4 (u 4) (holdEntry seq u 4) := fun u => by
    rw [segmentEntry_succ, dite_eq_left (by decide)]; rfl
  have hstep5 : ∀ u, segmentEntry seq u 6 =
      seq.holdFlow 5 (u 5) (seq.transitExit 5 (segmentEntry seq u 5)) := fun u => by
    rw [segmentEntry_succ, dite_eq_left (by decide)]; rfl
  have hseg6 : segmentEntry seq τ 6 = sub.tissueState sub.duration := by
    apply PiLp.ext (p := 2); intro i
    rw [hstep5, worked_holdFlow_ox hSurf hhSurf (Or.inr rfl), FixedStopSequence.transitExit_def,
      hdur5, hstep4, worked_transitFlow_ox hSurf hhSurf (by decide) ⟨by norm_num, le_rfl⟩,
      worked_holdFlow_ox hSurf hhSurf (Or.inl rfl), sub.tissueState_apply,
      sub.duration_eq, hsum_hold, show (6 - 3 : ℝ) / m.zDotMax = 1 / 3 by norm_num [m],
      ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    dsimp only [m]; congr 2; ring
  have hτ4' : τ' 4 = τ 4 + τ 5 := by simp [τ', updateDwell_apply]
  have hτ5' : τ' 5 = 0 := by simp [τ', updateDwell_apply]
  have hseg6' : segmentEntry seq τ' 6 = sub.consolidated.tissueState sub.consolidated.duration := by
    rw [sub.consolidated_duration, sub.consolidated_tissueState]
    apply PiLp.ext (p := 2); intro i
    rw [hstep5, worked_holdFlow_ox hSurf hhSurf (Or.inr rfl), hτ5', mul_zero, Real.exp_zero,
      one_mul, FixedStopSequence.transitExit_def, hdur5, hstep4,
      worked_transitFlow_ox hSurf hhSurf (by decide) ⟨by norm_num, le_rfl⟩, hpIn_eq,
      worked_holdFlow_ox hSurf hhSurf (Or.inl rfl), hτ4', sub.tissueState_apply,
      sub.duration_eq, hsum_hold, show (6 - 3 : ℝ) / m.zDotMax = 1 / 3 by norm_num [m],
      ← mul_assoc, ← Real.exp_add]
    dsimp only [m]; congr 2; ring
  have h_cons := sub.zeroInert_hold_consolidation_with_suffix (1 / 3) (fun s => 3 - 9 * s)
    (fun _ => 0)
  have hterm : terminalState seq τ' = terminalState seq τ := by
    rw [terminalState_def, terminalState_def, hseg6', hseg6,
      sub.zeroInert_hold_consolidation.2.2.2.2.1]
  have hcont_sub := subprofile_continuous_integrand m sub
  have hcont_cons := subprofile_continuous_integrand m sub.consolidated
  have hshift (f : ℝ → ℝ) (a b : ℝ) :
      ∫ t in a..(a + b), f t = ∫ s in (0 : ℝ)..b, f (s + a) := by
    convert (intervalIntegral.integral_comp_add_right f a (a := 0) (b := b)).symm using 2 <;> ring
  have haccum_sub : sub.accumRisk = seq.holdRisk 4 (τ 4) pIn +
      seq.transitRisk 5 (seq.holdFlow 4 (τ 4) pIn) +
      seq.holdRisk 5 (τ 5) (seq.transitExit 5 (seq.holdFlow 4 (τ 4) pIn)) := by
    have hdur : sub.duration = τ 4 + 1 / 3 + τ 5 := by
      rw [sub.duration_eq, hsum_hold, show (6 - 3 : ℝ) / m.zDotMax = 1 / 3 by norm_num [m]]; ring
    rw [sub_accumRisk_val, hdur,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont_sub.intervalIntegrable 0 (τ 4 + 1 / 3))
        (hcont_sub.intervalIntegrable (τ 4 + 1 / 3) (τ 4 + 1 / 3 + τ 5)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont_sub.intervalIntegrable 0 (τ 4)) (hcont_sub.intervalIntegrable (τ 4) (τ 4 + 1 / 3))]
    have h1 : ∫ t in (0 : ℝ)..τ 4, m.runningPenalty (sub.depth t) (sub.tissueState t) =
        seq.holdRisk 4 (τ 4) pIn := by
      rw [FixedStopSequence.holdRisk_def]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (hτ 4)] at ht
      have hdep : sub.depth t = seq.zStop 4 := by
        rw [sub_depth_val, stagedAscentTime_cons, stagedAscentTime_cons, stagedAscentTime_nil,
          max_eq_left (sub_nonpos.mpr ht.2), min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 3),
          max_eq_left (by linarith [ht.2, hτ 5] : t - (τ 4 + 1 / 3) - τ 5 ≤ 0),
          min_eq_right le_rfl]
        norm_num [sub, seq, m, workedFixedStops, workedStopDepths]
      have hfl : sub.tissueState t = seq.holdFlow 4 t pIn := by
        apply PiLp.ext (p := 2); intro i
        rw [sub.tissueState_apply, worked_holdFlow_ox hSurf hhSurf (Or.inl rfl)]
      rw [hdep, hfl]
    have h2 : ∫ t in τ 4..(τ 4 + 1 / 3), m.runningPenalty (sub.depth t) (sub.tissueState t) =
        seq.transitRisk 5 (seq.holdFlow 4 (τ 4) pIn) := by
      rw [FixedStopSequence.transitRisk_def, hdur5, hshift _ (τ 4) (1 / 3)]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hs
      have hdep : sub.depth (s + τ 4) = seq.transitDepth 5 s := by
        rw [sub_depth_val, stagedAscentTime_cons, stagedAscentTime_cons, stagedAscentTime_nil,
          show s + τ 4 - τ 4 = s by ring, max_eq_right hs.1, min_eq_right hs.2,
          max_eq_left (by linarith [hs.2, hτ 5] : s + τ 4 - (τ 4 + 1 / 3) - τ 5 ≤ 0),
          min_eq_right le_rfl, FixedStopSequence.transitDepth_def, FixedStopSequence.arcTop_def,
          stageTop_def]
        norm_num [sub, seq, m, workedFixedStops, workedStopDepths]
      have hfl : sub.tissueState (s + τ 4) = seq.transitFlow 5 s (seq.holdFlow 4 (τ 4) pIn) := by
        apply PiLp.ext (p := 2); intro i
        rw [sub.tissueState_apply, worked_transitFlow_ox hSurf hhSurf (by decide) hs,
          worked_holdFlow_ox hSurf hhSurf (Or.inl rfl), ← mul_assoc, ← Real.exp_add]
        dsimp only [m]; congr 2; ring
      rw [hdep, hfl]
    have h3 : ∫ t in (τ 4 + 1 / 3)..(τ 4 + 1 / 3 + τ 5),
          m.runningPenalty (sub.depth t) (sub.tissueState t) =
        seq.holdRisk 5 (τ 5) (seq.transitExit 5 (seq.holdFlow 4 (τ 4) pIn)) := by
      rw [FixedStopSequence.holdRisk_def, hshift _ (τ 4 + 1 / 3) (τ 5)]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (hτ 5)] at hs
      have hdep : sub.depth (s + (τ 4 + 1 / 3)) = seq.zStop 5 := by
        rw [sub_depth_val, stagedAscentTime_cons, stagedAscentTime_cons, stagedAscentTime_nil,
          show s + (τ 4 + 1 / 3) - τ 4 = s + 1 / 3 by ring,
          max_eq_right (by linarith [hs.1] : 0 ≤ s + 1 / 3),
          min_eq_left (by linarith [hs.1] : 1 / 3 ≤ s + 1 / 3),
          show s + (τ 4 + 1 / 3) - (τ 4 + 1 / 3) - τ 5 = s - τ 5 by ring,
          max_eq_left (sub_nonpos.mpr hs.2), min_eq_right le_rfl]
        norm_num [sub, seq, m, workedFixedStops, workedStopDepths]
      have hfl : sub.tissueState (s + (τ 4 + 1 / 3)) =
          seq.holdFlow 5 s (seq.transitExit 5 (seq.holdFlow 4 (τ 4) pIn)) := by
        apply PiLp.ext (p := 2); intro i
        rw [sub.tissueState_apply, worked_holdFlow_ox hSurf hhSurf (Or.inr rfl),
          FixedStopSequence.transitExit_def, hdur5,
          worked_transitFlow_ox hSurf hhSurf (by decide) ⟨by norm_num, le_rfl⟩,
          worked_holdFlow_ox hSurf hhSurf (Or.inl rfl), ← mul_assoc, ← mul_assoc, ← Real.exp_add,
          ← Real.exp_add]
        dsimp only [m]; congr 2; ring
      rw [hdep, hfl]
    rw [h1, h2, h3]
  have haccum_cons : sub.consolidated.accumRisk = seq.holdRisk 4 (τ 4 + τ 5) pIn +
      seq.transitRisk 5 (seq.holdFlow 4 (τ 4 + τ 5) pIn) := by
    have hdur : sub.consolidated.duration = (τ 4 + τ 5) + 1 / 3 := by
      rw [sub.consolidated_duration, sub.duration_eq, hsum_hold,
        show (6 - 3 : ℝ) / m.zDotMax = 1 / 3 by norm_num [m]]
    rw [sub_accumRisk_val, hdur,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont_cons.intervalIntegrable 0 (τ 4 + τ 5))
        (hcont_cons.intervalIntegrable (τ 4 + τ 5) ((τ 4 + τ 5) + 1 / 3))]
    have h1 : ∫ t in (0 : ℝ)..(τ 4 + τ 5),
          m.runningPenalty (sub.consolidated.depth t) (sub.consolidated.tissueState t) =
        seq.holdRisk 4 (τ 4 + τ 5) pIn := by
      rw [FixedStopSequence.holdRisk_def]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (add_nonneg (hτ 4) (hτ 5))] at ht
      have hdep : sub.consolidated.depth t = seq.zStop 4 := by
        rw [sub.consolidated_depth_hold (hsum_hold ▸ ht)]
        norm_num [sub, seq, workedFixedStops, workedStopDepths]
      have hfl : sub.consolidated.tissueState t = seq.holdFlow 4 t pIn := by
        rw [sub.consolidated_tissueState]; apply PiLp.ext (p := 2); intro i
        rw [sub.tissueState_apply, worked_holdFlow_ox hSurf hhSurf (Or.inl rfl)]
      rw [hdep, hfl]
    have h2 : ∫ t in (τ 4 + τ 5)..((τ 4 + τ 5) + 1 / 3),
          m.runningPenalty (sub.consolidated.depth t) (sub.consolidated.tissueState t) =
        seq.transitRisk 5 (seq.holdFlow 4 (τ 4 + τ 5) pIn) := by
      rw [FixedStopSequence.transitRisk_def, hdur5, hshift _ (τ 4 + τ 5) (1 / 3)]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hs
      have hdep : sub.consolidated.depth (s + (τ 4 + τ 5)) = seq.transitDepth 5 s := by
        rw [sub.consolidated_depth_ascent ⟨by linarith [hs.1, hsum_hold],
            by linarith [hs.2, hdur, sub.consolidated_duration]⟩,
          hsum_hold, FixedStopSequence.transitDepth_def, FixedStopSequence.arcTop_def, stageTop_def]
        norm_num [sub, seq, m, workedFixedStops, workedStopDepths]
      have hfl : sub.consolidated.tissueState (s + (τ 4 + τ 5)) =
          seq.transitFlow 5 s (seq.holdFlow 4 (τ 4 + τ 5) pIn) := by
        rw [sub.consolidated_tissueState]; apply PiLp.ext (p := 2); intro i
        rw [sub.tissueState_apply, worked_transitFlow_ox hSurf hhSurf (by decide) hs,
          worked_holdFlow_ox hSurf hhSurf (Or.inl rfl), ← mul_assoc, ← Real.exp_add]
        dsimp only [m]; congr 2; ring
      rw [hdep, hfl]
    rw [h1, h2]
  have hsuf6 : ∀ {P : EuclideanSpace ℝ (Fin 3)} (u : EuclideanSpace ℝ (Fin 6)),
      P ∈ ODE.nonnegOrthant (Fin 3) → transitSuffixRisk seq u 6 P =
        suffixRiskFrom m (1 / 3) (fun s => 3 - 9 * s) (fun _ => 0) P := by
    intro P u hP
    rw [transitSuffixRisk_eq, suffixRiskFrom_val]
    change seq.transitRisk 6 P + m.psi (clampNonneg (seq.transitExit 6 P)) = _
    rw [FixedStopSequence.transitExit_def,
      clampNonneg_eq_self (seq.transitFlow_mem_nonnegOrthant ⟨seq.transitDur_nonneg 6, le_rfl⟩ hP),
      FixedStopSequence.transitRisk_def, hdur6]
    have hfl : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 3), seq.transitFlow 6 s P =
        WithLp.toLp 2 fun i => tissueCoord (m.rateConst i) (P i) (fun _ => 0) s := fun s hs => by
      apply PiLp.ext (p := 2); intro i; dsimp only
      rw [worked_transitFlow_ox hSurf hhSurf (by decide) hs, tissueCoord_const]
      dsimp only [m]; ring
    have hdep : ∀ s, seq.transitDepth 6 s = 3 - 9 * s := fun s => by
      rw [FixedStopSequence.transitDepth_def, FixedStopSequence.arcTop_def, stageTop_def]
      norm_num [seq, m, workedFixedStops, workedStopDepths]
    congr 1
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hs
      rw [hdep s, hfl s hs]
    · rw [hfl (1 / 3) ⟨by norm_num, le_rfl⟩]
  have hsplit : ∀ (u : EuclideanSpace ℝ (Fin 6)), dwellRisk seq u =
      seq.transitRisk 0 (segmentEntry seq u 0) + seq.holdRisk 0 (u 0) (holdEntry seq u 0) +
      seq.transitRisk 1 (segmentEntry seq u 1) + seq.holdRisk 1 (u 1) (holdEntry seq u 1) +
      seq.transitRisk 2 (segmentEntry seq u 2) + seq.holdRisk 2 (u 2) (holdEntry seq u 2) +
      seq.transitRisk 3 (segmentEntry seq u 3) + seq.holdRisk 3 (u 3) (holdEntry seq u 3) +
      seq.transitRisk 4 (segmentEntry seq u 4) +
        (seq.holdRisk 4 (u 4) (holdEntry seq u 4) +
          seq.transitRisk 5 (seq.holdFlow 4 (u 4) (holdEntry seq u 4)) +
          seq.holdRisk 5 (u 5) (seq.transitExit 5 (seq.holdFlow 4 (u 4) (holdEntry seq u 4))) +
          transitSuffixRisk seq u 6 (segmentEntry seq u 6)) := by
    intro u
    have hs : ∀ (r : ℕ) (hr : r < 6) (r1 : ℕ) (hr1 : r1 = r + 1) (r' : Fin 7) (j : Fin 6),
        r' = ⟨r, by omega⟩ → j = ⟨r, hr⟩ →
        transitSuffixRisk seq u r (segmentEntry seq u r) =
          seq.transitRisk r' (segmentEntry seq u r) + seq.holdRisk j (u j) (holdEntry seq u j) +
            transitSuffixRisk seq u r1 (segmentEntry seq u r1) := by
      rintro r hr r1 rfl r' j rfl rfl
      rw [transitSuffixRisk_lt seq u hr, holdEntry_def, segmentEntry_succ, dite_eq_left hr]; rfl
    rw [dwellRisk_def, ← segmentEntry_zero seq u,
      hs 0 (by decide) 1 rfl 0 0 rfl rfl, hs 1 (by decide) 2 rfl 1 1 rfl rfl,
      hs 2 (by decide) 3 rfl 2 2 rfl rfl, hs 3 (by decide) 4 rfl 3 3 rfl rfl,
      hs 4 (by decide) 5 rfl 4 4 rfl rfl, hs 5 (by decide) 6 rfl 5 5 rfl rfl,
      show holdEntry seq u 5 = seq.transitExit 5 (segmentEntry seq u 5) from rfl, ← hstep4 u]
    ring
  have hrisk : dwellRisk seq τ' ≤ dwellRisk seq τ := by
    rw [hsplit τ', hsplit τ]
    have hp : ∀ j : Fin 6, j.val ≤ 3 → τ' j = τ j := fun j hj => by
      fin_cases j <;> first | exact absurd hj (by decide) | simp [τ', updateDwell_apply]
    have hheq : ∀ j : Fin 6, j.val ≤ 4 → holdEntry seq τ' j = holdEntry seq τ j := fun j hj => by
      rw [holdEntry_def, holdEntry_def, hseg_eq j.val hj]
    rw [hp 0 (by decide), hp 1 (by decide), hp 2 (by decide), hp 3 (by decide),
      hseg_eq 0 (by norm_num), hseg_eq 1 (by norm_num), hseg_eq 2 (by norm_num),
      hseg_eq 3 (by norm_num), hseg_eq 4 le_rfl, hheq 0 (by decide), hheq 1 (by decide),
      hheq 2 (by decide), hheq 3 (by decide), hpIn_eq, hτ4', hτ5',
      show seq.holdRisk 5 0 (seq.transitExit 5 (seq.holdFlow 4 (τ 4 + τ 5) pIn)) = 0 from by
        rw [FixedStopSequence.holdRisk_def, intervalIntegral.integral_same],
      add_zero, ← haccum_cons, hsuf6 τ' (segmentEntry_mem_nonnegOrthant seq hτ' 6), hseg6',
      hsuf6 τ (segmentEntry_mem_nonnegOrthant seq hτ 6), hseg6, ← haccum_sub]
    linarith [h_cons.2]
  refine ⟨hτ', hT, hterm, hrisk, fun {lam} hlam => ?_⟩
  rw [dwellScalarCost_def, dwellScalarCost_def]
  have hsum_eq : (∑ j : Fin 6, τ' j) = ∑ j : Fin 6, τ j := by
    have h := hT; rw [workedScheduleTime_eq, workedScheduleTime_eq] at h; linarith
  exact hsum_eq ▸ add_le_add_right (mul_le_mul_of_nonneg_left hrisk hlam) _

end Papers.arxiv_2510_17551
end

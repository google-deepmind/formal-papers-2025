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

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2510_17551.DwellSchedules
public import Papers.arxiv_2510_17551.GasEnvelope
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.OxygenBudget
public import Papers.arxiv_2510_17551.OxygenShadowAdjoint
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_17551.DwellClarke

/-!
# Oxygen Budget Duality, Shadow Price, and Priced Gas Envelope

Section 3.3 of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `oxygenValueExt`, `oxygenLagrangianInf`: extended-real fixed-path oxygen value function and
  Lagrangian infimum.
* `oxygenShadow_duality`: Slater attainment, strong Lagrangian duality (`eq:oxygen-duality`),
  subdifferential containment `-μ* ∈ ∂R_z(c)`, derivative identity, and complementarity
  (`thm:oxygen-shadow`).
* `oxygenShadow_pricedEnvelope_of_differentiable`: costate ODE (`eq:oxygen-adjoint`), positivity
  (`eq:oxygen-costate-positive`), and priced gas envelope (`eq:oxygen-priced-envelope`) in the
  differentiable case.
* `oxygenShadow_pricedEnvelope_nonsmooth`: measurable nonnegative Clarke subgradient selection and
  priced gas envelope in the general convex nonsmooth case (`thm:oxygen-shadow`).
* `oxygenSwitching_iff`, `oxygenSwitching_eq_permits_mixing`, `oxygenSwitching_linear_dose`:
  marginal two-gas switching rule and linear-dose reduction (`cor:oxygen-switching`).
* `oxygenShadow_scope_zero_shadow_recovers_envelope`,
  `oxygenShadow_scope_active_cap_zero_shadow_witness`: zero-shadow envelope recovery and
  binding-cap zero-shadow witness (`rem:oxygen-shadow-scope`).

## Source correspondence

* `main.tex`: Section 3.3 (`thm:oxygen-shadow`,
  `eq:oxygen-duality`, `eq:oxygen-adjoint`, `eq:oxygen-costate-positive`,
  `eq:oxygen-priced-envelope`, `cor:oxygen-switching`, `eq:oxygen-switch`,
  `rem:oxygen-shadow-scope`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology InnerProductSpace NNReal

namespace Papers.arxiv_2510_17551

section LocalHelpers
variable {G : Type*} (m : DecompressionModel G)
private lemma ambientPressure_val (z : ℝ) : m.ambientPressure z = m.pSurf + m.gamma * z := rfl
private lemma ppO2_val (g : G) (z : ℝ) : m.ppO2 g z = m.fO2 g * (m.ambientPressure z - m.w) := rfl
private lemma narFrac_val (g : G) : m.narFrac g = m.fN2 g + m.eta * m.fO2 g := rfl
private lemma endDepth_val (g : G) (z : ℝ) : m.endDepth g z =
    (m.narFrac g / (79 / 100 : ℝ) * (m.ambientPressure z - m.w) + m.w - m.pSurf) / m.gamma := rfl
private lemma isFeasibleGas_val (z : ℝ) (g : G) : m.IsFeasibleGas z g ↔
    m.pMin ≤ m.ppO2 g z ∧ m.ppO2 g z ≤ m.pMax ∧ m.endDepth g z ≤ m.endMax := Iff.rfl
private lemma ceiling_val (i : Fin m.n) (z : ℝ) :
    m.ceiling i z = m.a i + m.b i * m.ambientPressure z := rfl
private lemma normOversat_val (i : Fin m.n) (z p : ℝ) :
    m.normOversat i z p = max 0 ((p - m.ceiling i z) / m.ceiling i z) := rfl
private lemma runningPenalty_val (z : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) :
    m.runningPenalty z P = ∑ i : Fin m.n, m.phi i (m.normOversat i z (P i)) := rfl
private lemma doseRate_val {m : DecompressionModel G} (ext : OxygenDoseExt G m) (g : G)
    (z : ℝ) : ext.doseRate g z = ext.chi (m.ppO2 g z) := rfl
private lemma tissueStateBound_val : tissueStateBound m = ‖WithLp.toLp 2 (fun i : Fin m.n =>
    max (m.pInit i) (m.ambientPressure m.zMax - m.w))‖ := rfl
end LocalHelpers

/-! ## Strong Duality and 1D Subdifferential (`thm:oxygen-shadow`, `eq:oxygen-duality`) -/

section Duality

/-- Extended-real fixed-path minimum-risk value function `R_z : ℝ → EReal`. -/
@[expose] noncomputable def oxygenValueExt {G : Type*} (m : DecompressionModel G) [Fintype G]
    (T : ℝ) (z : ℝ → ℝ) (ext : OxygenDoseExt G m) (c : ℝ) : EReal :=
  @ite _ (c ∈ oxygenFeasibleDoses m T z ext) (Classical.propDecidable _)
    (oxygenValueFn m T z ext c : EReal) ⊤

/-- Definitional unfolding of `oxygenValueExt`. -/
theorem oxygenValueExt_def {G : Type*} (m : DecompressionModel G) [Fintype G]
    (T : ℝ) (z : ℝ → ℝ) (ext : OxygenDoseExt G m) (c : ℝ) :
    oxygenValueExt m T z ext c = @ite _ (c ∈ oxygenFeasibleDoses m T z ext)
      (Classical.propDecidable _) (oxygenValueFn m T z ext c : EReal) ⊤ := rfl

@[simp] theorem oxygenValueExt_of_mem {G : Type*} {m : DecompressionModel G} [Fintype G]
    {T : ℝ} {z : ℝ → ℝ} {ext : OxygenDoseExt G m} {c : ℝ}
    (hc : c ∈ oxygenFeasibleDoses m T z ext) :
    oxygenValueExt m T z ext c = (oxygenValueFn m T z ext c : EReal) := by
  classical
  rw [oxygenValueExt_def]; exact ite_eq_left_iff.mpr fun h => absurd hc h

@[simp] theorem oxygenValueExt_of_notMem {G : Type*} {m : DecompressionModel G} [Fintype G]
    {T : ℝ} {z : ℝ → ℝ} {ext : OxygenDoseExt G m} {c : ℝ}
    (hc : c ∉ oxygenFeasibleDoses m T z ext) :
    oxygenValueExt m T z ext c = ⊤ := by
  classical
  rw [oxygenValueExt_def]; exact ite_eq_right_iff.mpr fun h => absurd h hc

/-- Unconstrained fixed-path Lagrangian infimum `inf_α {R_z(α) + μ* C_z(α)}`. -/
@[expose] noncomputable def oxygenLagrangianInf {G : Type*} (m : DecompressionModel G) [Fintype G]
    (T : ℝ) (z : ℝ → ℝ) (ext : OxygenDoseExt G m) (muStar : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ α : RelaxedPathControl m T z, α.totalRisk + muStar * α.doseAccum ext = v}

/-- Definitional unfolding of `oxygenLagrangianInf`. -/
theorem oxygenLagrangianInf_def {G : Type*} (m : DecompressionModel G) [Fintype G]
    (T : ℝ) (z : ℝ → ℝ) (ext : OxygenDoseExt G m) (muStar : ℝ) :
    oxygenLagrangianInf m T z ext muStar = sInf {v : ℝ |
      ∃ α : RelaxedPathControl m T z, α.totalRisk + muStar * α.doseAccum ext = v} := rfl

private lemma oxygenValueFn_le_totalRisk {G : Type*} {m : DecompressionModel G} [Fintype G]
    (ext : OxygenDoseExt G m) {T : ℝ} {z : ℝ → ℝ} (hT : 0 ≤ T)
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) (α : RelaxedPathControl m T z) :
    oxygenValueFn m T z ext (α.doseAccum ext) ≤ α.totalRisk := by
  rw [oxygenValueFn_def]
  exact csInf_le ⟨0, fun _ ⟨β, _, h⟩ => h ▸ β.totalRisk_nonneg hT hz_range⟩ ⟨α, le_rfl, rfl⟩

private lemma hasDerivAt_oxygenValueFn_eq_of_mem_subdifferential {G : Type*}
    {m : DecompressionModel G} [Fintype G] {ext : OxygenDoseExt G m} {T : ℝ} {z : ℝ → ℝ}
    {c₀ c y r' : ℝ} (hc₀ : c₀ ∈ oxygenFeasibleDoses m T z ext) (hc₀_lt : c₀ < c)
    (hsub : y ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (oxygenValueExt m T z ext) c)
    (hd : HasDerivAt (oxygenValueFn m T z ext) r' c) : r' = y := by
  rw [TauCeti.mem_subdifferential_iff] at hsub
  obtain ⟨_, hc_ne_top, hle⟩ := hsub
  have hc_mem : c ∈ oxygenFeasibleDoses m T z ext :=
    not_not.mp fun hnot => hc_ne_top (oxygenValueExt_of_notMem hnot)
  have hmem_ge : ∀ c', c₀ ≤ c' → c' ∈ oxygenFeasibleDoses m T z ext := fun c' hc' =>
    let ⟨α₀, hα₀⟩ := hc₀; ⟨α₀, hα₀.trans hc'⟩
  have hslope_le : ∀ x ∈ Set.Ioo c₀ c, slope (oxygenValueFn m T z ext) c x ≤ y := fun x hx => by
    have hineq := hle x
    rw [oxygenValueExt_of_mem hc_mem, oxygenValueExt_of_mem (hmem_ge x hx.1.le), ← EReal.coe_add,
      EReal.coe_le_coe_iff, LinearMap.mul_apply'] at hineq
    rw [slope_def_field]; exact (div_le_iff_of_neg (sub_neg.mpr hx.2)).mpr (by linarith)
  have hle_slope : ∀ x ∈ Set.Ioi c, y ≤ slope (oxygenValueFn m T z ext) c x := fun x hx => by
    have hineq := hle x
    rw [oxygenValueExt_of_mem hc_mem, oxygenValueExt_of_mem (hmem_ge x (hc₀_lt.trans hx).le),
      ← EReal.coe_add, EReal.coe_le_coe_iff, LinearMap.mul_apply'] at hineq
    rw [slope_def_field]; exact (le_div_iff₀ (sub_pos.mpr hx)).mpr (by linarith)
  have hLR := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  exact le_antisymm
    (le_of_tendsto hLR.1 (mem_of_superset (Ioo_mem_nhdsLT hc₀_lt) hslope_le))
    (ge_of_tendsto hLR.2 (mem_of_superset self_mem_nhdsWithin hle_slope))

/-- Strong duality, attainment, subdifferential inclusion, derivative identity, and complementary
slackness for fixed-path oxygen budget minimization under Slater's condition
(`thm:oxygen-shadow`, `eq:oxygen-duality`). -/
theorem oxygenShadow_duality {G : Type*} {m : DecompressionModel G} [Fintype G]
    (ext : OxygenDoseExt G m) {T : ℝ} {z : ℝ → ℝ} (hT : 0 ≤ T)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax)
    (hpsi : ConvexOn ℝ (ODE.nonnegOrthant (Fin m.n)) m.psi) {c : ℝ}
    (hSlater : ∃ α₀ : RelaxedPathControl m T z, α₀.doseAccum ext < c) :
    (∃ αStar : RelaxedPathControl m T z,
      αStar.doseAccum ext ≤ c ∧ αStar.totalRisk = oxygenValueFn m T z ext c) ∧
    ∃ μStar : ℝ, 0 ≤ μStar ∧
      oxygenValueFn m T z ext c = oxygenLagrangianInf m T z ext μStar - μStar * c ∧
      (-μStar ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (oxygenValueExt m T z ext) c) ∧
      (∀ r' : ℝ, HasDerivAt (oxygenValueFn m T z ext) r' c → r' = -μStar) ∧
      (∀ αStar : RelaxedPathControl m T z,
        αStar.doseAccum ext ≤ c → αStar.totalRisk = oxygenValueFn m T z ext c →
          μStar * (αStar.doseAccum ext - c) = 0 ∧
          IsMinOn (fun α : RelaxedPathControl m T z => α.totalRisk + μStar * α.doseAccum ext)
            Set.univ αStar) := by
  obtain ⟨α₀, hα₀⟩ := hSlater
  let c₀ : ℝ := α₀.doseAccum ext
  have hc₀_mem : c₀ ∈ oxygenFeasibleDoses m T z ext := ⟨α₀, le_rfl⟩
  have hc_mem : c ∈ oxygenFeasibleDoses m T z ext := ⟨α₀, hα₀.le⟩
  have hconv := convexOn_oxygenValueFn ext hT hz_meas hz_range hpsi
  have hanti := antitoneOn_oxygenValueFn ext hT hz_range
  let B : Set ℝ := {s : ℝ | ∃ c' ∈ oxygenFeasibleDoses m T z ext,
    c' < c ∧ (oxygenValueFn m T z ext c' - oxygenValueFn m T z ext c) / (c - c') = s}
  have hB_ne : B.Nonempty := ⟨_, c₀, hc₀_mem, hα₀, rfl⟩
  have h0_lb : (0 : ℝ) ∈ lowerBounds B := fun _ ⟨c', hc', hlt, h⟩ =>
    h ▸ div_nonneg (sub_nonneg.mpr (hanti hc' hc_mem hlt.le)) (sub_pos.mpr hlt).le
  let μStar : ℝ := sInf B
  have hμ_nn : 0 ≤ μStar := le_csInf hB_ne h0_lb
  have hμ_le_left : ∀ c' ∈ oxygenFeasibleDoses m T z ext, c' < c →
      μStar ≤ (oxygenValueFn m T z ext c' - oxygenValueFn m T z ext c) / (c - c') :=
    fun c' hc' hlt => csInf_le ⟨0, h0_lb⟩ ⟨c', hc', hlt, rfl⟩
  have hright_le_μ : ∀ c'' ∈ oxygenFeasibleDoses m T z ext, c < c'' →
      (oxygenValueFn m T z ext c - oxygenValueFn m T z ext c'') / (c'' - c) ≤ μStar := by
    rintro c'' hc'' hlt; refine le_csInf hB_ne ?_; rintro _ ⟨c', hc', hlt', rfl⟩
    have hslope := hconv.slope_mono_adjacent hc' hc'' hlt' hlt
    rw [show (oxygenValueFn m T z ext c - oxygenValueFn m T z ext c') / (c - c') =
        -((oxygenValueFn m T z ext c' - oxygenValueFn m T z ext c) / (c - c')) by ring,
      show (oxygenValueFn m T z ext c'' - oxygenValueFn m T z ext c) / (c'' - c) =
        -((oxygenValueFn m T z ext c - oxygenValueFn m T z ext c'') / (c'' - c)) by ring] at hslope
    linarith
  have hsubgrad_ineq : ∀ c' ∈ oxygenFeasibleDoses m T z ext,
      oxygenValueFn m T z ext c + (c' - c) * (-μStar) ≤ oxygenValueFn m T z ext c' := by
    intro c' hc'; rcases lt_trichotomy c' c with hlt | rfl | hgt
    · have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp (hμ_le_left c' hc' hlt); linarith
    · simp
    · have hmul := (div_le_iff₀ (sub_pos.mpr hgt)).mp (hright_le_μ c' hc' hgt); linarith
  have hsub : -μStar ∈
      TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (oxygenValueExt m T z ext) c := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨by rw [oxygenValueExt_of_mem hc_mem]; exact EReal.coe_ne_bot _,
      by rw [oxygenValueExt_of_mem hc_mem]; exact EReal.coe_ne_top _, fun c' => ?_⟩
    by_cases hc' : c' ∈ oxygenFeasibleDoses m T z ext
    · rw [oxygenValueExt_of_mem hc_mem, oxygenValueExt_of_mem hc', ← EReal.coe_add,
        EReal.coe_le_coe_iff, LinearMap.mul_apply']; exact hsubgrad_ineq c' hc'
    · rw [oxygenValueExt_of_notMem hc']; exact le_top
  have hLB : ∀ α : RelaxedPathControl m T z,
      oxygenValueFn m T z ext c + μStar * c ≤ α.totalRisk + μStar * α.doseAccum ext := fun α => by
    linarith [hsubgrad_ineq (α.doseAccum ext) ⟨α, le_rfl⟩,
      oxygenValueFn_le_totalRisk ext hT hz_range α]
  obtain ⟨αW, hαW_dose, hαW_risk⟩ := oxygenValueFn_attained ext hT hz_meas hz_range hc_mem
  have hL_eq : oxygenLagrangianInf m T z ext μStar = oxygenValueFn m T z ext c + μStar * c := by
    rw [oxygenLagrangianInf_def]
    have hbdd : BddBelow {v : ℝ | ∃ α : RelaxedPathControl m T z,
        α.totalRisk + μStar * α.doseAccum ext = v} :=
      ⟨oxygenValueFn m T z ext c + μStar * c, fun _ ⟨α, hα⟩ => hα ▸ hLB α⟩
    exact le_antisymm (le_trans (csInf_le hbdd ⟨αW, rfl⟩)
      (by nlinarith [hαW_dose, hαW_risk, hμ_nn]))
      (le_csInf ⟨_, αW, rfl⟩ fun _ ⟨α, hα⟩ => hα ▸ hLB α)
  refine ⟨⟨αW, hαW_dose, hαW_risk⟩, μStar, hμ_nn, by linarith, hsub, fun r' hd =>
    hasDerivAt_oxygenValueFn_eq_of_mem_subdifferential hc₀_mem hα₀ hsub hd,
    fun αStar hd hr => ?_⟩
  have hcomp : μStar * (αStar.doseAccum ext - c) = 0 := by
    nlinarith [hLB αStar, hd, hμ_nn, show αStar.totalRisk = oxygenValueFn m T z ext c from hr]
  refine ⟨hcomp, fun α _ => ?_⟩
  change αStar.totalRisk + μStar * αStar.doseAccum ext ≤ α.totalRisk + μStar * α.doseAccum ext
  rw [hr, show μStar * αStar.doseAccum ext = μStar * c by linear_combination hcomp]; exact hLB α

end Duality

/-! ## Priced Gas Envelope: Shared Core and Differentiable Case -/

section PricedEnvelope

private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {P v g : E} (hf : HasFDerivAt f (innerSL ℝ g) P) :
    HasDerivAt (fun h : ℝ => f (P + h • v)) ⟪g, v⟫_ℝ 0 := by
  have hline : HasDerivAt (fun h : ℝ => P + h • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add P
  have hf0 : HasFDerivAt f (innerSL ℝ g) (P + (0 : ℝ) • v) := by simpa using hf
  simpa only [Function.comp_def, innerSL_apply_apply] using hf0.comp_hasDerivAt (0 : ℝ) hline

private lemma tendsto_one_div_add_one_nhdsGT_zero :
    Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
    (tendsto_const_nhds (x := (1 : ℝ))))).congr fun _ => by simp,
    Eventually.of_forall fun _ => Set.mem_Ioi.mpr (by positivity)⟩

private lemma pricedEnvelope_of_variational_ineq {G : Type*} {m : DecompressionModel G} [Fintype G]
    (ext : OxygenDoseExt G m) {T : ℝ} {z : ℝ → ℝ} (hT : 0 ≤ T)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax)
    {μStar : ℝ} (αStar : RelaxedPathControl m T z)
    {gr : ℝ → EuclideanSpace ℝ (Fin m.n)} {gpsi : EuclideanSpace ℝ (Fin m.n)}
    (hgr_int : IntervalIntegrable gr volume 0 T)
    (hgr_nonneg : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ i, 0 ≤ gr t i)
    (hgpsi_nonneg : ∀ i, 0 ≤ gpsi i)
    (hvar : ∀ β : RelaxedPathControl m T z,
      0 ≤ (∫ t in (0 : ℝ)..T, ⟪gr t, β.tissueState t - αStar.tissueState t⟫_ℝ) +
        ⟪gpsi, β.tissueState T - αStar.tissueState T⟫_ℝ +
        μStar * (β.doseAccum ext - αStar.doseAccum ext)) :
    (∀ i, ∀ t ∈ Set.Icc 0 T,
      0 ≤ oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T t) ∧
    (∀ t ∈ Set.Icc 0 T, 0 ≤ oxygenAdjointFactor m z gr gpsi T t) ∧
    (∀ i, ∀ᵐ t, t ∈ Set.uIcc 0 T →
      HasDerivAt (oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T)
        (m.rateConst i * oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T t -
          gr t i) t) ∧
    (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ g, 0 < αStar.alpha t g →
      m.IsFeasibleGas (z t) g ∧ ∀ g', m.IsFeasibleGas (z t) g' →
        oxygenAdjointFactor m z gr gpsi T t * m.inertFrac g + μStar * ext.doseRate g (z t) ≤
          oxygenAdjointFactor m z gr gpsi T t * m.inertFrac g' +
            μStar * ext.doseRate g' (z t)) := by
  classical
  have hgr_i (i : Fin m.n) : IntervalIntegrable (fun t => gr t i) volume 0 T :=
    intervalIntegrable_iff.mpr ((EuclideanSpace.proj (𝕜 := ℝ) i :
      EuclideanSpace ℝ (Fin m.n) →L[ℝ] ℝ).integrable_comp hgr_int.def')
  let A : ℝ → ℝ := oxygenAdjointFactor m z gr gpsi T
  have hham_int : ∀ β : RelaxedPathControl m T z, IntervalIntegrable (fun t =>
        ∑ g : G, (β.alpha t g - αStar.alpha t g) *
          (A t * m.inertFrac g + μStar * ext.doseRate g (z t))) volume 0 T ∧
      0 ≤ ∫ t in (0 : ℝ)..T, ∑ g : G, (β.alpha t g - αStar.alpha t g) *
        (A t * m.inertFrac g + μStar * ext.doseRate g (z t)) := by
    intro β
    have h0 := hvar β
    rw [variational_adjoint_identity hT hz_meas hz_range hgr_int gpsi β αStar,
      β.doseAccum_sub_eq αStar ext hT hz_meas hz_range,
      ← intervalIntegral.integral_const_mul μStar] at h0
    have hA_on := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
      (intervalIntegrable_oxygenAdjointFactor m hT hz_meas hz_range hgr_int gpsi)
    have h1 : IntervalIntegrable (fun t =>
        (∑ g : G, (β.alpha t g - αStar.alpha t g) * m.inertFrac g) * A t) volume 0 T := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hA_on.bdd_mul (c := 2)
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun g _ =>
          ((β.halpha_meas g).sub (αStar.halpha_meas g)).aestronglyMeasurable.mul
            aestronglyMeasurable_const) ?_)
      filter_upwards [β.halpha_nonneg, β.halpha_sum, αStar.halpha_nonneg,
        αStar.halpha_sum] with t hβnn hβs hαnn hαs
      rw [Real.norm_eq_abs]
      have hsum_le : ∑ g : G, |(β.alpha t g - αStar.alpha t g) * m.inertFrac g| ≤
          ∑ g : G, (β.alpha t g + αStar.alpha t g) := Finset.sum_le_sum fun g _ => by
        rw [abs_mul, abs_of_nonneg (m.inertFrac_nonneg g)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (m.inertFrac_le_one g)).trans
          ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hβnn g), abs_of_nonneg (hαnn g)]))
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (hsum_le.trans_eq (by rw [Finset.sum_add_distrib, hβs, hαs]; norm_num))
    have h2 : IntervalIntegrable (fun t => μStar *
        ∑ g : G, (β.alpha t g - αStar.alpha t g) * ext.doseRate g (z t)) volume 0 T := by
      rw [show (fun t => μStar * ∑ g : G, (β.alpha t g - αStar.alpha t g) * ext.doseRate g (z t)) =
          fun t => μStar * (β.doseRate ext t - αStar.doseRate ext t) from funext fun t => by
        simp only [RelaxedPathControl.doseRate_def, ← Finset.sum_sub_distrib, sub_mul]]
      exact ((β.doseRate_intervalIntegrable ext hT hz_meas hz_range).sub
        (αStar.doseRate_intervalIntegrable ext hT hz_meas hz_range)).const_mul μStar
    have hcomb : ∀ t, (∑ g : G, (β.alpha t g - αStar.alpha t g) * m.inertFrac g) * A t +
        μStar * ∑ g : G, (β.alpha t g - αStar.alpha t g) * ext.doseRate g (z t) =
        ∑ g : G, (β.alpha t g - αStar.alpha t g) *
          (A t * m.inertFrac g + μStar * ext.doseRate g (z t)) := fun t => by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => by ring
    refine ⟨(h1.add h2).congr fun t _ => hcomb t, ?_⟩
    rw [show (fun t => A t * ∑ g : G, (β.alpha t g - αStar.alpha t g) * m.inertFrac g) =
        fun t => (∑ g : G, (β.alpha t g - αStar.alpha t g) * m.inertFrac g) * A t from
      funext fun _ => mul_comm _ _, ← intervalIntegral.integral_add h1 h2] at h0
    exact h0.trans_eq (intervalIntegral.integral_congr fun t _ => hcomb t)
  obtain ⟨z', hz'_meas, hz'_range, hz'_ae⟩ := ae_measurable_depth_eq hz_meas hz_range
  let pSum : ℝ → ℝ := fun t => ∑ i : Fin m.n, m.rateConst i *
    oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T t
  have hpSum_meas : Measurable (fun t => if t ∈ Set.Icc 0 T then pSum t else 0) :=
    (continuousOn_finsetSum Finset.univ fun i _ => continuousOn_const.mul
      (Set.uIcc_of_le hT ▸ continuousOn_oxygenCostate (hgr_i i))).measurable_piecewise
      continuousOn_const measurableSet_Icc
  let H' : ℝ → G → ℝ := fun t g =>
    (oxygenQ m z' t * (if t ∈ Set.Icc 0 T then pSum t else 0)) * m.inertFrac g +
      μStar * ext.doseRate g (z' t)
  have hH'_meas : ∀ g : G, Measurable (fun t => H' t g) := fun g => by
    have hQ : Measurable (oxygenQ m z') := funext (oxygenQ_def m z') ▸
      ((measurable_const.add (hz'_meas.const_mul _)).sub_const _)
    have hchi : Measurable (fun p => ext.chi (max 0 p)) := Monotone.measurable fun _ _ h =>
      ext.hchi_mono (le_max_left 0 _) (le_max_left 0 _) (max_le_max le_rfl h)
    have hpp : Measurable (fun t => m.ppO2 g (z' t)) := by
      have heq : (fun t => m.ppO2 g (z' t)) = fun t => m.fO2 g * (m.pSurf + m.gamma * z' t - m.w) :=
        funext fun t => by rw [ppO2_val, ambientPressure_val]
      rw [heq]; exact ((measurable_const.add (hz'_meas.const_mul _)).sub_const _).const_mul _
    have hd : Measurable (fun t => ext.doseRate g (z' t)) := by
      have heq : (fun t => ext.doseRate g (z' t)) =
          fun t => ext.chi (max 0 (m.ppO2 g (z' t))) := funext fun t => by
        rw [doseRate_val, max_eq_right (ppO2_val m g (z' t) ▸ mul_nonneg (m.hfO2_nonneg g)
          (m.ambientPressure_sub_w_pos (hz'_range t).1).le)]
      exact heq ▸ hchi.comp hpp
    exact ((hQ.mul hpSum_meas).mul_const _).add (hd.const_mul _)
  obtain ⟨gStar, hgStar_meas, hgStar_prop⟩ :=
    @exists_measurable_gas_argmin G _ ⊤ m T z' hz'_meas (fun t _ => hz'_range t) H' hH'_meas
  have hgStar_feas : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), m.IsFeasibleGas (z t) (gStar t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hz'_ae] with t ht hzt
    rw [hzt]; exact (hgStar_prop t ht).1
  let βStar : RelaxedPathControl m T z :=
    RelaxedPathControl.ofPureSelector gStar (fun g' => @hgStar_meas {g'} trivial) hgStar_feas
  have hβ_sum : ∀ t, ∑ g : G, βStar.alpha t g * H' t g = H' t (gStar t) := fun t => by
    have hα : ∀ g, βStar.alpha t g = if gStar t = g then 1 else 0 :=
      RelaxedPathControl.ofPureSelector_alpha gStar _ hgStar_feas t
    rw [Finset.sum_eq_single (gStar t)]
    · simp [hα]
    · intro g _ hg; simp [hα, hg.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA_eq_of : ∀ {t}, t ∈ Set.Icc 0 T → z t = z' t →
      A t = oxygenQ m z' t * (if t ∈ Set.Icc 0 T then pSum t else 0) := fun {t} ht hzt => by
    simp only [A, oxygenAdjointFactor_def, oxygenQ_def, hzt, ht, ↓reduceIte, pSum]
  have hI_le_zero : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      ∑ g : G, (βStar.alpha t g - αStar.alpha t g) *
        (A t * m.inertFrac g + μStar * ext.doseRate g (z t)) ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hz'_ae, αStar.halpha_nonneg,
      αStar.halpha_sum, αStar.halpha_supp] with t ht hzt hnn hsum hsupp
    have hH_eq : ∀ g, A t * m.inertFrac g + μStar * ext.doseRate g (z t) = H' t g := fun g => by
      simp only [H', hA_eq_of ht hzt, hzt]
    have hα_ge : H' t (gStar t) ≤ ∑ g : G, αStar.alpha t g * H' t g :=
      calc H' t (gStar t) = ∑ g : G, αStar.alpha t g * H' t (gStar t) := by
            rw [← Finset.sum_mul, hsum, one_mul]
        _ ≤ ∑ g : G, αStar.alpha t g * H' t g := Finset.sum_le_sum fun g _ => by
            by_cases hfg : m.IsFeasibleGas (z t) g
            · rw [hzt] at hfg; exact mul_le_mul_of_nonneg_left ((hgStar_prop t ht).2 g hfg) (hnn g)
            · simp [hsupp g hfg]
    simp_rw [hH_eq, sub_mul, Finset.sum_sub_distrib, hβ_sum t]; linarith
  let fDiff : ℝ → ℝ := fun t => ∑ g : G, (βStar.alpha t g - αStar.alpha t g) *
    (A t * m.inertFrac g + μStar * ext.doseRate g (z t))
  have hI_eq_zero : fDiff =ᵐ[volume.restrict (Set.Icc 0 T)] 0 := by
    have hneg_nn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 T)] (-fDiff) :=
      hI_le_zero.mono fun _ ht => neg_nonneg.mpr ht
    have hpos_int : 0 ≤ ∫ t, fDiff t ∂volume.restrict (Set.Icc 0 T) := by
      have h := (hham_int βStar).2
      rwa [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
    have hneg_int : ∫ t, (-fDiff) t ∂volume.restrict (Set.Icc 0 T) = 0 :=
      le_antisymm (by simp only [Pi.neg_apply, integral_neg]; linarith)
        (integral_nonneg_of_ae hneg_nn)
    exact ((integral_eq_zero_iff_of_nonneg_ae hneg_nn
      ((intervalIntegrable_iff_integrableOn_Icc_of_le
        hT).mp (hham_int βStar).1).neg).mp hneg_int).mono fun _ h => neg_eq_zero.mp h
  refine ⟨fun i t ht => oxygenCostate_nonneg ht.2 (hgpsi_nonneg i) ((ae_mono
      (Measure.restrict_mono (Set.Icc_subset_Icc_left ht.1) le_rfl))
      (hgr_nonneg.mono fun _ h => h i)),
    fun t ht => oxygenAdjointFactor_nonneg m ht (hz_range t ht).1 hgr_nonneg hgpsi_nonneg,
    fun i => ae_hasDerivAt_oxygenCostate (hgr_i i), ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hz'_ae, αStar.halpha_nonneg,
    αStar.halpha_sum, αStar.halpha_supp, hI_eq_zero] with t ht hzt hnn hsum hsupp hf0
  have hH_eq : ∀ g, A t * m.inertFrac g + μStar * ext.doseRate g (z t) = H' t g := fun g => by
    simp only [H', hA_eq_of ht hzt, hzt]
  have hdiff_zero : ∑ g : G, αStar.alpha t g * (H' t g - H' t (gStar t)) = 0 := by
    have hf0' : fDiff t = 0 := hf0
    simp only [fDiff, hH_eq, sub_mul, Finset.sum_sub_distrib, hβ_sum t] at hf0'
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]; linarith
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => by
    by_cases hfg : m.IsFeasibleGas (z t) g
    · rw [hzt] at hfg; exact mul_nonneg (hnn g) (sub_nonneg.mpr ((hgStar_prop t ht).2 g hfg))
    · simp [hsupp g hfg]).mp hdiff_zero
  intro g hpos
  have hfg : m.IsFeasibleGas (z t) g := by by_contra hnot; linarith [hsupp g hnot]
  refine ⟨hfg, fun g' hg' => ?_⟩
  rcases mul_eq_zero.mp (hterm_zero g (Finset.mem_univ g)) with h0 | hdiff0
  · linarith
  · rw [hH_eq g, hH_eq g', sub_eq_zero.mp hdiff0]
    rw [hzt] at hg'; exact (hgStar_prop t ht).2 g' hg'

private lemma nonneg_of_hasFDerivAt_coordMono {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {P g : EuclideanSpace ℝ (Fin n)} (hf : HasFDerivAt f (innerSL ℝ g) P)
    (hmono : ∀ i : Fin n, ∀ h : ℝ, 0 < h → f P ≤ f (P + h • EuclideanSpace.single i (1 : ℝ))) :
    ∀ i : Fin n, 0 ≤ g i := by
  classical
  intro i
  have hd : HasDerivAt (fun h : ℝ => f (P + h • EuclideanSpace.single i (1 : ℝ))) (g i) 0 := by
    simpa [EuclideanSpace.inner_single_right] using
      hasDerivAt_line (v := EuclideanSpace.single i (1 : ℝ)) hf
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0,
      0 ≤ h⁻¹ • (f (P + (0 + h) • EuclideanSpace.single i (1 : ℝ)) -
        f (P + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using
      mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr (hmono i h hh))
  exact ge_of_tendsto hd.tendsto_slope_zero_right hev

private lemma intervalIntegrable_of_ae_hasFDerivAt_runningPenalty {G : Type*}
    {m : DecompressionModel G} [Fintype G] {T : ℝ} {z : ℝ → ℝ} (hT : 0 ≤ T)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax)
    (αStar : RelaxedPathControl m T z) {gr : ℝ → EuclideanSpace ℝ (Fin m.n)}
    (hgr_deriv : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      HasFDerivAt (m.runningPenalty (z t)) (innerSL ℝ (gr t)) (αStar.tissueState t)) :
    IntervalIntegrable gr volume 0 T := by
  classical
  let μ := volume.restrict (Set.Icc 0 T)
  have hr_meas (P : ℝ → EuclideanSpace ℝ (Fin m.n)) (hP : ContinuousOn P (Set.Icc 0 T)) :
      AEStronglyMeasurable (fun t => m.runningPenalty (z t) (P t)) μ :=
    aestronglyMeasurable_runningPenalty_along hz_meas hz_range fun j =>
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousOn.comp hP
        fun _ _ => Set.mem_univ _).aemeasurable measurableSet_Icc
  have hcoord_meas : ∀ i : Fin m.n, AEStronglyMeasurable (fun t => gr t i) μ := fun i => by
    let dq : ℕ → ℝ → ℝ := fun k t => ((k : ℝ) + 1) *
      (m.runningPenalty (z t) (αStar.tissueState t +
        (1 / ((k : ℝ) + 1)) • EuclideanSpace.single i (1 : ℝ)) -
        m.runningPenalty (z t) (αStar.tissueState t))
    have hdq_meas : ∀ k, AEStronglyMeasurable (dq k) μ := fun k =>
      ((hr_meas _ ((αStar.tissueState_continuousOn hT hz_meas hz_range).add continuousOn_const)).sub
        (hr_meas _ (αStar.tissueState_continuousOn hT hz_meas hz_range))).const_mul _
    refine aestronglyMeasurable_of_tendsto_ae atTop hdq_meas ?_
    filter_upwards [hgr_deriv] with t ht
    have hd : HasDerivAt (fun h : ℝ =>
        m.runningPenalty (z t) (αStar.tissueState t + h • EuclideanSpace.single i (1 : ℝ)))
        (gr t i) 0 := by
      simpa [EuclideanSpace.inner_single_right] using
        hasDerivAt_line (v := EuclideanSpace.single i (1 : ℝ)) ht
    exact (hd.tendsto_slope_zero_right.comp tendsto_one_div_add_one_nhdsGT_zero).congr fun k => by
      simp [dq, smul_eq_mul]
  have hgr_meas : AEStronglyMeasurable gr μ := by
    refine ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i =>
      (hcoord_meas i).stronglyMeasurable_mk.measurable)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_all_iff.mpr fun i => (hcoord_meas i).ae_eq_mk] with t ht
    ext i; exact (ht i).symm
  obtain ⟨K, hK⟩ := lipschitzOnWith_runningPenalty_ball (m := m) (0 : EuclideanSpace ℝ (Fin m.n))
    (add_nonneg (tissueStateBound_nonneg m) zero_le_one)
  have hgr_bdd : ∀ᵐ t ∂μ, ‖gr t‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hgr_deriv] with t ht hderiv
    have hP_mem := αStar.norm_tissueState_le hT hz_meas hz_range ht
    rw [Metric.mem_closedBall, dist_zero_right] at hP_mem
    have hinner_le : ∀ v : EuclideanSpace ℝ (Fin m.n), ‖v‖ = 1 → ⟪gr t, v⟫_ℝ ≤ K := fun v hv => by
      refine le_of_tendsto (hasDerivAt_line hderiv).tendsto_slope_zero_right ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h ⟨hh0, hh1⟩
      have hlip := (hK (z t) (hz_range t ht)).dist_le_mul (αStar.tissueState t + h • v)
        (by rw [Metric.mem_closedBall, dist_zero_right]
            have hadd := norm_add_le (αStar.tissueState t) (h • v)
            rw [norm_smul, Real.norm_of_nonneg hh0.le, hv, mul_one] at hadd; linarith)
        (αStar.tissueState t) (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hh0.le, hv, mul_one] at hlip
      simpa only [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div] using
        (div_le_iff₀ hh0).mpr ((le_abs_self _).trans hlip)
    by_cases h0 : gr t = 0
    · simp [h0]
    · have h1 := hinner_le ((‖gr t‖⁻¹) • gr t) (norm_smul_inv_norm h0)
      rwa [inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
        mul_div_cancel_right₀ _ (norm_pos_iff.mpr h0).ne'] at h1
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    ((integrableOn_const (C := (K : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hgr_meas hgr_bdd)

/-- Adjoint ODE (`eq:oxygen-adjoint`), costate positivity (`eq:oxygen-costate-positive`), and
priced gas envelope (`eq:oxygen-priced-envelope`) under differentiability along an optimal
Lagrangian control (`thm:oxygen-shadow`, holding for any real multiplier `μStar`). -/
theorem oxygenShadow_pricedEnvelope_of_differentiable {G : Type*} {m : DecompressionModel G}
    [Fintype G] (ext : OxygenDoseExt G m) {T : ℝ} {z : ℝ → ℝ} (hT : 0 ≤ T)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) {μStar : ℝ}
    {αStar : RelaxedPathControl m T z}
    (hmin : IsMinOn (fun α : RelaxedPathControl m T z => α.totalRisk + μStar * α.doseAccum ext)
      Set.univ αStar)
    {gr : ℝ → EuclideanSpace ℝ (Fin m.n)} {gpsi : EuclideanSpace ℝ (Fin m.n)}
    (hgr_deriv : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      HasFDerivAt (m.runningPenalty (z t)) (innerSL ℝ (gr t)) (αStar.tissueState t))
    (hgpsi_deriv : HasFDerivAt m.psi (innerSL ℝ gpsi) (αStar.tissueState T)) :
    IntervalIntegrable gr volume 0 T ∧
    (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ i, 0 ≤ gr t i) ∧
    (∀ i, 0 ≤ gpsi i) ∧
    (∀ i, ∀ t ∈ Set.Icc 0 T,
      0 ≤ oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T t) ∧
    (∀ t ∈ Set.Icc 0 T, 0 ≤ oxygenAdjointFactor m z gr gpsi T t) ∧
    (∀ i, ∀ᵐ t, t ∈ Set.uIcc 0 T →
      HasDerivAt (oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T)
        (m.rateConst i * oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T t -
          gr t i) t) ∧
    (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ g, 0 < αStar.alpha t g →
      m.IsFeasibleGas (z t) g ∧ ∀ g', m.IsFeasibleGas (z t) g' →
        oxygenAdjointFactor m z gr gpsi T t * m.inertFrac g + μStar * ext.doseRate g (z t) ≤
          oxygenAdjointFactor m z gr gpsi T t * m.inertFrac g' +
            μStar * ext.doseRate g' (z t)) := by
  have hgr_int := intervalIntegrable_of_ae_hasFDerivAt_runningPenalty hT hz_meas hz_range αStar
    hgr_deriv
  have hgr_nn : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ i, 0 ≤ gr t i := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hgr_deriv] with t ht hd i
    exact nonneg_of_hasFDerivAt_coordMono hd (fun j h hh => m.runningPenalty_mono_pressure
      (hz_range t ht).1 fun k => by obtain rfl | hkj := eq_or_ne k j <;> simp [*]; linarith) i
  have hgpsi_nn : ∀ i, 0 ≤ gpsi i := nonneg_of_hasFDerivAt_coordMono hgpsi_deriv fun j h hh =>
    m.hpsi_mono _ _ (αStar.tissueState_mem_nonnegOrthant hz_range (Set.right_mem_Icc.mpr hT))
      fun k => by obtain rfl | hkj := eq_or_ne k j <;> simp [*]; linarith
  obtain ⟨K_r, hK_r⟩ := lipschitzOnWith_runningPenalty_ball (m := m)
    (0 : EuclideanSpace ℝ (Fin m.n)) (tissueStateBound_nonneg m)
  have hvar : ∀ β : RelaxedPathControl m T z,
      0 ≤ (∫ t in (0 : ℝ)..T, ⟪gr t, β.tissueState t - αStar.tissueState t⟫_ℝ) +
        ⟪gpsi, β.tissueState T - αStar.tissueState T⟫_ℝ +
        μStar * (β.doseAccum ext - αStar.doseAccum ext) := by
    intro β
    let eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have heps_pos : ∀ k, 0 < eps k := fun k => by dsimp [eps]; positivity
    have heps_le : ∀ k, eps k ≤ 1 := fun k => div_le_one_of_le₀ (by linarith) (by positivity)
    let γ : ℕ → RelaxedPathControl m T z := fun k =>
      αStar.convexCombo β (sub_nonneg.mpr (heps_le k)) (heps_pos k).le (sub_add_cancel 1 (eps k))
    have hq_nn : ∀ k, 0 ≤
        (∫ t in (0 : ℝ)..T, (m.runningPenalty (z t) ((γ k).tissueState t) -
          m.runningPenalty (z t) (αStar.tissueState t)) / eps k) +
        (m.psi ((γ k).tissueState T) - m.psi (αStar.tissueState T)) / eps k +
        μStar * (β.doseAccum ext - αStar.doseAccum ext) := fun k => by
      have hdose : (γ k).doseAccum ext =
          (1 - eps k) * αStar.doseAccum ext + eps k * β.doseAccum ext :=
        αStar.doseAccum_convexCombo β ext hT hz_meas hz_range
          (sub_nonneg.mpr (heps_le k)) (heps_pos k).le (sub_add_cancel 1 (eps k))
      have hrisk_div : ((γ k).totalRisk - αStar.totalRisk) / eps k =
          (∫ t in (0 : ℝ)..T, (m.runningPenalty (z t) ((γ k).tissueState t) -
            m.runningPenalty (z t) (αStar.tissueState t)) / eps k) +
          (m.psi ((γ k).tissueState T) - m.psi (αStar.tissueState T)) / eps k := by
        rw [RelaxedPathControl.totalRisk_def, RelaxedPathControl.totalRisk_def, add_sub_add_comm,
          ← intervalIntegral.integral_sub
            ((γ k).runningPenalty_intervalIntegrable hT hz_meas hz_range)
            (αStar.runningPenalty_intervalIntegrable hT hz_meas hz_range),
          add_div, intervalIntegral.integral_div]
      have hstep : ((γ k).totalRisk + μStar * (γ k).doseAccum ext -
            (αStar.totalRisk + μStar * αStar.doseAccum ext)) / eps k =
          ((γ k).totalRisk - αStar.totalRisk) / eps k +
            μStar * (β.doseAccum ext - αStar.doseAccum ext) := by
        rw [hdose]; field_simp [(heps_pos k).ne']; ring
      linarith [div_nonneg (sub_nonneg.mpr (hmin (Set.mem_univ (γ k)))) (heps_pos k).le]
    have hγ_eq : ∀ k, ∀ t ∈ Set.Icc 0 T, (γ k).tissueState t =
        αStar.tissueState t + eps k • (β.tissueState t - αStar.tissueState t) := fun k t ht => by
      rw [αStar.tissueState_convexCombo β hT hz_meas hz_range _ _ _ ht, sub_smul, one_smul,
        smul_sub]; abel
    have hterm_tend : Tendsto (fun k =>
        (m.psi ((γ k).tissueState T) - m.psi (αStar.tissueState T)) / eps k)
        atTop (𝓝 ⟪gpsi, β.tissueState T - αStar.tissueState T⟫_ℝ) :=
      ((hasDerivAt_line hgpsi_deriv).tendsto_slope_zero_right.comp
        tendsto_one_div_add_one_nhdsGT_zero).congr fun k => by
          simp [hγ_eq k T (Set.right_mem_Icc.mpr hT), eps, smul_eq_mul, inv_mul_eq_div]
    have hrun_tend : Tendsto (fun k => ∫ t in (0 : ℝ)..T,
        (m.runningPenalty (z t) ((γ k).tissueState t) -
          m.runningPenalty (z t) (αStar.tissueState t)) / eps k)
        atTop (𝓝 (∫ t in (0 : ℝ)..T, ⟪gr t, β.tissueState t - αStar.tissueState t⟫_ℝ)) := by
      simp_rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine tendsto_integral_of_dominated_convergence
        (fun _ => (K_r : ℝ) * (2 * tissueStateBound m))
        (fun k => ((((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
          ((γ k).runningPenalty_intervalIntegrable hT hz_meas hz_range)).sub
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
              (αStar.runningPenalty_intervalIntegrable hT hz_meas hz_range))).div_const
                (eps k)).aestronglyMeasurable)
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) (fun k => ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have h1 := (γ k).norm_tissueState_le hT hz_meas hz_range ht
        have h2 := αStar.norm_tissueState_le hT hz_meas hz_range ht
        have h3 := β.norm_tissueState_le hT hz_meas hz_range ht
        have hlip := (hK_r (z t) (hz_range t ht)).dist_le_mul _ h1 _ h2
        rw [Real.dist_eq, dist_eq_norm, hγ_eq k t ht, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (heps_pos k).le] at hlip
        rw [Metric.mem_closedBall, dist_zero_right] at h2 h3
        have hnorm_diff : ‖β.tissueState t - αStar.tissueState t‖ ≤ 2 * tissueStateBound m := by
          linarith [norm_sub_le (β.tissueState t) (αStar.tissueState t)]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (heps_pos k), div_le_iff₀ (heps_pos k),
          hγ_eq k t ht]
        exact (hlip.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_diff
          (heps_pos k).le) K_r.coe_nonneg)).trans_eq (by ring)
      · filter_upwards [ae_restrict_mem measurableSet_Icc, hgr_deriv] with t ht hd_t
        exact ((hasDerivAt_line hd_t).tendsto_slope_zero_right.comp
          tendsto_one_div_add_one_nhdsGT_zero).congr fun k => by
            simp [hγ_eq k t ht, eps, smul_eq_mul, inv_mul_eq_div]
    exact ge_of_tendsto ((hrun_tend.add hterm_tend).add tendsto_const_nhds)
      (Eventually.of_forall hq_nn)
  exact ⟨hgr_int, hgr_nn, hgpsi_nn, pricedEnvelope_of_variational_ineq ext hT hz_meas hz_range
    αStar hgr_int hgr_nn hgpsi_nn hvar⟩

end PricedEnvelope

/-! ## Nonsmooth Clarke Subgradient Selection (`thm:oxygen-shadow`) -/

section NonsmoothClarke

private noncomputable def convexLipExt {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) (R : ℝ)
    (K : ℝ≥0) (P : E) : ℝ :=
  sInf {v : ℝ | ∃ Q ∈ Metric.closedBall (0 : E) R, f Q + (K : ℝ) * ‖P - Q‖ = v}

private lemma convexLipExt_bddBelow {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} {R : ℝ}
    (K : ℝ≥0) (hf_nn : ∀ Q ∈ Metric.closedBall (0 : E) R, 0 ≤ f Q) (P : E) :
    BddBelow {v : ℝ | ∃ Q ∈ Metric.closedBall (0 : E) R, f Q + (K : ℝ) * ‖P - Q‖ = v} :=
  ⟨0, fun _ ⟨Q, hQ, h⟩ => h ▸ add_nonneg (hf_nn Q hQ) (mul_nonneg K.coe_nonneg (norm_nonneg _))⟩

private lemma convexLipExt_nonneg {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} {R : ℝ}
    (K : ℝ≥0) (hR : 0 ≤ R) (hf_nn : ∀ Q ∈ Metric.closedBall (0 : E) R, 0 ≤ f Q) (P : E) :
    0 ≤ convexLipExt f R K P :=
  le_csInf ⟨_, 0, Metric.mem_closedBall_self hR, rfl⟩ fun _ ⟨Q, hQ, h⟩ =>
    h ▸ add_nonneg (hf_nn Q hQ) (mul_nonneg K.coe_nonneg (norm_nonneg _))

private lemma convexLipExt_le_add {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} {R : ℝ}
    (K : ℝ≥0) (hR : 0 ≤ R) (hf_nn : ∀ Q ∈ Metric.closedBall (0 : E) R, 0 ≤ f Q) (P : E) :
    convexLipExt f R K P ≤ f 0 + (K : ℝ) * ‖P‖ :=
  (csInf_le (convexLipExt_bddBelow K hf_nn P)
    ⟨0, Metric.mem_closedBall_self hR, rfl⟩).trans_eq (by simp)

private lemma convexLipExt_eq_self {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} {R : ℝ}
    {K : ℝ≥0} (hf_nn : ∀ Q ∈ Metric.closedBall (0 : E) R, 0 ≤ f Q)
    (hf_lip : LipschitzOnWith K f (Metric.closedBall (0 : E) R))
    {P : E} (hP : P ∈ Metric.closedBall (0 : E) R) :
    convexLipExt f R K P = f P := by
  refine le_antisymm ?_ (le_csInf ⟨_, P, hP, rfl⟩ fun _ ⟨Q, hQ, h⟩ => ?_)
  · exact (csInf_le (convexLipExt_bddBelow K hf_nn P) ⟨P, hP, rfl⟩).trans_eq (by simp)
  · rw [← h]; have hl := hf_lip.dist_le_mul P hP Q hQ
    rw [Real.dist_eq, dist_eq_norm] at hl; linarith [(le_abs_self _).trans hl]

private lemma lipschitzWith_convexLipExt {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} {R : ℝ}
    (K : ℝ≥0) (hR : 0 ≤ R) (hf_nn : ∀ Q ∈ Metric.closedBall (0 : E) R, 0 ≤ f Q) :
    LipschitzWith K (convexLipExt f R K) := by
  refine LipschitzWith.of_dist_le_mul fun P₁ P₂ => ?_
  have hle : ∀ A B : E, convexLipExt f R K A - convexLipExt f R K B ≤ (K : ℝ) * ‖A - B‖ := by
    intro A B
    have hbd : convexLipExt f R K A - (K : ℝ) * ‖A - B‖ ≤ convexLipExt f R K B := by
      refine le_csInf ⟨_, 0, Metric.mem_closedBall_self hR, rfl⟩ fun _ ⟨Q, hQ, h⟩ => ?_
      have h1 : convexLipExt f R K A ≤ f Q + (K : ℝ) * ‖A - Q‖ :=
        csInf_le (convexLipExt_bddBelow K hf_nn A) ⟨Q, hQ, rfl⟩
      have hKtri := mul_le_mul_of_nonneg_left (show ‖A - Q‖ ≤ ‖B - Q‖ + ‖A - B‖ by
        simpa [sub_add_sub_cancel, add_comm] using norm_add_le (A - B) (B - Q)) K.coe_nonneg
      rw [mul_add] at hKtri; rw [← h]; linarith
    linarith
  have h21 := hle P₂ P₁; rw [norm_sub_rev] at h21
  rw [Real.dist_eq, dist_eq_norm]; exact abs_le.mpr ⟨by linarith, hle P₁ P₂⟩

private lemma convexOn_convexLipExt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {R : ℝ} {K : ℝ≥0} (hR : 0 ≤ R)
    (hf_nn : ∀ Q ∈ Metric.closedBall (0 : E) R, 0 ≤ f Q)
    (hf_conv : ConvexOn ℝ (Metric.closedBall (0 : E) R) f) :
    ConvexOn ℝ Set.univ (convexLipExt f R K) := by
  refine ⟨convex_univ, fun P₁ _ P₂ _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨Q₁, hQ₁, rfl⟩, hlt₁⟩ := exists_lt_of_csInf_lt (s := {v : ℝ |
    ∃ Q ∈ Metric.closedBall (0 : E) R, f Q + (K : ℝ) * ‖P₁ - Q‖ = v})
    ⟨_, 0, Metric.mem_closedBall_self hR, rfl⟩ (lt_add_of_pos_right (convexLipExt f R K P₁) hε)
  obtain ⟨_, ⟨Q₂, hQ₂, rfl⟩, hlt₂⟩ := exists_lt_of_csInf_lt (s := {v : ℝ |
    ∃ Q ∈ Metric.closedBall (0 : E) R, f Q + (K : ℝ) * ‖P₂ - Q‖ = v})
    ⟨_, 0, Metric.mem_closedBall_self hR, rfl⟩ (lt_add_of_pos_right (convexLipExt f R K P₂) hε)
  let Q : E := a • Q₁ + b • Q₂
  have hQ : Q ∈ Metric.closedBall (0 : E) R := (convex_closedBall (0 : E) R) hQ₁ hQ₂ ha hb hab
  have hinf : convexLipExt f R K (a • P₁ + b • P₂) ≤ f Q + (K : ℝ) * ‖(a • P₁ + b • P₂) - Q‖ :=
    csInf_le (convexLipExt_bddBelow K hf_nn (a • P₁ + b • P₂)) ⟨Q, hQ, rfl⟩
  have hfc : f Q ≤ a * f Q₁ + b * f Q₂ := by simpa [Q] using hf_conv.2 hQ₁ hQ₂ ha hb hab
  have hnorm : ‖(a • P₁ + b • P₂) - Q‖ ≤ a * ‖P₁ - Q₁‖ + b * ‖P₂ - Q₂‖ := by
    rw [show (a • P₁ + b • P₂) - Q = a • (P₁ - Q₁) + b • (P₂ - Q₂) by
      dsimp [Q]; rw [smul_sub, smul_sub]; abel]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  calc convexLipExt f R K (a • P₁ + b • P₂)
      ≤ f Q + (K : ℝ) * ‖(a • P₁ + b • P₂) - Q‖ := hinf
    _ ≤ (a * f Q₁ + b * f Q₂) + (K : ℝ) * (a * ‖P₁ - Q₁‖ + b * ‖P₂ - Q₂‖) :=
        add_le_add hfc (mul_le_mul_of_nonneg_left hnorm K.coe_nonneg)
    _ = a * (f Q₁ + (K : ℝ) * ‖P₁ - Q₁‖) + b * (f Q₂ + (K : ℝ) * ‖P₂ - Q₂‖) := by ring
    _ ≤ a * (convexLipExt f R K P₁ + ε) + b * (convexLipExt f R K P₂ + ε) :=
        add_le_add (mul_le_mul_of_nonneg_left hlt₁.le ha) (mul_le_mul_of_nonneg_left hlt₂.le hb)
    _ = a * convexLipExt f R K P₁ + b * convexLipExt f R K P₂ + ε := by linear_combination ε * hab

private lemma clarkeGradSubdiff_congr_eventuallyEq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f g : H → ℝ} {x : H} (hfg : f =ᶠ[𝓝 x] g) :
    VariationalAnalysis.clarkeGradSubdiff f x = VariationalAnalysis.clarkeGradSubdiff g x := by
  have hdir : ∀ v : H,
      VariationalAnalysis.clarkeDirDeriv f x v = VariationalAnalysis.clarkeDirDeriv g x v := by
    intro v
    rw [VariationalAnalysis.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def]
    refine Filter.limsup_congr ?_
    have h1 : Tendsto (fun p : H × ℝ => p.1) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) :=
      tendsto_fst.mono_left (prod_mono le_rfl nhdsWithin_le_nhds)
    have h2 : Tendsto (fun p : H × ℝ => p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have hc : Tendsto (fun p : H × ℝ => p.1 + p.2 • v) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
        convert (continuous_fst.add (continuous_snd.smul continuous_const)).tendsto (x, (0 : ℝ))
          using 1
        simp
      rw [nhds_prod_eq] at hc
      exact hc.mono_left (prod_mono le_rfl nhdsWithin_le_nhds)
    filter_upwards [h1.eventually hfg, h2.eventually hfg] with p hp1 hp2
    rw [hp1, hp2]
  ext u
  simp only [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le, hdir]

private lemma nonneg_of_mem_clarkeGradSubdiff_of_convexOn_mono {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {P g : EuclideanSpace ℝ (Fin n)}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : ContinuousAt f P)
    (hf_mono : ∀ Q₁ Q₂ : EuclideanSpace ℝ (Fin n), (∀ i, Q₁ i ≤ Q₂ i) → f Q₁ ≤ f Q₂)
    (hg : g ∈ VariationalAnalysis.clarkeGradSubdiff f P) : ∀ i : Fin n, 0 ≤ g i := by
  classical
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf_conv hf_cont] at hg
  intro i
  let y := P - EuclideanSpace.single i (1 : ℝ)
  have hy_le : ∀ j, y j ≤ P j := fun j => by obtain rfl | hji := eq_or_ne j i <;> simp [y, *]
  have hineq := hg y; have hf_le := hf_mono y P hy_le
  have hinner : ⟪g, y - P⟫_ℝ = -g i := by
    rw [show y - P = -EuclideanSpace.single i (1 : ℝ) by dsimp [y]; abel]
    simp only [inner_neg_right, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  rw [hinner] at hineq; linarith

private lemma convexOn_psi_clampNonneg {G : Type*} (m : DecompressionModel G)
    (hpsi : ConvexOn ℝ (ODE.nonnegOrthant (Fin m.n)) m.psi) :
    ConvexOn ℝ Set.univ (fun P : EuclideanSpace ℝ (Fin m.n) => m.psi (clampNonneg P)) := by
  refine ⟨convex_univ, fun P _ Q _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hle : ∀ i, clampNonneg (a • P + b • Q) i ≤ (a • clampNonneg P + b • clampNonneg Q) i := by
    intro i; simp only [clampNonneg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact max_le (add_nonneg (mul_nonneg ha (le_max_left 0 _)) (mul_nonneg hb (le_max_left 0 _)))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right 0 _) hb))
  exact (m.hpsi_mono _ _ (clampNonneg_mem _) hle).trans
    (hpsi.2 (clampNonneg_mem P) (clampNonneg_mem Q) ha hb hab)

private lemma exists_ratVec_near {n : ℕ} (P : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Fin n → ℚ, ‖WithLp.toLp 2 (fun i => (q i : ℝ)) - P‖ < δ := by
  let rStep : ℝ := δ / ((n : ℝ) + 1)
  have hq : ∀ i : Fin n, ∃ q : ℚ, |(q : ℝ) - P i| < rStep := fun i =>
    let ⟨q, h1, h2⟩ := exists_rat_btwn (show P i - rStep < P i + rStep by
      have : 0 < rStep := div_pos hδ (by positivity); linarith)
    ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hq
  refine ⟨q, ?_⟩
  have hsum : ‖WithLp.toLp 2 (fun i => (q i : ℝ)) - P‖ ≤ ∑ i : Fin n, |(q i : ℝ) - P i| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      EuclideanSpace.real_norm_sq_eq]
    simpa only [PiLp.sub_apply, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (f := fun i => |(q i : ℝ) - P i|) fun _ _ => abs_nonneg _
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum; exact hsum.trans_lt hδ
  · calc ‖WithLp.toLp 2 (fun i => (q i : ℝ)) - P‖ ≤ ∑ i : Fin n, |(q i : ℝ) - P i| := hsum
      _ < ∑ _i : Fin n, rStep := Finset.sum_lt_sum (fun i _ => (hq i).le)
          ⟨⟨0, hn⟩, Finset.mem_univ _, hq ⟨0, hn⟩⟩
      _ = (n : ℝ) * rStep := by simp [Finset.sum_const]
      _ < δ := by dsimp [rStep]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith

private lemma exists_ratVec_near_ball {n : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {Q : EuclideanSpace ℝ (Fin n)} (hQ : Q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Fin n → ℚ, WithLp.toLp 2 (fun i => (q i : ℝ)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∧
      ‖WithLp.toLp 2 (fun i => (q i : ℝ)) - Q‖ < δ := by
  let η : ℝ := min (δ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hs_pos : 0 < 1 - η / R := by
    have : η / R < 1 := (div_lt_one (by linarith)).mpr (by linarith [min_le_right (δ / 2) (1 / 2)])
    linarith
  let Q' := (1 - η / R) • Q
  rw [Metric.mem_closedBall, dist_zero_right] at hQ
  have hQ'_norm : ‖Q'‖ ≤ R - η := by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    calc (1 - η / R) * ‖Q‖ ≤ (1 - η / R) * R := mul_le_mul_of_nonneg_left hQ hs_pos.le
      _ = R - η := by field_simp [show R ≠ 0 by linarith]
  have hQ'_diff : ‖Q' - Q‖ ≤ η := by
    rw [show Q' - Q = (-(η / R)) • Q by dsimp [Q']; rw [sub_smul, one_smul, sub_sub_cancel_left,
      neg_smul], norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hη_pos.le (by linarith))]
    calc (η / R) * ‖Q‖ ≤ (η / R) * R :=
          mul_le_mul_of_nonneg_left hQ (div_nonneg hη_pos.le (by linarith))
      _ = η := by field_simp [show R ≠ 0 by linarith]
  obtain ⟨q, hq⟩ := exists_ratVec_near Q' hη_pos
  refine ⟨q, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hle := norm_add_le (WithLp.toLp 2 (fun i => (q i : ℝ)) - Q') Q'
    rw [sub_add_cancel] at hle; linarith
  · have hle := norm_add_le (WithLp.toLp 2 (fun i => (q i : ℝ)) - Q') (Q' - Q)
    rw [sub_add_sub_cancel] at hle; linarith [min_le_left (δ / 2) (1 / 2)]

private lemma aestronglyMeasurable_convexLipExt_runningPenalty {G : Type*}
    {m : DecompressionModel G} {T : ℝ} {z : ℝ → ℝ}
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax)
    {R : ℝ} (hR : 1 ≤ R) {K_r : ℝ≥0}
    (hK_r : ∀ zVal ∈ Set.Icc 0 m.zMax, LipschitzOnWith K_r (m.runningPenalty zVal)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m.n)) R))
    {Q : ℝ → EuclideanSpace ℝ (Fin m.n)}
    (hQ_meas : AEStronglyMeasurable Q (volume.restrict (Set.Icc 0 T))) :
    AEStronglyMeasurable
      (fun t => convexLipExt (m.runningPenalty (z t)) R K_r (Q t))
      (volume.restrict (Set.Icc 0 T)) := by
  classical
  let qDom := {q : Fin m.n → ℚ |
    WithLp.toLp 2 (fun i => (q i : ℝ)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m.n)) R}
  have h0_eq : (WithLp.toLp 2 fun i : Fin m.n => ((0 : Fin m.n → ℚ) i : ℝ)) = 0 := by ext i; simp
  have hqDom_ne : Nonempty qDom :=
    ⟨⟨0, by rw [Set.mem_ofPred_eq, h0_eq]; exact Metric.mem_closedBall_self (by linarith)⟩⟩
  have hsurj : ∃ f : ℕ → qDom, Function.Surjective f := exists_surjective_nat qDom
  let qSeq : ℕ → EuclideanSpace ℝ (Fin m.n) := fun k => WithLp.toLp 2 fun i => (hsurj.choose k).1 i
  have hqSeq_mem : ∀ k, qSeq k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m.n)) R := fun k =>
    (hsurj.choose k).2
  obtain ⟨z', hz'_meas, hz'_range, hz'_ae⟩ := ae_measurable_depth_eq hz_meas hz_range
  let Q' : ℝ → EuclideanSpace ℝ (Fin m.n) := hQ_meas.mk Q
  let f_k : ℕ → ℝ → ℝ := fun k t => m.runningPenalty (z' t) (qSeq k) + (K_r : ℝ) * ‖Q' t - qSeq k‖
  have hf_k_meas : ∀ k, Measurable (f_k k) := fun k => by
    have hr_cont : Continuous (fun zVal : ℝ => m.runningPenalty (max 0 zVal) (qSeq k)) :=
      m.runningPenalty_continuousOn.comp_continuous ((continuous_const.max continuous_id).prodMk
        continuous_const) fun x => ⟨le_max_left 0 x, Set.mem_univ _⟩
    have hr_m : Measurable (fun t => m.runningPenalty (z' t) (qSeq k)) := by
      rw [show (fun t => m.runningPenalty (z' t) (qSeq k)) =
          (fun zVal => m.runningPenalty (max 0 zVal) (qSeq k)) ∘ z' from funext fun t => by
        dsimp [Function.comp_def]; rw [max_eq_right (hz'_range t).1]]
      exact hr_cont.measurable.comp hz'_meas
    exact hr_m.add (((hQ_meas.stronglyMeasurable_mk.measurable.sub_const _).norm).const_mul _)
  let F_N : ℕ → ℝ → ℝ := Nat.rec (f_k 0) (fun N prev t => min (prev t) (f_k (N + 1) t))
  have hF_N_meas : ∀ N, Measurable (F_N N) := fun N => by
    induction N with | zero => exact hf_k_meas 0 | succ N ih => exact ih.min (hf_k_meas (N + 1))
  have hF_N_le : ∀ N k, k ≤ N → ∀ t, F_N N t ≤ f_k k t := fun N => by
    induction N with
    | zero => intro k hk t; obtain rfl := Nat.le_zero.mp hk; exact le_rfl
    | succ N ih =>
      intro k hk t; rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact (min_le_left _ _).trans (ih k (Nat.lt_succ_iff.mp hlt) t)
      · exact min_le_right _ _
  have hF_N_mem : ∀ N t, ∃ k ≤ N, F_N N t = f_k k t := fun N t => by
    induction N with
    | zero => exact ⟨0, le_rfl, rfl⟩
    | succ N ih =>
      rcases le_total (F_N N t) (f_k (N + 1) t) with hle | hle
      · obtain ⟨k, hk, hkeq⟩ := ih; exact ⟨k, Nat.le_succ_of_le hk, (min_eq_left hle).trans hkeq⟩
      · exact ⟨N + 1, le_rfl, min_eq_right hle⟩
  have hlim : ∀ t, Tendsto (fun N => F_N N t) atTop
      (𝓝 (convexLipExt (m.runningPenalty (z' t)) R K_r (Q' t))) := fun t => by
    have hfk_bdd : BddBelow {v : ℝ | ∃ k : ℕ, f_k k t = v} :=
      ⟨0, fun _ ⟨j, hj⟩ => hj ▸ add_nonneg (m.runningPenalty_nonneg _ _)
        (mul_nonneg K_r.coe_nonneg (norm_nonneg _))⟩
    have hinf_eq : convexLipExt (m.runningPenalty (z' t)) R K_r (Q' t) =
        sInf {v : ℝ | ∃ k : ℕ, f_k k t = v} := by
      refine le_antisymm (le_csInf ⟨_, 0, rfl⟩ fun _ ⟨k, hk⟩ => hk ▸ csInf_le
        (convexLipExt_bddBelow K_r (fun _ _ => m.runningPenalty_nonneg _ _) (Q' t))
        ⟨qSeq k, hqSeq_mem k, rfl⟩)
        (le_csInf ⟨_, 0, Metric.mem_closedBall_self (by linarith), rfl⟩ fun _ ⟨P₀, hP₀, h⟩ => ?_)
      rw [← h]; refine le_of_forall_pos_le_add fun ε hε => ?_
      let δ : ℝ := ε / (2 * ((K_r : ℝ) + 1))
      obtain ⟨q, hq_ball, hq_dist⟩ := exists_ratVec_near_ball hR hP₀ (show 0 < δ by positivity)
      obtain ⟨k, hk⟩ := hsurj.choose_spec ⟨q, hq_ball⟩
      have hq_eq : qSeq k = WithLp.toLp 2 (fun i => (q i : ℝ)) := by dsimp [qSeq]; rw [hk]
      have h1 : sInf {v : ℝ | ∃ k : ℕ, f_k k t = v} ≤ f_k k t := csInf_le hfk_bdd ⟨k, rfl⟩
      have hlipP := (hK_r (z' t) (hz'_range t)).dist_le_mul (qSeq k) (hqSeq_mem k) P₀ hP₀
      rw [Real.dist_eq, dist_eq_norm, hq_eq] at hlipP
      have hnorm_diff : ‖Q' t - WithLp.toLp 2 (fun i => (q i : ℝ))‖ ≤
          ‖Q' t - P₀‖ + ‖WithLp.toLp 2 (fun i => (q i : ℝ)) - P₀‖ := by
        have hadd := norm_add_le (Q' t - P₀) (P₀ - WithLp.toLp 2 (fun i => (q i : ℝ)))
        rwa [sub_add_sub_cancel, norm_sub_rev P₀ _] at hadd
      have hKd := mul_le_mul_of_nonneg_left hq_dist.le K_r.coe_nonneg
      have hA : m.runningPenalty (z' t) (qSeq k) ≤
          m.runningPenalty (z' t) P₀ + (K_r : ℝ) * δ := by
        rw [hq_eq]; linarith [(le_abs_self _).trans hlipP]
      have hB : (K_r : ℝ) * ‖Q' t - qSeq k‖ ≤ (K_r : ℝ) * ‖Q' t - P₀‖ + (K_r : ℝ) * δ := by
        rw [hq_eq]; have hKm := mul_le_mul_of_nonneg_left hnorm_diff K_r.coe_nonneg
        rw [mul_add] at hKm; linarith
      have h2K : 2 * (K_r : ℝ) * δ ≤ ε := by
        dsimp [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [K_r.coe_nonneg]
      dsimp [f_k] at h1; linarith
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨k₀, rfl⟩, hk₀⟩ := exists_lt_of_csInf_lt (s := {v : ℝ | ∃ k : ℕ, f_k k t = v})
      ⟨_, 0, rfl⟩ (lt_add_of_pos_right _ hε)
    refine ⟨k₀, fun N hN => ?_⟩; rw [Real.dist_eq, hinf_eq]
    obtain ⟨j, _, hj⟩ := hF_N_mem N t
    rw [abs_of_nonneg (sub_nonneg.mpr (hj ▸ csInf_le hfk_bdd ⟨j, rfl⟩))]
    linarith [hF_N_le N k₀ hN t]
  refine (measurable_of_tendsto_metrizable hF_N_meas
    (tendsto_pi_nhds.mpr hlim)).aestronglyMeasurable.congr ?_
  filter_upwards [hz'_ae, hQ_meas.ae_eq_mk] with t hzt hQt
  rw [hzt, hQt]

/-- Nonsmooth Clarke subgradient adjoint system and priced gas envelope along any Lagrangian
minimizer (`thm:oxygen-shadow` final sentence, holding for any real multiplier `μStar`). -/
theorem oxygenShadow_pricedEnvelope_nonsmooth {G : Type*} {m : DecompressionModel G} [Fintype G]
    (ext : OxygenDoseExt G m) {T : ℝ} {z : ℝ → ℝ} (hT : 0 ≤ T)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax)
    (hpsi : ConvexOn ℝ (ODE.nonnegOrthant (Fin m.n)) m.psi) {μStar : ℝ}
    {αStar : RelaxedPathControl m T z}
    (hmin : IsMinOn (fun α : RelaxedPathControl m T z => α.totalRisk + μStar * α.doseAccum ext)
      Set.univ αStar) :
    ∃ (gr : ℝ → EuclideanSpace ℝ (Fin m.n)) (gpsi : EuclideanSpace ℝ (Fin m.n)),
      Measurable gr ∧ IntervalIntegrable gr volume 0 T ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        gr t ∈ VariationalAnalysis.clarkeGradSubdiff (m.runningPenalty (z t))
          (αStar.tissueState t) ∧ ∀ i, 0 ≤ gr t i) ∧
      gpsi ∈ VariationalAnalysis.clarkeGradSubdiff (fun P => m.psi (clampNonneg P))
        (αStar.tissueState T) ∧
      (∀ i, 0 ≤ gpsi i) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T,
        0 ≤ oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T t) ∧
      (∀ t ∈ Set.Icc 0 T, 0 ≤ oxygenAdjointFactor m z gr gpsi T t) ∧
      (∀ i, ∀ᵐ t, t ∈ Set.uIcc 0 T →
        HasDerivAt (oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T)
          (m.rateConst i * oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T t -
            gr t i) t) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ g, 0 < αStar.alpha t g →
        m.IsFeasibleGas (z t) g ∧ ∀ g', m.IsFeasibleGas (z t) g' →
          oxygenAdjointFactor m z gr gpsi T t * m.inertFrac g + μStar * ext.doseRate g (z t) ≤
            oxygenAdjointFactor m z gr gpsi T t * m.inertFrac g' +
              μStar * ext.doseRate g' (z t)) := by
  classical
  let μ := volume.restrict (Set.Icc 0 T)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let R : ℝ := tissueStateBound m + 1
  have hR1 : 1 ≤ R := by linarith [tissueStateBound_nonneg m]
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨K_r, hK_r⟩ := lipschitzOnWith_runningPenalty_ball (m := m)
    (0 : EuclideanSpace ℝ (Fin m.n)) hR0
  obtain ⟨K_psi, hK_psi⟩ :=
    (locallyLipschitz_psi_clampNonneg m).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m.n)) R)
  let rExt : ℝ → EuclideanSpace ℝ (Fin m.n) → ℝ :=
    fun zVal P => convexLipExt (m.runningPenalty zVal) R K_r P
  let psiExt : EuclideanSpace ℝ (Fin m.n) → ℝ :=
    convexLipExt (fun P => m.psi (clampNonneg P)) R K_psi
  have hpsi_cn_nn : ∀ Q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m.n)) R,
      0 ≤ m.psi (clampNonneg Q) := fun Q _ => m.hpsi_nonneg _ (clampNonneg_mem Q)
  have hpsiExt_conv : ConvexOn ℝ Set.univ psiExt := convexOn_convexLipExt hR0 hpsi_cn_nn
    ((convexOn_psi_clampNonneg m hpsi).subset (Set.subset_univ _) (convex_closedBall _ _))
  have hpsiExt_lip : LipschitzWith K_psi psiExt := lipschitzWith_convexLipExt K_psi hR0 hpsi_cn_nn
  obtain ⟨R_pen, _, hR_pen⟩ := exists_runningPenalty_uniform_bound m
  have hrExt_int : ∀ Q : MeasureTheory.Lp (EuclideanSpace ℝ (Fin m.n)) 2 μ,
      Integrable (fun t => rExt (z t) (Q t)) μ := fun Q => by
    refine ((integrable_const R_pen).add
      (((Lp.memLp Q).integrable one_le_two).norm.const_mul (K_r : ℝ))).mono'
      (aestronglyMeasurable_convexLipExt_runningPenalty hz_meas hz_range hR1 hK_r
        (Lp.aestronglyMeasurable Q)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hnn := convexLipExt_nonneg (f := m.runningPenalty (z t)) K_r hR0
      (fun _ _ => m.runningPenalty_nonneg _ _) (Q t)
    have hle := convexLipExt_le_add (f := m.runningPenalty (z t)) K_r hR0
      (fun _ _ => m.runningPenalty_nonneg _ _) (Q t)
    have h0_bd := hR_pen (z t) (hz_range t ht) 0
      (Metric.mem_closedBall_self (tissueStateBound_nonneg m))
    rw [Real.norm_of_nonneg hnn]; dsimp only [Pi.add_apply]; linarith
  let L2Space := MeasureTheory.Lp (EuclideanSpace ℝ (Fin m.n)) 2 μ
  let TailSpace := WithLp 2 (EuclideanSpace ℝ (Fin m.n) × ℝ)
  let H := WithLp 2 (L2Space × TailSpace)
  let F : H → ℝ := fun x => (∫ t, rExt (z t) (x.fst t) ∂μ) + psiExt x.snd.fst + μStar * x.snd.snd
  have hF_conv : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hae_eq : (fun t => rExt (z t) ((a • x.fst + b • y.fst) t)) =ᵐ[μ]
        fun t => rExt (z t) (a • (x.fst t) + b • (y.fst t)) := by
      filter_upwards [Lp.coeFn_add (a • x.fst) (b • y.fst), Lp.coeFn_smul a x.fst,
        Lp.coeFn_smul b y.fst] with t hadd hs1 hs2
      simp only [Pi.add_apply, Pi.smul_apply] at hadd hs1 hs2; rw [hadd, hs1, hs2]
    have hrun_le : (∫ t, rExt (z t) ((a • x.fst + b • y.fst) t) ∂μ) ≤
        a * (∫ t, rExt (z t) (x.fst t) ∂μ) + b * (∫ t, rExt (z t) (y.fst t) ∂μ) := by
      rw [integral_congr_ae hae_eq]
      calc ∫ t, rExt (z t) (a • (x.fst t) + b • (y.fst t)) ∂μ
          ≤ ∫ t, (a * rExt (z t) (x.fst t) + b * rExt (z t) (y.fst t)) ∂μ :=
            integral_mono_ae ((hrExt_int (a • x.fst + b • y.fst)).congr hae_eq)
              (((hrExt_int x.fst).const_mul a).add ((hrExt_int y.fst).const_mul b))
              ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
                (convexOn_convexLipExt (f := m.runningPenalty (z t)) hR0
                  (fun _ _ => m.runningPenalty_nonneg _ _) ((convexOn_runningPenalty m
                    (hz_range t ht).1).subset (Set.subset_univ _) (convex_closedBall _ _))).2
                  (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
        _ = a * (∫ t, rExt (z t) (x.fst t) ∂μ) + b * (∫ t, rExt (z t) (y.fst t) ∂μ) := by
            rw [integral_add ((hrExt_int x.fst).const_mul a) ((hrExt_int y.fst).const_mul b),
              integral_const_mul, integral_const_mul]
    have hpsi_le := hpsiExt_conv.2 (Set.mem_univ x.snd.fst) (Set.mem_univ y.snd.fst) ha hb hab
    simp only [smul_eq_mul] at hpsi_le; dsimp [F]
    change (∫ t, rExt (z t) ((a • x.fst + b • y.fst) t) ∂μ) +
        psiExt (a • x.snd.fst + b • y.snd.fst) + μStar * (a * x.snd.snd + b * y.snd.snd) ≤ _
    linarith
  have hF_cont : Continuous F := by
    let oneL2 : MeasureTheory.Lp ℝ 2 μ :=
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ)
    have h1_lip : LipschitzWith (K_r * ‖oneL2‖₊)
        (fun P : L2Space => ∫ t, rExt (z t) (P t) ∂μ) := by
      refine LipschitzWith.of_dist_le_mul fun P Q => ?_
      rw [Real.dist_eq, ← integral_sub (hrExt_int P) (hrExt_int Q)]
      let nPQ : MeasureTheory.Lp ℝ 2 μ := (Lp.memLp (P - Q)).norm.toLp (fun t => ‖(P - Q) t‖)
      have hnPQ_ae : (nPQ : ℝ → ℝ) =ᵐ[μ] fun t => ‖(P - Q) t‖ := MemLp.coeFn_toLp _
      have hnPQ_norm : ‖nPQ‖ = ‖P - Q‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        exact integral_congr_ae (hnPQ_ae.mono fun t ht => by simp [ht])
      have hcs : ∫ t, ‖(P - Q) t‖ ∂μ ≤ ‖oneL2‖ * ‖P - Q‖ := by
        have hinner : ⟪oneL2, nPQ⟫_ℝ = ∫ t, ‖(P - Q) t‖ ∂μ := by
          rw [L2.inner_indicatorConstLp_eq_setIntegral_inner, setIntegral_univ]
          exact integral_congr_ae (hnPQ_ae.mono fun t ht => by simp [ht])
        rw [← hinner, ← hnPQ_norm]
        exact (le_abs_self _).trans (abs_real_inner_le_norm oneL2 nPQ)
      calc |∫ t, (rExt (z t) (P t) - rExt (z t) (Q t)) ∂μ|
          ≤ ∫ t, |rExt (z t) (P t) - rExt (z t) (Q t)| ∂μ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun t => rExt (z t) (P t) - rExt (z t) (Q t))
        _ ≤ ∫ t, (K_r : ℝ) * ‖(P - Q) t‖ ∂μ := by
            refine integral_mono_ae ((hrExt_int P).sub (hrExt_int Q)).abs
              (((Lp.memLp (P - Q)).integrable one_le_two).norm.const_mul (K_r : ℝ)) ?_
            filter_upwards [Lp.coeFn_sub P Q] with t ht
            have h1 := (lipschitzWith_convexLipExt (f := m.runningPenalty (z t)) K_r hR0
              (fun _ _ => m.runningPenalty_nonneg _ _)).dist_le_mul (P t) (Q t)
            rwa [Real.dist_eq, dist_eq_norm, ← Pi.sub_apply, ← ht] at h1
        _ = (K_r : ℝ) * ∫ t, ‖(P - Q) t‖ ∂μ := integral_const_mul _ _
        _ ≤ (K_r : ℝ) * (‖oneL2‖ * ‖P - Q‖) := mul_le_mul_of_nonneg_left hcs K_r.coe_nonneg
        _ = ↑(K_r * ‖oneL2‖₊) * dist P Q := by rw [NNReal.coe_mul, coe_nnNorm, dist_eq_norm]; ring
    have hc_ofH := WithLp.prod_continuous_ofLp 2 L2Space TailSpace
    have hc_ofT := WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin m.n)) ℝ
    exact ((h1_lip.continuous.comp (continuous_fst.comp hc_ofH)).add
      (hpsiExt_lip.continuous.comp ((continuous_fst.comp hc_ofT).comp
        (continuous_snd.comp hc_ofH)))).add
      (continuous_const.mul ((continuous_snd.comp hc_ofT).comp (continuous_snd.comp hc_ofH)))
  let toL2 : RelaxedPathControl m T z → L2Space := fun α =>
    (MemLp.of_bound
      ((α.tissueState_continuousOn hT hz_meas hz_range).aestronglyMeasurable measurableSet_Icc)
      (tissueStateBound m) ((ae_restrict_mem measurableSet_Icc).mono fun t ht => by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          α.norm_tissueState_le hT hz_meas hz_range ht)).toLp α.tissueState
  have htoL2_ae : ∀ α : RelaxedPathControl m T z, (toL2 α : ℝ → EuclideanSpace ℝ (Fin m.n)) =ᵐ[μ]
      α.tissueState := fun α => MemLp.coeFn_toLp _
  let Φ : RelaxedPathControl m T z → H := fun α =>
    WithLp.toLp 2 (toL2 α, WithLp.toLp 2 (α.tissueState T, α.doseAccum ext))
  have hΦ_conv : ∀ α β : RelaxedPathControl m T z, ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hab : a + b = 1), Φ (α.convexCombo β ha hb hab) = a • Φ α + b • Φ β := by
    intro α β a b ha hb hab
    have hfst : toL2 (α.convexCombo β ha hb hab) = a • toL2 α + b • toL2 β := by
      apply Lp.ext
      filter_upwards [htoL2_ae (α.convexCombo β ha hb hab), Lp.coeFn_add (a • toL2 α) (b • toL2 β),
        Lp.coeFn_smul a (toL2 α), Lp.coeFn_smul b (toL2 β), htoL2_ae α, htoL2_ae β,
        ae_restrict_mem measurableSet_Icc] with t hγ hadd hs1 hs2 hα hβ ht
      rw [hγ, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, hα, hβ]
      exact α.tissueState_convexCombo β hT hz_meas hz_range ha hb hab ht
    exact (WithLp.equiv 2 (L2Space × TailSpace)).injective (Prod.ext hfst
      ((WithLp.equiv 2 (EuclideanSpace ℝ (Fin m.n) × ℝ)).injective (Prod.ext
        (α.tissueState_convexCombo β hT hz_meas hz_range ha hb hab (Set.right_mem_Icc.mpr hT))
        (α.doseAccum_convexCombo β ext hT hz_meas hz_range ha hb hab))))
  have hΦ_eq_F : ∀ α : RelaxedPathControl m T z,
      F (Φ α) = α.totalRisk + μStar * α.doseAccum ext := fun α => by
    have hrun : ∫ t, rExt (z t) ((toL2 α) t) ∂μ =
        ∫ t in (0 : ℝ)..T, m.runningPenalty (z t) (α.tissueState t) := by
      rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, htoL2_ae α] with t ht hlt
      rw [hlt]; exact convexLipExt_eq_self (fun _ _ => m.runningPenalty_nonneg _ _)
        (hK_r (z t) (hz_range t ht)) (Metric.closedBall_subset_closedBall (by linarith)
          (α.norm_tissueState_le hT hz_meas hz_range ht))
    have hterm : psiExt (α.tissueState T) = m.psi (α.tissueState T) := by
      have heq := convexLipExt_eq_self hpsi_cn_nn hK_psi (Metric.closedBall_subset_closedBall
        (by linarith) (α.norm_tissueState_le hT hz_meas hz_range (Set.right_mem_Icc.mpr hT)))
      rwa [clampNonneg_eq_self
        (α.tissueState_mem_nonnegOrthant hz_range (Set.right_mem_Icc.mpr hT))] at heq
    dsimp [F, Φ]; rw [hrun, hterm, RelaxedPathControl.totalRisk_def]
  let S : Set H := Set.range Φ
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ a b ha hb hab
    exact ⟨α.convexCombo β ha hb hab, hΦ_conv α β ha hb hab⟩
  have hmin_F : IsMinOn F S (Φ αStar) := by
    rintro _ ⟨α, rfl⟩; change F (Φ αStar) ≤ F (Φ α)
    rw [hΦ_eq_F αStar, hΦ_eq_F α]; exact hmin (Set.mem_univ α)
  obtain ⟨gH, hgH_sub, hgH_norm⟩ :=
    (VariationalAnalysis.isMinOn_iff_exists_neg_mem_convexNormalCone hS_conv hF_conv
      hF_cont.continuousAt ⟨αStar, rfl⟩).mp hmin_F
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hF_conv
    hF_cont.continuousAt] at hgH_sub
  let g_L2 : L2Space := gH.fst
  let gpsi : EuclideanSpace ℝ (Fin m.n) := gH.snd.fst
  let gr : ℝ → EuclideanSpace ℝ (Fin m.n) := (Lp.aestronglyMeasurable g_L2).mk g_L2
  have hgr_meas : Measurable gr := (Lp.aestronglyMeasurable g_L2).stronglyMeasurable_mk.measurable
  have hgr_ae : gr =ᵐ[μ] g_L2 := (Lp.aestronglyMeasurable g_L2).ae_eq_mk.symm
  have hgr_int : IntervalIntegrable gr volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (((Lp.memLp g_L2).integrable one_le_two).congr hgr_ae.symm)
  have hΦ_fst : (Φ αStar).fst = toL2 αStar := rfl
  have hgpsi_mem : gpsi ∈ VariationalAnalysis.clarkeGradSubdiff
      (fun P => m.psi (clampNonneg P)) (αStar.tissueState T) := by
    have hsub_ext : gpsi ∈ VariationalAnalysis.clarkeGradSubdiff psiExt (αStar.tissueState T) := by
      rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hpsiExt_conv
        hpsiExt_lip.continuous.continuousAt]
      intro P
      let y : H := WithLp.toLp 2 ((Φ αStar).fst, WithLp.toLp 2 (P, (Φ αStar).snd.snd))
      have hy := hgH_sub y
      have hinner : ⟪gH, y - Φ αStar⟫_ℝ = ⟪gpsi, P - αStar.tissueState T⟫_ℝ := by
        rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
        change ⟪g_L2, (y - Φ αStar).fst⟫_ℝ +
            (⟪gpsi, (y - Φ αStar).snd.fst⟫_ℝ + ⟪gH.snd.snd, (y - Φ αStar).snd.snd⟫_ℝ) = _
        rw [show (y - Φ αStar).fst = 0 from sub_self _,
          show (y - Φ αStar).snd.snd = 0 from sub_self _,
          inner_zero_right, inner_zero_right, zero_add, add_zero]; rfl
      dsimp [F] at hy
      rw [hinner, show y.fst = (Φ αStar).fst from rfl, show y.snd.fst = P from rfl,
        show y.snd.snd = (Φ αStar).snd.snd from rfl,
        show (Φ αStar).snd.fst = αStar.tissueState T from rfl] at hy; linarith
    have hev : psiExt =ᶠ[𝓝 (αStar.tissueState T)] (fun P => m.psi (clampNonneg P)) := by
      have h1 := αStar.norm_tissueState_le hT hz_meas hz_range (Set.right_mem_Icc.mpr hT)
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      filter_upwards [Metric.isOpen_ball.mem_nhds (show αStar.tissueState T ∈ Metric.ball 0 R by
        rw [Metric.mem_ball, dist_zero_right]; linarith)] with P hP
      exact convexLipExt_eq_self hpsi_cn_nn hK_psi (Metric.ball_subset_closedBall hP)
    rwa [← clarkeGradSubdiff_congr_eventuallyEq hev]
  have hgpsi_nn : ∀ i, 0 ≤ gpsi i :=
    nonneg_of_mem_clarkeGradSubdiff_of_convexOn_mono (convexOn_psi_clampNonneg m hpsi)
      (locallyLipschitz_psi_clampNonneg m).continuous.continuousAt
      (fun _ _ hPQ => m.hpsi_mono _ _ (clampNonneg_mem _) fun i => clampNonneg_mono hPQ i)
      hgpsi_mem
  have hshift_ae : ∀ (s : Set ℝ) (hs : MeasurableSet s) (v : EuclideanSpace ℝ (Fin m.n)),
      (fun t => rExt (z t) ((toL2 αStar + indicatorConstLp 2 hs (measure_ne_top μ s) v) t) -
          rExt (z t) ((toL2 αStar) t)) =ᵐ[μ]
        s.indicator fun t =>
          rExt (z t) (αStar.tissueState t + v) - rExt (z t) (αStar.tissueState t) := by
    intro s hs v
    filter_upwards [Lp.coeFn_add (toL2 αStar) (indicatorConstLp 2 hs (measure_ne_top μ s) v),
      (indicatorConstLp_coeFn : (indicatorConstLp 2 hs (measure_ne_top μ s) v :
        ℝ → EuclideanSpace ℝ (Fin m.n)) =ᵐ[μ] s.indicator fun _ => v),
      htoL2_ae αStar] with t hadd hind hα
    rw [hadd, Pi.add_apply, hind, hα]; by_cases hts : t ∈ s <;> simp [hts]
  have hset_le : ∀ (s : Set ℝ), MeasurableSet s → ∀ v : EuclideanSpace ℝ (Fin m.n),
      ∫ t in s, ⟪gr t, v⟫_ℝ ∂μ ≤
        ∫ t in s, (rExt (z t) (αStar.tissueState t + v) - rExt (z t) (αStar.tissueState t)) ∂μ := by
    intro s hs v
    let ind : L2Space := indicatorConstLp 2 hs (measure_ne_top μ s) v
    let Q : L2Space := toL2 αStar + ind
    let y : H := WithLp.toLp 2 (Q, (Φ αStar).snd)
    have hy := hgH_sub y
    have hinner : ⟪gH, y - Φ αStar⟫_ℝ = ∫ t in s, ⟪gr t, v⟫_ℝ ∂μ := by
      rw [WithLp.prod_inner_apply]
      change ⟪g_L2, (y - Φ αStar).fst⟫_ℝ + ⟪gH.snd, (y - Φ αStar).snd⟫_ℝ = _
      rw [show (y - Φ αStar).fst = ind by change Q - (Φ αStar).fst = ind; simp [Q, hΦ_fst],
        show (y - Φ αStar).snd = 0 from sub_self _, inner_zero_right, add_zero, real_inner_comm,
        L2.inner_indicatorConstLp_eq_setIntegral_inner]
      exact setIntegral_congr_ae hs (hgr_ae.mono fun t ht _ => by rw [ht, real_inner_comm])
    have hrhs_diff : (∫ t, rExt (z t) (Q t) ∂μ) - ∫ t, rExt (z t) ((toL2 αStar) t) ∂μ =
        ∫ t in s,
          (rExt (z t) (αStar.tissueState t + v) - rExt (z t) (αStar.tissueState t)) ∂μ := by
      rw [← integral_sub (hrExt_int Q) (hrExt_int (toL2 αStar)), ← integral_indicator hs]
      exact integral_congr_ae (hshift_ae s hs v)
    dsimp [F] at hy
    rw [show y.fst = Q from rfl, show y.snd = (Φ αStar).snd from rfl, hinner, hΦ_fst] at hy
    linarith
  have hae_rat : ∀ᵐ t ∂μ, ∀ q : Fin m.n → ℚ,
      ⟪gr t, WithLp.toLp 2 (fun i => (q i : ℝ))⟫_ℝ ≤
        rExt (z t) (αStar.tissueState t + WithLp.toLp 2 (fun i => (q i : ℝ))) -
        rExt (z t) (αStar.tissueState t) := by
    refine ae_all_iff.mpr fun q => ?_
    let v : EuclideanSpace ℝ (Fin m.n) := WithLp.toLp 2 (fun i => (q i : ℝ))
    have hR_int : Integrable (fun t => rExt (z t) (αStar.tissueState t + v) -
        rExt (z t) (αStar.tissueState t)) μ :=
      ((hrExt_int (toL2 αStar + indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ)
        v)).sub (hrExt_int (toL2 αStar))).congr
          ((hshift_ae Set.univ MeasurableSet.univ v).mono fun _ h => by simpa using h)
    exact ae_le_of_forall_setIntegral_le
      ((((Lp.memLp g_L2).integrable one_le_two).congr hgr_ae.symm).inner_const v) hR_int
      fun s hs _ => hset_le s hs v
  have hgr_sub_nn : ∀ᵐ t ∂μ,
      gr t ∈ VariationalAnalysis.clarkeGradSubdiff (m.runningPenalty (z t))
        (αStar.tissueState t) ∧ ∀ i, 0 ≤ gr t i := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_rat] with t ht hrat
    have hsub_ext : gr t ∈ VariationalAnalysis.clarkeGradSubdiff (rExt (z t))
        (αStar.tissueState t) := by
      have hc_conv := convexOn_convexLipExt (f := m.runningPenalty (z t)) (K := K_r) hR0
        (fun _ _ => m.runningPenalty_nonneg _ _) ((convexOn_runningPenalty m
          (hz_range t ht).1).subset (Set.subset_univ _) (convex_closedBall _ _))
      rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hc_conv
        ((lipschitzWith_convexLipExt (f := m.runningPenalty (z t)) K_r hR0
          (fun _ _ => m.runningPenalty_nonneg _ _)).continuous.continuousAt)]
      intro y
      suffices hle : ⟪gr t, y - αStar.tissueState t⟫_ℝ ≤
          rExt (z t) y - rExt (z t) (αStar.tissueState t) by linarith
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let δ : ℝ := ε / (‖gr t‖ + (K_r : ℝ) + 1)
      obtain ⟨q, hq⟩ := exists_ratVec_near (y - αStar.tissueState t) (show 0 < δ by positivity)
      let vq : EuclideanSpace ℝ (Fin m.n) := WithLp.toLp 2 (fun i => (q i : ℝ))
      have h1 : ⟪gr t, y - αStar.tissueState t⟫_ℝ - ⟪gr t, vq⟫_ℝ ≤ ‖gr t‖ * δ := by
        rw [← inner_sub_right]; refine (real_inner_le_norm (gr t) _).trans ?_
        rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hq.le (norm_nonneg (gr t))
      have h2 : rExt (z t) (αStar.tissueState t + vq) - rExt (z t) y ≤ (K_r : ℝ) * δ := by
        have hlip := (lipschitzWith_convexLipExt (f := m.runningPenalty (z t)) K_r hR0
          (fun _ _ => m.runningPenalty_nonneg _ _)).dist_le_mul (αStar.tissueState t + vq) y
        rw [Real.dist_eq, dist_eq_norm, show αStar.tissueState t + vq - y =
            vq - (y - αStar.tissueState t) by abel] at hlip
        exact (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hq.le K_r.coe_nonneg))
      have h3 : (‖gr t‖ + (K_r : ℝ)) * δ ≤ ε := by
        dsimp [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg (gr t), K_r.coe_nonneg]
      linarith [hrat q]
    have hev : rExt (z t) =ᶠ[𝓝 (αStar.tissueState t)] m.runningPenalty (z t) := by
      have h1 := αStar.norm_tissueState_le hT hz_meas hz_range ht
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      filter_upwards [Metric.isOpen_ball.mem_nhds (show αStar.tissueState t ∈ Metric.ball 0 R by
        rw [Metric.mem_ball, dist_zero_right]; linarith)] with P hP
      exact convexLipExt_eq_self (fun _ _ => m.runningPenalty_nonneg _ _)
        (hK_r (z t) (hz_range t ht)) (Metric.ball_subset_closedBall hP)
    have hsub_r : gr t ∈ VariationalAnalysis.clarkeGradSubdiff (m.runningPenalty (z t))
        (αStar.tissueState t) := by rwa [← clarkeGradSubdiff_congr_eventuallyEq hev]
    have hr_cont : Continuous (m.runningPenalty (z t)) :=
      m.runningPenalty_continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ => ⟨(hz_range t ht).1, Set.mem_univ _⟩
    exact ⟨hsub_r, nonneg_of_mem_clarkeGradSubdiff_of_convexOn_mono
      (convexOn_runningPenalty m (hz_range t ht).1) hr_cont.continuousAt
      (fun _ _ hPQ => m.runningPenalty_mono_pressure (hz_range t ht).1 hPQ) hsub_r⟩
  have hvar : ∀ β : RelaxedPathControl m T z,
      0 ≤ (∫ t in (0 : ℝ)..T, ⟪gr t, β.tissueState t - αStar.tissueState t⟫_ℝ) +
        ⟪gpsi, β.tissueState T - αStar.tissueState T⟫_ℝ +
        μStar * (β.doseAccum ext - αStar.doseAccum ext) := by
    have hgC : gH.snd.snd = μStar := by
      have hv : ∀ d : ℝ, gH.snd.snd * d ≤ μStar * d := fun d => by
        let y : H := WithLp.toLp 2 ((Φ αStar).fst, WithLp.toLp 2 ((Φ αStar).snd.fst,
          (Φ αStar).snd.snd + d))
        have hy := hgH_sub y
        have hinner : ⟪gH, y - Φ αStar⟫_ℝ = gH.snd.snd * d := by
          rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
          change ⟪g_L2, (y - Φ αStar).fst⟫_ℝ + (⟪gpsi, (y - Φ αStar).snd.fst⟫_ℝ +
            ⟪gH.snd.snd, (y - Φ αStar).snd.snd⟫_ℝ) = _
          rw [show (y - Φ αStar).fst = 0 from sub_self _,
            show (y - Φ αStar).snd.fst = 0 from sub_self _,
            show (y - Φ αStar).snd.snd = d from add_sub_cancel_left _ _,
            inner_zero_right, inner_zero_right, RCLike.inner_apply, conj_trivial]; ring
        dsimp [F] at hy
        rw [hinner, show y.fst = (Φ αStar).fst from rfl, show y.snd.fst =
          (Φ αStar).snd.fst from rfl, show y.snd.snd = (Φ αStar).snd.snd + d from rfl] at hy
        linarith
      linarith [hv 1, hv (-1)]
    intro β
    have hnorm := hgH_norm.2 (Φ β) ⟨β, rfl⟩
    rw [inner_neg_left, neg_nonpos, WithLp.prod_inner_apply, WithLp.prod_inner_apply] at hnorm
    change 0 ≤ ⟪g_L2, (Φ β - Φ αStar).fst⟫_ℝ + (⟪gpsi, (Φ β - Φ αStar).snd.fst⟫_ℝ +
      ⟪gH.snd.snd, (Φ β - Φ αStar).snd.snd⟫_ℝ) at hnorm
    have hL2_inner : ⟪g_L2, (Φ β - Φ αStar).fst⟫_ℝ =
        ∫ t in (0 : ℝ)..T, ⟪gr t, β.tissueState t - αStar.tissueState t⟫_ℝ := by
      rw [L2.inner_def, intervalIntegral.integral_of_le hT,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [hgr_ae, Lp.coeFn_sub (toL2 β) (toL2 αStar), htoL2_ae β,
        htoL2_ae αStar] with t hgrt hsub hβ hα
      change ⟪(g_L2 : ℝ → EuclideanSpace ℝ (Fin m.n)) t, ((toL2 β - toL2 αStar) : ℝ → _) t⟫_ℝ = _
      rw [← hgrt, hsub, Pi.sub_apply, hβ, hα]
    rw [hL2_inner, show (Φ β - Φ αStar).snd.fst = β.tissueState T - αStar.tissueState T from rfl,
      show (Φ β - Φ αStar).snd.snd = β.doseAccum ext - αStar.doseAccum ext from rfl,
      hgC, RCLike.inner_apply, conj_trivial, mul_comm _ μStar] at hnorm
    linarith
  obtain ⟨hcostate_nn, hA_nn, hODE, henv⟩ := pricedEnvelope_of_variational_ineq ext hT hz_meas
    hz_range αStar hgr_int (hgr_sub_nn.mono fun _ h => h.2) hgpsi_nn hvar
  exact ⟨gr, gpsi, hgr_meas, hgr_int, hgr_sub_nn, hgpsi_mem, hgpsi_nn, hcostate_nn, hA_nn,
    hODE, henv⟩

end NonsmoothClarke

/-! ## Marginal Oxygen Switching Rule and Shadow Price Scope -/

section SwitchingAndScope

/-- Exact two-gas marginal oxygen switching equivalence (`cor:oxygen-switching`,
`eq:oxygen-switch`). -/
theorem oxygenSwitching_iff {G : Type*} (m : DecompressionModel G) (ext : OxygenDoseExt G m)
    (A μStar zVal : ℝ) (gH gL : G) :
    A * m.inertFrac gH + μStar * ext.doseRate gH zVal ≤
        A * m.inertFrac gL + μStar * ext.doseRate gL zVal ↔
      μStar * (ext.doseRate gH zVal - ext.doseRate gL zVal) ≤
        A * (m.inertFrac gL - m.inertFrac gH) := by
  have _ := mul_sub μStar (ext.doseRate gH zVal) (ext.doseRate gL zVal)
  constructor <;> intro h <;> linarith

/-- Equality in the two-gas switching score makes every convex mixture of `gH` and `gL` attain the
same Hamiltonian score (`cor:oxygen-switching`). -/
theorem oxygenSwitching_eq_permits_mixing {G : Type*} (m : DecompressionModel G)
    (ext : OxygenDoseExt G m) {A μStar zVal : ℝ} {gH gL : G}
    (heq : μStar * (ext.doseRate gH zVal - ext.doseRate gL zVal) =
      A * (m.inertFrac gL - m.inertFrac gH)) (a : ℝ) :
    a * (A * m.inertFrac gH + μStar * ext.doseRate gH zVal) +
        (1 - a) * (A * m.inertFrac gL + μStar * ext.doseRate gL zVal) =
      A * m.inertFrac gH + μStar * ext.doseRate gH zVal := by
  have hscore : A * m.inertFrac gH + μStar * ext.doseRate gH zVal =
      A * m.inertFrac gL + μStar * ext.doseRate gL zVal := by linarith
  rw [← hscore]; ring

/-- In the linear oxygen dose case `χ(p) = p` with `F_I(gH) < F_I(gL)`, the switching inequality
`eq:oxygen-switch` reduces to `∑_i k_i p_i(t) ≥ μ*` (`cor:oxygen-switching`). -/
theorem oxygenSwitching_linear_dose {G : Type*} (m : DecompressionModel G)
    (ext : OxygenDoseExt G m) (hchi : ∀ p ∈ Set.Ici (0 : ℝ), ext.chi p = p)
    {z : ℝ → ℝ} {gr : ℝ → EuclideanSpace ℝ (Fin m.n)} {gpsi : EuclideanSpace ℝ (Fin m.n)}
    {T t μStar : ℝ} (hz : 0 ≤ z t) {gH gL : G} (hg : m.inertFrac gH < m.inertFrac gL) :
    μStar * (ext.doseRate gH (z t) - ext.doseRate gL (z t)) ≤
        oxygenAdjointFactor m z gr gpsi T t * (m.inertFrac gL - m.inertFrac gH) ↔
      μStar ≤ ∑ i : Fin m.n, m.rateConst i *
        oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T t := by
  have hd_eq : ∀ g : G, ext.doseRate g (z t) = m.fO2 g * oxygenQ m z t := fun g => by
    rw [doseRate_val, hchi (m.ppO2 g (z t)) (ppO2_val m g (z t) ▸
      mul_nonneg (m.hfO2_nonneg g) (m.ambientPressure_sub_w_pos hz).le), ppO2_val, oxygenQ_def]
  have hd_diff : ext.doseRate gH (z t) - ext.doseRate gL (z t) =
      oxygenQ m z t * (m.inertFrac gL - m.inertFrac gH) := by
    rw [hd_eq gH, hd_eq gL, ← sub_mul, show m.fO2 gH - m.fO2 gL = m.inertFrac gL - m.inertFrac gH
      by linarith [m.inertFrac_eq_one_sub gH, m.inertFrac_eq_one_sub gL], mul_comm]
  rw [oxygenAdjointFactor_def, hd_diff, mul_assoc (oxygenQ m z t), mul_left_comm (oxygenQ m z t)]
  exact mul_le_mul_iff_left₀ (mul_pos (oxygenQ_pos hz) (sub_pos.mpr hg))

/-- When `μ* = 0`, the priced gas envelope recovers the minimum-inert gas envelope wherever
`A(t) > 0` (`rem:oxygen-shadow-scope`). -/
theorem oxygenShadow_scope_zero_shadow_recovers_envelope {G : Type*} {m : DecompressionModel G}
    [Fintype G] (ext : OxygenDoseExt G m) {T : ℝ} {z : ℝ → ℝ}
    {gr : ℝ → EuclideanSpace ℝ (Fin m.n)} {gpsi : EuclideanSpace ℝ (Fin m.n)}
    {αStar : RelaxedPathControl m T z}
    (henv : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ g, 0 < αStar.alpha t g →
      m.IsFeasibleGas (z t) g ∧ ∀ g', m.IsFeasibleGas (z t) g' →
        oxygenAdjointFactor m z gr gpsi T t * m.inertFrac g + 0 * ext.doseRate g (z t) ≤
          oxygenAdjointFactor m z gr gpsi T t * m.inertFrac g' + 0 * ext.doseRate g' (z t)) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      0 < oxygenAdjointFactor m z gr gpsi T t →
        ∀ g, 0 < αStar.alpha t g → m.IsMinInertGas (z t) g := by
  refine henv.mono fun t ht hA g hpos => ?_
  obtain ⟨hg_feas, hmin⟩ := ht g hpos
  exact (m.isMinInertGas_def (z t) g).mpr ⟨hg_feas, fun g' hg' =>
    (mul_le_mul_iff_right₀ hA).mp (by simpa using hmin g' hg')⟩

/-- Concrete witness with two feasible gases, linear oxygen dose, Slater strict feasibility,
a binding oxygen cap `C_z(α*) = c`, and unique shadow price `μ* = 0`, showing that
complementary slackness is not an `iff` (`rem:oxygen-shadow-scope`). -/
theorem oxygenShadow_scope_active_cap_zero_shadow_witness :
    ∃ (m : DecompressionModel (Fin 2)) (ext : OxygenDoseExt (Fin 2) m)
      (c : ℝ) (αStar : RelaxedPathControl m 1 (fun _ => 0)),
      ConvexOn ℝ (ODE.nonnegOrthant (Fin m.n)) m.psi ∧
      (∃ α₀ : RelaxedPathControl m 1 (fun _ => 0), α₀.doseAccum ext < c) ∧
      αStar.doseAccum ext = c ∧
      αStar.totalRisk = oxygenValueFn m 1 (fun _ => 0) ext c ∧
      HasDerivAt (oxygenValueFn m 1 (fun _ => 0) ext) 0 c ∧
      ((0 : ℝ) ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
        (oxygenValueExt m 1 (fun _ => 0) ext) c) ∧
      (∀ μStar : ℝ, -μStar ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
        (oxygenValueExt m 1 (fun _ => 0) ext) c → μStar = 0) := by
  let m : DecompressionModel (Fin 2) :=
    { pSurf := 1, hpSurf := by norm_num, gamma := 1 / 10, hgamma := by norm_num, w := 1 / 20,
      hw_pos := by norm_num, hw_lt := by norm_num, zMax := 10, hzMax := by norm_num,
      fO2 := ![1 / 4, 1], fN2 := ![3 / 4, 0], fHe := ![0, 0],
      hfO2_nonneg := fun g => by fin_cases g <;> norm_num,
      hfN2_nonneg := fun g => by fin_cases g <;> norm_num,
      hfHe_nonneg := fun g => by fin_cases g <;> norm_num,
      hfrac_sum := fun g => by fin_cases g <;> norm_num,
      pMin := 1 / 10, pMax := 2, hpMin := by norm_num, hpMin_le := by norm_num, eta := 0,
      heta := ⟨le_rfl, zero_le_one⟩, endMax := 10, hendMax := ⟨by norm_num, le_rfl⟩,
      hfeasible_nonempty := fun z hz => ⟨0, by simp only [Matrix.cons_val_zero]; exact
        ⟨by nlinarith [hz.1], by nlinarith [hz.2], by nlinarith [hz.2]⟩⟩,
      n := 1, tau := ![10], htau_pos := fun _ => by norm_num, a := ![10], b := ![1],
      ha_pos := fun _ => by norm_num, hb_pos := fun _ => by norm_num,
      hb_le := fun i => by fin_cases i; norm_num, pInit := 0, hpInit_nonneg := fun _ => le_rfl,
      zStart := 0, hzStart := ⟨le_rfl, by norm_num⟩, zExit := 1, hzExit_pos := by norm_num,
      hzExit_le := by norm_num, zDotMax := 1, hzDotMax := by norm_num, phi := fun _ s => s,
      hphi_nonneg := fun _ _ hs => hs, hphi_convex := fun _ => convexOn_id (convex_Ici 0),
      hphi_mono := fun _ _ _ _ _ h => h, hphi_zero := fun _ => rfl, psi := fun _ => 0,
      hphi_lip := fun _ => (LipschitzWith.id.locallyLipschitz).locallyLipschitzOn,
      hpsi_nonneg := fun _ _ => le_rfl, hpsi_cont := continuousOn_const,
      hpsi_lip := (LipschitzWith.const 0).locallyLipschitz.locallyLipschitzOn,
      hpsi_mono := fun _ _ _ _ => le_rfl }
  let ext : OxygenDoseExt (Fin 2) m :=
    { chi := id, hchi_nonneg := fun _ hp => hp, hchi_mono := fun _ _ _ _ h => h,
      cBar := 19 / 20, hcBar := by norm_num }
  have hfeas : ∀ g : Fin 2, m.IsFeasibleGas 0 g := fun g => by
    rw [isFeasibleGas_val, ppO2_val, endDepth_val, narFrac_val, ambientPressure_val]
    fin_cases g <;> dsimp [m] <;> norm_num
  let mkCtrl : Fin 2 → RelaxedPathControl m 1 (fun _ => 0) := fun g =>
    RelaxedPathControl.ofPureSelector (fun _ => g)
      (fun g' => by by_cases hg : g = g' <;> simp [hg]) (Eventually.of_forall fun _ => hfeas g)
  let α₀ := mkCtrl 0; let αStar := mkCtrl 1
  have hdose_mk : ∀ g : Fin 2, (mkCtrl g).doseAccum ext = m.fO2 g * (19 / 20) := fun g => by
    have hfun : (mkCtrl g).doseRate ext = fun _ => m.fO2 g * (19 / 20) := funext fun _ => by
      rw [RelaxedPathControl.doseRate_def, Finset.sum_eq_single_of_mem g (Finset.mem_univ g)
        fun g' _ hg' => by simp [mkCtrl, RelaxedPathControl.ofPureSelector_alpha, hg'.symm]]
      simp [mkCtrl, RelaxedPathControl.ofPureSelector_alpha, doseRate_val, ppO2_val,
        ambientPressure_val, ext, m]; norm_num
    rw [RelaxedPathControl.doseAccum_def, hfun, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hα₀_dose : α₀.doseAccum ext = 19 / 80 := by rw [hdose_mk 0]; dsimp [m]; norm_num
  have hαS_dose : αStar.doseAccum ext = 19 / 20 := by rw [hdose_mk 1]; dsimp [m]; norm_num
  have hrisk_zero : ∀ α : RelaxedPathControl m 1 (fun _ => 0), α.totalRisk = 0 := fun α => by
    rw [RelaxedPathControl.totalRisk_def]
    have hcon : ∀ t ∈ Set.uIcc (0 : ℝ) 1, m.runningPenalty 0 (α.tissueState t) = 0 := fun t ht => by
      have hbd := α.norm_tissueState_le zero_le_one aemeasurable_const
        (fun _ _ => ⟨le_rfl, show (0 : ℝ) ≤ m.zMax by dsimp [m]; norm_num⟩)
        (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
      rw [Metric.mem_closedBall, dist_zero_right] at hbd
      have htb_le : tissueStateBound m ≤ 39 / 20 := by
        rw [← sq_le_sq₀ (tissueStateBound_nonneg m) (by norm_num), tissueStateBound_val,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, ambientPressure_val]
        dsimp [m]; norm_num
      have hPt_le : α.tissueState t 0 ≤ 39 / 20 :=
        (le_abs_self _).trans ((PiLp.norm_apply_le (α.tissueState t) 0).trans (hbd.trans htb_le))
      have hov0 : m.normOversat 0 0 (α.tissueState t 0) = 0 := by
        rw [normOversat_val, show m.ceiling 0 0 = 11 by
          rw [ceiling_val, ambientPressure_val]; dsimp [m]; norm_num, max_eq_left]; linarith
      rw [runningPenalty_val, Fin.sum_univ_one]; dsimp [m]; rw [hov0]
    rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_zero, zero_add]
  have hval_eq : ∀ c' : ℝ, (∃ α : RelaxedPathControl m 1 (fun _ => 0), α.doseAccum ext ≤ c') →
      oxygenValueFn m 1 (fun _ => 0) ext c' = 0 := fun c' ⟨α', hα'⟩ => by
    rw [oxygenValueFn_def, show {R : ℝ | ∃ α : RelaxedPathControl m 1 (fun _ => 0),
        α.doseAccum ext ≤ c' ∧ α.totalRisk = R} = {0} from Set.ext fun R => by
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨α, _, hR⟩ => (hrisk_zero α ▸ hR).symm,
        fun hR => ⟨α', hα', (hrisk_zero α').trans hR.symm⟩⟩, csInf_singleton]
  have hderiv : HasDerivAt (oxygenValueFn m 1 (fun _ => 0) ext) 0 (19 / 20) :=
    (hasDerivAt_const (19 / 20 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds (by norm_num : (19 / 80 : ℝ) < 19 / 20)) fun x hx =>
        hval_eq x ⟨α₀, hα₀_dose ▸ hx.le⟩)
  have hsub0 : (0 : ℝ) ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
      (oxygenValueExt m 1 (fun _ => 0) ext) (19 / 20) := by
    have hmem : (19 / 20 : ℝ) ∈ oxygenFeasibleDoses m 1 (fun _ => 0) ext :=
      ⟨α₀, by rw [hα₀_dose]; norm_num⟩
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨by rw [oxygenValueExt_of_mem hmem]; exact EReal.coe_ne_bot _,
      by rw [oxygenValueExt_of_mem hmem]; exact EReal.coe_ne_top _, fun c' => ?_⟩
    by_cases hc' : c' ∈ oxygenFeasibleDoses m 1 (fun _ => 0) ext
    · rw [oxygenValueExt_of_mem hmem, oxygenValueExt_of_mem hc', hval_eq _ hmem, hval_eq _ hc',
        LinearMap.mul_apply', mul_zero, EReal.coe_zero, add_zero]
    · rw [oxygenValueExt_of_notMem hc']; exact le_top
  refine ⟨m, ext, 19 / 20, αStar, convexOn_const 0 (ODE.convex_nonnegOrthant (Fin 1)),
    ⟨α₀, by rw [hα₀_dose]; norm_num⟩, hαS_dose,
    (hrisk_zero αStar).trans (hval_eq _ ⟨α₀, by rw [hα₀_dose]; norm_num⟩).symm,
    hderiv, hsub0, fun μStar hμ => ?_⟩
  linarith [hasDerivAt_oxygenValueFn_eq_of_mem_subdifferential ⟨α₀, le_rfl⟩
    (by rw [hα₀_dose]; norm_num) hμ hderiv]

end SwitchingAndScope

end Papers.arxiv_2510_17551

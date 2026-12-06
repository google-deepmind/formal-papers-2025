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

public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.GasEnvelope
public import Papers.arxiv_2510_17551.OxygenBudget
public import PaperLib.Analysis.ODE.Compartmental

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Fixed-Path Oxygen Controls, Weak-* Attainment, and Adjoint Costates

Fixed-path relaxed gas controls, weak-* compactness and attainment, convexity/antitonicity of
`R_z(c)`, backward tissue costate ODE (`eq:oxygen-adjoint`, `eq:oxygen-costate-positive`), and
exact adjoint IBP identity for Section 3.3 of Benjamin Marsh (`arXiv:2510.17551`), under standard
Lean axioms.

## Source correspondence

* `main.tex`: Section 3.3 (`thm:oxygen-shadow` primitives).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2510_17551

section Helpers
variable {G : Type*} (m : DecompressionModel G)
private lemma ambientPressure_val (z : ℝ) : m.ambientPressure z = m.pSurf + m.gamma * z := rfl
private lemma inspiredInert_val (g : G) (z : ℝ) :
    m.inspiredInert g z = m.inertFrac g * (m.ambientPressure z - m.w) := rfl
private lemma ppO2_val (g : G) (z : ℝ) :
    m.ppO2 g z = m.fO2 g * (m.ambientPressure z - m.w) := rfl
private lemma endDepth_val (g : G) (z : ℝ) : m.endDepth g z =
    (m.narFrac g / (79 / 100 : ℝ) * (m.ambientPressure z - m.w) + m.w - m.pSurf) / m.gamma := rfl
private lemma ceiling_val (i : Fin m.n) (z : ℝ) :
    m.ceiling i z = m.a i + m.b i * m.ambientPressure z := rfl
private lemma normOversat_val (i : Fin m.n) (z p : ℝ) :
    m.normOversat i z p = max 0 ((p - m.ceiling i z) / m.ceiling i z) := rfl
private lemma runningPenalty_val (z : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) :
    m.runningPenalty z P = ∑ i : Fin m.n, m.phi i (m.normOversat i z (P i)) := rfl
private lemma isFeasibleGas_val (z : ℝ) (g : G) : m.IsFeasibleGas z g ↔
    m.pMin ≤ m.ppO2 g z ∧ m.ppO2 g z ≤ m.pMax ∧ m.endDepth g z ≤ m.endMax := Iff.rfl
private lemma tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) : tissueCoord k p0 q t =
    Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl
private lemma doseRate_val {m : DecompressionModel G} (ext : OxygenDoseExt G m) (g : G)
    (z : ℝ) : ext.doseRate g z = ext.chi (m.ppO2 g z) := rfl
private lemma relaxed_doseAccum_val {m : DecompressionModel G} [Fintype G] (p : RelaxedProfile m)
    (ext : OxygenDoseExt G m) : p.doseAccum ext =
      ∫ t in (0 : ℝ)..p.horizon, ∑ g : G, p.alpha t g * ext.doseRate g (p.z t) := rfl
end Helpers

/-- Admissible relaxed gas control along a fixed depth path `z : [0, T] → [0, Z_max]`. -/
@[ext]
structure RelaxedPathControl {G : Type*} (m : DecompressionModel G) [Fintype G]
    (T : ℝ) (z : ℝ → ℝ) where
  /-- Measurable simplex gas weights `α(t, g)`. -/
  alpha : ℝ → G → ℝ
  halpha_meas : ∀ g, Measurable (fun t => alpha t g)
  halpha_nonneg : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ g, 0 ≤ alpha t g
  halpha_sum : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∑ g, alpha t g = 1
  halpha_supp : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
    ∀ g, ¬m.IsFeasibleGas (z t) g → alpha t g = 0

/-- Ambient minus alveolar water-vapour pressure `Q(t) = P_a(z(t)) - w`. -/
@[expose] def oxygenQ {G : Type*} (m : DecompressionModel G) (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  m.ambientPressure (z t) - m.w
theorem oxygenQ_def {G : Type*} (m : DecompressionModel G) (z : ℝ → ℝ) (t : ℝ) :
    oxygenQ m z t = m.ambientPressure (z t) - m.w := rfl

namespace RelaxedPathControl
variable {G : Type*} {m : DecompressionModel G} [Fintype G] {T : ℝ} {z : ℝ → ℝ}
/-- Inspired inert gas partial pressure `q^α(t) = Q(t) ∑_g α_g(t) F_I(g)`. -/
@[expose] def inertInput (α : RelaxedPathControl m T z) (t : ℝ) : ℝ :=
  oxygenQ m z t * ∑ g : G, α.alpha t g * m.inertFrac g
theorem inertInput_def (α : RelaxedPathControl m T z) (t : ℝ) :
    α.inertInput t = oxygenQ m z t * ∑ g : G, α.alpha t g * m.inertFrac g := rfl
/-- Instantaneous oxygen dose rate `d^α(t) = ∑_g α_g(t) d_g(z(t))`. -/
@[expose] def doseRate (α : RelaxedPathControl m T z) (ext : OxygenDoseExt G m) (t : ℝ) : ℝ :=
  ∑ g : G, α.alpha t g * ext.doseRate g (z t)
theorem doseRate_def (α : RelaxedPathControl m T z) (ext : OxygenDoseExt G m) (t : ℝ) :
    α.doseRate ext t = ∑ g : G, α.alpha t g * ext.doseRate g (z t) := rfl
/-- Cumulative oxygen exposure `C_z(α) = ∫_0^T d^α(t) dt`. -/
@[expose] noncomputable def doseAccum (α : RelaxedPathControl m T z) (ext : OxygenDoseExt G m) :
    ℝ :=
  ∫ t in (0 : ℝ)..T, α.doseRate ext t
theorem doseAccum_def (α : RelaxedPathControl m T z) (ext : OxygenDoseExt G m) :
    α.doseAccum ext = ∫ t in (0 : ℝ)..T, α.doseRate ext t := rfl
/-- Tissue inert gas pressure vector `P^α(t) ∈ ℝ^n`. -/
@[expose] noncomputable def tissueState (α : RelaxedPathControl m T z) (t : ℝ) :
    EuclideanSpace ℝ (Fin m.n) := m.tissuePath α.inertInput t
theorem tissueState_def (α : RelaxedPathControl m T z) (t : ℝ) :
    α.tissueState t = m.tissuePath α.inertInput t := rfl
/-- Total accumulated and terminal risk `R_z(α)`. -/
@[expose] noncomputable def totalRisk (α : RelaxedPathControl m T z) : ℝ :=
  (∫ t in (0 : ℝ)..T, m.runningPenalty (z t) (α.tissueState t)) + m.psi (α.tissueState T)
theorem totalRisk_def (α : RelaxedPathControl m T z) : α.totalRisk =
    (∫ t in (0 : ℝ)..T, m.runningPenalty (z t) (α.tissueState t)) + m.psi (α.tissueState T) := rfl
/-- Convex combination of two relaxed path controls. -/
@[expose] def convexCombo (α β : RelaxedPathControl m T z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : RelaxedPathControl m T z where
  alpha t g := a * α.alpha t g + b * β.alpha t g
  halpha_meas g :=
    (measurable_const.mul (α.halpha_meas g)).add (measurable_const.mul (β.halpha_meas g))
  halpha_nonneg := α.halpha_nonneg.mp (β.halpha_nonneg.mono fun _ hβ hα g =>
    add_nonneg (mul_nonneg ha (hα g)) (mul_nonneg hb (hβ g)))
  halpha_sum := α.halpha_sum.mp (β.halpha_sum.mono fun _ hβ hα => by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hα, hβ, mul_one, hab])
  halpha_supp := α.halpha_supp.mp (β.halpha_supp.mono fun _ hβ hα g hg => by
    rw [hα g hg, hβ g hg, mul_zero, mul_zero, add_zero])
@[simp] theorem convexCombo_alpha (α β : RelaxedPathControl m T z) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) (t : ℝ) (g : G) :
    (α.convexCombo β ha hb hab).alpha t g = a * α.alpha t g + b * β.alpha t g := rfl
/-- Embedding of a measurable feasible pure selector into `RelaxedPathControl`. -/
@[expose] def ofPureSelector [DecidableEq G] (g : ℝ → G)
    (hg_meas : ∀ g', MeasurableSet {t | g t = g'})
    (hg_feas : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), m.IsFeasibleGas (z t) (g t)) :
    RelaxedPathControl m T z where
  alpha t g' := if g t = g' then 1 else 0
  halpha_meas g' := Measurable.ite (hg_meas g') measurable_const measurable_const
  halpha_nonneg := Eventually.of_forall fun _ _ => by split_ifs <;> norm_num
  halpha_sum := Eventually.of_forall fun _ => by simp
  halpha_supp := hg_feas.mono fun _ ht g' hg' => ite_eq_right_iff.mpr fun h => absurd (h ▸ ht) hg'
@[simp] theorem ofPureSelector_alpha [DecidableEq G] (g : ℝ → G)
    (hg_meas : ∀ g', MeasurableSet {t | g t = g'})
    (hg_feas : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), m.IsFeasibleGas (z t) (g t))
    (t : ℝ) (g' : G) :
    (ofPureSelector g hg_meas hg_feas).alpha t g' = if g t = g' then 1 else 0 := rfl
end RelaxedPathControl

section BridgeAndValue
variable {G : Type*} {m : DecompressionModel G} [Fintype G]
/-- Conversion of a full `RelaxedProfile` to a `RelaxedPathControl` on its depth path. -/
@[expose] def RelaxedProfile.toPathControl (p : RelaxedProfile m) :
    RelaxedPathControl m p.horizon p.z :=
  ⟨p.alpha, p.halpha_meas, p.halpha_nonneg, p.halpha_sum, p.halpha_supp⟩
@[simp] theorem RelaxedProfile.toPathControl_alpha (p : RelaxedProfile m) :
    p.toPathControl.alpha = p.alpha := rfl
@[simp] theorem RelaxedProfile.toPathControl_inertInput (p : RelaxedProfile m) (t : ℝ) :
    p.toPathControl.inertInput t = p.drivingInput t := by
  rw [RelaxedPathControl.inertInput_def, relaxed_drivingInput_eq,
    RelaxedProfile.toPathControl_alpha, oxygenQ_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [inspiredInert_val]; ring
@[simp] theorem RelaxedProfile.toPathControl_tissueState (p : RelaxedProfile m) (t : ℝ) :
    p.toPathControl.tissueState t = p.tissueState t := by
  rw [RelaxedPathControl.tissueState_def, relaxed_tissueState_eq,
    funext p.toPathControl_inertInput]
@[simp] theorem RelaxedProfile.toPathControl_doseAccum (p : RelaxedProfile m)
    (ext : OxygenDoseExt G m) : p.toPathControl.doseAccum ext = p.doseAccum ext := by
  rw [p.toPathControl.doseAccum_def, relaxed_doseAccum_val p ext]; rfl
@[simp] theorem RelaxedProfile.toPathControl_totalRisk (p : RelaxedProfile m) :
    p.toPathControl.totalRisk = p.totalRisk := by
  rw [p.toPathControl.totalRisk_def, relaxed_totalRisk_eq]; simp
/-- Set of dose budgets `c` admitting at least one relaxed control along `(z, T)`. -/
@[expose] def oxygenFeasibleDoses (m : DecompressionModel G) (T : ℝ) (z : ℝ → ℝ)
    (ext : OxygenDoseExt G m) : Set ℝ :=
  {c : ℝ | ∃ α : RelaxedPathControl m T z, α.doseAccum ext ≤ c}
theorem oxygenFeasibleDoses_def (m : DecompressionModel G) (T : ℝ) (z : ℝ → ℝ)
    (ext : OxygenDoseExt G m) : oxygenFeasibleDoses m T z ext =
      {c : ℝ | ∃ α : RelaxedPathControl m T z, α.doseAccum ext ≤ c} := rfl
/-- Fixed-path minimum-risk value function `R_z(c) = inf {R_z(α) : C_z(α) ≤ c}`. -/
@[expose] noncomputable def oxygenValueFn (m : DecompressionModel G) (T : ℝ) (z : ℝ → ℝ)
    (ext : OxygenDoseExt G m) (c : ℝ) : ℝ :=
  sInf {R : ℝ | ∃ α : RelaxedPathControl m T z, α.doseAccum ext ≤ c ∧ α.totalRisk = R}
theorem oxygenValueFn_def (m : DecompressionModel G) (T : ℝ) (z : ℝ → ℝ)
    (ext : OxygenDoseExt G m) (c : ℝ) : oxygenValueFn m T z ext c =
      sInf {R : ℝ | ∃ α : RelaxedPathControl m T z, α.doseAccum ext ≤ c ∧ α.totalRisk = R} := rfl
end BridgeAndValue

/-! ## Bounds, Integrability, Convexity, and Affinity -/

section BoundsAndConvexity
variable {G : Type*} {m : DecompressionModel G} {T : ℝ} {z : ℝ → ℝ}

private lemma intervalIntegrable_Icc_of_bound {C : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hb : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ‖f t‖ ≤ C) : IntervalIntegrable f volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    ((integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono' hm hb)
theorem aestronglyMeasurable_oxygenQ (hz : AEMeasurable z (volume.restrict (Set.Icc 0 T))) :
    AEStronglyMeasurable (oxygenQ m z) (volume.restrict (Set.Icc 0 T)) :=
  (((continuous_const.add (continuous_const.mul continuous_id)).sub
    continuous_const).measurable.comp_aemeasurable hz).aestronglyMeasurable
theorem oxygenQ_pos {t : ℝ} (hz : 0 ≤ z t) : 0 < oxygenQ m z t := m.ambientPressure_sub_w_pos hz
theorem oxygenQ_nonneg {t : ℝ} (hz : 0 ≤ z t) : 0 ≤ oxygenQ m z t := (oxygenQ_pos hz).le
theorem oxygenQ_le {t : ℝ} (hz : z t ∈ Set.Icc 0 m.zMax) :
    oxygenQ m z t ≤ m.ambientPressure m.zMax - m.w :=
  sub_le_sub_right (m.ambientPressure_mono hz.2) m.w

theorem aestronglyMeasurable_doseRate (ext : OxygenDoseExt G m)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) (g : G) :
    AEStronglyMeasurable (fun t => ext.doseRate g (z t)) (volume.restrict (Set.Icc 0 T)) := by
  have hchi : Measurable (fun p => ext.chi (max 0 p)) := Monotone.measurable fun _ _ h =>
    ext.hchi_mono (le_max_left 0 _) (le_max_left 0 _) (max_le_max le_rfl h)
  have hpp : AEMeasurable (fun t => m.ppO2 g (z t)) (volume.restrict (Set.Icc 0 T)) :=
    (funext fun t => by rw [ppO2_val, ambientPressure_val] : (fun t => m.ppO2 g (z t)) =
      fun t => m.fO2 g * (m.pSurf + m.gamma * z t - m.w)) ▸ (continuous_const.mul
      ((continuous_const.add (continuous_const.mul continuous_id)).sub
        continuous_const)).measurable.comp_aemeasurable hz_meas
  refine (hchi.comp_aemeasurable hpp).aestronglyMeasurable.congr ((ae_restrict_mem
    measurableSet_Icc).mono fun t ht => ?_)
  dsimp only [comp_apply]; rw [doseRate_val, max_eq_right (ppO2_val m g (z t) ▸
    mul_nonneg (m.hfO2_nonneg g) (m.ambientPressure_sub_w_pos (hz_range t ht).1).le)]

theorem integrableOn_doseRate (ext : OxygenDoseExt G m)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) (g : G) :
    IntegrableOn (fun t => ext.doseRate g (z t)) (Set.Icc 0 T) :=
  (integrableOn_const (C := ext.chi (m.ambientPressure m.zMax - m.w))
    (hs := measure_Icc_lt_top.ne)).mono' (aestronglyMeasurable_doseRate ext hz_meas hz_range g)
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => (Real.norm_of_nonneg
      (ext.doseRate_nonneg g (hz_range t ht).1)).symm ▸ ext.doseRate_le g (hz_range t ht))

theorem aestronglyMeasurable_runningPenalty_along
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) {P : ℝ → EuclideanSpace ℝ (Fin m.n)}
    (hP : ∀ i, AEMeasurable (fun t => P t i) (volume.restrict (Set.Icc 0 T))) :
    AEStronglyMeasurable (fun t => m.runningPenalty (z t) (P t))
      (volume.restrict (Set.Icc 0 T)) := by
  refine (funext fun t => runningPenalty_val m _ _) ▸
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
  have hphi : Continuous (fun s => m.phi i (max 0 s)) := (m.hphi_lip i).continuousOn.comp_continuous
    (continuous_const.max continuous_id) fun _ => le_max_left 0 _
  have hceil : AEMeasurable (fun t => m.ceiling i (max 0 (z t))) (volume.restrict (Set.Icc 0 T)) :=
    (funext fun t => by rw [ceiling_val, ambientPressure_val] :
      (fun t => m.ceiling i (max 0 (z t))) =
        fun t => m.a i + m.b i * (m.pSurf + m.gamma * max 0 (z t))) ▸
      (continuous_const.add (continuous_const.mul (continuous_const.add (continuous_const.mul
        (continuous_const.max continuous_id))))).measurable.comp_aemeasurable hz_meas
  have hov : AEMeasurable (fun t => m.normOversat i (max 0 (z t)) (P t i))
      (volume.restrict (Set.Icc 0 T)) := (funext fun t => by rw [normOversat_val] :
        (fun t => m.normOversat i (max 0 (z t)) (P t i)) = fun t => max 0 ((P t i -
          m.ceiling i (max 0 (z t))) / m.ceiling i (max 0 (z t)))) ▸
      (continuous_const.max continuous_id).measurable.comp_aemeasurable
        (((hP i).sub hceil).div hceil)
  exact (hphi.measurable.comp_aemeasurable hov).aestronglyMeasurable.congr ((ae_restrict_mem
    measurableSet_Icc).mono fun t ht => by dsimp only [comp_apply]; rw [max_eq_right
      (m.normOversat_nonneg i _ _), max_eq_right (hz_range t ht).1])

theorem RelaxedPathControl.inertInput_ae_mem_Icc [Fintype G] (α : RelaxedPathControl m T z)
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      α.inertInput t ∈ Set.Icc 0 (m.ambientPressure m.zMax - m.w) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, α.halpha_nonneg, α.halpha_sum]
    with t ht hnn hs
  have hsn : 0 ≤ ∑ g : G, α.alpha t g * m.inertFrac g :=
    Finset.sum_nonneg fun g _ => mul_nonneg (hnn g) (m.inertFrac_nonneg g)
  have hsl : ∑ g : G, α.alpha t g * m.inertFrac g ≤ 1 := (Finset.sum_le_sum fun g _ =>
    mul_le_mul_of_nonneg_left (m.inertFrac_le_one g) (hnn g)).trans_eq
    (by rw [← Finset.sum_mul, hs, one_mul])
  exact RelaxedPathControl.inertInput_def α t ▸ ⟨mul_nonneg (oxygenQ_nonneg (hz_range t ht).1) hsn,
    (mul_le_mul (oxygenQ_le (hz_range t ht)) hsl hsn
      (m.ambientPressure_sub_w_pos m.hzMax).le).trans_eq (mul_one _)⟩

theorem RelaxedPathControl.inertInput_intervalIntegrable [Fintype G] (α : RelaxedPathControl m T z)
    (hT : 0 ≤ T) (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) :
    IntervalIntegrable α.inertInput volume 0 T :=
  intervalIntegrable_Icc_of_bound (C := m.ambientPressure m.zMax - m.w) hT
    ((funext α.inertInput_def) ▸ (aestronglyMeasurable_oxygenQ hz_meas).mul
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun g _ =>
        (α.halpha_meas g).aestronglyMeasurable.mul aestronglyMeasurable_const))
    ((α.inertInput_ae_mem_Icc hz_range).mono fun _ ht => (Real.norm_of_nonneg ht.1).symm ▸ ht.2)

theorem RelaxedPathControl.doseRate_intervalIntegrable [Fintype G] (α : RelaxedPathControl m T z)
    (ext : OxygenDoseExt G m) (hT : 0 ≤ T)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) :
    IntervalIntegrable (α.doseRate ext) volume 0 T := by
  refine intervalIntegrable_Icc_of_bound (C := ext.chi (m.ambientPressure m.zMax - m.w)) hT
    ((funext (α.doseRate_def ext)) ▸ Finset.aestronglyMeasurable_fun_sum Finset.univ fun g _ =>
      (α.halpha_meas g).aestronglyMeasurable.mul (aestronglyMeasurable_doseRate ext hz_meas
        hz_range g)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, α.halpha_nonneg, α.halpha_sum]
    with t ht hnn hs
  rw [RelaxedPathControl.doseRate_def, Real.norm_of_nonneg (Finset.sum_nonneg fun g _ =>
    mul_nonneg (hnn g) (ext.doseRate_nonneg g (hz_range t ht).1))]
  exact (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
    (ext.doseRate_le g (hz_range t ht)) (hnn g)).trans_eq (by rw [← Finset.sum_mul, hs, one_mul])

theorem RelaxedPathControl.doseAccum_nonneg [Fintype G] (α : RelaxedPathControl m T z)
    (ext : OxygenDoseExt G m) (hT : 0 ≤ T)
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) : 0 ≤ α.doseAccum ext :=
  RelaxedPathControl.doseAccum_def α ext ▸ intervalIntegral.integral_nonneg_of_ae_restrict hT
    ((ae_restrict_mem measurableSet_Icc).mp (α.halpha_nonneg.mono fun t hnn ht =>
      Finset.sum_nonneg fun g _ => mul_nonneg (hnn g) (ext.doseRate_nonneg g (hz_range t ht).1)))

theorem RelaxedPathControl.doseAccum_sub_eq [Fintype G] (α β : RelaxedPathControl m T z)
    (ext : OxygenDoseExt G m) (hT : 0 ≤ T)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) : α.doseAccum ext - β.doseAccum ext =
      ∫ t in (0 : ℝ)..T, ∑ g : G, (α.alpha t g - β.alpha t g) * ext.doseRate g (z t) := by
  rw [doseAccum_def, doseAccum_def, ← intervalIntegral.integral_sub
    (α.doseRate_intervalIntegrable ext hT hz_meas hz_range)
    (β.doseRate_intervalIntegrable ext hT hz_meas hz_range)]
  congr 1; ext t; simp only [doseRate_def, ← Finset.sum_sub_distrib, sub_mul]

theorem RelaxedPathControl.tissueState_mem_nonnegOrthant [Fintype G] (α : RelaxedPathControl m T z)
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    α.tissueState t ∈ ODE.nonnegOrthant (Fin m.n) :=
  tissueState_def α t ▸ m.tissuePath_mem_nonnegOrthant ht.1 ((ae_mono (Measure.restrict_mono
    (Set.Icc_subset_Icc_right ht.2) le_rfl)) ((α.inertInput_ae_mem_Icc hz_range).mono fun _ h =>
      h.1))

theorem RelaxedPathControl.tissueState_continuousOn [Fintype G] (α : RelaxedPathControl m T z)
    (hT : 0 ≤ T) (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) :
    ContinuousOn α.tissueState (Set.Icc 0 T) := Set.uIcc_of_le hT ▸
  m.tissuePath_continuousOn (α.inertInput_intervalIntegrable hT hz_meas hz_range)

/-- Uniform Euclidean norm radius containing all feasible tissue states on `[0, T]`. -/
@[expose] noncomputable def tissueStateBound (m : DecompressionModel G) : ℝ :=
  ‖WithLp.toLp 2 (fun i : Fin m.n => max (m.pInit i) (m.ambientPressure m.zMax - m.w))‖
theorem tissueStateBound_nonneg (m : DecompressionModel G) :
    0 ≤ tissueStateBound m := norm_nonneg _

theorem RelaxedPathControl.norm_tissueState_le [Fintype G] (α : RelaxedPathControl m T z)
    (hT : 0 ≤ T) (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    α.tissueState t ∈ Metric.closedBall 0 (tissueStateBound m) := by
  rw [Metric.mem_closedBall, dist_zero_right, tissueStateBound, ← sq_le_sq₀ (norm_nonneg _)
    (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 := α.tissueState_mem_nonnegOrthant hz_range ht i
  have h1 := tissueCoord_mono ht.1 (m.rateConst_pos i).le
    ((α.inertInput_intervalIntegrable hT hz_meas hz_range).mono_set (Set.uIcc_of_le ht.1 ▸
      Set.uIcc_of_le hT ▸ Set.Icc_subset_Icc_right ht.2)) intervalIntegrable_const
    (le_max_left (m.pInit i) (m.ambientPressure m.zMax - m.w)) ((ae_mono (Measure.restrict_mono
      (Set.Icc_subset_Icc_right ht.2) le_rfl)) ((α.inertInput_ae_mem_Icc hz_range).mono fun _ h =>
        h.2))
  rw [tissueCoord_const] at h1
  have hle : α.tissueState t i ≤ max (m.pInit i) (m.ambientPressure m.zMax - m.w) := by
    rw [tissueState_def, m.tissuePath_apply]
    exact h1.trans (by linarith [mul_le_of_le_one_right (sub_nonneg.mpr (le_max_right (m.pInit i)
      (m.ambientPressure m.zMax - m.w))) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (m.rateConst_pos i).le) ht.1))])
  exact (sq_le_sq₀ h0 (h0.trans hle)).mpr hle

theorem exists_runningPenalty_uniform_bound (m : DecompressionModel G) :
    ∃ R_pen : ℝ, 0 ≤ R_pen ∧ ∀ z_val ∈ Set.Icc 0 m.zMax,
      ∀ P ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m.n)) (tissueStateBound m),
        m.runningPenalty z_val P ≤ R_pen := by
  refine ⟨∑ i : Fin m.n, m.phi i (tissueStateBound m / m.a i), Finset.sum_nonneg fun i _ =>
    m.hphi_nonneg i _ (div_nonneg (tissueStateBound_nonneg m) (m.ha_pos i).le),
    fun z_val hz P hP => runningPenalty_val m z_val P ▸ Finset.sum_le_sum fun i _ =>
      m.hphi_mono i (m.normOversat_nonneg i z_val (P i)) (div_nonneg (tissueStateBound_nonneg m)
        (m.ha_pos i).le) (max_le (div_nonneg (tissueStateBound_nonneg m) (m.ha_pos i).le) ?_)⟩
  have hPi : P i ≤ tissueStateBound m := (le_abs_self _).trans ((PiLp.norm_apply_le P i).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hP))
  exact (div_le_div_of_nonneg_right (by linarith [m.ceiling_pos i hz.1])
    (m.ceiling_pos i hz.1).le).trans (div_le_div_of_nonneg_left (tissueStateBound_nonneg m)
      (m.ha_pos i) (m.a_le_ceiling i hz.1))

theorem RelaxedPathControl.runningPenalty_intervalIntegrable [Fintype G]
    (α : RelaxedPathControl m T z) (hT : 0 ≤ T)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) :
    IntervalIntegrable (fun t => m.runningPenalty (z t) (α.tissueState t)) volume 0 T := by
  obtain ⟨R_pen, _, hR⟩ := exists_runningPenalty_uniform_bound m
  refine intervalIntegrable_Icc_of_bound (C := R_pen) hT (aestronglyMeasurable_runningPenalty_along
    hz_meas hz_range fun i => ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn.comp
      (α.tissueState_continuousOn hT hz_meas hz_range) fun _ _ => Set.mem_univ _).aemeasurable
      measurableSet_Icc) ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
  exact (Real.norm_of_nonneg (m.runningPenalty_nonneg _ _)).symm ▸ hR (z t) (hz_range t ht)
    (α.tissueState t) (α.norm_tissueState_le hT hz_meas hz_range ht)

theorem RelaxedPathControl.totalRisk_nonneg [Fintype G] (α : RelaxedPathControl m T z)
    (hT : 0 ≤ T) (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) : 0 ≤ α.totalRisk :=
  totalRisk_def α ▸ add_nonneg (intervalIntegral.integral_nonneg hT fun _ _ =>
    m.runningPenalty_nonneg _ _) (m.hpsi_nonneg _ (α.tissueState_mem_nonnegOrthant hz_range
      (Set.right_mem_Icc.mpr hT)))

theorem RelaxedPathControl.doseAccum_convexCombo [Fintype G] (α β : RelaxedPathControl m T z)
    (ext : OxygenDoseExt G m) (hT : 0 ≤ T)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (α.convexCombo β ha hb hab).doseAccum ext = a * α.doseAccum ext + b * β.doseAccum ext := by
  have hfun : (α.convexCombo β ha hb hab).doseRate ext =
      fun t => a * α.doseRate ext t + b * β.doseRate ext t := funext fun t => by
    simp only [doseRate_def, convexCombo_alpha, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
  rw [doseAccum_def, hfun, intervalIntegral.integral_add ((α.doseRate_intervalIntegrable ext hT
    hz_meas hz_range).const_mul a) ((β.doseRate_intervalIntegrable ext hT hz_meas
    hz_range).const_mul b), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]; rfl

theorem RelaxedPathControl.tissueState_convexCombo [Fintype G] (α β : RelaxedPathControl m T z)
    (hT : 0 ≤ T) (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (α.convexCombo β ha hb hab).tissueState t = a • α.tissueState t + b • β.tissueState t := by
  have hsub := Set.uIcc_of_le ht.1 ▸ Set.uIcc_of_le hT ▸ Set.Icc_subset_Icc_right ht.2
  have hq : (α.convexCombo β ha hb hab).inertInput =
      fun s => a * α.inertInput s + b * β.inertInput s := funext fun s => by
    simp only [inertInput_def, convexCombo_alpha, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]; ring
  ext i; simp only [tissueState_def, m.tissuePath_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, tissueCoord_val, hq]
  have hexp : ContinuousOn (fun s => Real.exp (-m.rateConst i * (t - s))) (Set.uIcc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).continuousOn
  rw [show (fun s => Real.exp (-m.rateConst i * (t - s)) * (a * α.inertInput s +
      b * β.inertInput s)) = fun s => a * (Real.exp (-m.rateConst i * (t - s)) *
        α.inertInput s) + b * (Real.exp (-m.rateConst i * (t - s)) * β.inertInput s) from
      funext fun _ => by ring, intervalIntegral.integral_add
    ((((α.inertInput_intervalIntegrable hT hz_meas hz_range).mono_set hsub).continuousOn_mul
      hexp).const_mul a)
    ((((β.inertInput_intervalIntegrable hT hz_meas hz_range).mono_set hsub).continuousOn_mul
      hexp).const_mul b), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linear_combination -(Real.exp (-m.rateConst i * t) * m.pInit i) * hab

theorem RelaxedPathControl.totalRisk_convexCombo_le [Fintype G] (α β : RelaxedPathControl m T z)
    (hT : 0 ≤ T) (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax)
    (hpsi : ConvexOn ℝ (ODE.nonnegOrthant (Fin m.n)) m.psi) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (α.convexCombo β ha hb hab).totalRisk ≤ a * α.totalRisk + b * β.totalRisk := by
  let γ := α.convexCombo β ha hb hab
  have hαi := α.runningPenalty_intervalIntegrable hT hz_meas hz_range
  have hβi := β.runningPenalty_intervalIntegrable hT hz_meas hz_range
  have hrun : ∫ t in (0 : ℝ)..T, m.runningPenalty (z t) (γ.tissueState t) ≤
      a * (∫ t in (0 : ℝ)..T, m.runningPenalty (z t) (α.tissueState t)) +
        b * (∫ t in (0 : ℝ)..T, m.runningPenalty (z t) (β.tissueState t)) := by
    rw [← intervalIntegral.integral_const_mul a, ← intervalIntegral.integral_const_mul b,
      ← intervalIntegral.integral_add (hαi.const_mul a) (hβi.const_mul b)]
    refine intervalIntegral.integral_mono_on hT (γ.runningPenalty_intervalIntegrable hT hz_meas
      hz_range) ((hαi.const_mul a).add (hβi.const_mul b)) fun t ht => ?_
    rw [tissueState_convexCombo α β hT hz_meas hz_range ha hb hab ht]
    simp only [runningPenalty_val, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => (m.hphi_mono i (m.normOversat_nonneg i _ _) (add_nonneg
      (mul_nonneg ha (m.normOversat_nonneg i _ _)) (mul_nonneg hb (m.normOversat_nonneg i _ _)))
      ?_).trans ((m.hphi_convex i).2 (m.normOversat_nonneg i _ _)
        (m.normOversat_nonneg i _ _) ha hb hab)
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (m.normOversat_convexOn i (z t)).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hterm : m.psi (γ.tissueState T) ≤
      a * m.psi (α.tissueState T) + b * m.psi (β.tissueState T) :=
    (tissueState_convexCombo α β hT hz_meas hz_range ha hb hab (Set.right_mem_Icc.mpr hT)) ▸ by
      simpa only [smul_eq_mul] using hpsi.2 (α.tissueState_mem_nonnegOrthant hz_range
        (Set.right_mem_Icc.mpr hT)) (β.tissueState_mem_nonnegOrthant hz_range
          (Set.right_mem_Icc.mpr hT)) ha hb hab
  simp only [totalRisk_def]; linarith
end BoundsAndConvexity

/-! ## Weak-* Compactness, Attainment, and Convexity of Value Function -/

section AttainmentAndConvexity
variable {G : Type*} {m : DecompressionModel G} {T : ℝ} {z : ℝ → ℝ}

theorem ae_measurable_depth_eq (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) : ∃ z' : ℝ → ℝ,
    Measurable z' ∧ (∀ t, z' t ∈ Set.Icc 0 m.zMax) ∧ z =ᵐ[volume.restrict (Set.Icc 0 T)] z' := by
  refine ⟨fun t => max 0 (min m.zMax (hz_meas.mk z t)),
    measurable_const.max (measurable_const.min hz_meas.measurable_mk),
    fun _ => ⟨le_max_left 0 _, max_le m.hzMax (min_le_left _ _)⟩, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hz_meas.ae_eq_mk] with t ht hmk
  have h1 := hz_range t ht; rw [← hmk, min_eq_right h1.2, max_eq_right h1.1]

private lemma integrableOn_exp_oxygenQ (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) (k : ℝ) (hk : 0 ≤ k) (t c : ℝ) :
    IntegrableOn ((Set.Ioc 0 t).indicator
      (fun s => Real.exp (-k * (t - s)) * oxygenQ m z s * c)) (Set.Icc 0 T) := by
  refine (integrableOn_const (C := (m.ambientPressure m.zMax - m.w) * |c|)
    (hs := measure_Icc_lt_top.ne)).mono' (((((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).continuousOn.aestronglyMeasurable
      measurableSet_Icc).mul (aestronglyMeasurable_oxygenQ hz_meas)).mul
      aestronglyMeasurable_const).indicator measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_)
  by_cases hs0 : s ∈ Set.Ioc 0 t
  · rw [Set.indicator_of_mem hs0, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (oxygenQ_nonneg (hz_range s hs).1), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hs0.2]))
      (oxygenQ_le (hz_range s hs)) (oxygenQ_nonneg (hz_range s hs).1) zero_le_one).trans_eq
      (one_mul _)) (abs_nonneg c)
  · rw [Set.indicator_of_notMem hs0, norm_zero]
    exact mul_nonneg (m.ambientPressure_sub_w_pos m.hzMax).le (abs_nonneg c)

private lemma weak_tendsto_tissueState [Fintype G] (hT : 0 ≤ T)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax)
    {α : ℕ → RelaxedPathControl m T z} {φ : ℕ → ℕ} {αLim : RelaxedPathControl m T z}
    (hint_weak : ∀ (g : G) (ψ : ℝ → ℝ), IntegrableOn ψ (Set.Icc 0 T) →
      Tendsto (fun r => ∫ t in (0 : ℝ)..T, (α (φ r)).alpha t g * ψ t) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, αLim.alpha t g * ψ t)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Tendsto (fun r => (α (φ r)).tissueState t) atTop (𝓝 (αLim.tissueState t)) := by
  have hcoord_eq (β : RelaxedPathControl m T z) (i : Fin m.n) : β.tissueState t i =
      Real.exp (-m.rateConst i * t) * m.pInit i + m.rateConst i * ∑ g : G, ∫ s in (0 : ℝ)..T,
        β.alpha s g * (Set.Ioc 0 t).indicator (fun s =>
          Real.exp (-m.rateConst i * (t - s)) * oxygenQ m z s * m.inertFrac g) s := by
    rw [RelaxedPathControl.tissueState_def, m.tissuePath_apply, tissueCoord_val]; congr 2
    have hsum_in : (fun s => Real.exp (-m.rateConst i * (t - s)) * β.inertInput s) =
        fun s => ∑ g : G, β.alpha s g * (Real.exp (-m.rateConst i * (t - s)) *
          oxygenQ m z s * m.inertFrac g) := funext fun s => by
      rw [RelaxedPathControl.inertInput_def, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
    have hterm_int (g : G) : IntervalIntegrable (fun s => β.alpha s g *
        (Real.exp (-m.rateConst i * (t - s)) * oxygenQ m z s * m.inertFrac g)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      have hb : IntegrableOn (fun x => β.alpha x g * (Set.Ioc 0 t).indicator (fun s =>
          Real.exp (-m.rateConst i * (t - s)) * oxygenQ m z s * m.inertFrac g) x) (Set.Icc 0 T) :=
        (integrableOn_exp_oxygenQ hz_meas hz_range (m.rateConst i) (m.rateConst_pos i).le t
          (m.inertFrac g)).bdd_mul (β.halpha_meas g).aestronglyMeasurable
          (β.halpha_nonneg.mp (β.halpha_sum.mono fun s hsum hnn =>
            (Real.norm_of_nonneg (hnn g)).symm ▸
              (Finset.single_le_sum (fun g' _ => hnn g') (Finset.mem_univ g)).trans_eq hsum))
      exact (hb.mono_set ((Set.Ioc_subset_Ioc_right ht.2).trans Set.Ioc_subset_Icc_self)).congr_fun
        (fun s hs => by simp [Set.indicator_of_mem hs]) measurableSet_Ioc
    rw [hsum_in, intervalIntegral.integral_finsetSum fun g _ => hterm_int g]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hind : (fun s => β.alpha s g * (Set.Ioc 0 t).indicator (fun s =>
        Real.exp (-m.rateConst i * (t - s)) * oxygenQ m z s * m.inertFrac g) s) =
        (Set.Ioc 0 t).indicator (fun s => β.alpha s g * (Real.exp (-m.rateConst i * (t - s)) *
          oxygenQ m z s * m.inertFrac g)) := by ext s; by_cases hs : s ∈ Set.Ioc 0 t <;> simp [hs]
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hT, hind,
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right ht.2)]
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun i => ?_)
  change Tendsto (fun r => (α (φ r)).tissueState t i) atTop (𝓝 (αLim.tissueState t i))
  simp_rw [hcoord_eq _ i]
  exact tendsto_const_nhds.add ((tendsto_finsetSum Finset.univ fun g _ => hint_weak g _
    (integrableOn_exp_oxygenQ hz_meas hz_range (m.rateConst i) (m.rateConst_pos i).le t
      (m.inertFrac g))).const_mul _)

private lemma weak_tendsto_totalRisk [Fintype G] (hT : 0 ≤ T)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax)
    {α : ℕ → RelaxedPathControl m T z} {φ : ℕ → ℕ} {αLim : RelaxedPathControl m T z}
    (hstate : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun r => (α (φ r)).tissueState t) atTop (𝓝 (αLim.tissueState t))) :
    Tendsto (fun r => (α (φ r)).totalRisk) atTop (𝓝 αLim.totalRisk) := by
  obtain ⟨R_pen, _, hR⟩ := exists_runningPenalty_uniform_bound m
  have hrun : Tendsto (fun r => ∫ t in (0 : ℝ)..T, m.runningPenalty (z t) ((α (φ r)).tissueState t))
      atTop (𝓝 (∫ t in (0 : ℝ)..T, m.runningPenalty (z t) (αLim.tissueState t))) := by
    simp_rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine tendsto_integral_of_dominated_convergence (fun _ => R_pen)
      (fun r => ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
        ((α (φ r)).runningPenalty_intervalIntegrable hT hz_meas hz_range)).aestronglyMeasurable)
      (integrableOn_const (C := R_pen) (hs := measure_Icc_lt_top.ne))
      (fun r => (ae_restrict_mem measurableSet_Icc).mono fun t ht => (Real.norm_of_nonneg
        (m.runningPenalty_nonneg _ _)).symm ▸ hR (z t) (hz_range t ht) _
          ((α (φ r)).norm_tissueState_le hT hz_meas hz_range ht))
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
    have hcont : Continuous (fun P : EuclideanSpace ℝ (Fin m.n) => m.runningPenalty (z t) P) :=
      (funext fun P => runningPenalty_val m (z t) P) ▸ continuous_finsetSum Finset.univ fun i _ =>
        ((m.hphi_lip i).continuousOn).comp_continuous (continuous_const.max
          ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).div_const _)))
          fun _ => m.normOversat_nonneg i _ _
    exact (hcont.tendsto _).comp (hstate t ht)
  have hterm : Tendsto (fun r => m.psi ((α (φ r)).tissueState T)) atTop
      (𝓝 (m.psi (αLim.tissueState T))) :=
    (m.hpsi_cont (αLim.tissueState T) (αLim.tissueState_mem_nonnegOrthant hz_range
      (Set.right_mem_Icc.mpr hT))).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hstate T (Set.right_mem_Icc.mpr hT), Eventually.of_forall fun r =>
          (α (φ r)).tissueState_mem_nonnegOrthant hz_range (Set.right_mem_Icc.mpr hT)⟩)
  simpa only [RelaxedPathControl.totalRisk_def] using hrun.add hterm

private lemma ae_supp_of_weak_tendsto [Fintype G] {d : ℕ} (e : G ≃ Fin d) (hT : 0 ≤ T)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax)
    {α : ℕ → RelaxedPathControl m T z} {φ : ℕ → ℕ} {u_lim : ℝ → Fin d → ℝ}
    (hu_meas : AEStronglyMeasurable u_lim (volume.restrict (Set.Icc 0 T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), (∀ k, 0 ≤ u_lim t k) ∧ ∑ k, u_lim t k = 1)
    (hweak : ∀ (k : Fin d) (ψ : ℝ → ℝ), IntegrableOn ψ (Set.Icc 0 T) →
      Tendsto (fun r => ∫ t in (0 : ℝ)..T, (α (φ r)).alpha t (e.symm k) * ψ t) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, u_lim t k * ψ t))) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      ∀ g, ¬m.IsFeasibleGas (z t) g → hu_meas.mk u_lim t (e g) = 0 := by
  obtain ⟨z', hz'_meas, _, hz'_ae⟩ := ae_measurable_depth_eq hz_meas hz_range
  refine ae_all_iff.mpr fun g => ?_
  let A_g : Set ℝ := {t ∈ Set.Icc 0 T | ¬m.IsFeasibleGas (z' t) g}
  have hfeas_g : MeasurableSet {t : ℝ | m.IsFeasibleGas (z' t) g} := by
    have hzQ : Measurable fun t => m.ambientPressure (z' t) - m.w :=
      (measurable_const.add (measurable_const.mul hz'_meas)).sub measurable_const
    simp only [isFeasibleGas_val, ppO2_val, endDepth_val]
    exact (measurableSet_le measurable_const (measurable_const.mul hzQ)).inter
      ((measurableSet_le (measurable_const.mul hzQ) measurable_const).inter
        (measurableSet_le ((((measurable_const.mul hzQ).add measurable_const).sub
          measurable_const).div_const _) measurable_const))
  let ψ : ℝ → ℝ := A_g.indicator fun _ => (1 : ℝ)
  have hψ_int : IntegrableOn ψ (Set.Icc 0 T) :=
    (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).indicator
      (measurableSet_Icc.inter hfeas_g.compl)
  have hr0 (r : ℕ) : ∫ t in (0 : ℝ)..T, (α (φ r)).alpha t g * ψ t = 0 := by
    rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz'_ae, (α (φ r)).halpha_supp] with t hzt hsupp
    by_cases htA : t ∈ A_g
    · simp only [ψ, Set.indicator_of_mem htA, mul_one]; exact hsupp g (by rw [hzt]; exact htA.2)
    · have hψ0 : ψ t = 0 := Set.indicator_of_notMem htA _; rw [hψ0, mul_zero]; rfl
  have htw' : Tendsto (fun r => ∫ t in (0 : ℝ)..T, (α (φ r)).alpha t g * ψ t) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, u_lim t (e g) * ψ t)) := by
    simpa only [e.symm_apply_apply] using hweak (e g) ψ hψ_int
  have hlim_zero := tendsto_nhds_unique (by simpa only [hr0] using htw') tendsto_const_nhds
  have hprod_int : IntegrableOn (fun t => u_lim t (e g) * ψ t) (Set.Icc 0 T) :=
    (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).mono'
      (((continuous_apply (e g)).comp_aestronglyMeasurable hu_meas).mul
        hψ_int.aestronglyMeasurable) (hu_mem.mono fun t ht => by
          have h1 : u_lim t (e g) ≤ 1 := (Finset.single_le_sum (fun j _ => ht.1 j)
            (Finset.mem_univ (e g))).trans_eq ht.2
          by_cases htA : t ∈ A_g <;> simp [ψ, htA, Real.norm_of_nonneg (ht.1 (e g)), h1])
  have hprod_nn : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), 0 ≤ u_lim t (e g) * ψ t :=
    hu_mem.mono fun t ht => by by_cases htA : t ∈ A_g <;> simp [ψ, htA, ht.1 (e g)]
  rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hlim_zero
  filter_upwards [ae_restrict_mem measurableSet_Icc, hu_meas.ae_eq_mk.symm, hz'_ae,
    (integral_eq_zero_iff_of_nonneg_ae hprod_nn hprod_int).mp hlim_zero]
    with t ht hmk hzt h0 hnf
  have htA : t ∈ A_g := ⟨ht, by rwa [← hzt]⟩
  simp only [Pi.zero_apply, ψ, Set.indicator_of_mem htA, mul_one] at h0
  rw [show hu_meas.mk u_lim t (e g) = u_lim t (e g) from congrFun hmk (e g), h0]

/-- Weak-* sequential compactness of `RelaxedPathControl` (`thm:oxygen-shadow`). -/
theorem exists_subseq_weak_tendsto_relaxedPathControl [Fintype G] (ext : OxygenDoseExt G m)
    (hT : 0 ≤ T) (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) (α : ℕ → RelaxedPathControl m T z) :
    ∃ (φ : ℕ → ℕ) (αLim : RelaxedPathControl m T z),
      StrictMono φ ∧ Tendsto (fun r => (α (φ r)).doseAccum ext) atTop (𝓝 (αLim.doseAccum ext)) ∧
      (∀ t ∈ Set.Icc 0 T, Tendsto (fun r => (α (φ r)).tissueState t) atTop
        (𝓝 (αLim.tissueState t))) ∧
      Tendsto (fun r => (α (φ r)).totalRisk) atTop (𝓝 αLim.totalRisk) := by
  classical
  let d := Fintype.card G; let e : G ≃ Fin d := Fintype.equivFin G
  let U : Set (Fin d → ℝ) := {v | (∀ k, 0 ≤ v k) ∧ ∑ k, v k = 1}
  have hU_closed : IsClosed U := (show U = (⋂ k : Fin d, {v : Fin d → ℝ | 0 ≤ v k}) ∩
      {v : Fin d → ℝ | ∑ k, v k = 1} by ext v; simp [U]) ▸
    (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)).inter
      (isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const)
  have hU_comp : IsCompact U := (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    hU_closed fun v hv k _ => ⟨hv.1 k, (Finset.single_le_sum (fun j _ => hv.1 j)
      (Finset.mem_univ k)).trans_eq hv.2⟩
  have hU_conv : Convex ℝ U := fun v hv w hw a b ha hb hab => ⟨fun k =>
    add_nonneg (mul_nonneg ha (hv.1 k)) (mul_nonneg hb (hw.1 k)), by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hv.2, hw.2, mul_one, hab]⟩
  obtain ⟨φ, u_lim, hφ_mono, hu_meas, hu_mem, hweak⟩ :=
    Dynamics.exists_subseq_weak_tendsto_mem_convex hT hU_comp hU_conv
      (fun j => (Measurable.of_eval fun k => (α j).halpha_meas (e.symm k)).aestronglyMeasurable)
      (fun j => (α j).halpha_nonneg.mp ((α j).halpha_sum.mono fun _ hsum hnn =>
        ⟨fun k => hnn (e.symm k), by simpa only [e.symm.sum_comp] using hsum⟩))
  let αLim : RelaxedPathControl m T z :=
    { alpha := fun t g => hu_meas.mk u_lim t (e g)
      halpha_meas := fun g =>
        (continuous_apply (e g)).measurable.comp hu_meas.stronglyMeasurable_mk.measurable
      halpha_nonneg := (hu_mem.and hu_meas.ae_eq_mk.symm).mono fun _ ⟨ht, hmk⟩ g =>
        congrFun hmk (e g) ▸ ht.1 (e g)
      halpha_sum := (hu_mem.and hu_meas.ae_eq_mk.symm).mono fun _ ⟨ht, hmk⟩ => by
        rw [Finset.sum_congr rfl fun g _ => congrFun hmk (e g), e.sum_comp]; exact ht.2
      halpha_supp := ae_supp_of_weak_tendsto e hT hz_meas hz_range hu_meas hu_mem hweak }
  have hint_weak (g : G) (ψ : ℝ → ℝ) (hψ : IntegrableOn ψ (Set.Icc 0 T)) :
      Tendsto (fun r => ∫ t in (0 : ℝ)..T, (α (φ r)).alpha t g * ψ t) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, αLim.alpha t g * ψ t)) := by
    have hlim_eq : ∫ t in (0 : ℝ)..T, u_lim t (e g) * ψ t =
        ∫ t in (0 : ℝ)..T, αLim.alpha t g * ψ t := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact integral_congr_ae (hu_meas.ae_eq_mk.mono fun _ ht => by
        simp only [αLim]; rw [congrFun ht (e g)])
    simpa only [e.symm_apply_apply, hlim_eq] using hweak (e g) ψ hψ
  have hdose : Tendsto (fun r => (α (φ r)).doseAccum ext) atTop (𝓝 (αLim.doseAccum ext)) := by
    have hsum_eq (β : RelaxedPathControl m T z) : β.doseAccum ext =
        ∑ g : G, ∫ t in (0 : ℝ)..T, β.alpha t g * ext.doseRate g (z t) := by
      rw [RelaxedPathControl.doseAccum_def]; simp only [RelaxedPathControl.doseRate_def]
      refine intervalIntegral.integral_finsetSum fun g _ =>
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
          ((integrableOn_doseRate ext hz_meas hz_range g).bdd_mul
            (β.halpha_meas g).aestronglyMeasurable (β.halpha_nonneg.mp (β.halpha_sum.mono fun t
              hsum hnn => (Real.norm_of_nonneg (hnn g)).symm ▸ (Finset.single_le_sum
                (fun g' _ => hnn g') (Finset.mem_univ g)).trans_eq hsum)))
    simp_rw [hsum_eq]; exact tendsto_finsetSum Finset.univ fun g _ =>
      hint_weak g _ (integrableOn_doseRate ext hz_meas hz_range g)
  have hstate : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun r => (α (φ r)).tissueState t) atTop (𝓝 (αLim.tissueState t)) :=
    fun _ ht => weak_tendsto_tissueState hT hz_meas hz_range hint_weak ht
  exact ⟨φ, αLim, hφ_mono, hdose, hstate, weak_tendsto_totalRisk hT hz_meas hz_range hstate⟩

/-- Existence of a measurable feasible relaxed path control along `(T, z)`. -/
theorem exists_relaxedPathControl [Fintype G] (m : DecompressionModel G)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) :
    Nonempty (RelaxedPathControl m T z) := by
  classical
  obtain ⟨z', hz'_meas, hz'_range, hz'_ae⟩ := ae_measurable_depth_eq hz_meas hz_range
  obtain ⟨g, hg_meas, hg_feas⟩ :=
    @exists_measurable_gas_selection G _ ⊤ m T z' hz'_meas fun t _ => hz'_range t
  refine ⟨RelaxedPathControl.ofPureSelector g (fun g' => @hg_meas {g'} trivial) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hz'_ae] with t ht hzt
  rw [hzt]; exact hg_feas t ht

/-- Attainment of the minimum risk `oxygenValueFn m T z ext c` (`thm:oxygen-shadow`). -/
theorem oxygenValueFn_attained [Fintype G] (ext : OxygenDoseExt G m)
    (hT : 0 ≤ T) (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax)
    {c : ℝ} (hc : c ∈ oxygenFeasibleDoses m T z ext) :
    ∃ αStar : RelaxedPathControl m T z,
      αStar.doseAccum ext ≤ c ∧ αStar.totalRisk = oxygenValueFn m T z ext c := by
  let S : Set ℝ := {R : ℝ | ∃ α : RelaxedPathControl m T z, α.doseAccum ext ≤ c ∧ α.totalRisk = R}
  obtain ⟨α₀, hα₀⟩ := hc
  have hS_ne : S.Nonempty := ⟨α₀.totalRisk, α₀, hα₀, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨α, _, h⟩ => h ▸ α.totalRisk_nonneg hT hz_range⟩
  have hstep (k : ℕ) : ∃ α : RelaxedPathControl m T z,
      α.doseAccum ext ≤ c ∧ α.totalRisk < sInf S + 1 / ((k : ℝ) + 1) :=
    let ⟨_, ⟨α, hαd, hαr⟩, hlt⟩ := exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right (sInf S) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    ⟨α, hαd, hαr ▸ hlt⟩
  choose α hα_dose hα_risk using hstep
  obtain ⟨φ, αLim, hφ_mono, hdose_lim, _, hrisk_lim⟩ :=
    exists_subseq_weak_tendsto_relaxedPathControl ext hT hz_meas hz_range α
  have hdose : αLim.doseAccum ext ≤ c :=
    le_of_tendsto hdose_lim (Eventually.of_forall fun r => hα_dose (φ r))
  have hupper : Tendsto (fun r => sInf S + 1 / ((φ r : ℝ) + 1)) atTop (𝓝 (sInf S)) := by
    have h0 : Tendsto (fun r : ℕ => ((φ r : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
        hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    simpa only [one_div, add_zero] using tendsto_const_nhds.add h0
  exact ⟨αLim, hdose, le_antisymm
    (le_of_tendsto_of_tendsto' hrisk_lim hupper fun r => (hα_risk (φ r)).le)
    (csInf_le hS_bdd ⟨αLim, hdose, rfl⟩)⟩

/-- Antitonicity of `oxygenValueFn m T z ext` on `oxygenFeasibleDoses m T z ext`. -/
theorem antitoneOn_oxygenValueFn [Fintype G] (ext : OxygenDoseExt G m)
    (hT : 0 ≤ T) (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) :
    AntitoneOn (oxygenValueFn m T z ext) (oxygenFeasibleDoses m T z ext) :=
  fun _ ⟨α₁, hα₁⟩ _ _ hc => csInf_le_csInf
    ⟨0, fun _ ⟨α, _, h⟩ => h ▸ α.totalRisk_nonneg hT hz_range⟩
    ⟨α₁.totalRisk, α₁, hα₁, rfl⟩ fun _ ⟨α, hαd, hαr⟩ => ⟨α, hαd.trans hc, hαr⟩

/-- Convexity of `oxygenFeasibleDoses m T z ext`. -/
theorem convex_oxygenFeasibleDoses [Fintype G] (m : DecompressionModel G) (ext : OxygenDoseExt G m)
    (hT : 0 ≤ T) (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) :
    Convex ℝ (oxygenFeasibleDoses m T z ext) := fun _ ⟨α₁, h₁⟩ _ ⟨α₂, h₂⟩ a b ha hb hab =>
  ⟨α₁.convexCombo α₂ ha hb hab, by
    rw [α₁.doseAccum_convexCombo α₂ ext hT hz_meas hz_range ha hb hab]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)⟩

/-- Convexity of `oxygenValueFn m T z ext` on `oxygenFeasibleDoses m T z ext`. -/
theorem convexOn_oxygenValueFn [Fintype G] (ext : OxygenDoseExt G m)
    (hT : 0 ≤ T) (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax)
    (hpsi : ConvexOn ℝ (ODE.nonnegOrthant (Fin m.n)) m.psi) :
    ConvexOn ℝ (oxygenFeasibleDoses m T z ext) (oxygenValueFn m T z ext) := by
  refine ⟨convex_oxygenFeasibleDoses m ext hT hz_meas hz_range,
    fun c₁ hc₁ c₂ hc₂ a b ha hb hab => ?_⟩
  obtain ⟨α₁, hd₁, hr₁⟩ := oxygenValueFn_attained ext hT hz_meas hz_range hc₁
  obtain ⟨α₂, hd₂, hr₂⟩ := oxygenValueFn_attained ext hT hz_meas hz_range hc₂
  let γ := α₁.convexCombo α₂ ha hb hab
  have hγ_dose : γ.doseAccum ext ≤ a * c₁ + b * c₂ := by
    rw [α₁.doseAccum_convexCombo α₂ ext hT hz_meas hz_range ha hb hab]
    exact add_le_add (mul_le_mul_of_nonneg_left hd₁ ha) (mul_le_mul_of_nonneg_left hd₂ hb)
  calc oxygenValueFn m T z ext (a • c₁ + b • c₂)
      ≤ γ.totalRisk := csInf_le ⟨0, fun _ ⟨α, _, h⟩ => h ▸ α.totalRisk_nonneg hT hz_range⟩
        ⟨γ, hγ_dose, rfl⟩
    _ ≤ a * α₁.totalRisk + b * α₂.totalRisk :=
        α₁.totalRisk_convexCombo_le α₂ hT hz_meas hz_range hpsi ha hb hab
    _ = a • oxygenValueFn m T z ext c₁ + b • oxygenValueFn m T z ext c₂ := by
        simp only [smul_eq_mul, hr₁, hr₂]
end AttainmentAndConvexity

/-! ## Backward Costate ODE and Adjoint Variational Identity -/

section AdjointCostate

/-- Backward tissue costate `p_i(t)` (`eq:oxygen-costate-positive`). -/
@[expose] noncomputable def oxygenCostate (k : ℝ) (gr : ℝ → ℝ) (gpsi T t : ℝ) : ℝ :=
  Real.exp (-k * (T - t)) * gpsi + ∫ s in t..T, Real.exp (-k * (s - t)) * gr s
theorem oxygenCostate_def (k : ℝ) (gr : ℝ → ℝ) (gpsi T t : ℝ) : oxygenCostate k gr gpsi T t =
    Real.exp (-k * (T - t)) * gpsi + ∫ s in t..T, Real.exp (-k * (s - t)) * gr s := rfl
@[simp] theorem oxygenCostate_end (k : ℝ) (gr : ℝ → ℝ) (gpsi T : ℝ) :
    oxygenCostate k gr gpsi T T = gpsi := by simp [oxygenCostate]

theorem oxygenCostate_eq_exp_mul (k : ℝ) (gr : ℝ → ℝ) (gpsi T t : ℝ) :
    oxygenCostate k gr gpsi T t = Real.exp (k * t) *
      (Real.exp (-k * T) * gpsi + ∫ s in t..T, Real.exp (-k * s) * gr s) := by
  have h1 : Real.exp (-k * (T - t)) * gpsi = Real.exp (k * t) * (Real.exp (-k * T) * gpsi) := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have h2 : (fun s => Real.exp (-k * (s - t)) * gr s) =
      fun s => Real.exp (k * t) * (Real.exp (-k * s) * gr s) := funext fun s => by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [oxygenCostate_def, h1, h2, intervalIntegral.integral_const_mul, mul_add]

private lemma oxygenCostate_hasDerivAt_of_integral {k : ℝ} {gr : ℝ → ℝ} {gpsi T t : ℝ}
    (hI : HasDerivAt (fun u => ∫ s in T..u, Real.exp (-k * s) * gr s)
      (Real.exp (-k * t) * gr t) t) :
    HasDerivAt (oxygenCostate k gr gpsi T) (k * oxygenCostate k gr gpsi T t - gr t) t := by
  have hfun : (fun u => ∫ s in u..T, Real.exp (-k * s) * gr s) =
      fun u => - ∫ s in T..u, Real.exp (-k * s) * gr s :=
    funext fun u => intervalIntegral.integral_symm T u
  have hI' : HasDerivAt (fun u => ∫ s in u..T, Real.exp (-k * s) * gr s)
      (-(Real.exp (-k * t) * gr t)) t := hfun ▸ hI.neg
  convert ((((hasDerivAt_id' t).const_mul k).exp).mul
    (hI'.const_add (Real.exp (-k * T) * gpsi))).congr_of_eventuallyEq
    (Eventually.of_forall (oxygenCostate_eq_exp_mul k gr gpsi T)) using 1
  rw [oxygenCostate_eq_exp_mul]
  have hexp : Real.exp (k * t) * Real.exp (-k * t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination gr t * hexp

theorem absolutelyContinuousOnInterval_oxygenCostate {k : ℝ} {gr : ℝ → ℝ} {gpsi T : ℝ}
    (hgr : IntervalIntegrable gr volume 0 T) :
    AbsolutelyContinuousOnInterval (oxygenCostate k gr gpsi T) 0 T := by
  have hf : IntervalIntegrable (fun s => Real.exp (-k * s) * gr s) volume 0 T :=
    hgr.continuousOn_mul (Real.continuous_exp.comp
      ((continuous_const (y := -k)).mul continuous_id)).continuousOn
  have hfun : (fun t => ∫ s in t..T, Real.exp (-k * s) * gr s) =
      fun t => - ∫ s in T..t, Real.exp (-k * s) * gr s :=
    funext fun t => intervalIntegral.integral_symm T t
  have hac_int : AbsolutelyContinuousOnInterval
      (fun t => ∫ s in t..T, Real.exp (-k * s) * gr s) 0 T :=
    hfun ▸ (hf.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc).neg
  exact (((Real.contDiff_exp.comp (contDiff_const.mul
    contDiff_id)).contDiffOn.absolutelyContinuousOnInterval).mul
    ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.add hac_int)).congr
      fun t _ => (oxygenCostate_eq_exp_mul k gr gpsi T t).symm

theorem continuousOn_oxygenCostate {k : ℝ} {gr : ℝ → ℝ} {gpsi T : ℝ}
    (hgr : IntervalIntegrable gr volume 0 T) :
    ContinuousOn (oxygenCostate k gr gpsi T) (Set.uIcc 0 T) :=
  (absolutelyContinuousOnInterval_oxygenCostate hgr).continuousOn

theorem ae_hasDerivAt_oxygenCostate {k : ℝ} {gr : ℝ → ℝ} {gpsi T : ℝ}
    (hgr : IntervalIntegrable gr volume 0 T) : ∀ᵐ t, t ∈ Set.uIcc 0 T →
      HasDerivAt (oxygenCostate k gr gpsi T) (k * oxygenCostate k gr gpsi T t - gr t) t :=
  (hgr.continuousOn_mul (Real.continuous_exp.comp (continuous_const.mul
    continuous_id)).continuousOn).ae_hasDerivAt_integral.mono fun _ ht hm =>
    oxygenCostate_hasDerivAt_of_integral (ht hm T right_mem_uIcc)

theorem hasDerivAt_oxygenCostate_of_continuousAt {k : ℝ} {gr : ℝ → ℝ} {gpsi T t : ℝ}
    (hgr : IntervalIntegrable gr volume t T) (hm : StronglyMeasurableAtFilter gr (𝓝 t))
    (hc : ContinuousAt gr t) :
    HasDerivAt (oxygenCostate k gr gpsi T) (k * oxygenCostate k gr gpsi T t - gr t) t := by
  let ⟨s, hs, hqs⟩ := hm
  let he : ℝ → ℝ := fun u => Real.exp (-k * u)
  have he_cont : Continuous he := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact oxygenCostate_hasDerivAt_of_integral (intervalIntegral.integral_hasDerivAt_right
    (hgr.symm.continuousOn_mul he_cont.continuousOn) ⟨s, hs, he_cont.aestronglyMeasurable.mul hqs⟩
    (he_cont.continuousAt.mul hc))

theorem oxygenCostate_nonneg {k : ℝ} {gr : ℝ → ℝ} {gpsi T t : ℝ} (ht : t ≤ T) (hgpsi : 0 ≤ gpsi)
    (hgr : ∀ᵐ s ∂volume.restrict (Set.Icc t T), 0 ≤ gr s) : 0 ≤ oxygenCostate k gr gpsi T t :=
  oxygenCostate_def k gr gpsi T t ▸ add_nonneg (mul_nonneg (Real.exp_pos _).le hgpsi)
    (intervalIntegral.integral_nonneg_of_ae_restrict ht
      (hgr.mono fun _ hs => mul_nonneg (Real.exp_pos _).le hs))

/-- Adjoint gas weighting factor `A(t) = Q(t) ∑_i k_i p_i(t)` (`thm:oxygen-shadow`). -/
@[expose] noncomputable def oxygenAdjointFactor {G : Type*} (m : DecompressionModel G) (z : ℝ → ℝ)
    (gr : ℝ → EuclideanSpace ℝ (Fin m.n)) (gpsi : EuclideanSpace ℝ (Fin m.n)) (T t : ℝ) : ℝ :=
  oxygenQ m z t * ∑ i : Fin m.n, m.rateConst i *
    oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T t
theorem oxygenAdjointFactor_def {G : Type*} (m : DecompressionModel G) (z : ℝ → ℝ)
    (gr : ℝ → EuclideanSpace ℝ (Fin m.n)) (gpsi : EuclideanSpace ℝ (Fin m.n)) (T t : ℝ) :
    oxygenAdjointFactor m z gr gpsi T t = oxygenQ m z t * ∑ i : Fin m.n, m.rateConst i *
      oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T t := rfl

theorem oxygenAdjointFactor_nonneg {G : Type*} (m : DecompressionModel G) {z : ℝ → ℝ}
    {gr : ℝ → EuclideanSpace ℝ (Fin m.n)} {gpsi : EuclideanSpace ℝ (Fin m.n)} {T t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (hz : 0 ≤ z t)
    (hgr : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), ∀ i, 0 ≤ gr s i) (hgpsi : ∀ i, 0 ≤ gpsi i) :
    0 ≤ oxygenAdjointFactor m z gr gpsi T t :=
  oxygenAdjointFactor_def m z gr gpsi T t ▸ mul_nonneg (oxygenQ_nonneg hz)
    (Finset.sum_nonneg fun i _ => mul_nonneg (m.rateConst_pos i).le
      (oxygenCostate_nonneg ht.2 (hgpsi i) ((ae_mono (Measure.restrict_mono
        (Set.Icc_subset_Icc_left ht.1) le_rfl)) (hgr.mono fun _ h => h i))))

theorem intervalIntegrable_oxygenAdjointFactor {G : Type*} (m : DecompressionModel G)
    {T : ℝ} {z : ℝ → ℝ} (hT : 0 ≤ T)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax)
    {gr : ℝ → EuclideanSpace ℝ (Fin m.n)} (hgr : IntervalIntegrable gr volume 0 T)
    (gpsi : EuclideanSpace ℝ (Fin m.n)) :
    IntervalIntegrable (oxygenAdjointFactor m z gr gpsi T) volume 0 T := by
  have hgr_i (i : Fin m.n) : IntervalIntegrable (fun t => gr t i) volume 0 T :=
    intervalIntegrable_iff.mpr ((EuclideanSpace.proj (𝕜 := ℝ) i :
      EuclideanSpace ℝ (Fin m.n) →L[ℝ] ℝ).integrable_comp hgr.def')
  have hsum : ContinuousOn (fun t => ∑ i : Fin m.n, m.rateConst i *
      oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T t) (Set.Icc 0 T) :=
    continuousOn_finsetSum Finset.univ fun i _ => continuousOn_const.mul
      (Set.uIcc_of_le hT ▸ continuousOn_oxygenCostate (hgr_i i))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hsum
  refine intervalIntegrable_Icc_of_bound (C := (m.ambientPressure m.zMax - m.w) * max 0 C) hT
    ((funext (oxygenAdjointFactor_def m z gr gpsi T)) ▸ (aestronglyMeasurable_oxygenQ hz_meas).mul
      (hsum.aestronglyMeasurable measurableSet_Icc)) ((ae_restrict_mem measurableSet_Icc).mono
        fun t ht => ?_)
  rw [oxygenAdjointFactor_def, norm_mul, Real.norm_of_nonneg (oxygenQ_nonneg (hz_range t ht).1)]
  exact mul_le_mul (oxygenQ_le (hz_range t ht)) ((hC t ht).trans (le_max_right 0 C))
    (norm_nonneg _) (m.ambientPressure_sub_w_pos m.hzMax).le

/-- Exact adjoint integration-by-parts identity linking tissue-space variations of `(r, Ψ)` to the
gas-simplex Hamiltonian variation weighted by `A(t)` (`thm:oxygen-shadow`). -/
theorem variational_adjoint_identity {G : Type*} {m : DecompressionModel G} [Fintype G]
    {T : ℝ} {z : ℝ → ℝ} (hT : 0 ≤ T)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Icc 0 T)))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax)
    {gr : ℝ → EuclideanSpace ℝ (Fin m.n)} (hgr : IntervalIntegrable gr volume 0 T)
    (gpsi : EuclideanSpace ℝ (Fin m.n)) (α αStar : RelaxedPathControl m T z) :
    (∫ t in (0 : ℝ)..T, ⟪gr t, α.tissueState t - αStar.tissueState t⟫_ℝ) +
        ⟪gpsi, α.tissueState T - αStar.tissueState T⟫_ℝ =
      ∫ t in (0 : ℝ)..T, oxygenAdjointFactor m z gr gpsi T t *
        ∑ g : G, (α.alpha t g - αStar.alpha t g) * m.inertFrac g := by
  have hiα := α.inertInput_intervalIntegrable hT hz_meas hz_range
  have hiS := αStar.inertInput_intervalIntegrable hT hz_meas hz_range
  have hδq_int := hiα.sub hiS
  have hgr_i (i : Fin m.n) : IntervalIntegrable (fun t => gr t i) volume 0 T :=
    intervalIntegrable_iff.mpr ((EuclideanSpace.proj (𝕜 := ℝ) i :
      EuclideanSpace ℝ (Fin m.n) →L[ℝ] ℝ).integrable_comp hgr.def')
  have hcoord (i : Fin m.n) :
      (∫ t in (0 : ℝ)..T, gr t i * (α.tissueState t i - αStar.tissueState t i)) +
          gpsi i * (α.tissueState T i - αStar.tissueState T i) =
        ∫ t in (0 : ℝ)..T, m.rateConst i *
          oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T t *
          (α.inertInput t - αStar.inertInput t) := by
    let p := oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T
    let δP := fun t => α.tissueState t i - αStar.tissueState t i
    have hδ_eq : δP = fun t => tissueCoord (m.rateConst i) (m.pInit i) α.inertInput t -
        tissueCoord (m.rateConst i) (m.pInit i) αStar.inertInput t := funext fun t => by
      simp [δP, RelaxedPathControl.tissueState_def]
    have hδ_ac : AbsolutelyContinuousOnInterval δP 0 T := hδ_eq ▸
      (absolutelyContinuousOnInterval_tissueCoord hiα).sub
        (absolutelyContinuousOnInterval_tissueCoord hiS)
    have hibp := (absolutelyContinuousOnInterval_oxygenCostate (k := m.rateConst i)
      (gpsi := gpsi i) (hgr_i i)).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hδ_ac
      ((ae_hasDerivAt_oxygenCostate (hgr_i i)).mono fun _ ht hm => ht (Set.uIoc_subset_uIcc hm))
      (by filter_upwards [ae_hasDerivAt_tissueCoord (k := m.rateConst i) (p0 := m.pInit i) hiα,
            ae_hasDerivAt_tissueCoord (k := m.rateConst i) (p0 := m.pInit i) hiS] with t h1 h2 hm
          exact ((h1 (Set.uIoc_subset_uIcc hm)).sub (h2 (Set.uIoc_subset_uIcc
            hm))).congr_of_eventuallyEq (Eventually.of_forall (congrFun hδ_eq)))
    have hp_cont := continuousOn_oxygenCostate (k := m.rateConst i) (gpsi := gpsi i) (hgr_i i)
    have hint1 : IntervalIntegrable (fun t => m.rateConst i * (p t *
        (α.inertInput t - αStar.inertInput t))) volume 0 T :=
      ((hδq_int.continuousOn_mul hp_cont).const_mul (m.rateConst i)).congr fun t _ => by ring
    have hint2 : IntervalIntegrable (fun t => m.rateConst i * (p t * δP t)) volume 0 T :=
      ((hp_cont.mul hδ_ac.continuousOn).intervalIntegrable (μ := volume).const_mul
        (m.rateConst i)).congr fun _ _ => rfl
    have hfun1 : (fun t => p t * (m.rateConst i * (α.inertInput t - tissueCoord (m.rateConst i)
        (m.pInit i) α.inertInput t) - m.rateConst i * (αStar.inertInput t -
        tissueCoord (m.rateConst i) (m.pInit i) αStar.inertInput t))) =
        fun t => m.rateConst i * (p t * (α.inertInput t - αStar.inertInput t)) -
          m.rateConst i * (p t * δP t) := funext fun t => by
      simp only [p, δP, RelaxedPathControl.tissueState_def, m.tissuePath_apply]; ring
    have hfun2 : (fun t => (m.rateConst i * p t - gr t i) * δP t) =
        fun t => m.rateConst i * (p t * δP t) - gr t i * δP t := funext fun _ => by ring
    rw [hfun1, hfun2, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_sub hint2 ((hgr_i i).mul_continuousOn hδ_ac.continuousOn),
      show δP 0 = 0 by simp [δP, RelaxedPathControl.tissueState_def],
      oxygenCostate_end, mul_zero, sub_zero] at hibp
    rw [show (fun t => m.rateConst i * p t * (α.inertInput t - αStar.inertInput t)) =
      fun t => m.rateConst i * (p t * (α.inertInput t - αStar.inertInput t)) from
      funext fun _ => by ring]
    change (∫ t in (0 : ℝ)..T, gr t i * δP t) + gpsi i * δP T = _; linarith
  have hsum := Finset.sum_congr rfl fun (i : Fin m.n) (_ : i ∈ Finset.univ) => hcoord i
  have hgr_ts (i : Fin m.n) : IntervalIntegrable (fun t => gr t i *
      (α.tissueState t i - αStar.tissueState t i)) volume 0 T :=
    (hgr_i i).mul_continuousOn (((continuousOn_tissueCoord (k := m.rateConst i)
      (p0 := m.pInit i) hiα).sub (continuousOn_tissueCoord (k := m.rateConst i)
      (p0 := m.pInit i) hiS)).congr fun t _ => by simp [RelaxedPathControl.tissueState_def])
  have hco_int (i : Fin m.n) : IntervalIntegrable (fun t => m.rateConst i *
      oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T t *
      (α.inertInput t - αStar.inertInput t)) volume 0 T :=
    (hδq_int.continuousOn_mul ((continuousOn_oxygenCostate (k := m.rateConst i)
      (gpsi := gpsi i) (hgr_i i)).const_mul (m.rateConst i))).congr fun _ _ => by ring
  rw [Finset.sum_add_distrib, ← intervalIntegral.integral_finsetSum fun i _ => hgr_ts i,
    ← intervalIntegral.integral_finsetSum fun i _ => hco_int i] at hsum
  have hL : (∫ t in (0 : ℝ)..T, ⟪gr t, α.tissueState t - αStar.tissueState t⟫_ℝ) +
      ⟪gpsi, α.tissueState T - αStar.tissueState T⟫_ℝ = (∫ t in (0 : ℝ)..T, ∑ i : Fin m.n,
        gr t i * (α.tissueState t i - αStar.tissueState t i)) +
      ∑ i : Fin m.n, gpsi i * (α.tissueState T i - αStar.tissueState T i) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, mul_comm]
  have hR : (∫ t in (0 : ℝ)..T, ∑ i : Fin m.n, m.rateConst i *
        oxygenCostate (m.rateConst i) (fun s => gr s i) (gpsi i) T t *
        (α.inertInput t - αStar.inertInput t)) =
      ∫ t in (0 : ℝ)..T, oxygenAdjointFactor m z gr gpsi T t *
        ∑ g : G, (α.alpha t g - αStar.alpha t g) * m.inertFrac g := by
    congr 1; ext t; rw [oxygenAdjointFactor_def, ← Finset.sum_mul,
      RelaxedPathControl.inertInput_def, RelaxedPathControl.inertInput_def, ← mul_sub,
      ← Finset.sum_sub_distrib]; simp_rw [← sub_mul]; ring
  exact hL.trans (hsum.trans hR)
end AdjointCostate

end Papers.arxiv_2510_17551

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

import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gas Envelope Reduction and Zero Relaxation Gap

Section 3.3 of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `DecompressionModel.minInertFrac`, `DecompressionModel.IsMinInertGas`,
  `DecompressionModel.minInertGases`: pointwise minimum inert-fraction envelope and minimizing gas
  sets (`eq:gas-envelope`).
* `gasEnvelope_dominance_of_selector`, `gasEnvelope_dominance`, `gasEnvelope_pure_dominance`:
  pointwise dominance of minimum-inert pure selectors over relaxed and pure profiles
  (`thm:gas-envelope`).
* `gasEnvelope_scalarOptimal_of_relaxed`, `gasEnvelope_cappedOptimal_of_relaxed`,
  `gasEnvelope_scalar_zero_gap`, `gasEnvelope_capped_zero_gap`: optimality transfer and zero
  gas-relaxation value gap for `(P_λ)` and `(P_cap)` (`thm:gas-envelope`).

## Source correspondence

* `main.tex`: Section 3.3 (`eq:gas-envelope`, `thm:gas-envelope`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

/-! ## Gas Envelope Definitions -/

namespace DecompressionModel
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

/-- Pointwise minimum feasible inert gas fraction `F_I^{\min}(z)` (`eq:gas-envelope`). -/
@[expose] noncomputable def minInertFrac (z : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ g : G, m.IsFeasibleGas z g ∧ r = m.inertFrac g}

/-- Predicate stating that `g` attains the minimum feasible inert fraction at depth `z`. -/
@[expose] def IsMinInertGas (z : ℝ) (g : G) : Prop :=
  m.IsFeasibleGas z g ∧ ∀ g', m.IsFeasibleGas z g' → m.inertFrac g ≤ m.inertFrac g'

/-- Set of minimum-inert feasible gases `G_{\min}(z)` at depth `z` (`eq:gas-envelope`). -/
@[expose] def minInertGases (z : ℝ) : Set G := {g | m.IsMinInertGas z g}

/-- Defining formula for `minInertFrac`. -/
theorem minInertFrac_def (z : ℝ) :
    m.minInertFrac z = sInf {r : ℝ | ∃ g : G, m.IsFeasibleGas z g ∧ r = m.inertFrac g} := rfl

/-- Defining characterization of `IsMinInertGas`. -/
theorem isMinInertGas_def (z : ℝ) (g : G) :
    m.IsMinInertGas z g ↔
      m.IsFeasibleGas z g ∧ ∀ g', m.IsFeasibleGas z g' → m.inertFrac g ≤ m.inertFrac g' :=
  Iff.rfl

/-- Membership characterization for `minInertGases`. -/
@[simp] theorem mem_minInertGases_iff (z : ℝ) (g : G) :
    g ∈ m.minInertGases z ↔ m.IsMinInertGas z g := Iff.rfl

/-- Nonnegativity of `minInertFrac z` for every depth `z`. -/
theorem minInertFrac_nonneg (z : ℝ) : 0 ≤ m.minInertFrac z :=
  Real.sInf_nonneg fun _ ⟨g, _, h⟩ => h ▸ m.inertFrac_nonneg g

/-- Every feasible gas at depth `z` has inert fraction at least `m.minInertFrac z`. -/
theorem minInertFrac_le_inertFrac {z : ℝ} {g : G} (hg : m.IsFeasibleGas z g) :
    m.minInertFrac z ≤ m.inertFrac g :=
  csInf_le ⟨0, fun _ ⟨g', _, h'⟩ => h' ▸ m.inertFrac_nonneg g'⟩ ⟨g, hg, rfl⟩

/-- On `[0, Z_max]`, `minInertFrac z` is bounded above by `1`. -/
theorem minInertFrac_le_one {z : ℝ} (hz : z ∈ Set.Icc 0 m.zMax) : m.minInertFrac z ≤ 1 :=
  let ⟨g, hg⟩ := m.exists_feasibleGas hz
  (m.minInertFrac_le_inertFrac hg).trans (m.inertFrac_le_one g)

/-- Equivalence between `IsMinInertGas z g` and feasibility with `inertFrac g = minInertFrac z`. -/
theorem isMinInertGas_iff_eq_minInertFrac {z : ℝ} {g : G} :
    m.IsMinInertGas z g ↔ m.IsFeasibleGas z g ∧ m.inertFrac g = m.minInertFrac z :=
  ⟨fun ⟨hg, hmin⟩ => ⟨hg, le_antisymm
      (le_csInf ⟨m.inertFrac g, g, hg, rfl⟩ fun _ ⟨g', hg', he⟩ => he ▸ hmin g' hg')
      (m.minInertFrac_le_inertFrac hg)⟩,
   fun ⟨hg, he⟩ => ⟨hg, fun _ hg' => he ▸ m.minInertFrac_le_inertFrac hg'⟩⟩

section
variable {m}

/-- Every minimum-inert gas at depth `z` satisfies `m.inertFrac g = m.minInertFrac z`. -/
theorem IsMinInertGas.eq_minInertFrac {z : ℝ} {g : G} (hg : m.IsMinInertGas z g) :
    m.inertFrac g = m.minInertFrac z :=
  (m.isMinInertGas_iff_eq_minInertFrac.mp hg).2

/-- Every minimum-inert gas at depth `z` maximizes `fO2` among feasible gases at `z`. -/
theorem IsMinInertGas.fO2_max {z : ℝ} {g g' : G} (hg : m.IsMinInertGas z g)
    (hg' : m.IsFeasibleGas z g') : m.fO2 g' ≤ m.fO2 g := by
  have hle := hg.2 g' hg'
  rw [m.inertFrac_eq_one_sub, m.inertFrac_eq_one_sub] at hle
  linarith

/-- Any two minimum-inert gases at the same depth have identical `fO2` and `inertFrac`. -/
theorem IsMinInertGas.eq_fO2_of_isMinInertGas {z : ℝ} {g₁ g₂ : G} (h₁ : m.IsMinInertGas z g₁)
    (h₂ : m.IsMinInertGas z g₂) : m.fO2 g₁ = m.fO2 g₂ :=
  le_antisymm (h₂.fO2_max h₁.1) (h₁.fO2_max h₂.1)

end

/-- For finite `G` and `z ∈ [0, Z_max]`, some feasible gas attains `m.minInertFrac z`. -/
theorem exists_isFeasibleGas_eq_minInertFrac [Finite G] {z : ℝ} (hz : z ∈ Set.Icc 0 m.zMax) :
    ∃ g : G, m.IsFeasibleGas z g ∧ m.inertFrac g = m.minInertFrac z := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨g₀, hg₀⟩ := m.exists_feasibleGas hz
  obtain ⟨g, hgm, hgmin⟩ := (Finset.univ.filter fun g => m.IsFeasibleGas z g).exists_min_image
    m.inertFrac ⟨g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ g₀, hg₀⟩⟩
  have hg_feas : m.IsFeasibleGas z g := (Finset.mem_filter.mp hgm).2
  exact ⟨g, hg_feas, (m.isMinInertGas_iff_eq_minInertFrac.mp ⟨hg_feas, fun g' hg' =>
    hgmin g' (Finset.mem_filter.mpr ⟨Finset.mem_univ g', hg'⟩)⟩).2⟩

/-- For finite `G` and `z ∈ [0, Z_max]`, `m.minInertGases z` is nonempty. -/
theorem minInertGases_nonempty [Finite G] {z : ℝ} (hz : z ∈ Set.Icc 0 m.zMax) :
    (m.minInertGases z).Nonempty :=
  let ⟨g, hg, he⟩ := m.exists_isFeasibleGas_eq_minInertFrac hz
  ⟨g, m.isMinInertGas_iff_eq_minInertFrac.mpr ⟨hg, he⟩⟩

end DecompressionModel

/-! ## Gas-Envelope Dominance and Zero Relaxation Gap -/

section
variable {G : Type*} {m : DecompressionModel G}

/-- Defining formula for `PureProfile.drivingInput`. -/
theorem pure_drivingInput_eq [MeasurableSpace G] (p : PureProfile m) (t : ℝ) :
    p.drivingInput t = m.inspiredInert (p.g t) (p.z t) := rfl

/-- Defining formula for `PureProfile.tissueState`. -/
theorem pure_tissueState_eq [MeasurableSpace G] (p : PureProfile m) (t : ℝ) :
    p.tissueState t = m.tissuePath p.drivingInput t := rfl

/-- Defining formula for `PureProfile.totalRisk`. -/
theorem pure_totalRisk_eq [MeasurableSpace G] (p : PureProfile m) :
    p.totalRisk = (∫ t in (0 : ℝ)..p.horizon, m.runningPenalty (p.z t) (p.tissueState t)) +
      m.psi (p.tissueState p.horizon) := rfl

/-- Defining formula for `PureProfile.scalarCost`. -/
theorem pure_scalarCost_eq [MeasurableSpace G] (p : PureProfile m) (lam : ℝ) :
    p.scalarCost lam = p.horizon + lam * p.totalRisk := rfl

/-- Defining formula for `RelaxedProfile.drivingInput`. -/
theorem relaxed_drivingInput_eq [Fintype G] (p : RelaxedProfile m) (t : ℝ) :
    p.drivingInput t = ∑ g : G, p.alpha t g * m.inspiredInert g (p.z t) := rfl

/-- Defining formula for `RelaxedProfile.tissueState`. -/
theorem relaxed_tissueState_eq [Fintype G] (p : RelaxedProfile m) (t : ℝ) :
    p.tissueState t = m.tissuePath p.drivingInput t := rfl

/-- Defining formula for `RelaxedProfile.totalRisk`. -/
theorem relaxed_totalRisk_eq [Fintype G] (p : RelaxedProfile m) :
    p.totalRisk = (∫ t in (0 : ℝ)..p.horizon, m.runningPenalty (p.z t) (p.tissueState t)) +
      m.psi (p.tissueState p.horizon) := rfl

/-- Defining formula for `RelaxedProfile.scalarCost`. -/
theorem relaxed_scalarCost_eq [Fintype G] (p : RelaxedProfile m) (lam : ℝ) :
    p.scalarCost lam = p.horizon + lam * p.totalRisk := rfl

private lemma continuousOn_runningPenalty_path {u : ℝ} (p : DepthTrajectory m u) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 p.horizon) :
    ContinuousOn (fun t => m.runningPenalty (p.z t) (m.tissuePath q t)) (Set.Icc 0 p.horizon) := by
  have hz : ContinuousOn p.z (Set.Icc 0 p.horizon) := p.z_continuousOn
  have hP : ContinuousOn (m.tissuePath q) (Set.Icc 0 p.horizon) :=
    Set.uIcc_of_le p.hhorizon ▸ m.tissuePath_continuousOn hq
  have hpair : ContinuousOn (fun t => (p.z t, m.tissuePath q t)) (Set.Icc 0 p.horizon) :=
    hz.prodMk hP
  have hcomp : ContinuousOn
      ((fun zp : ℝ × EuclideanSpace ℝ (Fin m.n) => m.runningPenalty zp.1 zp.2) ∘
        fun t => (p.z t, m.tissuePath q t))
      (Set.Icc 0 p.horizon) :=
    m.runningPenalty_continuousOn.comp hpair fun t ht => ⟨(p.hz_range t ht).1, Set.mem_univ _⟩
  exact hcomp

/-- Interval integrability of the running penalty along any relaxed decompression profile. -/
theorem RelaxedProfile.runningPenalty_intervalIntegrable [Fintype G] (p : RelaxedProfile m) :
    IntervalIntegrable (fun t => m.runningPenalty (p.z t) (p.tissueState t))
      volume 0 p.horizon :=
  (Set.uIcc_of_le p.hhorizon ▸ continuousOn_runningPenalty_path p.toDepthTrajectory
    p.drivingInput_intervalIntegrable).intervalIntegrable

/-- Nonnegativity of `totalRisk` for any relaxed decompression profile. -/
theorem RelaxedProfile.totalRisk_nonneg [Fintype G] (p : RelaxedProfile m) : 0 ≤ p.totalRisk :=
  add_nonneg (intervalIntegral.integral_nonneg p.hhorizon fun t _ =>
      m.runningPenalty_nonneg (p.z t) (p.tissueState t))
    (m.hpsi_nonneg _ (p.tissueState_mem_nonnegOrthant (Set.right_mem_Icc.mpr p.hhorizon)))

/-- Horizon lower bound on scalarized cost `J_λ` for relaxed profiles with `0 ≤ λ`. -/
theorem RelaxedProfile.horizon_le_scalarCost [Fintype G] (p : RelaxedProfile m) {lam : ℝ}
    (hlam : 0 ≤ lam) : p.horizon ≤ p.scalarCost lam :=
  le_add_of_nonneg_right (mul_nonneg hlam p.totalRisk_nonneg)

/-- Pointwise dominance of any a.e. minimum-inert pure selector over any relaxed profile sharing
the same depth trajectory (`thm:gas-envelope`). -/
theorem gasEnvelope_dominance_of_selector [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (p : RelaxedProfile m) (pMin : PureProfile m)
    (hpath : pMin.toDepthTrajectory = p.toDepthTrajectory)
    (hmin : ∀ᵐ t ∂volume.restrict (Set.Icc 0 p.horizon),
      m.IsMinInertGas (p.z t) (pMin.g t)) :
    (∀ᵐ t ∂volume.restrict (Set.Icc 0 p.horizon),
      pMin.drivingInput t ≤ p.drivingInput t) ∧
    (∀ i : Fin m.n, ∀ t ∈ Set.Icc 0 p.horizon, pMin.tissueState t i ≤ p.tissueState t i) ∧
    pMin.totalRisk ≤ p.totalRisk ∧
    (∀ {lam : ℝ}, 0 ≤ lam → pMin.scalarCost lam ≤ p.scalarCost lam) := by
  have hhor : pMin.horizon = p.horizon := congrArg DepthTrajectory.horizon hpath
  have hz : pMin.z = p.z := congrArg DepthTrajectory.z hpath
  have hq : ∀ᵐ t ∂volume.restrict (Set.Icc 0 p.horizon),
      pMin.drivingInput t ≤ p.drivingInput t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hmin, p.halpha_nonneg, p.halpha_sum,
      p.halpha_supp] with t ht hg hnn hsum hsupp
    rw [pure_drivingInput_eq, hz, relaxed_drivingInput_eq, m.inspiredInert_val]
    have hp := (m.ambientPressure_sub_w_pos (p.hz_range t ht).1).le
    calc
      m.inertFrac (pMin.g t) * (m.ambientPressure (p.z t) - m.w)
          = (∑ g : G, p.alpha t g * m.inertFrac (pMin.g t)) *
              (m.ambientPressure (p.z t) - m.w) := by
              rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ (∑ g : G, p.alpha t g * m.inertFrac g) * (m.ambientPressure (p.z t) - m.w) := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun g _ => ?_) hp
          by_cases hfg : m.IsFeasibleGas (p.z t) g
          · exact mul_le_mul_of_nonneg_left (hg.2 g hfg) (hnn g)
          · simp [hsupp g hfg]
      _ = ∑ g : G, p.alpha t g * m.inspiredInert g (p.z t) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [m.inspiredInert_val]; ring
  have hP : ∀ i : Fin m.n, ∀ t ∈ Set.Icc 0 p.horizon,
      pMin.tissueState t i ≤ p.tissueState t i := by
    intro i t ht
    rw [pure_tissueState_eq, relaxed_tissueState_eq, m.tissuePath_apply, m.tissuePath_apply]
    have hq_t : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), pMin.drivingInput s ≤ p.drivingInput s :=
      (ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right ht.2) le_rfl)) hq
    exact tissueCoord_mono ht.1 (m.rateConst_pos i).le
      (pMin.drivingInput_intervalIntegrable.mono_set
        (by rw [Set.uIcc_of_le pMin.hhorizon, Set.uIcc_of_le ht.1, hhor]
            exact Set.Icc_subset_Icc_right ht.2))
      (p.drivingInput_intervalIntegrable.mono_set
        (by rw [Set.uIcc_of_le p.hhorizon, Set.uIcc_of_le ht.1]
            exact Set.Icc_subset_Icc_right ht.2))
      le_rfl hq_t
  have hrun : ∫ t in (0 : ℝ)..pMin.horizon, m.runningPenalty (pMin.z t) (pMin.tissueState t) ≤
      ∫ t in (0 : ℝ)..p.horizon, m.runningPenalty (p.z t) (p.tissueState t) := by
    rw [hhor]
    refine intervalIntegral.integral_mono_on p.hhorizon
      (hhor ▸ pMin.runningPenalty_intervalIntegrable) p.runningPenalty_intervalIntegrable
      fun t ht => ?_
    rw [hz]
    exact m.runningPenalty_mono_pressure (p.hz_range t ht).1 (fun i => hP i t ht)
  have hterm : m.psi (pMin.tissueState pMin.horizon) ≤ m.psi (p.tissueState p.horizon) := by
    rw [hhor]
    exact m.hpsi_mono _ _
      (hhor ▸ pMin.tissueState_mem_nonnegOrthant (hhor ▸ Set.right_mem_Icc.mpr p.hhorizon))
      fun i => hP i p.horizon (Set.right_mem_Icc.mpr p.hhorizon)
  have hrisk : pMin.totalRisk ≤ p.totalRisk := by
    rw [pure_totalRisk_eq, relaxed_totalRisk_eq]
    exact add_le_add hrun hterm
  exact ⟨hq, hP, hrisk, fun hlam => by
    rw [pure_scalarCost_eq, relaxed_scalarCost_eq, hhor]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrisk hlam)⟩

/-- Clamping of a depth trajectory `p.z` outside `[0, p.horizon]` into `[0, m.zMax]`. -/
@[expose] noncomputable def clampedPath {G : Type*} {m : DecompressionModel G} {u : ℝ}
    (p : DepthTrajectory m u) (t : ℝ) : ℝ :=
  p.z (max 0 (min t p.horizon))

/-- On `[0, p.horizon]`, `clampedPath p` agrees pointwise with `p.z`. -/
theorem clampedPath_eq_on {G : Type*} {m : DecompressionModel G} {u : ℝ}
    (p : DepthTrajectory m u) {t : ℝ} (ht : t ∈ Set.Icc 0 p.horizon) :
    clampedPath p t = p.z t :=
  congrArg p.z (by rw [min_eq_left ht.2, max_eq_right ht.1])

/-- Range containment `clampedPath p t ∈ [0, m.zMax]` for every `t : ℝ`. -/
theorem clampedPath_range {G : Type*} {m : DecompressionModel G} {u : ℝ}
    (p : DepthTrajectory m u) (t : ℝ) : clampedPath p t ∈ Set.Icc 0 m.zMax :=
  p.hz_range _ ⟨le_max_left _ _, max_le p.hhorizon (min_le_right _ _)⟩

/-- Global measurability of `clampedPath p`. -/
theorem clampedPath_measurable {G : Type*} {m : DecompressionModel G} {u : ℝ}
    (p : DepthTrajectory m u) : Measurable (clampedPath p) :=
  (p.z_continuousOn.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    fun _ => ⟨le_max_left _ _, max_le p.hhorizon (min_le_right _ _)⟩).measurable

/-- Existence of a measurable minimum-inert pure profile dominating any relaxed profile
(`thm:gas-envelope`). -/
theorem gasEnvelope_dominance [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (p : RelaxedProfile m) :
    ∃ pMin : PureProfile m, pMin.toDepthTrajectory = p.toDepthTrajectory ∧
      (∀ t ∈ Set.Icc 0 p.horizon, m.IsMinInertGas (p.z t) (pMin.g t)) ∧
      (∀ i : Fin m.n, ∀ t ∈ Set.Icc 0 p.horizon, pMin.tissueState t i ≤ p.tissueState t i) ∧
      pMin.totalRisk ≤ p.totalRisk ∧
      (∀ {lam : ℝ}, 0 ≤ lam → pMin.scalarCost lam ≤ p.scalarCost lam) := by
  obtain ⟨gMin, hgMin_meas, hgMin_prop⟩ := exists_measurable_gas_argmin m
    (clampedPath_measurable p.toDepthTrajectory)
    (fun t _ => clampedPath_range p.toDepthTrajectory t) (h := fun _ => m.inertFrac)
    (fun _ => measurable_const)
  have hmin_pt : ∀ t ∈ Set.Icc 0 p.horizon, m.IsMinInertGas (p.z t) (gMin t) := by
    intro t ht
    exact (m.isMinInertGas_def _ _).mpr
      (by simpa only [clampedPath_eq_on p.toDepthTrajectory ht] using hgMin_prop t ht)
  let pMin : PureProfile m :=
    { toDepthTrajectory := p.toDepthTrajectory
      g := gMin
      hg_meas := hgMin_meas
      hg_feas := (ae_restrict_mem measurableSet_Icc).mono fun t ht => (hmin_pt t ht).1 }
  have hdom := gasEnvelope_dominance_of_selector p pMin rfl
    ((ae_restrict_mem measurableSet_Icc).mono hmin_pt)
  exact ⟨pMin, rfl, hmin_pt, hdom.2.1, hdom.2.2.1, hdom.2.2.2⟩

/-- Pointwise dominance of a minimum-inert pure selector over any pure profile
(`thm:gas-envelope`). -/
theorem gasEnvelope_pure_dominance [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (p : PureProfile m) :
    ∃ pMin : PureProfile m, pMin.toDepthTrajectory = p.toDepthTrajectory ∧
      (∀ t ∈ Set.Icc 0 p.horizon, m.IsMinInertGas (p.z t) (pMin.g t)) ∧
      (∀ i : Fin m.n, ∀ t ∈ Set.Icc 0 p.horizon, pMin.tissueState t i ≤ p.tissueState t i) ∧
      pMin.totalRisk ≤ p.totalRisk ∧
      (∀ {lam : ℝ}, 0 ≤ lam → pMin.scalarCost lam ≤ p.scalarCost lam) := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨pMin, hpath, hmin, hP, hrisk, hcost⟩ := gasEnvelope_dominance p.toRelaxed
  refine ⟨pMin, hpath, hmin, fun i t ht => ?_, ?_, fun hlam => ?_⟩
  · simpa only [PureProfile.toRelaxed_tissueState] using hP i t ht
  · simpa only [PureProfile.toRelaxed_totalRisk] using hrisk
  · simpa only [PureProfile.toRelaxed_scalarCost] using hcost hlam

/-- Optimality transfer for `(P_λ)` from a relaxed optimal profile to an envelope pure profile. -/
theorem gasEnvelope_scalarOptimal_of_relaxed [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {lam : ℝ} (hlam : 0 ≤ lam) {p : RelaxedProfile m}
    (hp : IsRelaxedScalarOptimal lam p) :
    ∃ pMin : PureProfile m, pMin.toDepthTrajectory = p.toDepthTrajectory ∧
      (∀ t ∈ Set.Icc 0 p.horizon, m.IsMinInertGas (p.z t) (pMin.g t)) ∧
      IsScalarOptimal lam pMin ∧ pMin.scalarCost lam = p.scalarCost lam := by
  classical
  obtain ⟨pMin, hpath, hmin, _, _, hcost⟩ := gasEnvelope_dominance p
  have hle := hcost hlam
  have hge : p.scalarCost lam ≤ pMin.scalarCost lam := by
    simpa only [PureProfile.toRelaxed_scalarCost] using hp pMin.toRelaxed
  refine ⟨pMin, hpath, hmin, fun q => ?_, le_antisymm hle hge⟩
  exact hle.trans (by simpa only [PureProfile.toRelaxed_scalarCost] using hp q.toRelaxed)

/-- Optimality transfer for `(P_cap)` from a relaxed optimal profile to an envelope pure profile. -/
theorem gasEnvelope_cappedOptimal_of_relaxed [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {rho : ℝ} {p : RelaxedProfile m}
    (hp : IsRelaxedCappedOptimal rho p) :
    ∃ pMin : PureProfile m, pMin.toDepthTrajectory = p.toDepthTrajectory ∧
      (∀ t ∈ Set.Icc 0 p.horizon, m.IsMinInertGas (p.z t) (pMin.g t)) ∧
      IsCappedOptimal rho pMin ∧ pMin.horizon = p.horizon := by
  classical
  obtain ⟨pMin, hpath, hmin, _, hrisk, _⟩ := gasEnvelope_dominance p
  have hhor : pMin.horizon = p.horizon := congrArg DepthTrajectory.horizon hpath
  refine ⟨pMin, hpath, hmin, ⟨hrisk.trans hp.1, fun q hq => hhor ▸ hp.2 q.toRelaxed ?_⟩, hhor⟩
  simpa only [PureProfile.toRelaxed_totalRisk] using hq

/-- Zero gas-relaxation value gap in the scalarized problem `(P_λ)` (`thm:gas-envelope`). -/
theorem gasEnvelope_scalar_zero_gap (m : DecompressionModel G) [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf {v : ℝ | ∃ p : PureProfile m, p.scalarCost lam = v} =
      sInf {v : ℝ | ∃ p : RelaxedProfile m, p.scalarCost lam = v} := by
  classical
  have hbddP : BddBelow {v : ℝ | ∃ p : PureProfile m, p.scalarCost lam = v} :=
    ⟨0, fun _ ⟨p, hp⟩ => hp ▸ p.hhorizon.trans (p.horizon_le_scalarCost hlam)⟩
  have hbddR : BddBelow {v : ℝ | ∃ p : RelaxedProfile m, p.scalarCost lam = v} :=
    ⟨0, fun _ ⟨p, hp⟩ => hp ▸ p.hhorizon.trans (p.horizon_le_scalarCost hlam)⟩
  by_cases hne : ({v : ℝ | ∃ p : RelaxedProfile m, p.scalarCost lam = v}).Nonempty
  · obtain ⟨_, ⟨p₀, rfl⟩⟩ := hne
    obtain ⟨pMin₀, _, _, _, _, _⟩ := gasEnvelope_dominance p₀
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨p₀.scalarCost lam, p₀, rfl⟩ fun _ ⟨p, hp⟩ => ?_
      obtain ⟨pMin, _, _, _, _, hcost⟩ := gasEnvelope_dominance p
      exact (csInf_le hbddP ⟨pMin, rfl⟩).trans (hp ▸ hcost hlam)
    · refine le_csInf ⟨pMin₀.scalarCost lam, pMin₀, rfl⟩ fun _ ⟨p, hp⟩ => ?_
      exact csInf_le hbddR ⟨p.toRelaxed, by simpa only [PureProfile.toRelaxed_scalarCost]⟩
  · have hneP : ¬({v : ℝ | ∃ p : PureProfile m, p.scalarCost lam = v}).Nonempty :=
      fun ⟨_, p, hp⟩ => hne ⟨_, p.toRelaxed, by simpa only [PureProfile.toRelaxed_scalarCost]⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.not_nonempty_iff_eq_empty.mp hneP]

/-- Zero gas-relaxation value gap in the capped-risk problem `(P_cap)` (`thm:gas-envelope`). -/
theorem gasEnvelope_capped_zero_gap (m : DecompressionModel G) [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (rho : ℝ) :
    sInf {T : ℝ | ∃ p : PureProfile m, p.totalRisk ≤ rho ∧ p.horizon = T} =
      sInf {T : ℝ | ∃ p : RelaxedProfile m, p.totalRisk ≤ rho ∧ p.horizon = T} := by
  classical
  have hbddP : BddBelow {T : ℝ | ∃ p : PureProfile m, p.totalRisk ≤ rho ∧ p.horizon = T} :=
    ⟨0, fun _ ⟨p, _, hp⟩ => hp ▸ p.hhorizon⟩
  have hbddR : BddBelow {T : ℝ | ∃ p : RelaxedProfile m, p.totalRisk ≤ rho ∧ p.horizon = T} :=
    ⟨0, fun _ ⟨p, _, hp⟩ => hp ▸ p.hhorizon⟩
  by_cases hne : ({T : ℝ | ∃ p : RelaxedProfile m, p.totalRisk ≤ rho ∧ p.horizon = T}).Nonempty
  · obtain ⟨_, p₀, hp₀, rfl⟩ := hne
    obtain ⟨pMin₀, hpath₀, _, _, hrisk₀, _⟩ := gasEnvelope_dominance p₀
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨p₀.horizon, p₀, hp₀, rfl⟩ fun _ ⟨p, hp, hT⟩ => ?_
      obtain ⟨pMin, hpath, _, _, hrisk, _⟩ := gasEnvelope_dominance p
      have hhor := congrArg DepthTrajectory.horizon hpath
      exact (csInf_le hbddP ⟨pMin, hrisk.trans hp, hhor⟩).trans_eq hT
    · refine le_csInf ⟨pMin₀.horizon, pMin₀, hrisk₀.trans hp₀, rfl⟩ fun _ ⟨p, hp, hT⟩ => ?_
      exact csInf_le hbddR ⟨p.toRelaxed, by simpa only [PureProfile.toRelaxed_totalRisk], hT⟩
  · have hneP : ¬({T : ℝ | ∃ p : PureProfile m, p.totalRisk ≤ rho ∧ p.horizon = T}).Nonempty :=
      fun ⟨_, p, hp, hT⟩ => hne ⟨_, p.toRelaxed,
        by simpa only [PureProfile.toRelaxed_totalRisk], hT⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.not_nonempty_iff_eq_empty.mp hneP]

end
end Papers.arxiv_2510_17551
end

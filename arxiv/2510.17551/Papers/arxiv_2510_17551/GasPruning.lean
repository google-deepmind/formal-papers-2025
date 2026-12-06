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

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feasibility Cell Partition, Finite Switching, and Discrete Gas Pruning

Section 3.3 of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `DecompressionModel.FeasibilityPartition`, `DecompressionModel.feasibilityPartition`,
  `DecompressionModel.envelopeSelector`, `DecompressionModel.envelopeSelector_finite_switches`,
  `DecompressionModel.envelopeSelector_finite_switch_points`: finite depth-cell partition and
  piecewise-constant minimum-inert selector (`thm:gas-envelope`).
* `pureProfile_gasPruning_scalar`, `pureProfile_gasPruning_capped`: continuous-time gas pruning
  to `{m.envelopeSelector z}` without an oxygen budget (`cor:gas-pruning`).
* `DiscreteStopGrid`, `DiscreteStopGrid.discreteGasPruning_dom`,
  `DiscreteStopGrid.discreteGasPruning_scalar`, `DiscreteStopGrid.discreteGasPruning_capped`:
  finite stop-depth and dwell-menu grid pruning (`cor:gas-pruning`).

## Source correspondence

* `main.tex`: Section 3.3 (`thm:gas-envelope`, `cor:gas-pruning`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

/-! ## Feasibility Cell Partition and Finite Switching -/

namespace DecompressionModel
variable {G : Type*} (m : DecompressionModel G)

private lemma ambientPressure_val (z : ℝ) : m.ambientPressure z = m.pSurf + m.gamma * z := rfl
private lemma ppO2_val (g : G) (z : ℝ) :
    m.ppO2 g z = m.fO2 g * (m.ambientPressure z - m.w) := rfl
private lemma endDepth_val (g : G) (z : ℝ) : m.endDepth g z =
    (m.narFrac g / (79 / 100 : ℝ) * (m.ambientPressure z - m.w) + m.w - m.pSurf) / m.gamma := rfl
private lemma isFeasibleGas_iff (z : ℝ) (g : G) : m.IsFeasibleGas z g ↔
    m.pMin ≤ m.ppO2 g z ∧ m.ppO2 g z ≤ m.pMax ∧ m.endDepth g z ≤ m.endMax := Iff.rfl

/-- Finite ordered partition of `[0, m.zMax]` into open cells on which the feasible gas set
(and hence `minInertGases`) is constant (`thm:gas-envelope`). -/
structure FeasibilityPartition (G : Type*) (m : DecompressionModel G) where
  /-- Number of open depth cells `N`. -/
  numCells : ℕ
  /-- Strictly increasing boundary depths `0 = c₀ < c₁ < ... < c_N = m.zMax`. -/
  endpoints : Fin (numCells + 1) → ℝ
  /-- Strict monotonicity of boundary depths. -/
  hmono : StrictMono endpoints
  /-- Lower boundary equals `0`. -/
  hzero : endpoints 0 = 0
  /-- Upper boundary equals `m.zMax`. -/
  hzMax : endpoints (Fin.last numCells) = m.zMax
  /-- Constancy of gas feasibility on each open cell `(c_k, c_{k+1})`. -/
  hfeas_const : ∀ (k : Fin numCells) {z₁ z₂ : ℝ},
    z₁ ∈ Set.Ioo (endpoints k.castSucc) (endpoints k.succ) →
    z₂ ∈ Set.Ioo (endpoints k.castSucc) (endpoints k.succ) →
    ∀ g : G, m.IsFeasibleGas z₁ g ↔ m.IsFeasibleGas z₂ g

section
variable {m}

/-- On every open cell of a `FeasibilityPartition`, `m.minInertGases z` is constant. -/
theorem FeasibilityPartition.minInertGases_const {P : FeasibilityPartition G m}
    (k : Fin P.numCells) {z₁ z₂ : ℝ}
    (hz₁ : z₁ ∈ Set.Ioo (P.endpoints k.castSucc) (P.endpoints k.succ))
    (hz₂ : z₂ ∈ Set.Ioo (P.endpoints k.castSucc) (P.endpoints k.succ)) :
    m.minInertGases z₁ = m.minInertGases z₂ := by
  ext g; simp only [mem_minInertGases_iff, isMinInertGas_def, P.hfeas_const k hz₁ hz₂]

end

private lemma isFeasibleGas_same_on_disjoint (g : G) {a b z₁ z₂ : ℝ}
    (hz₁ : z₁ ∈ Set.Ioo a b) (hz₂ : z₂ ∈ Set.Ioo a b)
    (h1 : (m.pMin / m.fO2 g + m.w - m.pSurf) / m.gamma ∉ Set.Ioo a b)
    (h2 : (m.pMax / m.fO2 g + m.w - m.pSurf) / m.gamma ∉ Set.Ioo a b)
    (h3 : ((m.endMax * m.gamma + m.pSurf - m.w) * (79 / 100 : ℝ) / m.narFrac g +
      m.w - m.pSurf) / m.gamma ∉ Set.Ioo a b) :
    m.IsFeasibleGas z₁ g ↔ m.IsFeasibleGas z₂ g := by
  by_cases hfO2 : m.fO2 g = 0
  · have hnot : ∀ z, ¬m.IsFeasibleGas z g := fun z hz => by
      have hp : m.ppO2 g z = 0 := by rw [ppO2_val, hfO2, zero_mul]
      linarith [hz.1, m.hpMin]
    simp [hnot z₁, hnot z₂]
  have hfO2_pos : 0 < m.fO2 g := lt_of_le_of_ne (m.hfO2_nonneg g) (Ne.symm hfO2)
  have hpt : ∀ {c : ℝ}, c ∉ Set.Ioo a b → (c ≤ z₁ ↔ c ≤ z₂) ∧ (z₁ ≤ c ↔ z₂ ≤ c) := fun {c} hc =>
    (le_or_gt c a).elim
      (fun hca => let h1 := hca.trans_lt hz₁.1; let h2 := hca.trans_lt hz₂.1
        ⟨by simp [h1.le, h2.le], by simp [not_le.mpr h1, not_le.mpr h2]⟩)
      (fun hac => let hbc := not_lt.mp fun h => hc ⟨hac, h⟩
        let h1 := hz₁.2.trans_le hbc; let h2 := hz₂.2.trans_le hbc
        ⟨by simp [not_le.mpr h1, not_le.mpr h2], by simp [h1.le, h2.le]⟩)
  have hpp_min (z) : m.pMin ≤ m.ppO2 g z ↔ (m.pMin / m.fO2 g + m.w - m.pSurf) / m.gamma ≤ z := by
    rw [ppO2_val, ambientPressure_val, div_le_iff₀ m.hgamma, ← div_le_iff₀' hfO2_pos]
    constructor <;> intro h <;> linarith
  have hpp_max (z) : m.ppO2 g z ≤ m.pMax ↔ z ≤ (m.pMax / m.fO2 g + m.w - m.pSurf) / m.gamma := by
    rw [ppO2_val, ambientPressure_val, le_div_iff₀ m.hgamma, ← le_div_iff₀' hfO2_pos]
    constructor <;> intro h <;> linarith
  have hend_iff : m.endDepth g z₁ ≤ m.endMax ↔ m.endDepth g z₂ ≤ m.endMax := by
    by_cases hnar : m.narFrac g = 0
    · have hle : ∀ z, m.endDepth g z ≤ m.endMax := fun z => by
        rw [endDepth_val, hnar, zero_div, zero_mul, zero_add, div_le_iff₀ m.hgamma]
        nlinarith [m.hw_lt, m.hgamma, m.hendMax.1]
      simp [hle z₁, hle z₂]
    have hnar_pos : 0 < m.narFrac g := lt_of_le_of_ne
      (add_nonneg (m.hfN2_nonneg g) (mul_nonneg m.heta.1 (m.hfO2_nonneg g))) (Ne.symm hnar)
    have h79 : (0 : ℝ) < 79 / 100 := by norm_num
    have hend_z : ∀ z, m.endDepth g z ≤ m.endMax ↔ z ≤ ((m.endMax * m.gamma + m.pSurf - m.w) *
        (79 / 100 : ℝ) / m.narFrac g + m.w - m.pSurf) / m.gamma := fun z => by
      rw [endDepth_val, ambientPressure_val, div_le_iff₀ m.hgamma, le_div_iff₀ m.hgamma]
      constructor <;> intro h
      · have h1 : m.narFrac g * (m.pSurf + m.gamma * z - m.w) / (79 / 100 : ℝ) ≤
            m.endMax * m.gamma + m.pSurf - m.w := by linarith
        linarith [(le_div_iff₀' hnar_pos).mpr ((div_le_iff₀ h79).mp h1)]
      · have h1 := (le_div_iff₀' hnar_pos).mp (by linarith : m.pSurf + m.gamma * z - m.w ≤
          (m.endMax * m.gamma + m.pSurf - m.w) * (79 / 100 : ℝ) / m.narFrac g)
        rw [← div_le_iff₀ h79] at h1; linarith
    rw [hend_z z₁, hend_z z₂]; exact (hpt h3).2
  rw [isFeasibleGas_iff, isFeasibleGas_iff, hpp_min z₁, hpp_min z₂, hpp_max z₁, hpp_max z₂]
  exact and_congr (hpt h1).1 (and_congr (hpt h2).2 hend_iff)

/-- Explicit finite feasibility partition of `[0, m.zMax]` induced by the affine `ppO_2` and
`END` constraints (`thm:gas-envelope`). -/
noncomputable def feasibilityPartition [Fintype G] : FeasibilityPartition G m := by
  classical
  let e1 (g : G) : ℝ := (m.pMin / m.fO2 g + m.w - m.pSurf) / m.gamma
  let e2 (g : G) : ℝ := (m.pMax / m.fO2 g + m.w - m.pSurf) / m.gamma
  let e3 (g : G) : ℝ := ((m.endMax * m.gamma + m.pSurf - m.w) * (79 / 100 : ℝ) / m.narFrac g +
    m.w - m.pSurf) / m.gamma
  let S : Finset ℝ := (({0, m.zMax} : Finset ℝ) ∪ Finset.univ.biUnion fun g : G =>
    ({e1 g, e2 g, e3 g} : Finset ℝ)).filter (fun z => 0 ≤ z ∧ z ≤ m.zMax)
  have h0S : (0 : ℝ) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), le_rfl, m.hzMax⟩
  have hzMS : m.zMax ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), m.hzMax, le_rfl⟩
  let N := S.card - 1
  have hcard : S.card = N + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0S⟩)).symm
  let e : Fin (N + 1) ↪o ℝ := S.orderEmbOfFin hcard
  have he_range : ∀ x ∈ S, 0 ≤ x ∧ x ≤ m.zMax := fun _ hx => (Finset.mem_filter.mp hx).2
  exact {
    numCells := N, endpoints := e, hmono := e.strictMono
    hzero := by
      change (S.orderEmbOfFin hcard) ⟨0, Nat.succ_pos N⟩ = 0; rw [Finset.orderEmbOfFin_zero]
      exact le_antisymm (Finset.min'_le _ _ h0S) (he_range _ (Finset.min'_mem _ _)).1
    hzMax := by
      change (S.orderEmbOfFin hcard) ⟨N, Nat.lt_succ_self N⟩ = m.zMax
      rw [show (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) =
        ⟨(N + 1) - 1, Nat.sub_lt (Nat.succ_pos N) Nat.zero_lt_one⟩ from Fin.ext (by simp),
        Finset.orderEmbOfFin_last hcard (Nat.succ_pos N)]
      exact le_antisymm (he_range _ (Finset.max'_mem _ _)).2 (Finset.le_max' _ _ hzMS)
    hfeas_const := fun k z₁ z₂ hz₁ hz₂ g => by
      have hnot_raw : ∀ c ∈ ({e1 g, e2 g, e3 g} : Finset ℝ),
          c ∉ Set.Ioo (e k.castSucc) (e k.succ) := fun c hc hcIoo => by
        have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, hc⟩),
          (he_range _ (S.orderEmbOfFin_mem hcard k.castSucc)).1.trans hcIoo.1.le,
          hcIoo.2.le.trans (he_range _ (S.orderEmbOfFin_mem hcard k.succ)).2⟩
        obtain ⟨j, rfl⟩ := ((S.range_orderEmbOfFin hcard).symm ▸ hcS : c ∈ Set.range e)
        rcases hcIoo with ⟨h1, h2⟩
        rw [e.lt_iff_lt, Fin.lt_def, Fin.val_castSucc] at h1
        rw [e.lt_iff_lt, Fin.lt_def, Fin.val_succ] at h2; omega
      exact m.isFeasibleGas_same_on_disjoint g hz₁ hz₂ (hnot_raw _ (by simp [e1]))
        (hnot_raw _ (by simp [e2])) (hnot_raw _ (by simp [e3])) }

/-- Deterministic tie-broken minimum-inert gas selector `z ↦ g_{sel}(z)` (`thm:gas-envelope`). -/
@[expose] noncomputable def envelopeSelector (m : DecompressionModel G) [Fintype G]
    (z : ℝ) : G := by
  classical
  exact Finset.univ.toList.foldr (fun g acc => if m.IsMinInertGas z g then g else acc)
    (m.nonempty_of_model).some

private lemma foldr_minInert_spec (d : G) (L : List G) (z : ℝ) (h : ∃ g ∈ L, m.IsMinInertGas z g) :
    m.IsMinInertGas z (L.foldr (fun g acc =>
      @ite G (m.IsMinInertGas z g) (Classical.propDecidable _) g acc) d) := by
  induction L with
  | nil => simp at h
  | cons g gs ih =>
      simp only [List.foldr_cons]; by_cases hg : m.IsMinInertGas z g
      · simp [hg]
      · simp only [hg, ↓reduceIte]; rcases h with ⟨_, hm, hg'⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        exacts [absurd hg' hg, ih ⟨_, hm', hg'⟩]

private lemma foldr_minInert_congr (d : G) (L : List G) {z₁ z₂ : ℝ}
    (h : m.minInertGases z₁ = m.minInertGases z₂) :
    L.foldr (fun g acc => @ite G (m.IsMinInertGas z₁ g) (Classical.propDecidable _) g acc) d =
    L.foldr (fun g acc => @ite G (m.IsMinInertGas z₂ g) (Classical.propDecidable _) g acc) d := by
  induction L with
  | nil => rfl
  | cons g gs ih =>
      have hg : m.IsMinInertGas z₁ g ↔ m.IsMinInertGas z₂ g := by
        simpa only [mem_minInertGases_iff] using Set.ext_iff.mp h g
      simp only [List.foldr_cons]; by_cases h1 : m.IsMinInertGas z₁ g
      · simp [h1, hg.1 h1]
      · simp [h1, mt hg.2 h1, ih]

private lemma foldr_minInert_measurable [Finite G] [MeasurableSpace G]
    (d : G) (L : List G) :
    Measurable (fun z => L.foldr (fun g acc =>
      @ite G (m.IsMinInertGas z g) (Classical.propDecidable _) g acc) d) := by
  have : Countable G := inferInstance
  have hz : Measurable (fun z => m.ambientPressure z - m.w) :=
    (measurable_const.add (measurable_const.mul measurable_id)).sub measurable_const
  have hfeas : ∀ g : G, MeasurableSet {z : ℝ | m.IsFeasibleGas z g} := fun g =>
    let hpp := measurable_const.mul hz
    let hend := (((measurable_const.mul hz).add measurable_const).sub measurable_const).div_const _
    (measurableSet_le measurable_const hpp).inter
      ((measurableSet_le hpp measurable_const).inter (measurableSet_le hend measurable_const))
  have hmin_set : ∀ g : G, MeasurableSet {z : ℝ | m.IsMinInertGas z g} := fun g => by
    have hle : ∀ g' : G, MeasurableSet {z : ℝ | m.inertFrac g ≤ m.inertFrac g'} := fun g' => by
      by_cases h : m.inertFrac g ≤ m.inertFrac g' <;> simp [h]
    convert (hfeas g).inter (MeasurableSet.iInter fun g' => (hfeas g').compl.union (hle g')) using 1
    ext z; simp [isMinInertGas_def, imp_iff_not_or]
  induction L with
  | nil => exact measurable_const
  | cons _ _ ih => exact Measurable.ite (hmin_set _) measurable_const ih

/-- For every `z ∈ [0, Z_max]`, `m.envelopeSelector z` is a minimum-inert feasible gas. -/
theorem envelopeSelector_isMinInertGas [Fintype G] {z : ℝ} (hz : z ∈ Set.Icc 0 m.zMax) :
    m.IsMinInertGas z (m.envelopeSelector z) := by
  classical
  obtain ⟨g, hg⟩ := m.minInertGases_nonempty hz
  exact m.foldr_minInert_spec _ Finset.univ.toList z
    ⟨g, Finset.mem_toList.mpr (Finset.mem_univ g), hg⟩

/-- Measurability of the deterministic tie-broken envelope selector. -/
theorem envelopeSelector_measurable [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] :
    Measurable m.envelopeSelector := by
  classical
  exact measurable_to_countable' fun g =>
    (m.foldr_minInert_measurable _ Finset.univ.toList) (measurableSet_singleton g)

/-- `m.envelopeSelector` is constant on every open cell of `m.feasibilityPartition`. -/
theorem envelopeSelector_const_on_cell [Fintype G] (k : Fin m.feasibilityPartition.numCells)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Ioo (m.feasibilityPartition.endpoints k.castSucc)
      (m.feasibilityPartition.endpoints k.succ))
    (hz₂ : z₂ ∈ Set.Ioo (m.feasibilityPartition.endpoints k.castSucc)
      (m.feasibilityPartition.endpoints k.succ)) :
    m.envelopeSelector z₁ = m.envelopeSelector z₂ := by
  classical
  exact m.foldr_minInert_congr _ Finset.univ.toList
    (m.feasibilityPartition.minInertGases_const k hz₁ hz₂)

private def depthStratum {N : ℕ} (P : FeasibilityPartition G m) (hN : P.numCells = N)
    (r : Fin (2 * N + 1)) : Set ℝ :=
  if h : r.1 % 2 = 0 then {P.endpoints ⟨r.1 / 2, by rw [hN]; omega⟩}
  else Set.Ioo (P.endpoints ⟨r.1 / 2, by rw [hN]; omega⟩)
    (P.endpoints ⟨r.1 / 2 + 1, by have := r.2; rw [hN]; omega⟩)

private lemma depthStratum_lt {N : ℕ} (P : FeasibilityPartition G m) (hN : P.numCells = N)
    {r₁ r₂ : Fin (2 * N + 1)} (hr : r₁ < r₂) {z₁ z₂ : ℝ}
    (hz₁ : z₁ ∈ depthStratum m P hN r₁) (hz₂ : z₂ ∈ depthStratum m P hN r₂) : z₁ < z₂ := by
  have h12 : r₁.1 < r₂.1 := hr; dsimp only [depthStratum] at hz₁ hz₂
  split_ifs at hz₁ hz₂ with h1 h2
  · rw [Set.mem_singleton_iff.mp hz₁, Set.mem_singleton_iff.mp hz₂]
    exact P.hmono (Fin.mk_lt_mk.mpr (by omega))
  · exact (Set.mem_singleton_iff.mp hz₁) ▸
      (P.hmono.monotone (Fin.mk_le_mk.mpr (by omega))).trans_lt hz₂.1
  · exact (Set.mem_singleton_iff.mp hz₂) ▸
      hz₁.2.trans_le (P.hmono.monotone (Fin.mk_le_mk.mpr (by omega)))
  · exact hz₁.2.trans_le ((P.hmono.monotone (Fin.mk_le_mk.mpr (by omega))).trans hz₂.1.le)

private lemma mem_depthStratum_of_Icc {N : ℕ} (P : FeasibilityPartition G m) (hN : P.numCells = N)
    {z : ℝ} (hz : z ∈ Set.Icc 0 m.zMax) : ∃ r : Fin (2 * N + 1), z ∈ depthStratum m P hN r := by
  classical
  let S := Finset.univ.filter fun j : Fin (P.numCells + 1) => P.endpoints j ≤ z
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, P.hzero.symm ▸ hz.1⟩⟩
  let j := S.max' hS_ne
  have hj_le : P.endpoints j ≤ z := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  rcases eq_or_lt_of_le hj_le with hjeq | hjlt
  · exact ⟨⟨2 * j.1, by have := j.2; omega⟩,
      by simp [depthStratum, Nat.mul_div_right _ (by omega : 0 < 2), hjeq]⟩
  · have hj_lt_N : j.1 < P.numCells := by
      by_contra hge
      have hjlast : j = Fin.last P.numCells := Fin.ext (by have := j.2; rw [Fin.val_last]; omega)
      linarith [P.hzMax ▸ hjlast ▸ hjlt, hz.2]
    have hj1_gt : z < P.endpoints ⟨j.1 + 1, by omega⟩ := by
      by_contra hle
      have hle' : P.endpoints ⟨j.1 + 1, by omega⟩ ≤ z := not_lt.mp hle
      exact absurd (Finset.le_max' S ⟨j.1 + 1, by omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle'⟩)) (by change ¬ j.1 + 1 ≤ j.1; omega)
    refine ⟨⟨2 * j.1 + 1, by omega⟩, ?_⟩
    simp only [depthStratum, show (2 * j.1 + 1) % 2 ≠ 0 by omega, ↓reduceDIte,
      show (2 * j.1 + 1) / 2 = j.1 by omega]; exact ⟨hjlt, hj1_gt⟩

/-- Along any monotone depth trajectory `p`, the tie-broken envelope selector `m.envelopeSelector`
is piecewise constant on a finite partition of `[0, p.horizon]` into subintervals
(`thm:gas-envelope`). -/
theorem envelopeSelector_finite_switches [Fintype G] (p : DepthTrajectory m 0) :
    ∃ (M : ℕ) (t : Fin (M + 1) → ℝ),
      Monotone t ∧ t 0 = 0 ∧ t (Fin.last M) = p.horizon ∧
      ∀ k : Fin M, ∃ g : G,
        ∀ s ∈ Set.Ioo (t k.castSucc) (t k.succ), m.envelopeSelector (p.z s) = g := by
  classical
  let P := m.feasibilityPartition; let M := 2 * P.numCells + 1
  let A : Fin M → Set ℝ := fun r =>
    {s ∈ Set.Icc 0 p.horizon | p.z s ∈ depthStratum m P rfl (Fin.rev r)}
  have hA_cov : ∀ s ∈ Set.Icc 0 p.horizon, ∃ r : Fin M, s ∈ A r := fun s hs =>
    let ⟨r', hr'⟩ := mem_depthStratum_of_Icc m P rfl (p.hz_range s hs)
    ⟨Fin.rev r', hs, by simpa only [Fin.rev_rev] using hr'⟩
  have hA_ord : ∀ {r₁ r₂ : Fin M}, r₁ < r₂ → ∀ {s₁ s₂ : ℝ},
      s₁ ∈ A r₁ → s₂ ∈ A r₂ → s₁ < s₂ := fun {_ _} hr {_ _} hs₁ hs₂ =>
    not_le.mp fun hle => not_le.mpr
      (depthStratum_lt m P rfl (Fin.rev_lt_rev.mpr hr) hs₂.2 hs₁.2) (p.z_antitoneOn hs₂.1 hs₁.1 hle)
  have hA_const : ∀ r : Fin M, ∃ g : G, ∀ s ∈ A r, m.envelopeSelector (p.z s) = g := fun r => by
    let r' := Fin.rev r
    by_cases he : r'.1 % 2 = 0
    · refine ⟨m.envelopeSelector (P.endpoints ⟨r'.1 / 2, by have := r'.2; omega⟩), fun s hs => ?_⟩
      have hmem : p.z s ∈ depthStratum m P rfl r' := hs.2
      simp only [depthStratum, he, ↓reduceDIte, Set.mem_singleton_iff] at hmem; rw [hmem]
    · let k : Fin P.numCells := ⟨r'.1 / 2, by have := r'.2; omega⟩
      have hcell : depthStratum m P rfl r' =
          Set.Ioo (P.endpoints k.castSucc) (P.endpoints k.succ) := by
        simp only [depthStratum, he, ↓reduceDIte]; rfl
      by_cases hne : (A r).Nonempty
      · obtain ⟨s₀, hs₀⟩ := hne; exact ⟨m.envelopeSelector (p.z s₀), fun s hs =>
          m.envelopeSelector_const_on_cell k (hcell ▸ hs.2) (hcell ▸ hs₀.2)⟩
      · exact ⟨(m.nonempty_of_model).some, fun s hs => absurd ⟨s, hs⟩ hne⟩
  let U : Fin (M + 1) → Set ℝ := fun i => insert p.horizon (⋃ (j : Fin M) (_ : i.1 ≤ j.1), A j)
  have hU_sub : ∀ i, U i ⊆ Set.Icc 0 p.horizon := fun i s hs => hs.elim
    (fun h => h.symm ▸ Set.right_mem_Icc.mpr p.hhorizon) fun h => by
      simp only [Set.mem_iUnion, exists_prop] at h; exact h.choose_spec.2.1
  have hU_ne : ∀ i, (U i).Nonempty := fun i => ⟨p.horizon, Set.mem_insert _ _⟩
  let t : Fin (M + 1) → ℝ := fun i => sInf (U i)
  have ht_le_hor : ∀ i, t i ≤ p.horizon := fun i =>
    csInf_le ⟨0, fun _ hx => (hU_sub i hx).1⟩ (Set.mem_insert _ _)
  have ht_mono : Monotone t := fun _ _ hii =>
    csInf_le_csInf ⟨0, fun _ hx => (hU_sub _ hx).1⟩ (hU_ne _) fun _ hx => hx.elim
      (fun h => h ▸ Set.mem_insert _ _) fun h => by
        obtain ⟨j, hj, hxj⟩ := (by simpa only [Set.mem_iUnion, exists_prop] using h)
        exact Set.mem_insert_of_mem _
          (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨le_trans (Fin.le_def.mp hii) hj, hxj⟩⟩)
  have ht_zero : t 0 = 0 :=
    let ⟨r₀, hr₀⟩ := hA_cov 0 (Set.left_mem_Icc.mpr p.hhorizon)
    le_antisymm (csInf_le ⟨0, fun _ hx => (hU_sub _ hx).1⟩ (Set.mem_insert_of_mem _
        (Set.mem_iUnion.mpr ⟨r₀, Set.mem_iUnion.mpr ⟨Nat.zero_le _, hr₀⟩⟩)))
      (le_csInf (hU_ne 0) fun _ hx => (hU_sub _ hx).1)
  have ht_last : t (Fin.last M) = p.horizon := by
    have hU_last : U (Fin.last M) = {p.horizon} := by
      ext x; simp only [U, Set.mem_insert_iff, Set.mem_iUnion, exists_prop,
        Set.mem_singleton_iff, or_iff_left_iff_imp]
      rintro ⟨j, hj, _⟩; exact absurd hj (not_le_of_gt j.2)
    simp [t, hU_last]
  refine ⟨M, t, ht_mono, ht_zero, ht_last, fun k => ?_⟩
  obtain ⟨g, hg⟩ := hA_const k; refine ⟨g, fun s hs => hg s ?_⟩
  have hs_Icc : s ∈ Set.Icc 0 p.horizon :=
    ⟨(ht_zero ▸ ht_mono (Fin.zero_le k.castSucc)).trans hs.1.le, hs.2.le.trans (ht_le_hor k.succ)⟩
  obtain ⟨j, hj⟩ := hA_cov s hs_Icc; suffices hjk : j = k from hjk ▸ hj
  apply Fin.ext; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : s ≤ t k.castSucc := le_csInf (hU_ne k.castSucc) fun y hy => hy.elim
      (fun h => h ▸ hs.2.le.trans (ht_le_hor k.succ)) fun hy' => by
        obtain ⟨j', hj', hyj'⟩ := (by simpa only [Set.mem_iUnion, exists_prop] using hy')
        exact (hA_ord (Fin.lt_def.mpr (by rw [Fin.val_castSucc] at hj'; omega)) hj hyj').le
    linarith [hs.1]
  · have hsU : s ∈ U k.succ := Set.mem_insert_of_mem _
      (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨by change k.1 + 1 ≤ j.1; omega, hj⟩⟩)
    linarith [csInf_le ⟨0, fun _ hx => (hU_sub _ hx).1⟩ hsU, hs.2]

/-- Finite switching set formulation of `envelopeSelector_finite_switches`: finitely many times
partition `[0, p.horizon]` into open intervals on each of which `m.envelopeSelector (p.z ·)` is
constant (`thm:gas-envelope`). -/
theorem envelopeSelector_finite_switch_points [Fintype G] (p : DepthTrajectory m 0) :
    ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Set.Icc 0 p.horizon ∧
      ∀ a b : ℝ, a ∈ Set.Icc 0 p.horizon → b ∈ Set.Icc 0 p.horizon → a < b →
        Disjoint (Set.Ioo a b) (↑S : Set ℝ) →
        ∃ g : G, ∀ s ∈ Set.Ioo a b, m.envelopeSelector (p.z s) = g := by
  classical
  obtain ⟨M, t, ht_mono, ht0, htM, hconst⟩ := m.envelopeSelector_finite_switches p
  refine ⟨Finset.univ.image t, fun x hx => ?_, fun a b ha hb hab hdisj => ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨ht0 ▸ ht_mono (Fin.zero_le i), htM ▸ ht_mono (Fin.le_last i)⟩
  · let S := Finset.univ.filter fun i : Fin (M + 1) => t i ≤ a
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ht0.symm ▸ ha.1⟩⟩
    let i := S.max' hS_ne
    have hi_le : t i ≤ a := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    have hi_lt_M : i.1 < M := by
      by_contra hge
      have hiM : i = Fin.last M := Fin.ext (by have := i.2; rw [Fin.val_last]; omega)
      linarith [htM ▸ hiM ▸ hi_le, hab, hb.2]
    let k : Fin M := ⟨i.1, hi_lt_M⟩
    have hb_le : b ≤ t k.succ := by
      by_contra hlt
      exact absurd (Finset.le_max' S (k.succ : Fin (M + 1)) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_lt.mp fun halt => Set.disjoint_left.mp hdisj
          ⟨halt, not_le.mp hlt⟩ (Finset.mem_coe.mpr (Finset.mem_image_of_mem t
            (Finset.mem_univ _)))⟩)) (by change ¬ i.1 + 1 ≤ i.1; omega)
    obtain ⟨g, hg⟩ := hconst k
    exact ⟨g, fun s hs => hg s ⟨hi_le.trans_lt hs.1, hs.2.trans_le hb_le⟩⟩

end DecompressionModel

/-! ## Gas Pruning Without an Oxygen Exposure Budget -/

section
variable {G : Type*} {m : DecompressionModel G}

private noncomputable def toEnvelopeProfile [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (p : PureProfile m) : PureProfile m where
  toDepthTrajectory := p.toDepthTrajectory
  g := fun t => m.envelopeSelector (clampedPath p.toDepthTrajectory t)
  hg_meas := m.envelopeSelector_measurable.comp (clampedPath_measurable p.toDepthTrajectory)
  hg_feas := (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
    rw [clampedPath_eq_on p.toDepthTrajectory ht]
    exact (m.envelopeSelector_isMinInertGas (p.hz_range t ht)).1

private lemma toEnvelopeProfile_dom [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (p : PureProfile m) :
    (∀ t ∈ Set.Icc 0 p.horizon, (toEnvelopeProfile p).g t = m.envelopeSelector (p.z t)) ∧
    (toEnvelopeProfile p).totalRisk ≤ p.totalRisk ∧
    (∀ {lam : ℝ}, 0 ≤ lam → (toEnvelopeProfile p).scalarCost lam ≤ p.scalarCost lam) := by
  classical
  have hsel : ∀ t ∈ Set.Icc 0 p.horizon, (toEnvelopeProfile p).g t = m.envelopeSelector (p.z t) :=
    fun t ht => congrArg m.envelopeSelector (clampedPath_eq_on p.toDepthTrajectory ht)
  have hdom := gasEnvelope_dominance_of_selector p.toRelaxed (toEnvelopeProfile p) rfl
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => by
      rw [hsel t ht]; exact m.envelopeSelector_isMinInertGas (p.hz_range t ht))
  exact ⟨hsel, by simpa only [PureProfile.toRelaxed_totalRisk] using hdom.2.2.1,
    fun hlam => by simpa only [PureProfile.toRelaxed_scalarCost] using hdom.2.2.2 hlam⟩

private lemma sInf_eq_of_sets {S T : Set ℝ} (hS0 : ∀ v ∈ S, 0 ≤ v) (hT0 : ∀ v ∈ T, 0 ≤ v)
    (hTS : T ⊆ S) (hST : ∀ v ∈ S, ∃ w ∈ T, w ≤ v) : sInf S = sInf T := by
  by_cases hne : S.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne; obtain ⟨w₀, hw₀, _⟩ := hST v₀ hv₀
    refine le_antisymm (le_csInf ⟨w₀, hw₀⟩ fun w hw => csInf_le ⟨0, hS0⟩ (hTS hw))
      (le_csInf ⟨v₀, hv₀⟩ fun v hv =>
        let ⟨w, hw, hle⟩ := hST v hv; (csInf_le ⟨0, hT0⟩ hw).trans hle)
  · have hne' : ¬T.Nonempty := fun ⟨w, hw⟩ => hne ⟨w, hTS hw⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.not_nonempty_iff_eq_empty.mp hne']

/-- Replacing all gas choices along any family `D` of monotone depth trajectories by the
singleton selector `{m.envelopeSelector z}` preserves the infimal scalarized cost
(`cor:gas-pruning`). -/
theorem pureProfile_gasPruning_scalar [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (D : DepthTrajectory m 0 → Prop) {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf {v : ℝ | ∃ p : PureProfile m, D p.toDepthTrajectory ∧ p.scalarCost lam = v} =
      sInf {v : ℝ | ∃ p : PureProfile m, D p.toDepthTrajectory ∧
        (∀ t ∈ Set.Icc 0 p.horizon, p.g t = m.envelopeSelector (p.z t)) ∧
        p.scalarCost lam = v} :=
  sInf_eq_of_sets (fun _ ⟨p, _, hv⟩ => hv ▸ p.hhorizon.trans (p.horizon_le_scalarCost hlam))
    (fun _ ⟨p, _, _, hv⟩ => hv ▸ p.hhorizon.trans (p.horizon_le_scalarCost hlam))
    (fun _ ⟨p, hD, _, hv⟩ => ⟨p, hD, hv⟩)
    (fun _ ⟨p, hD, hv⟩ => let h := toEnvelopeProfile_dom p
      ⟨_, ⟨toEnvelopeProfile p, hD, h.1, rfl⟩, hv ▸ h.2.2 hlam⟩)

/-- Replacing all gas choices along any family `D` of monotone depth trajectories by the
singleton selector `{m.envelopeSelector z}` preserves the infimal capped horizon
(`cor:gas-pruning`). -/
theorem pureProfile_gasPruning_capped [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (D : DepthTrajectory m 0 → Prop) (rho : ℝ) :
    sInf {T : ℝ | ∃ p : PureProfile m, D p.toDepthTrajectory ∧ p.totalRisk ≤ rho ∧ p.horizon = T} =
      sInf {T : ℝ | ∃ p : PureProfile m, D p.toDepthTrajectory ∧
        (∀ t ∈ Set.Icc 0 p.horizon, p.g t = m.envelopeSelector (p.z t)) ∧
        p.totalRisk ≤ rho ∧ p.horizon = T} :=
  sInf_eq_of_sets (fun _ ⟨p, _, _, hT⟩ => hT ▸ p.hhorizon)
    (fun _ ⟨p, _, _, _, hT⟩ => hT ▸ p.hhorizon) (fun _ ⟨p, hD, _, hr, hT⟩ => ⟨p, hD, hr, hT⟩)
    (fun _ ⟨p, hD, hr, hT⟩ => let h := toEnvelopeProfile_dom p
      ⟨_, ⟨toEnvelopeProfile p, hD, h.1, h.2.1.trans hr, rfl⟩, hT.le⟩)

private lemma tissueCoord_vec_continuousOn (P : EuclideanSpace ℝ (Fin m.n)) {q : ℝ → ℝ}
    {T : ℝ} (hq : IntervalIntegrable q volume 0 T) :
    ContinuousOn (fun s => WithLp.toLp 2 fun i => tissueCoord (m.rateConst i) (P i) q s)
      (Set.uIcc 0 T) :=
  continuousOn_iff_continuous_domRestrict.mpr <| (PiLp.continuous_toLp 2 _).comp (continuous_pi
    fun _ => continuousOn_iff_continuous_domRestrict.mp (continuousOn_tissueCoord hq))

/-- Finite stop-depth and dwell-menu grid for finite-state decompression algorithms
(`cor:gas-pruning`). -/
structure DiscreteStopGrid (G : Type*) (m : DecompressionModel G) [MeasurableSpace G] where
  /-- Number of stop nodes. -/
  numStops : ℕ
  /-- Nonincreasing stop depths `z_0 ≥ ... ≥ z_{k-1}` in `[0, Z_max]`. -/
  zStop : Fin numStops → ℝ
  /-- Antitonicity of the stop depths. -/
  hzStop_anti : Antitone zStop
  /-- Range containment of every stop depth in `[0, Z_max]`. -/
  hzStop_range : ∀ j, zStop j ∈ Set.Icc 0 m.zMax
  /-- Exit depth `z_end ≥ 0` reached after the last stop. -/
  zEnd : ℝ
  /-- Nonnegativity of `zEnd`. -/
  hzEnd_nonneg : 0 ≤ zEnd
  /-- `zEnd` lies at or below every stop depth. -/
  hzEnd_le : ∀ j, zEnd ≤ zStop j
  /-- Finite dwell-time menu `T_j` at each stop node `j`. -/
  dwellMenu : Fin numStops → Finset ℝ
  /-- Nonemptiness of each dwell menu. -/
  hdwell_nonempty : ∀ j, (dwellMenu j).Nonempty
  /-- Nonnegativity of every dwell option. -/
  hdwell_nonneg : ∀ j, ∀ τ ∈ dwellMenu j, 0 ≤ τ
  /-- Fixed measurable gas policy used on each max-rate ascent transit segment. -/
  gTrans : Fin numStops → ℝ → G
  /-- Measurability of each transit gas policy. -/
  hgTrans_meas : ∀ j, Measurable (gTrans j)

namespace DiscreteStopGrid
section
variable [MeasurableSpace G] (grid : DiscreteStopGrid G m)

/-- Target depth at the end of transit arc `j`. -/
def nextDepth (j : Fin grid.numStops) : ℝ :=
  if h : j.1 + 1 < grid.numStops then grid.zStop ⟨j.1 + 1, h⟩ else grid.zEnd
/-- Max-rate ascent duration of transit arc `j`. -/
noncomputable def transitTime (j : Fin grid.numStops) : ℝ :=
  (grid.zStop j - grid.nextDepth j) / m.zDotMax
/-- Nonnegativity of each transit duration. -/
theorem transitTime_nonneg (j : Fin grid.numStops) : 0 ≤ grid.transitTime j := by
  refine div_nonneg (sub_nonneg.mpr ?_) m.hzDotMax.le; dsimp only [nextDepth]; split_ifs with h
  · exact grid.hzStop_anti (Fin.mk_le_mk.mpr (Nat.le_succ _))
  · exact grid.hzEnd_le j
/-- Exact single-stop tissue state and running risk transition `(P_in, R_in) ↦ (P_out, R_out)`
for hold duration `τ` and stop gas `g` at node `j`. -/
noncomputable def arcStep (j : Fin grid.numStops) (τ : ℝ) (g : G)
    (st : EuclideanSpace ℝ (Fin m.n) × ℝ) : EuclideanSpace ℝ (Fin m.n) × ℝ :=
  let z := grid.zStop j
  let pHold : ℝ → EuclideanSpace ℝ (Fin m.n) := fun s =>
    WithLp.toLp 2 fun i => tissueCoord (m.rateConst i) (st.1 i) (fun _ => m.inspiredInert g z) s
  let rHold := ∫ s in (0 : ℝ)..τ, m.runningPenalty z (pHold s)
  let zArc : ℝ → ℝ := fun s => z - m.zDotMax * s
  let qArc : ℝ → ℝ := fun s => m.inspiredInert (grid.gTrans j (zArc s)) (zArc s)
  let pArc : ℝ → EuclideanSpace ℝ (Fin m.n) := fun s =>
    WithLp.toLp 2 fun i => tissueCoord (m.rateConst i) (pHold τ i) qArc s
  let dt := grid.transitTime j
  (pArc dt, st.2 + rHold + ∫ s in (0 : ℝ)..dt, m.runningPenalty (zArc s) (pArc s))
/-- Recursive prefix evolution through the first `k` stops of `grid`. -/
noncomputable def evalPrefix (grid : DiscreteStopGrid G m)
    (τ : Fin grid.numStops → ℝ) (gStop : Fin grid.numStops → G) :
    ∀ k : ℕ, k ≤ grid.numStops → EuclideanSpace ℝ (Fin m.n) × ℝ
  | 0, _ => (m.pInit, 0)
  | k + 1, hk =>
      let j : Fin grid.numStops := ⟨k, hk⟩
      grid.arcStep j (τ j) (gStop j) (grid.evalPrefix τ gStop k (Nat.le_of_lt hk))
/-- Total duration `T(τ)` across all stops and transit segments of `grid`. -/
noncomputable def totalTime (τ : Fin grid.numStops → ℝ) : ℝ :=
  (∑ j : Fin grid.numStops, τ j) + ∑ j : Fin grid.numStops, grid.transitTime j
/-- Total accumulated and terminal risk `R(τ, g)` along `grid`. -/
@[expose] noncomputable def totalRisk (τ : Fin grid.numStops → ℝ)
    (gStop : Fin grid.numStops → G) : ℝ :=
  let res := grid.evalPrefix τ gStop grid.numStops le_rfl; res.2 + m.psi res.1
/-- Scalarized objective `J_λ(τ, g) = T(τ) + λ R(τ, g)` along `grid`. -/
@[expose] noncomputable def scalarCost (lam : ℝ) (τ : Fin grid.numStops → ℝ)
    (gStop : Fin grid.numStops → G) : ℝ :=
  grid.totalTime τ + lam * grid.totalRisk τ gStop

private lemma transit_depth_range (j : Fin grid.numStops) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (grid.transitTime j)) :
    grid.zStop j - m.zDotMax * s ∈ Set.Icc 0 m.zMax := by
  have hz_j := grid.hzStop_range j
  have hnext_nn : 0 ≤ grid.nextDepth j := by
    dsimp only [nextDepth]; split_ifs; exacts [(grid.hzStop_range _).1, grid.hzEnd_nonneg]
  have h1 := mul_le_mul_of_nonneg_left hs.2 m.hzDotMax.le
  have h2 : m.zDotMax * grid.transitTime j = grid.zStop j - grid.nextDepth j := by
    dsimp only [transitTime]; field_simp [m.hzDotMax.ne']
  exact ⟨by linarith, (sub_le_self _ (mul_nonneg m.hzDotMax.le hs.1)).trans hz_j.2⟩

private lemma transit_input_integrable [Finite G] [MeasurableSingletonClass G]
    (j : Fin grid.numStops) :
    IntervalIntegrable (fun s => m.inspiredInert (grid.gTrans j (grid.zStop j - m.zDotMax * s))
      (grid.zStop j - m.zDotMax * s)) volume 0 (grid.transitTime j) := by
  have hmeas : Measurable (fun s => m.inspiredInert (grid.gTrans j (grid.zStop j - m.zDotMax * s))
      (grid.zStop j - m.zDotMax * s)) :=
    ((Measurable.of_discrete : Measurable m.inertFrac).comp
      ((grid.hgTrans_meas j).comp (measurable_const.sub (measurable_const.mul measurable_id)))).mul
      ((measurable_const.add (measurable_const.mul
        (measurable_const.sub (measurable_const.mul measurable_id)))).sub measurable_const)
  refine intervalIntegrable_iff.mpr <| Set.uIoc_of_le (grid.transitTime_nonneg j) ▸
    MeasureTheory.Integrable.mono' (integrableOn_const (C := m.ambientPressure m.zMax - m.w)
      (by simp)) hmeas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_)
  have hm := grid.transit_depth_range j (Set.Ioc_subset_Icc_self hs)
  simpa only [Real.norm_of_nonneg (m.inspiredInert_nonneg _ hm.1)] using
    m.inspiredInert_le hm.1 hm.2

private lemma arcStep_running_integrable [Finite G] [MeasurableSingletonClass G]
    (j : Fin grid.numStops) {τ : ℝ} (hτ : 0 ≤ τ) (g : G) (P : EuclideanSpace ℝ (Fin m.n)) :
    IntervalIntegrable (fun s => m.runningPenalty (grid.zStop j)
      (WithLp.toLp 2 fun i => tissueCoord (m.rateConst i) (P i)
        (fun _ => m.inspiredInert g (grid.zStop j)) s)) volume 0 τ ∧
    IntervalIntegrable (fun s => m.runningPenalty (grid.zStop j - m.zDotMax * s)
      (WithLp.toLp 2 fun i => tissueCoord (m.rateConst i)
        ((WithLp.toLp 2 fun i => tissueCoord (m.rateConst i) (P i)
          (fun _ => m.inspiredInert g (grid.zStop j)) τ) i)
        (fun u => m.inspiredInert (grid.gTrans j (grid.zStop j - m.zDotMax * u))
          (grid.zStop j - m.zDotMax * u)) s)) volume 0 (grid.transitTime j) := by
  have hz_j := grid.hzStop_range j; have hdt := grid.transitTime_nonneg j
  have hp1 := (continuousOn_const : ContinuousOn (fun _ : ℝ => grid.zStop j) _).prodMk
    (Set.uIcc_of_le hτ ▸ tissueCoord_vec_continuousOn (m := m) P
      (q := fun _ => m.inspiredInert g (grid.zStop j)) intervalIntegrable_const)
  let pMid : EuclideanSpace ℝ (Fin m.n) := WithLp.toLp 2 fun i =>
    tissueCoord (m.rateConst i) (P i) (fun _ => m.inspiredInert g (grid.zStop j)) τ
  have hp2 := ((continuousOn_const : ContinuousOn (fun _ : ℝ => grid.zStop j) _).sub
    ((continuousOn_const : ContinuousOn (fun _ : ℝ => m.zDotMax) _).mul continuousOn_id)).prodMk
    (Set.uIcc_of_le hdt ▸
      tissueCoord_vec_continuousOn (m := m) pMid (grid.transit_input_integrable j))
  exact ⟨(Set.uIcc_of_le hτ ▸ (m.runningPenalty_continuousOn.comp hp1 fun _ _ =>
      ⟨hz_j.1, Set.mem_univ _⟩)).intervalIntegrable,
    (Set.uIcc_of_le hdt ▸ (m.runningPenalty_continuousOn.comp hp2 fun s hs =>
      ⟨(grid.transit_depth_range j hs).1, Set.mem_univ _⟩)).intervalIntegrable⟩

private lemma arcStep_mono [Finite G] [MeasurableSingletonClass G]
    (j : Fin grid.numStops) {τ : ℝ} (hτ : 0 ≤ τ) {g₁ g₂ : G}
    (hg : m.inertFrac g₁ ≤ m.inertFrac g₂) {st₁ st₂ : EuclideanSpace ℝ (Fin m.n) × ℝ}
    (hnn₁ : ∀ i, 0 ≤ st₁.1 i) (hP : ∀ i, st₁.1 i ≤ st₂.1 i) (hR : st₁.2 ≤ st₂.2) :
    (∀ i, 0 ≤ (grid.arcStep j τ g₁ st₁).1 i) ∧
    (∀ i, (grid.arcStep j τ g₁ st₁).1 i ≤ (grid.arcStep j τ g₂ st₂).1 i) ∧
    (grid.arcStep j τ g₁ st₁).2 ≤ (grid.arcStep j τ g₂ st₂).2 := by
  have hz_j := grid.hzStop_range j; have hdt := grid.transitTime_nonneg j
  have hq_le := mul_le_mul_of_nonneg_right hg (m.ambientPressure_sub_w_pos hz_j.1).le
  have hpHold_le : ∀ s ∈ Set.Icc 0 τ, ∀ i,
      tissueCoord (m.rateConst i) (st₁.1 i) (fun _ => m.inspiredInert g₁ (grid.zStop j)) s ≤
      tissueCoord (m.rateConst i) (st₂.1 i) (fun _ => m.inspiredInert g₂ (grid.zStop j)) s :=
    fun s hs i => tissueCoord_mono hs.1 (m.rateConst_pos i).le intervalIntegrable_const
      intervalIntegrable_const (hP i) (Eventually.of_forall fun _ => hq_le)
  have hqArc_int := grid.transit_input_integrable j
  let qArc : ℝ → ℝ := fun u =>
    m.inspiredInert (grid.gTrans j (grid.zStop j - m.zDotMax * u)) (grid.zStop j - m.zDotMax * u)
  have hpArc_le : ∀ s ∈ Set.Icc 0 (grid.transitTime j), ∀ i,
      tissueCoord (m.rateConst i) (tissueCoord (m.rateConst i) (st₁.1 i)
        (fun _ => m.inspiredInert g₁ (grid.zStop j)) τ) qArc s ≤
      tissueCoord (m.rateConst i) (tissueCoord (m.rateConst i) (st₂.1 i)
        (fun _ => m.inspiredInert g₂ (grid.zStop j)) τ) qArc s := fun s hs i =>
    have hsub : Set.uIcc 0 s ⊆ Set.uIcc 0 (grid.transitTime j) :=
      (Set.uIcc_of_le hdt).symm ▸ (Set.uIcc_of_le hs.1).symm ▸ Set.Icc_subset_Icc_right hs.2
    tissueCoord_mono hs.1 (m.rateConst_pos i).le (hqArc_int.mono_set hsub)
      (hqArc_int.mono_set hsub) (hpHold_le τ (Set.right_mem_Icc.mpr hτ) i)
      (Eventually.of_forall fun _ => le_rfl)
  have hi1 := grid.arcStep_running_integrable j hτ g₁ st₁.1
  have hi2 := grid.arcStep_running_integrable j hτ g₂ st₂.1
  refine ⟨fun i => tissueCoord_nonneg hdt (m.rateConst_pos i).le (tissueCoord_nonneg hτ
      (m.rateConst_pos i).le (hnn₁ i) (Eventually.of_forall fun _ =>
        m.inspiredInert_nonneg _ hz_j.1)) ((ae_restrict_mem measurableSet_Icc).mono fun s hs =>
        m.inspiredInert_nonneg _ (grid.transit_depth_range j hs).1),
    hpArc_le _ (Set.right_mem_Icc.mpr hdt), ?_⟩
  dsimp only [arcStep]
  exact add_le_add (add_le_add hR (intervalIntegral.integral_mono_on hτ hi1.1 hi2.1 fun s hs =>
    m.runningPenalty_mono_pressure hz_j.1 (hpHold_le s hs)))
    (intervalIntegral.integral_mono_on hdt hi1.2 hi2.2 fun s hs =>
      m.runningPenalty_mono_pressure (grid.transit_depth_range j hs).1 (hpArc_le s hs))

private lemma totalTime_nonneg {τ : Fin grid.numStops → ℝ} (hτ : ∀ j, τ j ∈ grid.dwellMenu j) :
    0 ≤ grid.totalTime τ :=
  add_nonneg (Finset.sum_nonneg fun j _ => grid.hdwell_nonneg j _ (hτ j))
    (Finset.sum_nonneg fun j _ => grid.transitTime_nonneg j)

private lemma totalRisk_nonneg_of [Finite G] [MeasurableSingletonClass G]
    {τ : Fin grid.numStops → ℝ} (hτ : ∀ j, 0 ≤ τ j) (gStop : Fin grid.numStops → G) :
    0 ≤ grid.totalRisk τ gStop := by
  have hind : ∀ k (hk : k ≤ grid.numStops),
      (∀ i, 0 ≤ (grid.evalPrefix τ gStop k hk).1 i) ∧ 0 ≤ (grid.evalPrefix τ gStop k hk).2 := by
    intro k; induction k with
    | zero => exact fun _ => ⟨m.hpInit_nonneg, le_rfl⟩
    | succ k ih =>
        intro hk; obtain ⟨hnn, hR⟩ := ih (Nat.le_of_lt hk); let j : Fin grid.numStops := ⟨k, hk⟩
        refine ⟨(grid.arcStep_mono j (hτ j) le_rfl hnn (fun _ => le_rfl) le_rfl).1, ?_⟩
        dsimp only [evalPrefix, arcStep]
        exact add_nonneg (add_nonneg hR (intervalIntegral.integral_nonneg (hτ j) fun _ _ =>
          m.runningPenalty_nonneg _ _)) (intervalIntegral.integral_nonneg
          (grid.transitTime_nonneg j) fun _ _ => m.runningPenalty_nonneg _ _)
  exact add_nonneg (hind grid.numStops le_rfl).2 (m.hpsi_nonneg _ (hind grid.numStops le_rfl).1)

/-- Pointwise dominance of any minimum-inert singleton gas assignment `gMin` over any feasible
stop-gas assignment `gStop` on `grid` (`cor:gas-pruning`). -/
theorem discreteGasPruning_dom [Finite G] [MeasurableSingletonClass G]
    {τ : Fin grid.numStops → ℝ} (hτ : ∀ j, 0 ≤ τ j) {gMin gStop : Fin grid.numStops → G}
    (hgMin : ∀ j, m.IsMinInertGas (grid.zStop j) (gMin j))
    (hgStop : ∀ j, m.IsFeasibleGas (grid.zStop j) (gStop j)) :
    grid.totalRisk τ gMin ≤ grid.totalRisk τ gStop ∧
    (∀ {lam : ℝ}, 0 ≤ lam → grid.scalarCost lam τ gMin ≤ grid.scalarCost lam τ gStop) := by
  have hind : ∀ k (hk : k ≤ grid.numStops),
      (∀ i, 0 ≤ (grid.evalPrefix τ gMin k hk).1 i) ∧
      (∀ i, (grid.evalPrefix τ gMin k hk).1 i ≤ (grid.evalPrefix τ gStop k hk).1 i) ∧
      (grid.evalPrefix τ gMin k hk).2 ≤ (grid.evalPrefix τ gStop k hk).2 := by
    intro k; induction k with
    | zero => exact fun _ => ⟨m.hpInit_nonneg, fun _ => le_rfl, le_rfl⟩
    | succ k ih =>
        intro hk; obtain ⟨hnn, hP, hR⟩ := ih (Nat.le_of_lt hk)
        exact grid.arcStep_mono ⟨k, hk⟩ (hτ ⟨k, hk⟩) ((hgMin ⟨k, hk⟩).2 _ (hgStop ⟨k, hk⟩))
          hnn hP hR
  obtain ⟨hnn, hP, hR⟩ := hind grid.numStops le_rfl
  have hrisk := add_le_add hR (m.hpsi_mono _ _ hnn hP)
  exact ⟨hrisk, fun hlam => add_le_add le_rfl (mul_le_mul_of_nonneg_left hrisk hlam)⟩

/-- Pruning every stop node `z_j` of `grid` to a singleton `{gMin j}` with
`gMin j ∈ minInertGases z_j` preserves the exact minimum scalarized value `J_λ`
(`cor:gas-pruning`). -/
theorem discreteGasPruning_scalar [Finite G] [MeasurableSingletonClass G]
    {gMin : Fin grid.numStops → G} (hgMin : ∀ j, m.IsMinInertGas (grid.zStop j) (gMin j))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf {v : ℝ | ∃ (τ : Fin grid.numStops → ℝ) (gStop : Fin grid.numStops → G),
      (∀ j, τ j ∈ grid.dwellMenu j) ∧ (∀ j, m.IsFeasibleGas (grid.zStop j) (gStop j)) ∧
      grid.scalarCost lam τ gStop = v} =
    sInf {v : ℝ | ∃ τ : Fin grid.numStops → ℝ,
      (∀ j, τ j ∈ grid.dwellMenu j) ∧ grid.scalarCost lam τ gMin = v} :=
  sInf_eq_of_sets
    (fun _ ⟨_τ, g, hτ, _, hv⟩ => hv ▸ add_nonneg (grid.totalTime_nonneg hτ)
      (mul_nonneg hlam (grid.totalRisk_nonneg_of (fun j => grid.hdwell_nonneg j _ (hτ j)) g)))
    (fun _ ⟨_τ, hτ, hv⟩ => hv ▸ add_nonneg (grid.totalTime_nonneg hτ)
      (mul_nonneg hlam (grid.totalRisk_nonneg_of (fun j => grid.hdwell_nonneg j _ (hτ j)) gMin)))
    (fun _ ⟨τ, hτ, hv⟩ => ⟨τ, gMin, hτ, fun j => (hgMin j).1, hv⟩)
    (fun _ ⟨τ, _, hτ, hg, hv⟩ => ⟨_, ⟨τ, hτ, rfl⟩, hv ▸
      (grid.discreteGasPruning_dom (fun j => grid.hdwell_nonneg j _ (hτ j)) hgMin hg).2 hlam⟩)

/-- Pruning every stop node `z_j` of `grid` to a singleton `{gMin j}` with
`gMin j ∈ minInertGases z_j` preserves the exact minimum capped duration `T` (`cor:gas-pruning`). -/
theorem discreteGasPruning_capped [Finite G] [MeasurableSingletonClass G]
    {gMin : Fin grid.numStops → G} (hgMin : ∀ j, m.IsMinInertGas (grid.zStop j) (gMin j))
    (rho : ℝ) :
    sInf {T : ℝ | ∃ (τ : Fin grid.numStops → ℝ) (gStop : Fin grid.numStops → G),
      (∀ j, τ j ∈ grid.dwellMenu j) ∧ (∀ j, m.IsFeasibleGas (grid.zStop j) (gStop j)) ∧
      grid.totalRisk τ gStop ≤ rho ∧ grid.totalTime τ = T} =
    sInf {T : ℝ | ∃ τ : Fin grid.numStops → ℝ,
      (∀ j, τ j ∈ grid.dwellMenu j) ∧ grid.totalRisk τ gMin ≤ rho ∧ grid.totalTime τ = T} :=
  sInf_eq_of_sets
    (fun _ ⟨_τ, _, hτ, _, _, hT⟩ => hT ▸ grid.totalTime_nonneg hτ)
    (fun _ ⟨_τ, hτ, _, hT⟩ => hT ▸ grid.totalTime_nonneg hτ)
    (fun _ ⟨τ, hτ, hr, hT⟩ => ⟨τ, gMin, hτ, fun j => (hgMin j).1, hr, hT⟩)
    (fun _ ⟨τ, _, hτ, hg, hr, hT⟩ => ⟨_, ⟨τ, hτ,
      (grid.discreteGasPruning_dom (fun j => grid.hdwell_nonneg j _ (hτ j)) hgMin hg).1.trans
        hr, rfl⟩, hT.le⟩)

end
end DiscreteStopGrid
end

end Papers.arxiv_2510_17551
end

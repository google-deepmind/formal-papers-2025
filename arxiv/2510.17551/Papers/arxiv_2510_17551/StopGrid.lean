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
public import Papers.arxiv_2510_17551.GasPruning
public import Papers.arxiv_2510_17551.WellPosedness
public import Papers.arxiv_2510_17551.SegmentedApproximation
public import Papers.arxiv_2510_17551.BangBangAndGrid

import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Finite Stop Grids Preserving Cell Feasibility and Risk Slack

Section 4.4 (`lem:grid`) of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `IsGridStagedProfile`, `isGridStagedProfile_def`, `IsGridStagedProfile.isSegmentedProfile`,
  `PureProfile.hold_ge_zExit`: finite cell-respecting grid-staged profiles.
* `exists_finite_stopGrid_near_segmented`, `exists_finite_stopGrid_near_scalar`,
  `exists_finite_stopGrid_near_capped`, `exists_finite_stopGrid_capped_of_slack`: existence of
  finite depth grids `Z_ε ⊆ [0, Z_max]` containing `z_exit` and all feasibility cell endpoints
  that achieve `ε`-optimality and exact cap feasibility under positive slack (`lem:grid`).

## Source correspondence

* `main.tex`: Section 4.4 (`lem:grid`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

section
variable {G : Type*}

private lemma ambientPressure_val (m : DecompressionModel G) (z : ℝ) :
    m.ambientPressure z = m.pSurf + m.gamma * z := rfl

private lemma inspiredInert_val (m : DecompressionModel G) (g : G) (z : ℝ) :
    m.inspiredInert g z = m.inertFrac g * (m.ambientPressure z - m.w) := rfl

private lemma tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

/-! ## Finite Stop Grid Suffices (`lem:grid`) -/

/-- A finite segmented minimum-inert envelope profile whose positive-length hold stops all lie on
the finite depth grid `Zgrid` (with `0, z_exit ∈ Zgrid` and all holds at depth `≥ z_exit`)
(`lem:grid`). -/
def IsGridStagedProfile [Fintype G] [MeasurableSpace G] {m : DecompressionModel G}
    (Zgrid : Finset ℝ) (p : PureProfile m) : Prop :=
  (∀ t ∈ Set.Icc 0 p.horizon, p.g t = m.envelopeSelector (p.z t)) ∧
  (0 : ℝ) ∈ Zgrid ∧ m.zExit ∈ Zgrid ∧
  ∃ (M : ℕ) (t : Fin (M + 1) → ℝ),
    Monotone t ∧ t 0 = 0 ∧ t (Fin.last M) = p.horizon ∧
    ∀ j : Fin M,
      (((∀ s ∈ Set.Icc (t j.castSucc) (t j.succ), p.z s = p.z (t j.castSucc)) ∧
          (t j.castSucc < t j.succ →
            p.z (t j.castSucc) ∈ Zgrid ∧ m.zExit ≤ p.z (t j.castSucc))) ∨
        (∀ s ∈ Set.Icc (t j.castSucc) (t j.succ),
          p.z s = p.z (t j.castSucc) - m.zDotMax * (s - t j.castSucc))) ∧
      ∃ g : G, ∀ s ∈ Set.Ioo (t j.castSucc) (t j.succ), p.g s = g

/-- Defining characterization for `IsGridStagedProfile`. -/
theorem isGridStagedProfile_def [Fintype G] [MeasurableSpace G] {m : DecompressionModel G}
    (Zgrid : Finset ℝ) (p : PureProfile m) :
    IsGridStagedProfile Zgrid p ↔
      (∀ t ∈ Set.Icc 0 p.horizon, p.g t = m.envelopeSelector (p.z t)) ∧
      (0 : ℝ) ∈ Zgrid ∧ m.zExit ∈ Zgrid ∧
      ∃ (M : ℕ) (t : Fin (M + 1) → ℝ),
        Monotone t ∧ t 0 = 0 ∧ t (Fin.last M) = p.horizon ∧
        ∀ j : Fin M,
          (((∀ s ∈ Set.Icc (t j.castSucc) (t j.succ), p.z s = p.z (t j.castSucc)) ∧
              (t j.castSucc < t j.succ →
                p.z (t j.castSucc) ∈ Zgrid ∧ m.zExit ≤ p.z (t j.castSucc))) ∨
            (∀ s ∈ Set.Icc (t j.castSucc) (t j.succ),
              p.z s = p.z (t j.castSucc) - m.zDotMax * (s - t j.castSucc))) ∧
          ∃ g : G, ∀ s ∈ Set.Ioo (t j.castSucc) (t j.succ), p.g s = g :=
  ⟨id, id⟩

/-- Every grid-staged profile is a finite segmented profile. -/
theorem IsGridStagedProfile.isSegmentedProfile [Fintype G] [MeasurableSpace G]
    {m : DecompressionModel G} {Zgrid : Finset ℝ} {p : PureProfile m}
    (hp : IsGridStagedProfile Zgrid p) : IsSegmentedProfile p :=
  let ⟨hg, _, _, M, t, hm, h0, hM, hseg⟩ := hp
  ⟨hg, M, t, hm, h0, hM, fun j => ⟨(hseg j).1.imp And.left id, (hseg j).2⟩⟩

/-- Every positive-duration constant-depth hold of an admissible pure profile lies at or above
`m.zExit` (`lem:grid`). -/
theorem PureProfile.hold_ge_zExit [MeasurableSpace G] {m : DecompressionModel G} (p : PureProfile m)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ p.horizon)
    (hconst : ∀ s ∈ Set.Icc a b, p.z s = p.z a) : m.zExit ≤ p.z a := by
  by_contra hlt; push Not at hlt
  have hsub : Set.Ioo a b ⊆ Set.Icc 0 p.horizon := fun _ hs => ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩
  have hfalse : ∀ᵐ s ∂volume.restrict (Set.Ioo a b), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub p.hz_exit,
      ae_restrict_mem measurableSet_Ioo] with s hs_ex hs
    have hd : HasDerivAt p.z 0 s := (hasDerivAt_const s (p.z a)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun u hu => hconst u ⟨hu.1.le, hu.2.le⟩)
    have hpos := p.hz_first_hit s ⟨ha.trans hs.1.le, hs.2.trans_le hb⟩
    linarith [hs_ex hpos ((hconst s ⟨hs.1.le, hs.2.le⟩).symm ▸ hlt), hd.deriv, m.hzDotMax]
  have hzero : volume (Set.Ioo a b) = 0 := by
    simpa only [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hfalse
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero; linarith

private noncomputable def stopGridBase (m : DecompressionModel G) [Fintype G] (δ : ℝ) : Finset ℝ :=
  let K : ℕ := Nat.ceil (m.zMax / δ) + 1
  (({0, m.zExit, m.zStart} : Finset ℝ) ∪ Finset.univ.image m.feasibilityPartition.endpoints) ∪
    (Finset.range (K + 1)).image fun j : ℕ => (j : ℝ) * (m.zMax / (K : ℝ))

private lemma stopGridBase_mem_Icc [Fintype G] {m : DecompressionModel G} {δ : ℝ} :
    (↑(stopGridBase m δ) : Set ℝ) ⊆ Set.Icc 0 m.zMax := by
  intro z hz
  simp only [stopGridBase, Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range] at hz
  rcases hz with ((rfl | rfl | rfl) | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩
  · exact ⟨le_rfl, m.hzMax⟩
  · exact ⟨m.hzExit_pos.le, m.hzExit_le⟩
  · exact m.hzStart
  · exact ⟨m.feasibilityPartition.hzero ▸ m.feasibilityPartition.hmono.monotone (Fin.zero_le j),
      m.feasibilityPartition.hzMax ▸ m.feasibilityPartition.hmono.monotone (Fin.le_last j)⟩
  · have hK : (0 : ℝ) < ((Nat.ceil (m.zMax / δ) + 1 : ℕ) : ℝ) := by positivity
    have hΔ : 0 ≤ m.zMax / ((Nat.ceil (m.zMax / δ) + 1 : ℕ) : ℝ) := div_nonneg m.hzMax hK.le
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hΔ, (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.lt_succ_iff.mp hj : (j : ℝ) ≤ (Nat.ceil (m.zMax / δ) + 1 : ℕ))
      hΔ).trans_eq (mul_div_cancel₀ _ hK.ne')⟩

private noncomputable def cellWitness (m : DecompressionModel G) [Fintype G] (δ : ℝ)
    (k : Fin m.feasibilityPartition.numCells) : ℝ :=
  let P := m.feasibilityPartition
  let U := (stopGridBase m δ).filter fun g => P.endpoints k.castSucc < g
  have hU : U.Nonempty := ⟨P.endpoints k.succ, Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ _))), P.hmono Fin.castSucc_lt_succ⟩⟩
  (P.endpoints k.castSucc + min (U.min' hU) (P.endpoints k.castSucc + δ)) / 2

private noncomputable def stopGrid (m : DecompressionModel G) [Fintype G] (δ : ℝ) : Finset ℝ :=
  stopGridBase m δ ∪ Finset.univ.image (cellWitness m δ)

private lemma cellWitness_spec [Fintype G] (m : DecompressionModel G) {δ : ℝ} (hδ : 0 < δ)
    (k : Fin m.feasibilityPartition.numCells) :
    let P := m.feasibilityPartition
    cellWitness m δ k ∈ Set.Ioo (P.endpoints k.castSucc) (P.endpoints k.succ) ∧
      cellWitness m δ k < P.endpoints k.castSucc + δ ∧
      ∀ g ∈ stopGridBase m δ, P.endpoints k.castSucc < g → cellWitness m δ k < g := by
  intro P; dsimp only [cellWitness]
  let U := (stopGridBase m δ).filter fun g => P.endpoints k.castSucc < g
  have hU : U.Nonempty := ⟨P.endpoints k.succ, Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ _))), P.hmono Fin.castSucc_lt_succ⟩⟩
  have hmin_gt : P.endpoints k.castSucc < U.min' hU := (Finset.mem_filter.mp (U.min'_mem hU)).2
  have hmin_le : U.min' hU ≤ P.endpoints k.succ := Finset.min'_le U _ (Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ _))), P.hmono Fin.castSucc_lt_succ⟩)
  have hlt1 := lt_min hmin_gt (by linarith : P.endpoints k.castSucc < P.endpoints k.castSucc + δ)
  refine ⟨⟨by linarith, by linarith [min_le_left (U.min' hU) (P.endpoints k.castSucc + δ)]⟩,
    by linarith [min_le_right (U.min' hU) (P.endpoints k.castSucc + δ)], fun g hg hgt => ?_⟩
  linarith [Finset.min'_le U g (Finset.mem_filter.mpr ⟨hg, hgt⟩),
    min_le_left (U.min' hU) (P.endpoints k.castSucc + δ)]

private lemma stopGrid_spec [Fintype G] (m : DecompressionModel G) {δ : ℝ} (hδ : 0 < δ) :
    (↑(stopGrid m δ) : Set ℝ) ⊆ Set.Icc 0 m.zMax ∧
      (0 : ℝ) ∈ stopGrid m δ ∧ m.zExit ∈ stopGrid m δ ∧ m.zStart ∈ stopGrid m δ ∧
      ∀ j : Fin (m.feasibilityPartition.numCells + 1),
        m.feasibilityPartition.endpoints j ∈ stopGrid m δ := by
  let P := m.feasibilityPartition
  refine ⟨fun z hz => ?_, by simp [stopGrid, stopGridBase], by simp [stopGrid, stopGridBase],
    by simp [stopGrid, stopGridBase], fun j => by simp [stopGrid, stopGridBase]⟩
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hz0 | hzw
  · exact stopGridBase_mem_Icc hz0
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hzw; have hw := (cellWitness_spec m hδ k).1
    exact ⟨(P.hzero ▸ P.hmono.monotone (Fin.zero_le k.castSucc)).trans hw.1.le,
      hw.2.le.trans (P.hzMax ▸ P.hmono.monotone (Fin.le_last k.succ))⟩

private noncomputable def maxLeOrZero (Z : Finset ℝ) (z : ℝ) : ℝ :=
  let F := Z.filter (· ≤ z); if h : F.Nonempty then F.max' h else 0

private noncomputable def cellSnap (m : DecompressionModel G) [Fintype G] (δ z : ℝ) : ℝ :=
  let P := m.feasibilityPartition; let gf := maxLeOrZero (stopGrid m δ) z
  if h : ∃ k : Fin P.numCells, z ∈ Set.Ioo (P.endpoints k.castSucc) (P.endpoints k.succ) then
    max gf (cellWitness m δ h.choose)
  else gf

private lemma mem_endpoints_or_Ioo [Fintype G] (m : DecompressionModel G) {z : ℝ}
    (hz : z ∈ Set.Icc 0 m.zMax) :
    (∃ j : Fin (m.feasibilityPartition.numCells + 1), z = m.feasibilityPartition.endpoints j) ∨
      ∃ k : Fin m.feasibilityPartition.numCells,
        z ∈ Set.Ioo (m.feasibilityPartition.endpoints k.castSucc)
          (m.feasibilityPartition.endpoints k.succ) := by
  classical
  let P := m.feasibilityPartition
  let S := Finset.univ.filter fun j : Fin (P.numCells + 1) => P.endpoints j ≤ z
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, P.hzero.symm ▸ hz.1⟩⟩
  let j := S.max' hS; have hj_le : P.endpoints j ≤ z := (Finset.mem_filter.mp (S.max'_mem hS)).2
  rcases eq_or_lt_of_le hj_le with hjeq | hjlt; · exact Or.inl ⟨j, hjeq.symm⟩
  · have hj_lt : j.1 < P.numCells := by
      by_contra hge
      have hjlast : j = Fin.last P.numCells := Fin.ext (by have := j.2; rw [Fin.val_last]; omega)
      linarith [P.hzMax ▸ hjlast ▸ hjlt, hz.2]
    refine Or.inr ⟨⟨j.1, hj_lt⟩, hjlt, ?_⟩; by_contra hle
    have hmax := Finset.le_max' S ⟨j.1 + 1, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
    rw [Fin.le_def] at hmax; change j.1 + 1 ≤ j.1 at hmax; omega

private lemma maxLeOrZero_spec {Z : Finset ℝ} (h0 : (0 : ℝ) ∈ Z) {z : ℝ} (hz : 0 ≤ z) :
    maxLeOrZero Z z ∈ Z ∧ maxLeOrZero Z z ≤ z ∧ ∀ g ∈ Z, g ≤ z → g ≤ maxLeOrZero Z z := by
  classical
  let F := Z.filter (· ≤ z); have hF : F.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, hz⟩⟩
  dsimp only [maxLeOrZero]; split_ifs with h
  · have hm := Finset.mem_filter.mp (F.max'_mem h)
    exact ⟨hm.1, hm.2, fun g hg hgz => Finset.le_max' F g (Finset.mem_filter.mpr ⟨hg, hgz⟩)⟩
  · exact absurd hF h

private lemma Ioo_cell_unique [Fintype G] {m : DecompressionModel G} {z : ℝ}
    {k₁ k₂ : Fin m.feasibilityPartition.numCells}
    (h1 : z ∈ Set.Ioo (m.feasibilityPartition.endpoints k₁.castSucc)
      (m.feasibilityPartition.endpoints k₁.succ))
    (h2 : z ∈ Set.Ioo (m.feasibilityPartition.endpoints k₂.castSucc)
      (m.feasibilityPartition.endpoints k₂.succ)) : k₁ = k₂ := by
  let P := m.feasibilityPartition; by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := P.hmono.monotone (Fin.le_def.mpr hlt : k₁.succ ≤ k₂.castSucc); linarith [h1.2, h2.1]
  · have := P.hmono.monotone (Fin.le_def.mpr hgt : k₂.succ ≤ k₁.castSucc); linarith [h1.1, h2.2]

private lemma cellSnap_props [Fintype G] (m : DecompressionModel G) {δ : ℝ} (hδ : 0 < δ) :
    (∀ z ∈ Set.Icc 0 m.zMax, cellSnap m δ z ∈ stopGrid m δ ∧ |cellSnap m δ z - z| ≤ δ ∧
      m.envelopeSelector (cellSnap m δ z) = m.envelopeSelector z ∧
      (z = 0 → cellSnap m δ z = 0) ∧ (z = m.zStart → cellSnap m δ z = m.zStart) ∧
      (m.zExit ≤ z → m.zExit ≤ cellSnap m δ z) ∧ (0 < z → 0 < cellSnap m δ z)) ∧
    MonotoneOn (cellSnap m δ) (Set.Icc 0 m.zMax) := by
  classical
  let P := m.feasibilityPartition; let Z := stopGrid m δ; have hZ := stopGrid_spec m hδ
  have hcell : ∀ {z : ℝ} (hz : z ∈ Set.Icc 0 m.zMax), cellSnap m δ z ∈ Z ∧
      |cellSnap m δ z - z| ≤ δ ∧ m.envelopeSelector (cellSnap m δ z) = m.envelopeSelector z ∧
      (z = 0 → cellSnap m δ z = 0) ∧ (z = m.zStart → cellSnap m δ z = m.zStart) ∧
      (m.zExit ≤ z → m.zExit ≤ cellSnap m δ z) ∧ (0 < z → 0 < cellSnap m δ z) := fun {z} hz => by
    obtain ⟨hgf_mem, hgf_le, hgf_max⟩ := maxLeOrZero_spec hZ.2.1 hz.1
    dsimp only [cellSnap]; split_ifs with hIoo
    · set k := hIoo.choose; have hk_spec := hIoo.choose_spec; have hw := cellWitness_spec m hδ k
      have hw_mem : cellWitness m δ k ∈ Z :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hmax_mem : max (maxLeOrZero Z z) (cellWitness m δ k) ∈ Z := by
        rcases le_total (maxLeOrZero Z z) (cellWitness m δ k) with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
      have hsnap_in : max (maxLeOrZero Z z) (cellWitness m δ k) ∈
          Set.Ioo (P.endpoints k.castSucc) (P.endpoints k.succ) :=
        ⟨lt_max_of_lt_right hw.1.1, max_lt (hgf_le.trans_lt hk_spec.2) hw.1.2⟩
      let K := Nat.ceil (m.zMax / δ) + 1; let Δ := m.zMax / (K : ℝ)
      have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hΔ_pos : 0 < Δ := div_pos (m.hzExit_pos.trans_le m.hzExit_le) hK_pos
      have hΔ_lt : Δ < δ := (div_lt_iff₀ hK_pos).mpr <|
        ((div_lt_iff₀ hδ).mp ((Nat.le_ceil _).trans_lt
        (by exact_mod_cast Nat.lt_succ_self _))).trans_eq (mul_comm _ _)
      let r := Nat.floor (z / Δ)
      have hr_lt : r < K := (Nat.floor_lt (div_nonneg hz.1 hΔ_pos.le)).mpr ((div_lt_iff₀ hΔ_pos).mpr
        ((hk_spec.2.trans_le (P.hzMax ▸ P.hmono.monotone (Fin.le_last k.succ))).trans_eq
          (mul_div_cancel₀ m.zMax hK_pos.ne').symm))
      have hgf_ge_r : (r : ℝ) * Δ ≤ maxLeOrZero Z z := hgf_max _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_lt hr_lt), rfl⟩)))
        ((le_div_iff₀ hΔ_pos).mp (Nat.floor_le (div_nonneg hz.1 hΔ_pos.le)))
      have hz_sub_hr : z - (r : ℝ) * Δ < δ := by
        linarith [(div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one (z / Δ))]
      refine ⟨hmax_mem, abs_le.mpr
          ⟨by linarith [le_max_left (maxLeOrZero Z z) (cellWitness m δ k)],
           sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith [hw.2.1, hk_spec.1]))⟩,
        m.envelopeSelector_const_on_cell k hsnap_in hk_spec,
        fun hz0 => by linarith [hk_spec.1, P.hzero ▸ P.hmono.monotone (Fin.zero_le k.castSucc)],
        fun hzS => ?_, fun hEx => (hgf_max m.zExit hZ.2.2.1 hEx).trans (le_max_left _ _),
        fun _ => lt_max_of_lt_right
          ((P.hzero ▸ P.hmono.monotone (Fin.zero_le k.castSucc)).trans_lt hw.1.1)⟩
      have hgf_S : maxLeOrZero Z z = m.zStart :=
        le_antisymm (hzS ▸ hgf_le) (hgf_max m.zStart hZ.2.2.2.1 (hzS ▸ le_rfl))
      have hw_lt_S := hw.2.2 m.zStart (by simp [stopGridBase]) (hzS ▸ hk_spec.1)
      change max (maxLeOrZero Z z) (cellWitness m δ k) = m.zStart
      rw [hgf_S]; exact max_eq_left hw_lt_S.le
    · obtain ⟨j, hj⟩ := (mem_endpoints_or_Ioo m hz).resolve_right hIoo
      rw [le_antisymm hgf_le (hgf_max z (hj ▸ hZ.2.2.2.2 j) le_rfl)]
      exact ⟨hj ▸ hZ.2.2.2.2 j, by simp [hδ.le], rfl, id, id, id, id⟩
  refine ⟨fun z hz => hcell hz, fun z₁ hz₁ z₂ hz₂ h12 => ?_⟩
  rcases eq_or_lt_of_le h12 with rfl | hlt; · exact le_rfl
  have hgf_mono : maxLeOrZero Z z₁ ≤ maxLeOrZero Z z₂ := (maxLeOrZero_spec hZ.2.1 hz₂.1).2.2 _
    (maxLeOrZero_spec hZ.2.1 hz₁.1).1 ((maxLeOrZero_spec hZ.2.1 hz₁.1).2.1.trans h12)
  have hgf_le_snap : maxLeOrZero Z z₂ ≤ cellSnap m δ z₂ := by
    dsimp only [cellSnap]; split_ifs; exacts [le_max_left _ _, le_rfl]
  by_cases h1 : ∃ k : Fin P.numCells, z₁ ∈ Set.Ioo (P.endpoints k.castSucc) (P.endpoints k.succ)
  · obtain ⟨k, hk1⟩ := h1
    have hs1 : cellSnap m δ z₁ = max (maxLeOrZero Z z₁) (cellWitness m δ k) := by
      dsimp only [cellSnap]; split_ifs with h1''
      exacts [congrArg (max _) (congrArg (cellWitness m δ) (Ioo_cell_unique h1''.choose_spec hk1)),
        absurd ⟨k, hk1⟩ h1'']
    rcases lt_or_ge z₂ (P.endpoints k.succ) with hz2_lt | hz2_ge
    · rw [hs1]; dsimp only [cellSnap]; split_ifs with h2
      · rw [Ioo_cell_unique h2.choose_spec ⟨hk1.1.trans hlt, hz2_lt⟩]
        exact max_le_max hgf_mono le_rfl
      · exact absurd ⟨k, hk1.1.trans hlt, hz2_lt⟩ h2
    · have hsnap1_lt : cellSnap m δ z₁ < P.endpoints k.succ := hs1 ▸ max_lt
        ((maxLeOrZero_spec hZ.2.1 hz₁.1).2.1.trans_lt hk1.2) (cellWitness_spec m hδ k).1.2
      exact hsnap1_lt.le.trans (((maxLeOrZero_spec hZ.2.1 hz₂.1).2.2 (P.endpoints k.succ)
        (hZ.2.2.2.2 k.succ) hz2_ge).trans hgf_le_snap)
  · have hs1 : cellSnap m δ z₁ = z₁ := by
      obtain ⟨j, hj⟩ := (mem_endpoints_or_Ioo m hz₁).resolve_right h1
      have hs1' : cellSnap m δ z₁ = maxLeOrZero Z z₁ := by
        dsimp only [cellSnap]; split_ifs with h1'; exacts [absurd h1' h1, rfl]
      exact hs1'.trans (le_antisymm (maxLeOrZero_spec hZ.2.1 hz₁.1).2.1
        ((maxLeOrZero_spec hZ.2.1 hz₁.1).2.2 z₁ (hj ▸ hZ.2.2.2.2 j) le_rfl))
    exact (hs1 ▸ (maxLeOrZero_spec hZ.2.1 hz₂.1).2.2 z₁ (hs1 ▸ (hcell hz₁).1) h12).trans
      hgf_le_snap

private lemma glue_antitone_lipschitz {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {L : ℝ} (hL : 0 ≤ L)
    {f : ℝ → ℝ} (ha : AntitoneOn f (Set.Icc a b)) (hb : AntitoneOn f (Set.Icc b c))
    (hla : LipschitzOnWith L.toNNReal f (Set.Icc a b))
    (hlb : LipschitzOnWith L.toNNReal f (Set.Icc b c)) :
    AntitoneOn f (Set.Icc a c) ∧ LipschitzOnWith L.toNNReal f (Set.Icc a c) := by
  refine ⟨fun x hx y hy hxy => ?_, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_⟩
  · rcases le_total y b with hyb | hby; · exact ha ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
    · rcases le_total x b with hxb | hbx
      exacts [(hb ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hby).trans (ha ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb),
        hb ⟨hbx, hx.2⟩ ⟨hby, hy.2⟩ hxy]
  · rw [lipschitzOnWith_iff_dist_le_mul] at hla hlb
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
    rcases le_total y b with hyb | hby; · exact hla x ⟨hx.1, hxy.trans hyb⟩ y ⟨hy.1, hyb⟩
    rcases le_total x b with hxb | hbx
    · have h1 := hla x ⟨hx.1, hxb⟩ b ⟨hab, le_rfl⟩; have h2 := hlb b ⟨le_rfl, hbc⟩ y ⟨hby, hy.2⟩
      simp only [Real.dist_eq, Real.coe_toNNReal _ hL] at h1 h2 ⊢
      rw [abs_sub_comm x b, abs_of_nonneg (sub_nonneg.mpr hxb)] at h1
      rw [abs_sub_comm b y, abs_of_nonneg (sub_nonneg.mpr hby)] at h2
      rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact (abs_sub_le (f x) (f b) (f y)).trans (by linarith)
    · exact hlb x ⟨hbx, hx.2⟩ y ⟨hby, hy.2⟩

private lemma pure_tissueState_l1_le_L1 [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {m : DecompressionModel G} (q p : PureProfile m) {T : ℝ} (hqT : q.horizon = T)
    (hpT : p.horizon = T) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    ∑ i : Fin m.n, |q.tissueState s i - p.tissueState s i| ≤ (∑ i : Fin m.n, m.rateConst i) *
      ∫ u in (0 : ℝ)..T, |q.drivingInput u - p.drivingInput u| := by
  have hT_nn : 0 ≤ T := hs.1.trans hs.2; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_; have hk := m.rateConst_pos i
  have hsub_t := Set.uIcc_of_le hT_nn ▸ Set.uIcc_of_le hs.1 ▸ Set.Icc_subset_Icc_right hs.2
  have he_c : ContinuousOn (fun u => Real.exp (-m.rateConst i * (s - u))) (Set.uIcc 0 s) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hdiff : q.tissueState s i - p.tissueState s i = m.rateConst i * ∫ u in (0 : ℝ)..s,
      Real.exp (-m.rateConst i * (s - u)) * (q.drivingInput u - p.drivingInput u) := by
    rw [pure_tissueState_eq, pure_tissueState_eq, m.tissuePath_apply, m.tissuePath_apply,
      tissueCoord_val, tissueCoord_val, ← show (fun u => Real.exp (-m.rateConst i * (s - u)) *
        q.drivingInput u - Real.exp (-m.rateConst i * (s - u)) * p.drivingInput u) = fun u =>
        Real.exp (-m.rateConst i * (s - u)) * (q.drivingInput u - p.drivingInput u) from
        funext fun _ => by ring, intervalIntegral.integral_sub
        (((hqT ▸ q.drivingInput_intervalIntegrable).mono_set hsub_t).continuousOn_mul he_c)
        (((hpT ▸ p.drivingInput_intervalIntegrable).mono_set hsub_t).continuousOn_mul he_c)]; ring
  rw [hdiff, abs_mul, abs_of_pos hk]; refine mul_le_mul_of_nonneg_left ?_ hk.le
  rw [← Real.norm_eq_abs]
  have hint := ((hqT ▸ q.drivingInput_intervalIntegrable).sub
    (hpT ▸ p.drivingInput_intervalIntegrable)).norm
  refine (intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_ (hint.mono_set hsub_t)).trans ?_
  · filter_upwards with u hu; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hk, hu.2]))
  · have hsum := intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hsub_t)
      (hint.mono_set (Set.uIcc_of_le hT_nn ▸ Set.uIcc_of_le hs.2 ▸ Set.Icc_subset_Icc_left hs.1))
    have hnn : 0 ≤ ∫ u in s..T, |q.drivingInput u - p.drivingInput u| :=
      intervalIntegral.integral_nonneg hs.2 fun _ _ => abs_nonneg _
    simp_rw [Real.norm_eq_abs] at hsum ⊢; linarith

private lemma fin_prefix_sum_succ {M : ℕ} (τ : Fin M → ℝ) (j : Fin M) :
    (∑ i : Fin M, if i.1 < j.1 + 1 then τ i else 0) =
      (∑ i : Fin M, if i.1 < j.1 then τ i else 0) + τ j := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    by_cases h : i.1 < j.1 <;> simp [h, show i.1 < j.1 + 1 ↔ i.1 < j.1 by omega]
  · simp

private lemma interval_overlap_l1_bound {T a b a' b' d B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 ≤ d) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hda : |a' - a| ≤ d) (hdb : |b' - b| ≤ d) {diff : ℝ → ℝ}
    (hint : IntervalIntegrable diff volume 0 T) (hbdd : ∀ s ∈ Set.Icc a b, diff s ≤ B)
    (hov : ∀ s ∈ Set.Icc a b ∩ Set.Icc a' b', diff s ≤ C) :
    ∫ s in a..b, diff s ≤ 2 * B * d + (b - a) * C := by
  let u := min b (max a a'); let v := max u (min b b')
  have hau : a ≤ u := le_min hab (le_max_left _ _); have huv : u ≤ v := le_max_left _ _
  have hvb : v ≤ b := max_le (min_le_left _ _) (min_le_left _ _)
  have hint_sub : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ b → IntervalIntegrable diff volume x y :=
    fun hax hxy hyb => hint.mono_set (by
      rw [Set.uIcc_of_le (ha.trans (hab.trans hb)), Set.uIcc_of_le hxy]
      exact Set.Icc_subset_Icc (ha.trans hax) (hyb.trans hb))
  have h_int_bdd : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ b → ∫ s in x..y, diff s ≤ (y - x) * B :=
    fun hax hxy hyb => (intervalIntegral.integral_mono_on hxy (hint_sub hax hxy hyb)
      intervalIntegrable_const fun s hs => hbdd s ⟨hax.trans hs.1, hs.2.trans hyb⟩).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul])
  have h1 : ∫ s in a..u, diff s ≤ B * d := by
    have hlen : u - a ≤ d := (sub_le_sub_right (min_le_right b _) a).trans
      (sub_le_iff_le_add'.mpr (max_le (le_add_of_nonneg_right hd)
        (by linarith [(abs_le.mp hda).2])))
    exact (h_int_bdd le_rfl hau (huv.trans hvb)).trans
      ((mul_le_mul_of_nonneg_right hlen hB).trans_eq (mul_comm _ _))
  have h3 : ∫ s in v..b, diff s ≤ B * d := by
    have hlen : b - v ≤ d := (sub_le_sub_left (le_max_right u _) b).trans
      (by linarith [(abs_le.mp hdb).1, min_le_right b b', min_le_left b b',
        le_min (sub_le_self b hd) (by linarith [(abs_le.mp hdb).1] : b - d ≤ b')])
    exact (h_int_bdd (hau.trans huv) hvb le_rfl).trans
      ((mul_le_mul_of_nonneg_right hlen hB).trans_eq (mul_comm _ _))
  have h2 : ∫ s in u..v, diff s ≤ (b - a) * C := by
    rcases eq_or_lt_of_le huv with huv_eq | huv_lt
    · rw [huv_eq, intervalIntegral.integral_same]; exact mul_nonneg (sub_nonneg.mpr hab) hC
    · have hu_lt : u < min b b' := (lt_max_iff.mp huv_lt).resolve_left (lt_irrefl u)
      have hv_eq : v = min b b' := max_eq_right_of_lt hu_lt
      have hu_eq : u = max a a' := min_eq_right_of_lt (by
        have hlt_b : u < b := hu_lt.trans_le (min_le_left _ _)
        by_contra hle; exact absurd (min_eq_left (not_lt.mp hle) ▸ hlt_b) (lt_irrefl b))
      refine (intervalIntegral.integral_mono_on huv_lt.le (hint_sub hau huv hvb)
        intervalIntegrable_const fun s hs => hov s ⟨⟨hau.trans hs.1, hs.2.trans hvb⟩,
          ⟨(le_max_right a a').trans (hu_eq ▸ hs.1),
           hs.2.trans (hv_eq ▸ min_le_right _ _)⟩⟩).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hC
  have hadd : ∫ s in a..b, diff s =
      (∫ s in a..u, diff s) + (∫ s in u..v, diff s) + ∫ s in v..b, diff s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_sub le_rfl (hau.trans huv) hvb) (hint_sub (hau.trans huv) hvb le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_sub le_rfl hau (huv.trans hvb)) (hint_sub hau huv hvb)]
  linarith

private lemma staged_pw_trajectory [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {m : DecompressionModel G} (Z : Finset ℝ) (h0Z : (0 : ℝ) ∈ Z) (hexZ : m.zExit ∈ Z)
    {M : ℕ} {T : ℝ} (hT : 0 ≤ T) {t' z' : Fin (M + 1) → ℝ}
    (ht'_mono : Monotone t') (ht'0 : t' 0 = 0) (ht'M : t' (Fin.last M) = T)
    (hz'0 : z' 0 = m.zStart) (hz'M : z' (Fin.last M) = 0)
    (hz'_range : ∀ k, z' k ∈ Set.Icc 0 m.zMax) (isHold : Fin M → Prop) [DecidablePred isHold]
    (hhold_spec : ∀ j : Fin M, isHold j → z' j.succ = z' j.castSucc ∧
      (t' j.castSucc < t' j.succ → z' j.castSucc ∈ Z ∧ m.zExit ≤ z' j.castSucc))
    (htrans_spec : ∀ j : Fin M, ¬isHold j →
      z' j.castSucc - z' j.succ = m.zDotMax * (t' j.succ - t' j.castSucc)) :
    ∃ q : PureProfile m, IsGridStagedProfile Z q ∧ q.horizon = T ∧
      ∀ j : Fin M, ∀ s ∈ Set.Icc (t' j.castSucc) (t' j.succ), q.z s =
        if isHold j then z' j.castSucc else z' j.castSucc - m.zDotMax * (s - t' j.castSucc) := by
  classical
  let segFun : Fin M → ℝ → ℝ := fun j s =>
    if isHold j then z' j.castSucc else z' j.castSucc - m.zDotMax * (s - t' j.castSucc)
  have hseg_end : ∀ j : Fin M, segFun j (t' j.castSucc) = z' j.castSucc ∧
      segFun j (t' j.succ) = z' j.succ := fun j => by
    dsimp only [segFun]; split_ifs with hj
    exacts [⟨rfl, (hhold_spec j hj).1.symm⟩, ⟨by ring, by linarith [htrans_spec j hj]⟩]
  have hz_const_eq : ∀ {a b : Fin (M + 1)}, a ≤ b → t' a = t' b → z' a = z' b := by
    have hrun : ∀ d (a b : Fin (M + 1)), b.1 - a.1 = d → a ≤ b → t' a = t' b → z' a = z' b := by
      intro d; induction d with
      | zero => intro a b _ _ _; obtain rfl : a = b := Fin.ext (by omega); rfl
      | succ d ih =>
        intro a b hd hab hteq; have hlt : a.1 < b.1 := by omega
        let j : Fin M := ⟨a.1, by omega⟩; have hj_le : j.succ ≤ b := Fin.le_def.mpr hlt
        have hj_eq : t' j.castSucc = t' j.succ :=
          le_antisymm (ht'_mono (Fin.castSucc_le_succ j)) ((ht'_mono hj_le).trans_eq hteq.symm)
        have hstep : z' j.castSucc = z' j.succ := by
          by_cases hjh : isHold j; · exact (hhold_spec j hjh).1.symm
          · have := htrans_spec j hjh; rw [← hj_eq, sub_self, mul_zero] at this; linarith
        exact hstep.trans (ih j.succ b (by rw [Fin.val_succ]; dsimp [j]; omega) hj_le
          (le_antisymm (ht'_mono hj_le) (hteq.symm.trans_le (ht'_mono (Fin.castSucc_le_succ j)))))
    exact fun {a b} => hrun (b.1 - a.1) a b rfl
  let pwZ : ℝ → ℝ := fun s => if s ≤ 0 then m.zStart else if T ≤ s then 0
    else let S := Finset.univ.filter fun i : Fin (M + 1) => t' i ≤ s
      if hS : S.Nonempty then if hi : (S.max' hS).1 < M then segFun ⟨(S.max' hS).1, hi⟩ s else 0
      else 0
  have hpw0 : pwZ 0 = m.zStart := by simp [pwZ]
  have hpwT : pwZ T = 0 := by
    rcases hT.eq_or_lt with rfl | hTpos
    · rw [hpw0, ← hz'0, ← hz'M]; exact hz_const_eq (Fin.zero_le _) (ht'0.trans ht'M.symm)
    · dsimp only [pwZ]; split_ifs <;> linarith
  have hpw_seg : ∀ j : Fin M, ∀ s ∈ Set.Icc (t' j.castSucc) (t' j.succ), pwZ s = segFun j s :=
    fun j s hs => by
      rcases le_or_gt s 0 with hs0 | hs0_gt
      · obtain rfl : s = 0 :=
          le_antisymm hs0 ((ht'0 ▸ ht'_mono (Fin.zero_le j.castSucc)).trans hs.1)
        have hteq : t' 0 = t' j.castSucc := le_antisymm (ht'_mono (Fin.zero_le _)) (ht'0 ▸ hs.1)
        rw [hpw0, show (0 : ℝ) = t' j.castSucc from ht'0.symm.trans hteq, (hseg_end j).1,
          ← hz_const_eq (Fin.zero_le _) hteq, hz'0]
      · rcases le_or_gt T s with hsT | hsT_lt
        · have hs_eq : s = T :=
            le_antisymm (hs.2.trans ((ht'_mono (Fin.le_last j.succ)).trans_eq ht'M)) hsT
          have hteq : t' j.succ = t' (Fin.last M) :=
            le_antisymm (ht'_mono (Fin.le_last _)) (ht'M ▸ hs_eq ▸ hs.2)
          rw [hs_eq, hpwT, show T = t' j.succ from ht'M.symm.trans hteq.symm, (hseg_end j).2,
            hz_const_eq (Fin.le_last _) hteq, hz'M]
        · obtain ⟨r, hr_lo, hr_hi⟩ :=
            fin_interval_of_mem (ht'0.symm ▸ hs0_gt.le) (ht'M.symm ▸ hsT_lt)
          let S := Finset.univ.filter fun i : Fin (M + 1) => t' i ≤ s
          have hS : S.Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ht'0.symm ▸ hs0_gt.le⟩⟩
          have hi_eq : (S.max' hS).1 = r.1 := by
            have h1 : t' (S.max' hS) ≤ s := (Finset.mem_filter.mp (S.max'_mem hS)).2
            have h2 :=
              Finset.le_max' S r.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lo⟩)
            have h3 : ¬ r.succ ≤ S.max' hS := fun hri => by linarith [ht'_mono hri]
            rw [Fin.le_def, Fin.val_castSucc] at h2; rw [Fin.le_def, Fin.val_succ] at h3; omega
          have hpw_r : pwZ s = segFun r s := by
            dsimp only [pwZ]
            rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hs0_gt),
              ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hsT_lt),
              dite_eq_left hS, dite_eq_left (hi_eq ▸ r.2)]
            congr 1; exact Fin.ext hi_eq
          rw [hpw_r]; rcases lt_trichotomy r.1 j.1 with hlt | heq | hgt
          · have : t' r.succ ≤ t' j.castSucc := ht'_mono (Fin.succ_le_castSucc_iff.mpr hlt)
            linarith [hr_hi, hs.1]
          · congr 1; exact Fin.ext heq
          · have h_eq : t' j.succ = t' r.castSucc :=
              le_antisymm (ht'_mono (Fin.mk_le_mk.mpr hgt)) (hr_lo.trans hs.2)
            rw [le_antisymm (hs.2.trans_eq h_eq) hr_lo, (hseg_end r).1,
              show t' r.castSucc = t' j.succ from h_eq.symm, (hseg_end j).2]
            exact (hz_const_eq (Fin.mk_le_mk.mpr hgt) h_eq).symm
  have hanti_lip :
      AntitoneOn pwZ (Set.Icc 0 T) ∧ LipschitzOnWith m.zDotMax.toNNReal pwZ (Set.Icc 0 T) := by
    have hpref : ∀ k (hk : k ≤ M), AntitoneOn pwZ (Set.Icc 0 (t' ⟨k, Nat.lt_succ_of_le hk⟩)) ∧
        LipschitzOnWith m.zDotMax.toNNReal pwZ (Set.Icc 0 (t' ⟨k, Nat.lt_succ_of_le hk⟩)) := by
      intro k; induction k with
      | zero =>
        intro _; rw [show t' ⟨0, Nat.succ_pos M⟩ = 0 from ht'0, Set.Icc_self]
        exact ⟨fun _ hx _ hy _ => by rw [hx, hy],
          fun _ hx _ hy => by rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]; simp⟩
      | succ k ih =>
        intro hk; obtain ⟨ha1, hl1⟩ := ih (Nat.le_of_lt hk); let j : Fin M := ⟨k, hk⟩
        refine glue_antitone_lipschitz (ht'0 ▸ ht'_mono (Fin.zero_le _))
          (ht'_mono (Fin.castSucc_le_succ j)) m.hzDotMax.le ha1 (fun x hx y hy hxy => by
            rw [hpw_seg j x hx, hpw_seg j y hy]; dsimp only [segFun]; split_ifs
            exacts [le_rfl, by nlinarith [m.hzDotMax]]) hl1
          (lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => by
            rw [hpw_seg j x hx, hpw_seg j y hy, Real.dist_eq, Real.dist_eq,
              Real.coe_toNNReal _ m.hzDotMax.le]; dsimp only [segFun]; split_ifs
            · rw [sub_self, abs_zero]; exact mul_nonneg m.hzDotMax.le (abs_nonneg _)
            · rw [show (z' j.castSucc - m.zDotMax * (x - t' j.castSucc)) -
                  (z' j.castSucc - m.zDotMax * (y - t' j.castSucc)) = -m.zDotMax * (x - y) by ring,
                abs_mul, abs_neg, abs_of_pos m.hzDotMax])
    have hM' := hpref M le_rfl; rwa [show t' ⟨M, Nat.lt_succ_of_le le_rfl⟩ = T from ht'M] at hM'
  have hderiv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), HasDerivAt pwZ (deriv pwZ s) s ∧
      deriv pwZ s ∈ Set.Icc (-m.zDotMax) 0 ∧
      (0 < pwZ s → pwZ s < m.zExit → deriv pwZ s = -m.zDotMax) := by
    have hknot : ∀ᵐ s : ℝ, s ∉ (Finset.univ.image t' : Finset ℝ) := by
      rw [ae_iff]; exact ((Finset.univ.image t').finite_toSet.subset
        fun _ h => not_not.mp h).measure_zero volume
    rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards [hknot] with s hs_not hs
    obtain ⟨j, hj_lo, hj_hi⟩ := fin_interval_of_mem (ht'0.symm ▸ hs.1)
      (lt_of_le_of_ne (ht'M.symm ▸ hs.2) fun h =>
        hs_not (Finset.mem_image.mpr ⟨Fin.last M, Finset.mem_univ _, h.symm⟩))
    have hj_lo' : t' j.castSucc < s := lt_of_le_of_ne hj_lo fun h =>
      hs_not (Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, h⟩)
    have hev : pwZ =ᶠ[𝓝 s] segFun j := Filter.eventually_of_mem (Ioo_mem_nhds hj_lo' hj_hi)
      fun u hu => hpw_seg j u ⟨hu.1.le, hu.2.le⟩
    by_cases hj : isHold j
    · have hd : HasDerivAt pwZ 0 s := (hasDerivAt_const s (z' j.castSucc)).congr_of_eventuallyEq
        (hev.mono fun u hu => by rw [hu]; simp [segFun, hj])
      have hpw_eq : pwZ s = z' j.castSucc := by
        rw [hpw_seg j s ⟨hj_lo, hj_hi.le⟩]; simp [segFun, hj]
      refine ⟨hd.deriv.symm ▸ hd, by rw [hd.deriv]; exact ⟨neg_nonpos.mpr m.hzDotMax.le, le_rfl⟩,
        fun _ _ => by linarith [hpw_eq ▸ ((hhold_spec j hj).2 (hj_lo'.trans hj_hi)).2]⟩
    · have hd : HasDerivAt pwZ (-m.zDotMax) s :=
        ((hasDerivAt_const s (z' j.castSucc)).sub (((hasDerivAt_id' s).sub_const
          (t' j.castSucc)).const_mul m.zDotMax)).congr_of_eventuallyEq
            (hev.mono fun u hu => by rw [hu]; simp [segFun, hj]) |>.congr_deriv (by ring)
      exact ⟨hd.deriv.symm ▸ hd, by rw [hd.deriv]; exact ⟨le_rfl, neg_nonpos.mpr m.hzDotMax.le⟩,
        fun _ _ => hd.deriv⟩
  let traj : DepthTrajectory m 0 :=
    { horizon := T, hhorizon := hT, z := pwZ,
      hz_ac := (Set.uIcc_of_le hT ▸ hanti_lip.2).absolutelyContinuousOnInterval,
      hz_range := fun s hs => ⟨hpwT ▸ hanti_lip.1 hs ⟨hT, le_rfl⟩ hs.2,
        (hpw0 ▸ hanti_lip.1 ⟨le_rfl, hT⟩ hs hs.1).trans m.hzStart.2⟩,
      hz_start := hpw0, hz_end := hpwT,
      hz_first_hit := fun s hs => by
        obtain ⟨j, hj_lo, hj_hi⟩ := fin_interval_of_mem (ht'0.symm ▸ hs.1) (ht'M.symm ▸ hs.2)
        rw [hpw_seg j s ⟨hj_lo, hj_hi.le⟩]; dsimp only [segFun]; split_ifs with hj
        · exact m.hzExit_pos.trans_le ((hhold_spec j hj).2 (hj_lo.trans_lt hj_hi)).2
        · have := htrans_spec j hj; linarith [mul_pos m.hzDotMax (sub_pos.mpr hj_hi),
            (hz'_range j.succ).1],
      hz_rate := hderiv.mono fun _ h => ⟨h.1, h.2.1⟩,
      hz_exit := hderiv.mono fun _ h hpos hlt => h.2.2 hpos hlt }
  let q : PureProfile m :=
    { toDepthTrajectory := traj, g := fun s => m.envelopeSelector (clampedPath traj s),
      hg_meas := m.envelopeSelector_measurable.comp (clampedPath_measurable traj),
      hg_feas := (ae_restrict_mem measurableSet_Icc).mono fun s hs => by
        rw [clampedPath_eq_on traj hs]
        exact (m.envelopeSelector_isMinInertGas (traj.hz_range s hs)).1 }
  have hq_env : ∀ s ∈ Set.Icc 0 q.horizon, q.g s = m.envelopeSelector (q.z s) := fun s hs =>
    congrArg m.envelopeSelector (clampedPath_eq_on traj hs)
  obtain ⟨S_sw, hS_sw_sub, hS_sw⟩ := m.envelopeSelector_finite_switch_points traj
  let S := ({0, T} : Finset ℝ) ∪ Finset.univ.image t' ∪ S_sw
  obtain ⟨N, tS, htS0, htSN, hpart⟩ := partition_of_finset_pts (T := T) S
    (by simp [S]) (by simp [S]) (by
      rw [Finset.coe_union, Finset.coe_union]
      refine Set.union_subset (Set.union_subset ?_ ?_) hS_sw_sub
      · intro x hx; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl; exacts [⟨le_rfl, hT⟩, ⟨hT, le_rfl⟩]
      · intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact ⟨ht'0 ▸ ht'_mono (Fin.zero_le k), (ht'_mono (Fin.le_last k)).trans_eq ht'M⟩)
  refine ⟨q, ⟨hq_env, h0Z, hexZ, N, tS, tS.monotone, htS0, htSN, fun r => ?_⟩, rfl, hpw_seg⟩
  obtain ⟨ha_mem, hb_mem, hab, hdisj⟩ := hpart r
  obtain ⟨g, hg⟩ := hS_sw (tS r.castSucc) (tS r.succ) ha_mem hb_mem hab
    (hdisj.mono_right (Finset.coe_subset.mpr Finset.subset_union_right))
  obtain ⟨j, hj_lo, hj_hi⟩ :=
    fin_interval_of_mem (ht'0.symm ▸ ha_mem.1) (ht'M.symm ▸ hab.trans_le hb_mem.2)
  have hrb_le : tS r.succ ≤ t' j.succ := by
    by_contra hlt; exact Set.disjoint_left.mp hdisj ⟨hj_hi, not_le.mp hlt⟩
      (Finset.mem_coe.mpr (by simp [S]))
  refine ⟨?_, g, fun s hs => by
    rw [hq_env s ⟨ha_mem.1.trans hs.1.le, hs.2.le.trans hb_mem.2⟩]; exact hg s hs⟩
  by_cases hj : isHold j
  · left; have hc : ∀ s ∈ Set.Icc (tS r.castSucc) (tS r.succ), q.z s = z' j.castSucc :=
      fun s hs => by
        rw [show q.z s = pwZ s from rfl, hpw_seg j s ⟨hj_lo.trans hs.1, hs.2.trans hrb_le⟩]
        simp [segFun, hj]
    exact ⟨fun s hs => (hc s hs).trans (hc _ ⟨le_rfl, hab.le⟩).symm,
      fun _ => (hc _ ⟨le_rfl, hab.le⟩) ▸ (hhold_spec j hj).2 (hj_lo.trans_lt (hab.trans_le hrb_le))⟩
  · right; intro s hs
    have h1 := hpw_seg j s ⟨hj_lo.trans hs.1, hs.2.trans hrb_le⟩
    have h2 := hpw_seg j (tS r.castSucc) ⟨hj_lo, hab.le.trans hrb_le⟩
    change pwZ s = segFun j s at h1; change pwZ (tS r.castSucc) = segFun j (tS r.castSucc) at h2
    dsimp only [segFun] at h1 h2; rw [ite_eq_right_iff.mpr fun h => absurd h hj] at h1 h2
    change pwZ s = pwZ (tS r.castSucc) - m.zDotMax * (s - tS r.castSucc); linarith

/-- Any finite segmented profile `p` can be approximated in horizon (exact) and risk (within `ε`)
by a grid-staged profile `q` on a finite grid `Zgrid ⊆ [0, Z_max]` containing `m.zExit` and all
feasibility partition endpoints (`lem:grid`). -/
theorem exists_finite_stopGrid_near_segmented [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {m : DecompressionModel G} {p : PureProfile m}
    (hp : IsSegmentedProfile p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Zgrid : Finset ℝ) (q : PureProfile m), (↑Zgrid : Set ℝ) ⊆ Set.Icc 0 m.zMax ∧
      (∀ j : Fin (m.feasibilityPartition.numCells + 1),
        m.feasibilityPartition.endpoints j ∈ Zgrid) ∧
      m.zExit ∈ Zgrid ∧ IsGridStagedProfile Zgrid q ∧
      q.horizon = p.horizon ∧ q.totalRisk ≤ p.totalRisk + ε := by
  classical
  obtain ⟨Lz, Lr, hLz_nn, hLr_nn, hLr, hLz⟩ := exists_runningPenalty_lipschitz_box m
  obtain ⟨Lpsi, hLpsi_nn, hLpsi⟩ := exists_psi_lipschitz_box m
  obtain ⟨hp_env, M, t, ht_mono, ht0, htM, hseg⟩ := hp
  let kSum := ∑ i : Fin m.n, m.rateConst i
  have hkSum_nn : 0 ≤ kSum := Finset.sum_nonneg fun i _ => (m.rateConst_pos i).le
  let C_err : ℝ := p.horizon * (2 * Lz) + (Lr * p.horizon + Lpsi) * kSum *
    (p.horizon * m.gamma + 2 * (M : ℝ) * (qMax m / m.zDotMax))
  have hC_nn : 0 ≤ C_err := by
    have h1 := p.hhorizon; have h2 := m.hgamma.le; have h3 := qMax_nonneg m
    have h4 := m.hzDotMax.le; positivity
  let δ := ε / (C_err + 1); have hδ : 0 < δ := div_pos hε (by linarith)
  let Z := stopGrid m δ; have hZ_spec := stopGrid_spec m hδ; have hsnap := cellSnap_props m hδ
  let z' : Fin (M + 1) → ℝ := fun k => cellSnap m δ (p.z (t k))
  let isHold : Fin M → Prop := fun j => p.z (t j.succ) = p.z (t j.castSucc)
  let τ : Fin M → ℝ := fun j => if isHold j then t j.succ - t j.castSucc else 0
  let t' : Fin (M + 1) → ℝ := fun k =>
    (∑ j : Fin M, if j.1 < k.1 then τ j else 0) + (m.zStart - z' k) / m.zDotMax
  have ht_mem : ∀ k : Fin (M + 1), t k ∈ Set.Icc 0 p.horizon := fun k =>
    ⟨ht0 ▸ ht_mono (Fin.zero_le k), (ht_mono (Fin.le_last k)).trans_eq htM⟩
  have hz'_anti : Antitone z' := fun k₁ k₂ hk => hsnap.2 (p.hz_range _ (ht_mem k₂))
    (p.hz_range _ (ht_mem k₁)) (p.z_antitoneOn (ht_mem k₁) (ht_mem k₂) (ht_mono hk))
  have hz'_range : ∀ k, z' k ∈ Set.Icc 0 m.zMax := fun k =>
    hZ_spec.1 (Finset.mem_coe.mpr (hsnap.1 _ (p.hz_range _ (ht_mem k))).1)
  have hz'0 : z' 0 = m.zStart := by
    dsimp only [z']; rw [ht0, p.hz_start]; exact (hsnap.1 _ m.hzStart).2.2.2.2.1 rfl
  have hz'M : z' (Fin.last M) = 0 := by
    dsimp only [z']; rw [htM, p.hz_end]; exact (hsnap.1 _ ⟨le_rfl, m.hzMax⟩).2.2.2.1 rfl
  have ht'_step : ∀ j : Fin M,
      t' j.succ - t' j.castSucc = τ j + (z' j.castSucc - z' j.succ) / m.zDotMax := fun j => by
    dsimp only [t']; rw [Fin.val_succ, Fin.val_castSucc, fin_prefix_sum_succ]; ring
  have ht_step : ∀ j : Fin M,
      t j.succ - t j.castSucc = τ j + (p.z (t j.castSucc) - p.z (t j.succ)) / m.zDotMax :=
    fun j => by
      dsimp only [τ, isHold]; rcases (hseg j).1 with hhold | htrans
      · have heq := hhold (t j.succ) ⟨ht_mono (Fin.castSucc_le_succ j), le_rfl⟩
        rw [ite_eq_left_iff.mpr fun h => absurd heq h, heq, sub_self, zero_div, add_zero]
      · have heq := htrans (t j.succ) ⟨ht_mono (Fin.castSucc_le_succ j), le_rfl⟩
        by_cases h0 : t j.succ = t j.castSucc; · rw [h0]; simp
        · have hne : p.z (t j.succ) ≠ p.z (t j.castSucc) := by
            have := lt_of_le_of_ne (ht_mono (Fin.castSucc_le_succ j)) (Ne.symm h0)
            nlinarith [m.hzDotMax]
          rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_add, heq]
          field_simp [m.hzDotMax.ne']; ring
  have ht'_mono : Monotone t' := by
    have hind : ∀ (a b : ℕ) (ha : a ≤ b) (hb : b ≤ M),
        t' ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩ ≤ t' ⟨b, Nat.lt_succ_of_le hb⟩ := by
      intro a b ha hb; induction b with
      | zero => obtain rfl : a = 0 := Nat.le_zero.mp ha; exact le_rfl
      | succ b ih =>
        rcases eq_or_lt_of_le ha with rfl | hlt; · exact le_rfl
        · let j : Fin M := ⟨b, hb⟩
          have hτ : 0 ≤ τ j := by
            dsimp only [τ]; split_ifs
            exacts [sub_nonneg.mpr (ht_mono (Fin.castSucc_le_succ j)), le_rfl]
          have hnn : 0 ≤ τ j + (z' j.castSucc - z' j.succ) / m.zDotMax := add_nonneg hτ
            (div_nonneg (sub_nonneg.mpr (hz'_anti (Fin.castSucc_le_succ j))) m.hzDotMax.le)
          have hstep := sub_nonneg.mp (ht'_step j ▸ hnn)
          exact (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt hb)).trans hstep
    exact fun a b hab => hind a.1 b.1 hab (Nat.le_of_lt_succ b.2)
  have ht_formula : ∀ k : Fin (M + 1),
      t k = (∑ j : Fin M, if j.1 < k.1 then τ j else 0) + (m.zStart - p.z (t k)) / m.zDotMax := by
    intro k; have hind : ∀ m0 (hm : m0 ≤ M), t ⟨m0, Nat.lt_succ_of_le hm⟩ =
        (∑ j : Fin M, if j.1 < m0 then τ j else 0) +
          (m.zStart - p.z (t ⟨m0, Nat.lt_succ_of_le hm⟩)) / m.zDotMax := by
      intro m0; induction m0 with
      | zero => intro _; change t 0 = _ + (m.zStart - p.z (t 0)) / m.zDotMax
                rw [ht0, p.hz_start, sub_self, zero_div]; simp
      | succ m0 ih =>
        intro hm; let j : Fin M := ⟨m0, hm⟩; have h1 := ih (Nat.le_of_lt hm)
        change t j.castSucc = (∑ i : Fin M, if i.1 < m0 then τ i else 0) +
          (m.zStart - p.z (t j.castSucc)) / m.zDotMax at h1
        have h2 := ht_step j
        have hd : (m.zStart - p.z (t j.castSucc)) / m.zDotMax + (p.z (t j.castSucc) -
            p.z (t j.succ)) / m.zDotMax = (m.zStart - p.z (t j.succ)) / m.zDotMax := by ring
        rw [show (⟨m0 + 1, Nat.lt_succ_of_le hm⟩ : Fin (M + 1)) = j.succ from rfl,
          show m0 = j.1 from rfl, fin_prefix_sum_succ τ j]; linarith [h1, h2, hd]
    exact hind k.1 (Nat.le_of_lt_succ k.2)
  have ht'0 : t' 0 = 0 := by dsimp only [t']; rw [hz'0, sub_self, zero_div]; simp
  have ht'M : t' (Fin.last M) = p.horizon := by
    have htM' := ht_formula (Fin.last M); rw [htM, p.hz_end, sub_zero] at htM'
    dsimp only [t']; rw [hz'M, sub_zero]; exact htM'.symm
  have ht'_diff : ∀ k : Fin (M + 1), |t' k - t k| ≤ δ / m.zDotMax := fun k => by
    rw [show t' k - t k = (p.z (t k) - z' k) / m.zDotMax by
        have htk := ht_formula k; dsimp only [t']; linear_combination -htk,
      abs_div, abs_of_pos m.hzDotMax, abs_sub_comm]
    exact div_le_div_of_nonneg_right (hsnap.1 _ (p.hz_range _ (ht_mem k))).2.1 m.hzDotMax.le
  have hhold_spec : ∀ j : Fin M, isHold j → z' j.succ = z' j.castSucc ∧
      (t' j.castSucc < t' j.succ → z' j.castSucc ∈ Z ∧ m.zExit ≤ z' j.castSucc) := fun j hj => by
    refine ⟨by dsimp only [z']; rw [hj], fun hlt => ?_⟩
    have ht_lt : t j.castSucc < t j.succ := by
      have hst := ht'_step j
      rw [show z' j.succ = z' j.castSucc by dsimp only [z']; rw [hj], sub_self, zero_div,
        add_zero] at hst
      dsimp only [τ] at hst; rw [ite_eq_left_iff.mpr fun h => absurd hj h] at hst; linarith
    have hconst : ∀ s ∈ Set.Icc (t j.castSucc) (t j.succ), p.z s = p.z (t j.castSucc) := by
      rcases (hseg j).1 with hh | ht
      exacts [hh, fun _ _ => absurd (ht (t j.succ) ⟨ht_lt.le, le_rfl⟩)
        (by dsimp only [isHold] at hj; have := m.hzDotMax; nlinarith)]
    exact ⟨(hsnap.1 _ (p.hz_range _ (ht_mem j.castSucc))).1,
      (hsnap.1 _ (p.hz_range _ (ht_mem j.castSucc))).2.2.2.2.2.1
        (p.hold_ge_zExit (ht_mem j.castSucc).1 ht_lt (ht_mem j.succ).2 hconst)⟩
  have htrans_spec : ∀ j : Fin M, ¬isHold j →
      z' j.castSucc - z' j.succ = m.zDotMax * (t' j.succ - t' j.castSucc) := fun j hj => by
    have hst := ht'_step j; dsimp only [τ] at hst
    rw [ite_eq_right_iff.mpr fun h => absurd h hj, zero_add] at hst
    field_simp [m.hzDotMax.ne'] at hst ⊢; linarith
  obtain ⟨q, hq_grid, hq_hor, hq_seg⟩ := staged_pw_trajectory Z hZ_spec.2.1 hZ_spec.2.2.1
    p.hhorizon ht'_mono ht'0 ht'M hz'0 hz'M hz'_range isHold hhold_spec htrans_spec
  have hfk_rel : ∀ j : Fin M, z' j.castSucc + m.zDotMax * t' j.castSucc =
      p.z (t j.castSucc) + m.zDotMax * t j.castSucc := fun j => by
    have hfk' : m.zDotMax * t' j.castSucc = m.zDotMax *
        (∑ i : Fin M, if i.1 < j.castSucc.1 then τ i else 0) + (m.zStart - z' j.castSucc) := by
      dsimp only [t']; rw [mul_add, mul_div_cancel₀ _ m.hzDotMax.ne']
    have hfk := congrArg (m.zDotMax * ·) (ht_formula j.castSucc)
    rw [mul_add, mul_div_cancel₀ _ m.hzDotMax.ne'] at hfk; linarith [hfk, hfk']
  have hz_err : ∀ s ∈ Set.Icc 0 p.horizon, |q.z s - p.z s| ≤ 2 * δ := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · rw [show q.z p.horizon = 0 from hq_hor ▸ q.hz_end, p.hz_end, sub_self, abs_zero]; linarith
    · obtain ⟨j, hj_lo, hj_hi⟩ := fin_interval_of_mem (ht0.symm ▸ hs.1) (htM.symm ▸ hs_lt)
      have hsj : s ∈ Set.Icc (t j.castSucc) (t j.succ) := ⟨hj_lo, hj_hi.le⟩
      let s' := max (t' j.castSucc) (min (t' j.succ) s)
      have hs'_mem : s' ∈ Set.Icc (t' j.castSucc) (t' j.succ) :=
        ⟨le_max_left _ _, max_le (ht'_mono (Fin.castSucc_le_succ j)) (min_le_left _ _)⟩
      have hss'_le : |s' - s| ≤ δ / m.zDotMax := by
        have ha := (abs_le.mp (ht'_diff j.castSucc)).2; have hb := (abs_le.mp (ht'_diff j.succ)).1
        have hd := div_nonneg hδ.le m.hzDotMax.le
        have hlo : s - δ / m.zDotMax ≤ s' :=
          (le_min (by linarith [hsj.2]) (sub_le_self s hd)).trans (le_max_right _ _)
        have hhi : s' ≤ s + δ / m.zDotMax := max_le (by linarith [hsj.1])
          ((min_le_right _ _).trans (le_add_of_nonneg_right hd))
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hqz_lip : |q.z s - q.z s'| ≤ δ := by
        have hlip := (q.z_lipschitzOnWith).dist_le_mul s (hq_hor ▸ hs) s'
          ⟨(ht'0 ▸ ht'_mono (Fin.zero_le j.castSucc)).trans hs'_mem.1,
           hs'_mem.2.trans ((ht'_mono (Fin.le_last j.succ)).trans_eq (ht'M.trans hq_hor.symm))⟩
        simp only [Real.dist_eq, Real.coe_toNNReal _ m.hzDotMax.le, abs_sub_comm s s'] at hlip
        exact hlip.trans ((mul_le_mul_of_nonneg_left hss'_le m.hzDotMax.le).trans_eq
          (mul_div_cancel₀ _ m.hzDotMax.ne'))
      have hmid_err : |q.z s' - p.z s| ≤ δ := by
        rw [hq_seg j s' hs'_mem]; rcases (hseg j).1 with hhold | htrans
        · have heq : isHold j := hhold (t j.succ) ⟨ht_mono (Fin.castSucc_le_succ j), le_rfl⟩
          rw [ite_eq_left_iff.mpr fun h => absurd heq h, hhold s hsj]
          exact (hsnap.1 _ (p.hz_range _ (ht_mem j.castSucc))).2.1
        · by_cases heq : isHold j
          · rw [ite_eq_left_iff.mpr fun h => absurd heq h, htrans s hsj]
            have h0 : t j.succ = t j.castSucc := by
              have := htrans (t j.succ) ⟨ht_mono (Fin.castSucc_le_succ j), le_rfl⟩
              dsimp only [isHold] at heq; nlinarith [m.hzDotMax]
            rw [le_antisymm (hsj.2.trans_eq h0) hsj.1, sub_self, mul_zero, sub_zero]
            exact (hsnap.1 _ (p.hz_range _ (ht_mem j.castSucc))).2.1
          · rw [ite_eq_right_iff.mpr fun h => absurd h heq, htrans s hsj,
              show z' j.castSucc - m.zDotMax * (s' - t' j.castSucc) -
                (p.z (t j.castSucc) - m.zDotMax * (s - t j.castSucc)) = m.zDotMax * (s - s') by
                  linarith [hfk_rel j], abs_mul, abs_of_pos m.hzDotMax, abs_sub_comm s s']
            exact (mul_le_mul_of_nonneg_left hss'_le m.hzDotMax.le).trans_eq
              (mul_div_cancel₀ _ m.hzDotMax.ne')
      exact (abs_sub_le (q.z s) (q.z s') (p.z s)).trans (by linarith)
  have hL1 : ∫ s in (0 : ℝ)..p.horizon, |q.drivingInput s - p.drivingInput s| ≤
      (p.horizon * m.gamma + 2 * (M : ℝ) * (qMax m / m.zDotMax)) * δ := by
    let diff : ℝ → ℝ := fun s => |q.drivingInput s - p.drivingInput s|
    have hint_diff : IntervalIntegrable diff volume 0 p.horizon :=
      ((hq_hor ▸ q.drivingInput_intervalIntegrable).sub p.drivingInput_intervalIntegrable).norm
    rw [show ∫ s in (0 : ℝ)..p.horizon, diff s = ∫ s in t 0..t (Fin.last M), diff s by
        rw [ht0, htM], sum_integral_fin_partition ht_mono (by rw [ht0, htM]; exact hint_diff)]
    have hseg_L1 : ∀ j : Fin M, ∫ s in t j.castSucc..t j.succ, diff s ≤
        2 * (qMax m / m.zDotMax) * δ + (t j.succ - t j.castSucc) * (m.gamma * δ) := fun j => by
      refine (interval_overlap_l1_bound (qMax_nonneg m) (mul_nonneg m.hgamma.le hδ.le)
        (div_nonneg hδ.le m.hzDotMax.le) (ht_mem j.castSucc).1 (ht_mono (Fin.castSucc_le_succ j))
        (ht_mem j.succ).2 (ht'_diff j.castSucc) (ht'_diff j.succ) hint_diff
        (fun s hs => ?_) (fun s hs => ?_)).trans_eq (by ring)
      · have hs_all : s ∈ Set.Icc 0 p.horizon :=
          ⟨(ht_mem j.castSucc).1.trans hs.1, hs.2.trans (ht_mem j.succ).2⟩
        dsimp only [diff]; rw [pure_drivingInput_eq, pure_drivingInput_eq, qMax_def, abs_le]
        exact ⟨by linarith [m.inspiredInert_nonneg (q.g s) (q.hz_range s (hq_hor ▸ hs_all)).1,
          m.inspiredInert_le (g := p.g s) (p.hz_range s hs_all).1 (p.hz_range s hs_all).2],
          by linarith [m.inspiredInert_nonneg (p.g s) (p.hz_range s hs_all).1,
            m.inspiredInert_le (g := q.g s) (q.hz_range s (hq_hor ▸ hs_all)).1
              (q.hz_range s (hq_hor ▸ hs_all)).2]⟩
      · have hs_all : s ∈ Set.Icc 0 p.horizon :=
          ⟨(ht_mem j.castSucc).1.trans hs.1.1, hs.1.2.trans (ht_mem j.succ).2⟩
        have hqz := hq_seg j s hs.2; by_cases heq : isHold j
        · rw [ite_eq_left_iff.mpr fun h => absurd heq h] at hqz
          have hhold : p.z s = p.z (t j.castSucc) := by
            rcases (hseg j).1 with hh | ht; · exact hh s hs.1
            · have := ht (t j.succ) ⟨ht_mono (Fin.castSucc_le_succ j), le_rfl⟩
              have hba0 : t j.succ = t j.castSucc := by
                dsimp only [isHold] at heq; nlinarith [m.hzDotMax]
              rw [le_antisymm (hs.1.2.trans_eq hba0) hs.1.1]
          have hsnap_s := hsnap.1 (p.z (t j.castSucc)) (p.hz_range _ (ht_mem j.castSucc))
          have hg_eq : q.g s = p.g s := by
            rw [hq_grid.1 s (hq_hor ▸ hs_all), hp_env s hs_all, hqz, hhold]
            dsimp only [z']; exact hsnap_s.2.2.1
          dsimp only [diff]; rw [pure_drivingInput_eq, pure_drivingInput_eq, hg_eq,
            inspiredInert_val, inspiredInert_val, ← mul_sub, abs_mul,
            abs_of_nonneg (m.inertFrac_nonneg _), ambientPressure_val, ambientPressure_val,
            show m.pSurf + m.gamma * q.z s - m.w - (m.pSurf + m.gamma * p.z s - m.w) =
              m.gamma * (q.z s - p.z s) by ring, abs_mul, abs_of_pos m.hgamma]
          exact (mul_le_of_le_one_left (mul_nonneg m.hgamma.le (abs_nonneg _))
            (m.inertFrac_le_one _)).trans (mul_le_mul_of_nonneg_left
              (by rw [hqz, hhold]; exact hsnap_s.2.1) m.hgamma.le)
        · rw [ite_eq_right_iff.mpr fun h => absurd h heq] at hqz
          have htrans_j : p.z s = p.z (t j.castSucc) - m.zDotMax * (s - t j.castSucc) := by
            rcases (hseg j).1 with hh | ht
            exacts [absurd (hh (t j.succ) ⟨ht_mono (Fin.castSucc_le_succ j), le_rfl⟩) heq,
              ht s hs.1]
          dsimp only [diff]; rw [pure_drivingInput_eq, pure_drivingInput_eq,
            hq_grid.1 s (hq_hor ▸ hs_all), hp_env s hs_all,
            show q.z s = p.z s by rw [hqz, htrans_j]; linarith [hfk_rel j], sub_self, abs_zero]
          exact mul_nonneg m.hgamma.le hδ.le
    refine (Finset.sum_le_sum fun j _ => hseg_L1 j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, fin_sum_sub_telescope t, htM, ht0, sub_zero]; linarith
  have hP_err : ∀ s ∈ Set.Icc 0 p.horizon, ∑ i : Fin m.n, |q.tissueState s i - p.tissueState s i| ≤
      kSum * ((p.horizon * m.gamma + 2 * (M : ℝ) * (qMax m / m.zDotMax)) * δ) := fun s hs =>
    (pure_tissueState_l1_le_L1 q p hq_hor rfl hs).trans (mul_le_mul_of_nonneg_left hL1 hkSum_nn)
  have hrun : (∫ s in (0 : ℝ)..p.horizon, m.runningPenalty (q.z s) (q.tissueState s)) -
      (∫ s in (0 : ℝ)..p.horizon, m.runningPenalty (p.z s) (p.tissueState s)) ≤
      (p.horizon * (2 * Lz) + Lr * p.horizon * kSum *
        (p.horizon * m.gamma + 2 * (M : ℝ) * (qMax m / m.zDotMax))) * δ := by
    let C_int := (2 * Lz + Lr * kSum *
      (p.horizon * m.gamma + 2 * (M : ℝ) * (qMax m / m.zDotMax))) * δ
    rw [← intervalIntegral.integral_sub (hq_hor ▸ q.runningPenalty_intervalIntegrable)
      p.runningPenalty_intervalIntegrable]
    refine (intervalIntegral.integral_mono_on p.hhorizon
      ((hq_hor ▸ q.runningPenalty_intervalIntegrable).sub p.runningPenalty_intervalIntegrable)
      (intervalIntegrable_const : IntervalIntegrable (fun _ => C_int) volume 0 p.horizon)
      fun s hs => ?_).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; dsimp only [C_int]; ring)
    have h1 := mul_le_mul_of_nonneg_left (hz_err s hs) hLz_nn
    have h2 := mul_le_mul_of_nonneg_left (hP_err s hs) hLr_nn
    have hLz' := hLz (q.z s) (q.hz_range s (hq_hor ▸ hs)) (p.z s) (p.hz_range s hs)
      (q.tissueState s) (q.tissueState_mem_reachablePressureBox (hq_hor ▸ hs))
    have hLr' := hLr (p.z s) (p.hz_range s hs) (q.tissueState s)
      (q.tissueState_mem_reachablePressureBox (hq_hor ▸ hs))
      (p.tissueState s) (p.tissueState_mem_reachablePressureBox hs)
    exact (le_abs_self _).trans ((abs_sub_le _ (m.runningPenalty (p.z s) (q.tissueState s)) _).trans
      (by dsimp only [C_int]; linarith))
  have hterm : m.psi (q.tissueState p.horizon) - m.psi (p.tissueState p.horizon) ≤
      Lpsi * kSum * (p.horizon * m.gamma + 2 * (M : ℝ) * (qMax m / m.zDotMax)) * δ := by
    have hl := hLpsi (q.tissueState p.horizon)
      (q.tissueState_mem_reachablePressureBox ⟨p.hhorizon, hq_hor.ge⟩) (p.tissueState p.horizon)
      (p.tissueState_mem_reachablePressureBox (Set.right_mem_Icc.mpr p.hhorizon))
    exact (le_abs_self _).trans (hl.trans ((mul_le_mul_of_nonneg_left (hP_err p.horizon
      (Set.right_mem_Icc.mpr p.hhorizon)) hLpsi_nn).trans_eq (by ring)))
  have hCerr_bound : C_err * δ ≤ ε := (mul_le_mul_of_nonneg_right (by linarith : C_err ≤ C_err + 1)
    hδ.le).trans_eq (by dsimp only [δ]; field_simp [show (C_err + 1 : ℝ) ≠ 0 by linarith])
  refine ⟨Z, q, hZ_spec.1, hZ_spec.2.2.2.2, hZ_spec.2.2.1, hq_grid, hq_hor, ?_⟩
  rw [pure_totalRisk_eq, pure_totalRisk_eq, hq_hor]; linarith

/-- For every `0 ≤ λ` and `ε > 0`, there exists a finite depth grid `Z_ε ⊆ [0, Z_max]`
(containing `m.zExit` and all feasibility partition endpoints) and a grid-staged profile `q` on
`Z_ε` that is `ε`-optimal for `(P_λ)` (`lem:grid`). -/
theorem exists_finite_stopGrid_near_scalar (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {lam : ℝ} (hlam : 0 ≤ lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Zgrid : Finset ℝ) (q : PureProfile m), (↑Zgrid : Set ℝ) ⊆ Set.Icc 0 m.zMax ∧
      (∀ j : Fin (m.feasibilityPartition.numCells + 1),
        m.feasibilityPartition.endpoints j ∈ Zgrid) ∧
      m.zExit ∈ Zgrid ∧ IsGridStagedProfile Zgrid q ∧
      q.scalarCost lam ≤ sInf {v : ℝ | ∃ r : PureProfile m, r.scalarCost lam = v} + ε := by
  obtain ⟨p, hp_seg, hp_cost⟩ := exists_segmented_near_scalarInf m hlam (half_pos hε)
  let δ := ε / (2 * (lam + 1)); have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨Zgrid, q, hZ_sub, hZ_end, hZ_exit, hq_grid, hq_hor, hq_risk⟩ :=
    exists_finite_stopGrid_near_segmented hp_seg hδ
  refine ⟨Zgrid, q, hZ_sub, hZ_end, hZ_exit, hq_grid, ?_⟩; rw [pure_scalarCost_eq, hq_hor]
  have hlam_δ : lam * δ ≤ ε / 2 := (mul_le_mul_of_nonneg_right (by linarith : lam ≤ lam + 1)
    hδ.le).trans_eq (by dsimp only [δ]; field_simp [show (2 * (lam + 1) : ℝ) ≠ 0 by positivity])
  have hmul : lam * q.totalRisk ≤ lam * p.totalRisk + ε / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hq_risk hlam]
  rw [pure_scalarCost_eq] at hp_cost; linarith

/-- For any feasible capped problem `(P_cap)` and `ε > 0`, there exists a finite depth grid
`Z_ε ⊆ [0, Z_max]` (containing `m.zExit` and all feasibility partition endpoints) and a grid-staged
profile `q` on `Z_ε` achieving `q.horizon ≤ T^* + ε` and `q.totalRisk ≤ ρ + ε` (`lem:grid`). -/
theorem exists_finite_stopGrid_near_capped (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {rho : ℝ} (hfeas : ∃ r : PureProfile m, r.totalRisk ≤ rho) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Zgrid : Finset ℝ) (q : PureProfile m), (↑Zgrid : Set ℝ) ⊆ Set.Icc 0 m.zMax ∧
      (∀ j : Fin (m.feasibilityPartition.numCells + 1),
        m.feasibilityPartition.endpoints j ∈ Zgrid) ∧
      m.zExit ∈ Zgrid ∧ IsGridStagedProfile Zgrid q ∧
      q.horizon ≤ sInf {T : ℝ | ∃ r : PureProfile m, r.totalRisk ≤ rho ∧ r.horizon = T} + ε ∧
      q.totalRisk ≤ rho + ε := by
  obtain ⟨p, hp_seg, hp_hor, hp_risk⟩ := exists_segmented_near_cappedInf m hfeas (half_pos hε)
  obtain ⟨Zgrid, q, hZ_sub, hZ_end, hZ_exit, hq_grid, hq_hor, hq_risk⟩ :=
    exists_finite_stopGrid_near_segmented hp_seg (half_pos hε)
  refine ⟨Zgrid, q, hZ_sub, hZ_end, hZ_exit, hq_grid, ?_, by linarith⟩; rw [hq_hor]; linarith

/-- If an optimal capped profile `pOpt` has strict risk slack `pOpt.totalRisk < ρ`, then a finite
depth grid `Zgrid ⊆ [0, Z_max]` admits an exact capped optimal grid-staged profile `q` with
`q.horizon = pOpt.horizon` and `q.totalRisk ≤ ρ` (`lem:grid`). -/
theorem exists_finite_stopGrid_capped_of_slack (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {rho : ℝ} {pOpt : PureProfile m} (hpOpt : IsCappedOptimal rho pOpt)
    (hslack : pOpt.totalRisk < rho) :
    ∃ (Zgrid : Finset ℝ) (q : PureProfile m), (↑Zgrid : Set ℝ) ⊆ Set.Icc 0 m.zMax ∧
      (∀ j : Fin (m.feasibilityPartition.numCells + 1),
        m.feasibilityPartition.endpoints j ∈ Zgrid) ∧
      m.zExit ∈ Zgrid ∧ IsGridStagedProfile Zgrid q ∧
      IsCappedOptimal rho q ∧ q.horizon = pOpt.horizon := by
  have hhalf : 0 < (rho - pOpt.totalRisk) / 2 := half_pos (sub_pos.mpr hslack)
  obtain ⟨p, hp_seg, hp_hor, hp_risk⟩ := exists_segmented_near_pure pOpt hhalf
  obtain ⟨Zgrid, q, hZ_sub, hZ_end, hZ_exit, hq_grid, hq_hor, hq_risk⟩ :=
    exists_finite_stopGrid_near_segmented hp_seg hhalf
  have hq_T : q.horizon = pOpt.horizon := hq_hor.trans hp_hor
  exact ⟨Zgrid, q, hZ_sub, hZ_end, hZ_exit, hq_grid,
    ⟨by linarith, fun r hr => hq_T ▸ hpOpt.2 r hr⟩, hq_T⟩

end
end Papers.arxiv_2510_17551
end

/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.EReal.Operations
public import Papers.arxiv_2503_19485.ComparisonFunctions

import Mathlib.Tactic
import Mathlib.Topology.Order.Lattice

/-!
# Nominal control barrier functions

Section 3 of *A multiobjective approach to robust predictive control barrier functions for
discrete-time systems* (Didier and Zeilinger, `arXiv:2503.19485v1`): nominal discrete-time control
barrier functions (CBFs).

The definitions take the nominal dynamics `g z v = f(z, v, 0)` and the set of admissible inputs as
parameters, because Assumption 4 uses them with tightened input constraints.

## Main declarations

* `IsCBFWith`, `IsCBF`: Definition 1, with and without a given decrease function.
* `safeInputs`: the inputs which satisfy the conditions (3).
* `nextInf_le_iff`: the infimum in the conditions (3) is attained.
* `IsCBFWith.exists_decrease`: a uniform rate for the decrease of a CBF.
-/

@[expose] public section

open Set Filter Topology

namespace Papers.arxiv_2503_19485

/-- The safe set `𝒮 = {z ∈ 𝒟 | h(z) ≤ 0}` of a function `h : 𝒟 → ℝ`. -/
def safeSet {X : Type*} (h : X → ℝ) (D : Set X) : Set X := {z ∈ D | h z ≤ 0}

section Definitions
variable {X U : Type*} (g : X → U → X) (V : Set U)

/-- `inf_{v ∈ 𝒱} {h(g(z, v)) | g(z, v) ∈ 𝒟}` as an extended real number, so that the infimum is `∞`
if no input leads to `𝒟`. -/
noncomputable def nextInf (h : X → ℝ) (D : Set X) (z : X) : EReal :=
  ⨅ v ∈ V, ⨅ _ : g z v ∈ D, (h (g z v) : EReal)

/-- The inputs in `𝒱` which satisfy the conditions (3) of a CBF in the state `z`. -/
def safeInputs (h Δh : X → ℝ) (D : Set X) (z : X) : Set U :=
  {v ∈ V | (z ∈ D \ safeSet h D → h (g z v) - h z ≤ -Δh z) ∧ (z ∈ safeSet h D → h (g z v) ≤ 0)}

variable [TopologicalSpace X]

/-- **Definition 1**, with a given decrease function: `h : 𝒟 → ℝ` is a nominal discrete-time CBF
with safe set `𝒮 = {z ∈ 𝒟 | h(z) ≤ 0}` and decrease function `Δh`, for the dynamics `g` and the
admissible inputs `𝒱`. -/
structure IsCBFWith (h Δh : X → ℝ) (D : Set X) : Prop where
  /-- `𝒟` is compact. -/
  isCompact_domain : IsCompact D
  /-- `𝒮` is compact. -/
  isCompact_safeSet : IsCompact (safeSet h D)
  /-- `𝒮` is non-empty, and so is `𝒟 ⊇ 𝒮`. -/
  nonempty_safeSet : (safeSet h D).Nonempty
  /-- `h` is continuous on `𝒟`. -/
  continuousOn : ContinuousOn h D
  /-- `Δh` is continuous on `𝒟`. -/
  continuousOn_decrease : ContinuousOn Δh D
  /-- `Δh > 0` on `𝒟 ∖ 𝒮`. -/
  decrease_pos : ∀ z ∈ D \ safeSet h D, 0 < Δh z
  /-- The decrease condition (3a) on `𝒟 ∖ 𝒮`. -/
  nextInf_le : ∀ z ∈ D \ safeSet h D, nextInf g V h D z ≤ ((h z - Δh z : ℝ) : EReal)
  /-- The invariance condition (3b) on `𝒮`. -/
  nextInf_le_zero : ∀ z ∈ safeSet h D, nextInf g V h D z ≤ ((0 : ℝ) : EReal)

/-- **Definition 1**: `h : 𝒟 → ℝ` is a nominal discrete-time CBF. -/
def IsCBF (h : X → ℝ) (D : Set X) : Prop := ∃ Δh, IsCBFWith g V h Δh D

end Definitions

section Basic
variable {X U : Type*} [MetricSpace X] [TopologicalSpace U] {g : X → U → X} {V : Set U}
  {h Δh : X → ℝ} {D : Set X}

/-- The infimum in the CBF conditions is attained, so that an upper bound on it is the same as an
admissible input which achieves the bound. -/
lemma nextInf_le_iff (hg : Continuous fun p : X × U ↦ g p.1 p.2) (hV : IsCompact V)
    (hD : IsClosed D) (hh : ContinuousOn h D) (z : X) (a : ℝ) :
    nextInf g V h D z ≤ (a : EReal) ↔ ∃ v ∈ V, g z v ∈ D ∧ h (g z v) ≤ a := by
  have hcont : Continuous fun v ↦ g z v := hg.comp (continuous_const.prodMk continuous_id)
  constructor
  · intro hle
    have hK : IsCompact (V ∩ (fun v ↦ g z v) ⁻¹' D) := hV.inter_right (hD.preimage hcont)
    rcases (V ∩ (fun v ↦ g z v) ⁻¹' D).eq_empty_or_nonempty with he | hne
    · have htop : nextInf g V h D z = ⊤ := by
        refine iInf₂_eq_top.mpr fun v hv ↦ iInf_eq_top.mpr fun hmem ↦ ?_
        have h1 : v ∈ V ∩ (fun v ↦ g z v) ⁻¹' D := ⟨hv, hmem⟩
        rw [he] at h1
        exact h1.elim
      rw [htop] at hle
      exact absurd hle (not_le.mpr (EReal.coe_lt_top a))
    · obtain ⟨v, hv, hmin⟩ := hK.exists_isMinOn hne (hh.comp hcont.continuousOn fun v hv ↦ hv.2)
      refine ⟨v, hv.1, hv.2, EReal.coe_le_coe_iff.mp (le_trans ?_ hle)⟩
      exact le_iInf₂ fun u hu ↦ le_iInf fun hmem ↦ EReal.coe_le_coe_iff.mpr (hmin ⟨hu, hmem⟩)
  · rintro ⟨v, hv, hmem, hle⟩
    exact (iInf₂_le_of_le v hv (iInf_le _ hmem)).trans (EReal.coe_le_coe_iff.mpr hle)

namespace IsCBFWith

/-- From every state of `𝒟` there is a safe input which keeps the nominal system in `𝒟`. -/
lemma exists_safeInput (H : IsCBFWith g V h Δh D) (hg : Continuous fun p : X × U ↦ g p.1 p.2)
    (hV : IsCompact V) {z : X} (hz : z ∈ D) : ∃ v ∈ safeInputs g V h Δh D z, g z v ∈ D := by
  have hiff := nextInf_le_iff hg hV H.isCompact_domain.isClosed H.continuousOn z
  by_cases hzS : z ∈ safeSet h D
  · obtain ⟨v, hv, hmem, hle⟩ := (hiff 0).mp (H.nextInf_le_zero z hzS)
    exact ⟨v, ⟨hv, fun h' ↦ absurd hzS h'.2, fun _ ↦ hle⟩, hmem⟩
  · obtain ⟨v, hv, hmem, hle⟩ := (hiff _).mp (H.nextInf_le z ⟨hz, hzS⟩)
    exact ⟨v, ⟨hv, fun _ ↦ by linarith, fun h' ↦ absurd h' hzS⟩, hmem⟩

omit [TopologicalSpace U] in
/-- The truncation `max {0, h}` decreases at a rate which is uniform over all safe inputs. -/
theorem exists_decrease (H : IsCBFWith g V h Δh D) :
    ∃ α, IsClassK α ∧ ∀ z ∈ D, ∀ v ∈ safeInputs g V h Δh D z,
      max 0 (h (g z v)) ≤ max 0 (h z) - α (max 0 (h z)) := by
  have hpos : ∀ z ∈ D \ safeSet h D, 0 < h z := fun z hz ↦
    not_le.mp fun hle ↦ hz.2 ⟨hz.1, hle⟩
  obtain ⟨α, hα, hle⟩ := exists_isClassK_le (fun z : ↥(D \ safeSet h D) ↦ h z)
    (fun z ↦ min (Δh z) (h z)) (fun z ↦ (hpos z z.2).le)
    (fun z ↦ le_min (H.decrease_pos z z.2).le (hpos z z.2).le) fun ε hε ↦ by
      have hK : IsCompact (D ∩ h ⁻¹' Ici ε) := H.isCompact_domain.of_isClosed_subset
        (H.continuousOn.preimage_isClosed_of_isClosed H.isCompact_domain.isClosed isClosed_Ici)
          inter_subset_left
      rcases (D ∩ h ⁻¹' Ici ε).eq_empty_or_nonempty with he | hne
      · refine ⟨1, one_pos, fun z hz ↦ ?_⟩
        have h1 : (z : X) ∈ D ∩ h ⁻¹' Ici ε := ⟨z.2.1, hz⟩
        rw [he] at h1
        exact h1.elim
      · obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne
          ((H.continuousOn_decrease.inf H.continuousOn).mono inter_subset_left)
        have hy' : ε ≤ h y := hy.2
        have hyS : y ∈ D \ safeSet h D := ⟨hy.1, fun hS ↦ by linarith [hS.2]⟩
        exact ⟨_, lt_min (H.decrease_pos y hyS) (hpos y hyS), fun z hz ↦ hmin ⟨z.2.1, hz⟩⟩
  refine ⟨α, hα, fun z hz v hv ↦ ?_⟩
  by_cases hzS : z ∈ safeSet h D
  · rw [max_eq_left hzS.2, hα.map_zero, sub_zero]
    exact max_le le_rfl (hv.2.2 hzS)
  · have h1 := le_min_iff.mp (hle ⟨z, hz, hzS⟩)
    have h2 := hv.2.1 ⟨hz, hzS⟩
    rw [max_eq_right (hpos z ⟨hz, hzS⟩).le]
    exact max_le (by linarith [h1.2]) (by linarith [h1.1])

end IsCBFWith
end Basic

end Papers.arxiv_2503_19485

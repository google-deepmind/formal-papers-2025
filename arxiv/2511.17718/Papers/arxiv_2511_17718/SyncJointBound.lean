module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazanin Mirhosseini, Jie Luo, "Unified
   Error Analysis for Synchronous and Asynchronous Two-User Random Access", arXiv:2511.17718
   (v2), https://arxiv.org/abs/2511.17718. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17718.SyncJointCondBound

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Joint Sub-Decoder `D_{12}` Achievable GEP Bound (Theorem 1)

Completes the threshold change-of-measure optimization (`sum_condErr12Bound_le_grouped`), ensemble
expectation bounds (`pmfExpect_syncGEP12_le_grouped`, `pmfExpect_syncGEP12_le`,
`pmfExpect_syncAvgGEP12_le_grouped`, `pmfExpect_syncAvgGEP12_le`), and deterministic multi-codebook
existence (`exists_syncAvgGEP12_le`, `exists_syncGEP12_le`) for Theorem 1 of
Mirhosseini and Luo (`arXiv:2511.17718v2`).

## Main declarations

- `Papers.arxiv_2511_17718.pmfExpect_syncGEP12_le_grouped`,
  `Papers.arxiv_2511_17718.pmfExpect_syncGEP12_le`,
  `Papers.arxiv_2511_17718.pmfExpect_syncAvgGEP12_le_grouped`,
  `Papers.arxiv_2511_17718.pmfExpect_syncAvgGEP12_le`,
  `Papers.arxiv_2511_17718.exists_syncAvgGEP12_le`,
  `Papers.arxiv_2511_17718.exists_syncGEP12_le`.

## Source correspondence

In `ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`):
- Section II-A (`Theorem 1`, lines 115–147).
- Appendix A (`\label{AppGEP12}`, lines 461–544): threshold change-of-measure step and final
  assembly of the `GEP_{12}` bound.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

section Theorem1

variable {X₁ G₁ X₂ G₂ Y : Type*} {N : ℕ}

private lemma joint_threshold_pair_le [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (gOp gTilde : G₁ × G₂)
    (q : (Fin N → X₁) → (Fin N → X₂) → (Fin N → Y) → ℝ) (hq : ∀ x₁ x₂ y, 0 ≤ q x₁ x₂ y)
    {baseScale rateScale : ℝ} (hBase : 0 < baseScale) (hRate : 0 < rateScale)
    (hBR : baseScale * rateScale = (2 : ℝ) ^ ((N : ℝ) * (E₁.rate gOp.1 + E₂.rate gOp.2)))
    (thresh : (Fin N → X₁) → (Fin N → X₂) → (Fin N → Y) → ℝ)
    (hth : ∀ x₁ x₂ y, thresh x₁ x₂ y = (prior gTilde).toReal * q x₁ x₂ y / baseScale) :
    (prior gOp).toReal * syncJointChanExp W E₁ E₂ gOp (fun x₁ x₂ y ↦ by
        classical
        exact if syncJointLikelihood W E₁ E₂ prior gOp x₁ x₂ y ≤ thresh x₁ x₂ y then
          1
        else 0) +
      (prior gTilde).toReal * rateScale * syncJointMissExp E₁ E₂ gOp q (fun x₁ x₂ y ↦
        thresh x₁ x₂ y < syncJointLikelihood W E₁ E₂ prior gOp x₁ x₂ y) ≤
      2 * min (prior gOp).toReal ((prior gTilde).toReal * rateScale *
        syncJointChanExp W E₁ E₂ gOp fun x₁ x₂ y ↦
          q x₁ x₂ y / (syncBlockChannel W N x₁ x₂ y).toReal) := by
  classical
  let μ : PMF ((Fin N → X₁) × (Fin N → X₂)) :=
    channelJointPMF (E₁.wordPMF gOp.1) fun _ ↦ E₂.wordPMF gOp.2
  have hthr := threshold_collision_add_miss_le μ
    (p := fun ω y ↦ (syncBlockChannel W N ω.1 ω.2 y).toReal) (q := fun ω y ↦ q ω.1 ω.2 y)
    (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun ω ↦ PMF.sum_toReal_eq_one (syncBlockChannel W N ω.1 ω.2))
    (fun ω y ↦ hq ω.1 ω.2 y) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hBase hRate
    (w := (prior gOp).toReal) (wTilde := (prior gTilde).toReal)
  have hμ : ∀ ω : (Fin N → X₁) × (Fin N → X₂),
      (μ ω).toReal = (E₁.wordPMF gOp.1 ω.1).toReal * (E₂.wordPMF gOp.2 ω.2).toReal :=
    fun ⟨x₁, x₂⟩ ↦ by
      dsimp only [μ]
      rw [channelJointPMF_apply, ENNReal.toReal_mul]
  have hL : ∀ (ω : (Fin N → X₁) × (Fin N → X₂)) (y : Fin N → Y),
      (syncBlockChannel W N ω.1 ω.2 y).toReal * (prior gOp).toReal /
        (baseScale * rateScale) = syncJointLikelihood W E₁ E₂ prior gOp ω.1 ω.2 y :=
    fun ω y ↦ by
      rw [syncJointLikelihood_def, hBR, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
  have hT : ∀ (ω : (Fin N → X₁) × (Fin N → X₂)) (y : Fin N → Y),
      (prior gTilde).toReal * q ω.1 ω.2 y / baseScale = thresh ω.1 ω.2 y :=
    fun ω y ↦ (hth ω.1 ω.2 y).symm
  simp_rw [hL, hT, Fintype.sum_prod_type, hμ] at hthr
  simpa only [syncJointChanExp_def, syncJointMissExp_def, mul_assoc] using hthr

private lemma sum_condErr12Bound_le_grouped
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) :
    (∑ g : G₁ × G₂, condErr12Bound W E₁ E₂ P₁₂ prior g * (prior g).toReal) ≤
      syncJointBoundGrouped W E₁ E₂ P₁₂ prior := by
  classical
  rw [syncJointBoundGrouped_def]
  have hrew : (∑ g : G₁ × G₂, condErr12Bound W E₁ E₂ P₁₂ prior g * (prior g).toReal) =
      (∑ g ∈ P₁₂.op, (prior g).toReal * inc12Sum W E₁ E₂ P₁₂ prior g) +
      (∑ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision, if gt.1 = g.1 then
        (prior g).toReal * jointColl1Sum W E₁ E₂ prior g gt +
        (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * E₂.rate g.2) * jointMiss1Sum W E₁ E₂ prior g gt
        else 0) +
      (∑ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision, if gt.2 = g.2 then
        (prior g).toReal * jointColl2Sum W E₁ E₂ prior g gt +
        (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) * jointMiss2Sum W E₁ E₂ prior g gt
        else 0) +
      (∑ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
        ((prior g).toReal * jointColl0Sum W E₁ E₂ prior g gt +
        (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * (E₁.rate g.1 + E₂.rate g.2)) *
          jointMiss0Sum W E₁ E₂ prior g gt)) := by
    simp_rw [condErr12Bound_def, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_mem, Finset.univ_inter]
    have hOp : (∑ g ∈ P₁₂.op,
        (inc12Sum W E₁ E₂ P₁₂ prior g +
          (∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
            if gt.1 = g.1 then jointColl1Sum W E₁ E₂ prior g gt else 0) +
          (∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
            if gt.2 = g.2 then jointColl2Sum W E₁ E₂ prior g gt else 0) +
          (∑ gt ∈ P₁₂.margin ∪ P₁₂.collision, jointColl0Sum W E₁ E₂ prior g gt)) *
          (prior g).toReal) =
        (∑ g ∈ P₁₂.op, (prior g).toReal * inc12Sum W E₁ E₂ P₁₂ prior g) +
        (∑ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
          if gt.1 = g.1 then (prior g).toReal * jointColl1Sum W E₁ E₂ prior g gt else 0) +
        (∑ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
          if gt.2 = g.2 then (prior g).toReal * jointColl2Sum W E₁ E₂ prior g gt else 0) +
        (∑ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
          (prior g).toReal * jointColl0Sum W E₁ E₂ prior g gt) := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_comm _ (prior _).toReal, Finset.mul_sum]
      congr 1; congr 1
      · congr 1; exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun gt _ ↦ by
          split_ifs <;> ring
      · exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun gt _ ↦ by
          split_ifs <;> ring
    have hs1 : (∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
        (∑ gOp ∈ P₁₂.op, if gOp.1 = gt.1 then
          (2 : ℝ) ^ ((N : ℝ) * E₂.rate gOp.2) * jointMiss1Sum W E₁ E₂ prior gOp gt else 0) *
          (prior gt).toReal) =
        ∑ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision, if gt.1 = g.1 then
          (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * E₂.rate g.2) *
            jointMiss1Sum W E₁ E₂ prior g gt else 0 := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun gt _ ↦ ?_
      by_cases h : gt.1 = g.1
      · simp only [h, ↓reduceIte]; ring
      · have hsym : (g.1 = gt.1) ↔ (gt.1 = g.1) := eq_comm
        simp only [hsym, h, ↓reduceIte, zero_mul]
    have hs2 : (∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
        (∑ gOp ∈ P₁₂.op, if gOp.2 = gt.2 then
          (2 : ℝ) ^ ((N : ℝ) * E₁.rate gOp.1) * jointMiss2Sum W E₁ E₂ prior gOp gt else 0) *
          (prior gt).toReal) =
        ∑ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision, if gt.2 = g.2 then
          (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) *
            jointMiss2Sum W E₁ E₂ prior g gt else 0 := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun gt _ ↦ ?_
      by_cases h : gt.2 = g.2
      · simp only [h, ↓reduceIte]; ring
      · have hsym : (g.2 = gt.2) ↔ (gt.2 = g.2) := eq_comm
        simp only [hsym, h, ↓reduceIte, zero_mul]
    have hs0 : (∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
        (∑ gOp ∈ P₁₂.op,
          (2 : ℝ) ^ ((N : ℝ) * (E₁.rate gOp.1 + E₂.rate gOp.2)) *
            jointMiss0Sum W E₁ E₂ prior gOp gt) * (prior gt).toReal) =
        ∑ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
          (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * (E₁.rate g.1 + E₂.rate g.2)) *
            jointMiss0Sum W E₁ E₂ prior g gt := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun gt _ ↦ by ring
    have hMiss : (∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
        ((∑ gOp ∈ P₁₂.op, if gOp.1 = gt.1 then
            (2 : ℝ) ^ ((N : ℝ) * E₂.rate gOp.2) * jointMiss1Sum W E₁ E₂ prior gOp gt else 0) +
          (∑ gOp ∈ P₁₂.op, if gOp.2 = gt.2 then
            (2 : ℝ) ^ ((N : ℝ) * E₁.rate gOp.1) * jointMiss2Sum W E₁ E₂ prior gOp gt else 0) +
          (∑ gOp ∈ P₁₂.op,
            (2 : ℝ) ^ ((N : ℝ) * (E₁.rate gOp.1 + E₂.rate gOp.2)) *
              jointMiss0Sum W E₁ E₂ prior gOp gt)) * (prior gt).toReal) =
        (∑ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision, if gt.1 = g.1 then
          (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * E₂.rate g.2) *
            jointMiss1Sum W E₁ E₂ prior g gt else 0) +
        (∑ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision, if gt.2 = g.2 then
          (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) *
            jointMiss2Sum W E₁ E₂ prior g gt else 0) +
        (∑ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
          (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * (E₁.rate g.1 + E₂.rate g.2)) *
            jointMiss0Sum W E₁ E₂ prior g gt) := by
      simp_rw [add_mul, Finset.sum_add_distrib, hs1, hs2, hs0]
    rw [hOp, hMiss]
    have he1 : ∀ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
        (if gt.1 = g.1 then (prior g).toReal * jointColl1Sum W E₁ E₂ prior g gt +
          (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * E₂.rate g.2) *
            jointMiss1Sum W E₁ E₂ prior g gt else 0) =
        (∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
          if gt.1 = g.1 then (prior g).toReal * jointColl1Sum W E₁ E₂ prior g gt else 0) +
        ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision, if gt.1 = g.1 then
          (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * E₂.rate g.2) *
            jointMiss1Sum W E₁ E₂ prior g gt else 0 := fun g _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun gt _ ↦ by split_ifs <;> ring
    have he2 : ∀ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
        (if gt.2 = g.2 then (prior g).toReal * jointColl2Sum W E₁ E₂ prior g gt +
          (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) *
            jointMiss2Sum W E₁ E₂ prior g gt else 0) =
        (∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
          if gt.2 = g.2 then (prior g).toReal * jointColl2Sum W E₁ E₂ prior g gt else 0) +
        ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision, if gt.2 = g.2 then
          (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) *
            jointMiss2Sum W E₁ E₂ prior g gt else 0 := fun g _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun gt _ ↦ by split_ifs <;> ring
    simp only [Finset.sum_congr rfl he1, Finset.sum_congr rfl he2, Finset.sum_add_distrib]
    ring
  rw [hrew]
  have hp1 : ∀ g ∈ P₁₂.op, ∀ gt ∈ P₁₂.margin ∪ P₁₂.collision,
      (if gt.1 = g.1 then (prior g).toReal * jointColl1Sum W E₁ E₂ prior g gt +
        (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * E₂.rate g.2) *
          jointMiss1Sum W E₁ E₂ prior g gt else 0) ≤
      2 * (if gt.1 = g.1 then jointMissCollBoundOne W E₁ E₂ prior g gt else 0) := fun g _ gt _ ↦ by
    by_cases hg1 : gt.1 = g.1
    · simp only [hg1, ↓reduceIte, jointMissCollBoundOne_def, jointColl1Sum_def,
        jointMiss1Sum_def]
      have h := joint_threshold_pair_le W E₁ E₂ prior g gt
        (fun x₁ _ y ↦ (syncCondOutGivenX1PMF W E₂ gt.2 x₁ y).toReal)
        (fun _ _ _ ↦ ENNReal.toReal_nonneg)
        (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos zero_lt_two _)
        (by rw [← Real.rpow_add two_pos, mul_add])
        (fun x₁ _ y ↦ syncJointThreshOne W E₁ E₂ prior gt x₁ y)
        (fun x₁ _ y ↦ by rw [syncJointThreshOne_def, hg1, div_eq_mul_inv,
          ← Real.rpow_neg zero_le_two]; ring)
      simpa only [syncJointChanExp_def] using h
    · simp [hg1]
  have hp2 : ∀ g ∈ P₁₂.op, ∀ gt ∈ P₁₂.margin ∪ P₁₂.collision,
      (if gt.2 = g.2 then (prior g).toReal * jointColl2Sum W E₁ E₂ prior g gt +
        (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) *
          jointMiss2Sum W E₁ E₂ prior g gt else 0) ≤
      2 * (if gt.2 = g.2 then jointMissCollBoundTwo W E₁ E₂ prior g gt else 0) := fun g _ gt _ ↦ by
    by_cases hg2 : gt.2 = g.2
    · simp only [hg2, ↓reduceIte, jointMissCollBoundTwo_def, jointColl2Sum_def,
        jointMiss2Sum_def]
      have h := joint_threshold_pair_le W E₁ E₂ prior g gt
        (fun _ x₂ y ↦ (syncCondOutGivenX2PMF W E₁ gt.1 x₂ y).toReal)
        (fun _ _ _ ↦ ENNReal.toReal_nonneg)
        (baseScale := (2 : ℝ) ^ ((N : ℝ) * E₂.rate g.2))
        (rateScale := (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1))
        (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos zero_lt_two _)
        (by rw [← Real.rpow_add two_pos, ← mul_add, add_comm])
        (fun _ x₂ y ↦ syncJointThreshTwo W E₁ E₂ prior gt x₂ y)
        (fun _ x₂ y ↦ by rw [syncJointThreshTwo_def, hg2, div_eq_mul_inv,
          ← Real.rpow_neg zero_le_two]; ring)
      simpa only [syncJointChanExp_def] using h
    · simp [hg2]
  have hp0 : ∀ g ∈ P₁₂.op, ∀ gt ∈ P₁₂.margin ∪ P₁₂.collision,
      (prior g).toReal * jointColl0Sum W E₁ E₂ prior g gt +
        (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * (E₁.rate g.1 + E₂.rate g.2)) *
          jointMiss0Sum W E₁ E₂ prior g gt ≤
      2 * jointMissCollBoundEmpty W E₁ E₂ prior g gt := fun g _ gt _ ↦ by
    rw [jointMissCollBoundEmpty_def, jointColl0Sum_def, jointMiss0Sum_def]
    have h := joint_threshold_pair_le W E₁ E₂ prior g gt
      (fun _ _ y ↦ (syncMarginalOutPMF W E₁ E₂ gt y).toReal)
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)
      (baseScale := 1) (rateScale := (2 : ℝ) ^ ((N : ℝ) * (E₁.rate g.1 + E₂.rate g.2)))
      zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _) (by rw [one_mul])
      (fun _ _ y ↦ syncJointThreshEmpty W E₁ E₂ prior gt y)
      (fun _ _ y ↦ by rw [syncJointThreshEmpty_def, div_one])
    simpa only [syncJointChanExp_def] using h
  have hsum1 :
      (∑ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision, if gt.1 = g.1 then
        (prior g).toReal * jointColl1Sum W E₁ E₂ prior g gt +
        (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * E₂.rate g.2) * jointMiss1Sum W E₁ E₂ prior g gt
        else 0) ≤
      ∑ g ∈ P₁₂.op, 2 * ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
        if gt.1 = g.1 then jointMissCollBoundOne W E₁ E₂ prior g gt else 0 :=
    Finset.sum_le_sum fun g hg ↦ by rw [Finset.mul_sum]; exact Finset.sum_le_sum (hp1 g hg)
  have hsum2 :
      (∑ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision, if gt.2 = g.2 then
        (prior g).toReal * jointColl2Sum W E₁ E₂ prior g gt +
        (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) * jointMiss2Sum W E₁ E₂ prior g gt
        else 0) ≤
      ∑ g ∈ P₁₂.op, 2 * ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
        if gt.2 = g.2 then jointMissCollBoundTwo W E₁ E₂ prior g gt else 0 :=
    Finset.sum_le_sum fun g hg ↦ by rw [Finset.mul_sum]; exact Finset.sum_le_sum (hp2 g hg)
  have hsum0 :
      (∑ g ∈ P₁₂.op, ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
        ((prior g).toReal * jointColl0Sum W E₁ E₂ prior g gt +
        (prior gt).toReal * (2 : ℝ) ^ ((N : ℝ) * (E₁.rate g.1 + E₂.rate g.2)) *
          jointMiss0Sum W E₁ E₂ prior g gt)) ≤
      ∑ g ∈ P₁₂.op, 2 * ∑ gt ∈ P₁₂.margin ∪ P₁₂.collision,
        jointMissCollBoundEmpty W E₁ E₂ prior g gt :=
    Finset.sum_le_sum fun g hg ↦ by rw [Finset.mul_sum]; exact Finset.sum_le_sum (hp0 g hg)
  refine (add_le_add (add_le_add (add_le_add le_rfl hsum1) hsum2) hsum0).trans_eq ?_
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [inc12Sum_def, syncJointChanExp_def]

/-- Ensemble-averaged generalized error performance `E[GEP_{12}]` of joint sub-decoder `D_{12}` is
at most `syncJointBoundGrouped` for every deterministic message assignment `(w₁, w₂)`. -/
theorem pmfExpect_syncGEP12_le_grouped
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    pmfExpect (syncCodebookPMF E₁ E₂)
        (fun C ↦ syncGEP12 W E₁ E₂ P₁₂ prior C (subDecoder12Rule W E₁ E₂ P₁₂ prior C) w₁ w₂) ≤
      syncJointBoundGrouped W E₁ E₂ P₁₂ prior := by
  classical
  simp_rw [syncGEP12_def]
  rw [pmfExpect_finset_sum]
  calc
    (∑ g : G₁ × G₂, pmfExpect (syncCodebookPMF E₁ E₂) fun C ↦
        subDecoder12CondErr W E₁ E₂ P₁₂ C (subDecoder12Rule W E₁ E₂ P₁₂ prior C)
          g (w₁ g.1) (w₂ g.2) * (prior g).toReal)
      = ∑ g : G₁ × G₂, (prior g).toReal * pmfExpect (syncCodebookPMF E₁ E₂) fun C ↦
          subDecoder12CondErr W E₁ E₂ P₁₂ C (subDecoder12Rule W E₁ E₂ P₁₂ prior C)
            g (w₁ g.1) (w₂ g.2) := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp_rw [mul_comm _ (prior g).toReal, pmfExpect_const_mul]
    _ ≤ ∑ g : G₁ × G₂, condErr12Bound W E₁ E₂ P₁₂ prior g * (prior g).toReal :=
        Finset.sum_le_sum fun g _ ↦ by
          rw [mul_comm (prior g).toReal]
          exact mul_le_mul_of_nonneg_right
            (pmfExpect_subDecoder12CondErr_le W E₁ E₂ P₁₂ prior g (w₁ g.1) (w₂ g.2))
            ENNReal.toReal_nonneg
    _ ≤ syncJointBoundGrouped W E₁ E₂ P₁₂ prior :=
        sum_condErr12Bound_le_grouped W E₁ E₂ P₁₂ prior

/-- Ensemble-averaged generalized error performance `E[GEP_{12}]` of joint sub-decoder `D_{12}` is
at most the repaired pairwise Theorem 1 bound `syncJointBound`. -/
theorem pmfExpect_syncGEP12_le
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    pmfExpect (syncCodebookPMF E₁ E₂)
        (fun C ↦ syncGEP12 W E₁ E₂ P₁₂ prior C (subDecoder12Rule W E₁ E₂ P₁₂ prior C) w₁ w₂) ≤
      syncJointBound W E₁ E₂ P₁₂ prior :=
  le_trans (pmfExpect_syncGEP12_le_grouped W E₁ E₂ P₁₂ prior w₁ w₂)
    (syncJointBoundGrouped_le_syncJointBound W E₁ E₂ P₁₂ prior)

/-- Ensemble-averaged message-averaged generalized error performance `E[GEP_{12}]` of joint
sub-decoder `D_{12}` is at most `syncJointBoundGrouped`. -/
theorem pmfExpect_syncAvgGEP12_le_grouped
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) :
    pmfExpect (syncCodebookPMF E₁ E₂)
        (fun C ↦ syncAvgGEP12 W E₁ E₂ P₁₂ prior C (subDecoder12Rule W E₁ E₂ P₁₂ prior C)) ≤
      syncJointBoundGrouped W E₁ E₂ P₁₂ prior := by
  classical
  simp_rw [syncAvgGEP12_def]
  rw [pmfExpect_finset_sum]
  calc
    (∑ g : G₁ × G₂, pmfExpect (syncCodebookPMF E₁ E₂) fun C ↦
        ((∑ w₁ : Fin (E₁.msgCount g.1), ∑ w₂ : Fin (E₂.msgCount g.2),
          subDecoder12CondErr W E₁ E₂ P₁₂ C (subDecoder12Rule W E₁ E₂ P₁₂ prior C) g w₁ w₂) /
          ((E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ))) * (prior g).toReal)
      = ∑ g : G₁ × G₂,
          ((∑ w₁ : Fin (E₁.msgCount g.1), ∑ w₂ : Fin (E₂.msgCount g.2),
            pmfExpect (syncCodebookPMF E₁ E₂) fun C ↦ subDecoder12CondErr W E₁ E₂ P₁₂ C
              (subDecoder12Rule W E₁ E₂ P₁₂ prior C) g w₁ w₂) /
            ((E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ))) * (prior g).toReal := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp_rw [mul_comm _ (prior g).toReal, pmfExpect_const_mul, div_eq_mul_inv, mul_comm _ _⁻¹,
          pmfExpect_const_mul, pmfExpect_finset_sum]
    _ ≤ ∑ g : G₁ × G₂,
          ((∑ _w₁ : Fin (E₁.msgCount g.1), ∑ _w₂ : Fin (E₂.msgCount g.2),
            condErr12Bound W E₁ E₂ P₁₂ prior g) /
            ((E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ))) * (prior g).toReal := by
        refine Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (Finset.sum_le_sum fun w₁ _ ↦ Finset.sum_le_sum fun w₂ _ ↦
            pmfExpect_subDecoder12CondErr_le W E₁ E₂ P₁₂ prior g w₁ w₂) (by positivity))
          ENNReal.toReal_nonneg
    _ = ∑ g : G₁ × G₂, condErr12Bound W E₁ E₂ P₁₂ prior g * (prior g).toReal := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hpos : ((E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ)) ≠ 0 :=
          ne_of_gt (mul_pos (Nat.cast_pos.mpr (E₁.msgCount_pos g.1))
            (Nat.cast_pos.mpr (E₂.msgCount_pos g.2)))
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, mul_div_cancel_left₀ _ hpos]
    _ ≤ syncJointBoundGrouped W E₁ E₂ P₁₂ prior :=
        sum_condErr12Bound_le_grouped W E₁ E₂ P₁₂ prior

/-- Ensemble-averaged message-averaged generalized error performance `E[GEP_{12}]` of joint
sub-decoder `D_{12}` is at most the repaired pairwise Theorem 1 bound `syncJointBound`. -/
theorem pmfExpect_syncAvgGEP12_le
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) :
    pmfExpect (syncCodebookPMF E₁ E₂)
        (fun C ↦ syncAvgGEP12 W E₁ E₂ P₁₂ prior C (subDecoder12Rule W E₁ E₂ P₁₂ prior C)) ≤
      syncJointBound W E₁ E₂ P₁₂ prior :=
  le_trans (pmfExpect_syncAvgGEP12_le_grouped W E₁ E₂ P₁₂ prior)
    (syncJointBoundGrouped_le_syncJointBound W E₁ E₂ P₁₂ prior)

/-- Theorem 1 (`\label{GEP12}`, message-averaged, repaired): there exists a deterministic two-user
codebook `C : SyncCodebook E₁ E₂` whose joint sub-decoder `D_{12}` generalized error performance
`syncAvgGEP12` is at most `syncJointBound`. -/
theorem exists_syncAvgGEP12_le
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) :
    ∃ C : SyncCodebook E₁ E₂,
      syncAvgGEP12 W E₁ E₂ P₁₂ prior C (subDecoder12Rule W E₁ E₂ P₁₂ prior C) ≤
        syncJointBound W E₁ E₂ P₁₂ prior :=
  exists_le_of_pmfExpect_le (syncCodebookPMF E₁ E₂) _
    (pmfExpect_syncAvgGEP12_le W E₁ E₂ P₁₂ prior)

/-- Theorem 1 (`\label{GEP12}`, per-message, repaired): for any fixed message assignment `(w₁, w₂)`,
there exists a deterministic two-user codebook `C : SyncCodebook E₁ E₂` whose joint sub-decoder
`D_{12}` generalized error performance `syncGEP12` is at most `syncJointBound`. -/
theorem exists_syncGEP12_le
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    ∃ C : SyncCodebook E₁ E₂,
      syncGEP12 W E₁ E₂ P₁₂ prior C (subDecoder12Rule W E₁ E₂ P₁₂ prior C) w₁ w₂ ≤
        syncJointBound W E₁ E₂ P₁₂ prior :=
  exists_le_of_pmfExpect_le (syncCodebookPMF E₁ E₂) _
    (pmfExpect_syncGEP12_le W E₁ E₂ P₁₂ prior w₁ w₂)

end Theorem1
end Papers.arxiv_2511_17718

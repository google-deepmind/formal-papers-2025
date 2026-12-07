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

public import Papers.arxiv_2511_17718.ReceiverSynthesis
public import Papers.arxiv_2511_17718.SyncJointBound
public import Papers.arxiv_2511_17718.SyncSingleBound
public import Papers.arxiv_2511_17718.AsyncBound

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# End-to-End Combined Receiver Achievability and Intended-Domain Witnesses

Complements the sub-decoder bounds and receiver synthesis theorems of Mirhosseini and Luo
(`arXiv:2511.17718v2`) with:

1. End-to-end combined synchronous receiver achievability (`exists_syncAvgGEP_combine_le`,
   `exists_syncGEP_combine_le`), exhibiting a single deterministic codebook `C : SyncCodebook E₁ E₂`
   whose synthesized receiver (`combineSubDecoders` of `subDecoder12Rule` and `subDecoder1Rule`)
   achieves `GEP ≤ syncSingleBound + syncJointBound` (and the sharper grouped bound).
2. Non-degenerate intended-domain witnesses (`syncNonDegenerateWitness`,
   `asyncNonDegenerateWitness`, `tempIDCollisionProb_bool_two`) confirming that all standing
   hypotheses of Theorems 1–4 and Eq. (28) are jointly realized by nontrivial systems with nonempty
   operation, margin, and collision regions and positive-rate ensembles.

Counterexamples to the literal printed Theorem 1, 2, and 4 discrepancies logged in
`README.md#formalization-notes` live in `SyncJointErrata.lean`, `SyncSingleErrata.lean`, and
`AsyncErrata.lean`.

## Main declarations

- `Papers.arxiv_2511_17718.pmfExpect_syncAvgGEP_combine_le_grouped`,
  `Papers.arxiv_2511_17718.pmfExpect_syncAvgGEP_combine_le`,
  `Papers.arxiv_2511_17718.exists_syncAvgGEP_combine_le_grouped`,
  `Papers.arxiv_2511_17718.exists_syncAvgGEP_combine_le`,
  `Papers.arxiv_2511_17718.pmfExpect_syncGEP_combine_le_grouped`,
  `Papers.arxiv_2511_17718.pmfExpect_syncGEP_combine_le`,
  `Papers.arxiv_2511_17718.exists_syncGEP_combine_le_grouped`,
  `Papers.arxiv_2511_17718.exists_syncGEP_combine_le`.
- `Papers.arxiv_2511_17718.syncNonDegenerateWitness`,
  `Papers.arxiv_2511_17718.asyncNonDegenerateWitness`,
  `Papers.arxiv_2511_17718.tempIDCollisionProb_bool_two`.

## Source correspondence

In `ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`):
- Section II-A (`Theorem 1`, lines 115–147).
- Section II-B (`Theorem 2`, lines 170–196).
- Section II-C (`Theorem 3`, lines 202–207).
- Section III-B (`Theorem 4`, lines 263–293).
- Section IV (`Eq. (28)`, line 309).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

/-! ### 1. End-to-End Combined Synchronous Receiver Achievability (Theorems 1–3) -/

section CombinedSynchronousAchievability

variable {X₁ G₁ X₂ G₂ Y : Type*} {N : ℕ}
  [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
  (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
  (P : RegionPartition (G₁ × G₂)) {R₁ R₁₂ : Finset (G₁ × G₂)} (hSplit : P.IsOpSplit R₁ R₁₂)
  (prior : PMF (G₁ × G₂))

/-- Ensemble-averaged message-averaged `GEP` of the synthesized synchronous receiver combining
`subDecoder12Rule` (on `R₁₂`) and `subDecoder1Rule` (on `R₁`) is at most the sum of the grouped
bounds from Theorems 1 and 2. -/
theorem pmfExpect_syncAvgGEP_combine_le_grouped :
    pmfExpect (syncCodebookPMF E₁ E₂)
        (fun C ↦ syncAvgGEP W E₁ E₂ P prior C fun y ↦ combineSubDecoders
          (subDecoder12Rule W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C y)
          (subDecoder1Rule W E₁ E₂ (P.subPartition1 hSplit) prior C.1 y)) ≤
      syncSingleBoundGrouped W E₁ E₂ (P.subPartition1 hSplit) prior +
        syncJointBoundGrouped W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior := by
  classical
  have hcomb : pmfExpect (syncCodebookPMF E₁ E₂)
      (fun C ↦ syncAvgGEP W E₁ E₂ P prior C fun y ↦ combineSubDecoders
        (subDecoder12Rule W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C y)
        (subDecoder1Rule W E₁ E₂ (P.subPartition1 hSplit) prior C.1 y)) ≤
      pmfExpect (syncCodebookPMF E₁ E₂) (fun C ↦
        syncAvgGEP1 W E₁ E₂ (P.subPartition1 hSplit) prior C
          (subDecoder1Rule W E₁ E₂ (P.subPartition1 hSplit) prior C.1) +
        syncAvgGEP12 W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C
          (subDecoder12Rule W E₁ E₂
            (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C)) :=
    pmfExpect_mono (syncCodebookPMF E₁ E₂) fun C ↦
      syncAvgGEP_combine_le_add W E₁ E₂ P hSplit prior C
        (subDecoder12Rule W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C)
        (subDecoder1Rule W E₁ E₂ (P.subPartition1 hSplit) prior C.1)
  refine le_trans hcomb ?_
  rw [pmfExpect_add]
  exact add_le_add
    (pmfExpect_syncAvgGEP1_le_grouped W E₁ E₂ (P.subPartition1 hSplit) prior)
    (pmfExpect_syncAvgGEP12_le_grouped W E₁ E₂
      (P.subPartition12 R₁₂ hSplit.subset_op_right) prior)

/-- Ensemble-averaged message-averaged `GEP` of the synthesized synchronous receiver is at most
the sum of the pairwise bounds from Theorems 1 and 2. -/
theorem pmfExpect_syncAvgGEP_combine_le :
    pmfExpect (syncCodebookPMF E₁ E₂)
        (fun C ↦ syncAvgGEP W E₁ E₂ P prior C fun y ↦ combineSubDecoders
          (subDecoder12Rule W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C y)
          (subDecoder1Rule W E₁ E₂ (P.subPartition1 hSplit) prior C.1 y)) ≤
      syncSingleBound W E₁ E₂ (P.subPartition1 hSplit) prior +
        syncJointBound W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior :=
  le_trans (pmfExpect_syncAvgGEP_combine_le_grouped W E₁ E₂ P hSplit prior)
    (add_le_add
      (syncSingleBoundGrouped_le_syncSingleBound W E₁ E₂ (P.subPartition1 hSplit) prior)
      (syncJointBoundGrouped_le_syncJointBound W E₁ E₂
        (P.subPartition12 R₁₂ hSplit.subset_op_right) prior))

/-- Combined synchronous receiver achievability (grouped, message-averaged): there exists a single
deterministic codebook `C` satisfying the combined grouped bound. -/
theorem exists_syncAvgGEP_combine_le_grouped :
    ∃ C : SyncCodebook E₁ E₂,
      syncAvgGEP W E₁ E₂ P prior C (fun y ↦ combineSubDecoders
        (subDecoder12Rule W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C y)
        (subDecoder1Rule W E₁ E₂ (P.subPartition1 hSplit) prior C.1 y)) ≤
      syncSingleBoundGrouped W E₁ E₂ (P.subPartition1 hSplit) prior +
        syncJointBoundGrouped W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior :=
  exists_le_of_pmfExpect_le (syncCodebookPMF E₁ E₂) _
    (pmfExpect_syncAvgGEP_combine_le_grouped W E₁ E₂ P hSplit prior)

/-- Combined synchronous receiver achievability (Theorems 1–3, message-averaged): there exists a
single deterministic codebook `C` whose synthesized receiver satisfies
`syncAvgGEP ≤ syncSingleBound + syncJointBound`. -/
theorem exists_syncAvgGEP_combine_le :
    ∃ C : SyncCodebook E₁ E₂,
      syncAvgGEP W E₁ E₂ P prior C (fun y ↦ combineSubDecoders
        (subDecoder12Rule W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C y)
        (subDecoder1Rule W E₁ E₂ (P.subPartition1 hSplit) prior C.1 y)) ≤
      syncSingleBound W E₁ E₂ (P.subPartition1 hSplit) prior +
        syncJointBound W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior :=
  exists_le_of_pmfExpect_le (syncCodebookPMF E₁ E₂) _
    (pmfExpect_syncAvgGEP_combine_le W E₁ E₂ P hSplit prior)

/-- Ensemble-averaged per-message `GEP` of the synthesized synchronous receiver is at most the sum
of the grouped bounds from Theorems 1 and 2. -/
theorem pmfExpect_syncGEP_combine_le_grouped
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    pmfExpect (syncCodebookPMF E₁ E₂)
        (fun C ↦ syncGEP W E₁ E₂ P prior C (fun y ↦ combineSubDecoders
          (subDecoder12Rule W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C y)
          (subDecoder1Rule W E₁ E₂ (P.subPartition1 hSplit) prior C.1 y)) w₁ w₂) ≤
      syncSingleBoundGrouped W E₁ E₂ (P.subPartition1 hSplit) prior +
        syncJointBoundGrouped W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior := by
  classical
  have hcomb : pmfExpect (syncCodebookPMF E₁ E₂)
      (fun C ↦ syncGEP W E₁ E₂ P prior C (fun y ↦ combineSubDecoders
        (subDecoder12Rule W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C y)
        (subDecoder1Rule W E₁ E₂ (P.subPartition1 hSplit) prior C.1 y)) w₁ w₂) ≤
      pmfExpect (syncCodebookPMF E₁ E₂) (fun C ↦
        syncGEP1 W E₁ E₂ (P.subPartition1 hSplit) prior C
          (subDecoder1Rule W E₁ E₂ (P.subPartition1 hSplit) prior C.1) w₁ w₂ +
        syncGEP12 W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C
          (subDecoder12Rule W E₁ E₂
            (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C) w₁ w₂) :=
    pmfExpect_mono (syncCodebookPMF E₁ E₂) fun C ↦
      syncGEP_combine_le_add W E₁ E₂ P hSplit prior C
        (subDecoder12Rule W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C)
        (subDecoder1Rule W E₁ E₂ (P.subPartition1 hSplit) prior C.1) w₁ w₂
  refine le_trans hcomb ?_
  rw [pmfExpect_add]
  exact add_le_add
    (pmfExpect_syncGEP1_le_grouped W E₁ E₂ (P.subPartition1 hSplit) prior w₁ w₂)
    (pmfExpect_syncGEP12_le_grouped W E₁ E₂
      (P.subPartition12 R₁₂ hSplit.subset_op_right) prior w₁ w₂)

/-- Ensemble-averaged per-message `GEP` of the synthesized synchronous receiver is at most the sum
of the pairwise bounds from Theorems 1 and 2. -/
theorem pmfExpect_syncGEP_combine_le
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    pmfExpect (syncCodebookPMF E₁ E₂)
        (fun C ↦ syncGEP W E₁ E₂ P prior C (fun y ↦ combineSubDecoders
          (subDecoder12Rule W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C y)
          (subDecoder1Rule W E₁ E₂ (P.subPartition1 hSplit) prior C.1 y)) w₁ w₂) ≤
      syncSingleBound W E₁ E₂ (P.subPartition1 hSplit) prior +
        syncJointBound W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior :=
  le_trans (pmfExpect_syncGEP_combine_le_grouped W E₁ E₂ P hSplit prior w₁ w₂)
    (add_le_add
      (syncSingleBoundGrouped_le_syncSingleBound W E₁ E₂ (P.subPartition1 hSplit) prior)
      (syncJointBoundGrouped_le_syncJointBound W E₁ E₂
        (P.subPartition12 R₁₂ hSplit.subset_op_right) prior))

/-- Combined synchronous receiver achievability (grouped, per-message): there exists a single
deterministic codebook `C` satisfying the combined grouped bound. -/
theorem exists_syncGEP_combine_le_grouped
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    ∃ C : SyncCodebook E₁ E₂,
      syncGEP W E₁ E₂ P prior C (fun y ↦ combineSubDecoders
        (subDecoder12Rule W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C y)
        (subDecoder1Rule W E₁ E₂ (P.subPartition1 hSplit) prior C.1 y)) w₁ w₂ ≤
      syncSingleBoundGrouped W E₁ E₂ (P.subPartition1 hSplit) prior +
        syncJointBoundGrouped W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior :=
  exists_le_of_pmfExpect_le (syncCodebookPMF E₁ E₂) _
    (pmfExpect_syncGEP_combine_le_grouped W E₁ E₂ P hSplit prior w₁ w₂)

/-- Combined synchronous receiver achievability (Theorems 1–3, per-message): there exists a single
deterministic codebook `C` whose synthesized receiver satisfies
`syncGEP ≤ syncSingleBound + syncJointBound`. -/
theorem exists_syncGEP_combine_le
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    ∃ C : SyncCodebook E₁ E₂,
      syncGEP W E₁ E₂ P prior C (fun y ↦ combineSubDecoders
        (subDecoder12Rule W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C y)
        (subDecoder1Rule W E₁ E₂ (P.subPartition1 hSplit) prior C.1 y)) w₁ w₂ ≤
      syncSingleBound W E₁ E₂ (P.subPartition1 hSplit) prior +
        syncJointBound W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior :=
  exists_le_of_pmfExpect_le (syncCodebookPMF E₁ E₂) _
    (pmfExpect_syncGEP_combine_le W E₁ E₂ P hSplit prior w₁ w₂)

end CombinedSynchronousAchievability

/-! ### 2. Non-Degenerate Intended-Domain Witnesses (Anti-Vacuity) -/

section NonDegenerateWitnesses

/-- Non-degenerate synchronous witness: binary two-user channel (`X₁ = X₂ = Y = Bool`), nontrivial
multi-rate ensembles (`msgCount ≥ 2`, `rate > 0`), three-region partition with nonempty `op`,
`margin`, and `collision`, nontrivial split `(R₁, R₁₂)`, and a deterministic codebook `C` satisfying
the combined achievability bound. -/
theorem syncNonDegenerateWitness :
    ∃ (W : DiscreteChannel (Bool × Bool) Bool)
      (E₁ : CodeEnsemble Bool (Fin 2) 1) (E₂ : CodeEnsemble Bool (Fin 2) 1)
      (P : RegionPartition (Fin 2 × Fin 2)) (R₁ R₁₂ : Finset (Fin 2 × Fin 2))
      (hSplit : P.IsOpSplit R₁ R₁₂) (prior : PMF (Fin 2 × Fin 2))
      (C : SyncCodebook E₁ E₂),
      R₁.Nonempty ∧ R₁₂.Nonempty ∧ P.margin.Nonempty ∧ P.collision.Nonempty ∧
        (∃ g₁, 2 ≤ E₁.msgCount g₁ ∧ 0 < E₁.rate g₁) ∧
        syncAvgGEP W E₁ E₂ P prior C (fun y ↦ combineSubDecoders
          (subDecoder12Rule W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior C y)
          (subDecoder1Rule W E₁ E₂ (P.subPartition1 hSplit) prior C.1 y)) ≤
        syncSingleBound W E₁ E₂ (P.subPartition1 hSplit) prior +
          syncJointBound W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right) prior := by
  let W : DiscreteChannel (Bool × Bool) Bool := fun x ↦ PMF.pure (xor x.1 x.2)
  let E : CodeEnsemble Bool (Fin 2) 1 :=
    { inputDist := fun _ ↦ PMF.uniformFintype Bool
      msgCount := fun g ↦ if g = 0 then 2 else 1
      rate := fun g ↦ if g = 0 then 1 else 0
      msgCount_pos := fun g ↦ by split_ifs <;> omega
      msgCount_le_two_rpow := fun g ↦ by split_ifs <;> simp }
  let opSet : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1)}
  let marSet : Finset (Fin 2 × Fin 2) := {(1, 0)}
  let colSet : Finset (Fin 2 × Fin 2) := {(1, 1)}
  let P : RegionPartition (Fin 2 × Fin 2) :=
    { op := opSet
      margin := marSet
      collision := colSet
      disjoint_op_margin := by decide
      disjoint_op_collision := by decide
      disjoint_margin_collision := by decide
      mem_trichotomy := fun g ↦ by
        rcases g with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide }
  let R₁ : Finset (Fin 2 × Fin 2) := {(0, 0)}
  let R₁₂ : Finset (Fin 2 × Fin 2) := {(0, 1)}
  have hSplit : P.IsOpSplit R₁ R₁₂ := by
    rw [RegionPartition.isOpSplit_iff]
    refine ⟨by decide, fun g ↦ ?_⟩
    rcases g with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
  let prior : PMF (Fin 2 × Fin 2) := PMF.uniformFintype (Fin 2 × Fin 2)
  obtain ⟨C, hC⟩ := exists_syncAvgGEP_combine_le W E E P hSplit prior
  exact ⟨W, E, E, P, R₁, R₁₂, hSplit, prior, C, ⟨(0, 0), by simp [R₁]⟩,
    ⟨(0, 1), by simp [R₁₂]⟩, ⟨(1, 0), by simp [P, marSet]⟩, ⟨(1, 1), by simp [P, colSet]⟩,
    ⟨0, by simp [E]⟩, hC⟩

/-- Non-degenerate asynchronous witness: staggered frame model (`L = 2`, `T₂ = 1`, `N = 1`) over
binary alphabets with a proper nonempty target subset `D ⊂ U`, nonempty `op`, `margin`, and
`collision` regions in `P_D`, and a deterministic multi-codebook `C` realizing Theorem 4. -/
theorem asyncNonDegenerateWitness :
    ∃ (W : DiscreteChannel (Bool × Bool) Bool)
      (E₁ : CodeEnsemble Bool Bool 1) (E₂ : CodeEnsemble Bool Bool 1)
      (D : Finset (AsyncIdx 2)) (P_D : RegionPartition (AsyncCodeVec Bool Bool 2))
      (prior : PMF (AsyncCodeVec Bool Bool 2)) (C : AsyncCodebook E₁ E₂ 2),
      D.Nonempty ∧ (∃ u : AsyncIdx 2, u ∉ D) ∧
        P_D.op.Nonempty ∧ P_D.margin.Nonempty ∧ P_D.collision.Nonempty ∧
        asyncAvgGEP_D W E₁ E₂ false false 1 D P_D prior C
          (subDecoderDRule W E₁ E₂ false false 1 D P_D prior C) ≤
        asyncBound W E₁ E₂ false false 1 D P_D prior := by
  classical
  let W : DiscreteChannel (Bool × Bool) Bool := fun x ↦ PMF.pure (xor x.1 x.2)
  let E : CodeEnsemble Bool Bool 1 :=
    { inputDist := fun _ ↦ PMF.uniformFintype Bool
      msgCount := fun g ↦ if g then 1 else 2
      rate := fun g ↦ if g then 0 else 1
      msgCount_pos := fun g ↦ by split_ifs <;> omega
      msgCount_le_two_rpow := fun g ↦ by cases g <;> simp }
  let D : Finset (AsyncIdx 2) := {.inl 0, .inr 0}
  let opSet : Finset (AsyncCodeVec Bool Bool 2) :=
    Finset.univ.filter fun gU ↦ gU (.inl 0) = false
  let marSet : Finset (AsyncCodeVec Bool Bool 2) :=
    Finset.univ.filter fun gU ↦ gU (.inl 0) = true ∧ gU (.inr 0) = false
  let colSet : Finset (AsyncCodeVec Bool Bool 2) :=
    Finset.univ.filter fun gU ↦ gU (.inl 0) = true ∧ gU (.inr 0) = true
  let P_D : RegionPartition (AsyncCodeVec Bool Bool 2) :=
    { op := opSet
      margin := marSet
      collision := colSet
      disjoint_op_margin := Finset.disjoint_left.mpr fun gU h1 h2 ↦ by
        simp only [opSet, marSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1] at h2; cases h2.1
      disjoint_op_collision := Finset.disjoint_left.mpr fun gU h1 h2 ↦ by
        simp only [opSet, colSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1] at h2; cases h2.1
      disjoint_margin_collision := Finset.disjoint_left.mpr fun gU h1 h2 ↦ by
        simp only [marSet, colSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1.2] at h2; cases h2.2
      mem_trichotomy := fun gU ↦ by
        have h0 : (gU (.inl 0) : Bool) = true ∨ (gU (.inl 0) : Bool) = false :=
          Bool.eq_false_or_eq_true (gU (.inl 0) : Bool)
        have h1 : (gU (.inr 0) : Bool) = true ∨ (gU (.inr 0) : Bool) = false :=
          Bool.eq_false_or_eq_true (gU (.inr 0) : Bool)
        rcases h0 with ha | ha <;> rcases h1 with hb | hb
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩))
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩))
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) }
  let gOp : AsyncCodeVec Bool Bool 2 := fun u ↦ match u with | .inl _ => false | .inr _ => false
  let gMar : AsyncCodeVec Bool Bool 2 := fun u ↦ match u with | .inl _ => true | .inr _ => false
  let gCol : AsyncCodeVec Bool Bool 2 := fun u ↦ match u with | .inl _ => true | .inr _ => true
  have : Nonempty (AsyncCodeVec Bool Bool 2) := ⟨gOp⟩
  let prior : PMF (AsyncCodeVec Bool Bool 2) := PMF.uniformFintype (AsyncCodeVec Bool Bool 2)
  obtain ⟨C, hC⟩ := exists_asyncAvgGEP_D_le W E E false false 1 D P_D prior
  refine ⟨W, E, E, D, P_D, prior, C, ⟨.inl 0, by simp [D]⟩, ⟨.inl 1, by simp [D]⟩, ?_, ?_, ?_, hC⟩
  · exact ⟨gOp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show gOp (.inl 0) = false from rfl⟩⟩
  · exact ⟨gMar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
  · exact ⟨gCol, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩

/-- Concrete Section IV temporary ID witness (`K = 2`, `ID = Bool`): `P_{IDC} = 1 / 2`. -/
theorem tempIDCollisionProb_bool_two :
    tempIDCollisionProb Bool 2 = 1 / 2 := by
  rw [tempIDCollisionProb_two Bool, Fintype.card_bool]
  norm_num

end NonDegenerateWitnesses

end Papers.arxiv_2511_17718

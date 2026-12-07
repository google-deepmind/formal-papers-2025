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

public import Papers.arxiv_2511_17718.SyncJointCases

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Error Expectation Bounds for Joint Sub-Decoder `D_{12}`

Proves the ensemble collision and miss-detection expectation bounds (`coll_expect_le`,
`miss_expect_one_le`, `miss_expect_two_le`, `miss_expect_empty_le`), defines `inc12Sum` and
`condErr12Bound`, and establishes the per-coding-vector conditional error expectation bound
`pmfExpect_subDecoder12CondErr_le` for Appendix A of Mirhosseini and Luo
(`arXiv:2511.17718v2`).

## Main declarations

- `Papers.arxiv_2511_17718.coll_expect_le`,
  `Papers.arxiv_2511_17718.miss_expect_one_le`,
  `Papers.arxiv_2511_17718.miss_expect_two_le`,
  `Papers.arxiv_2511_17718.miss_expect_empty_le`.
- `Papers.arxiv_2511_17718.inc12Sum`,
  `Papers.arxiv_2511_17718.condErr12Bound`,
  `Papers.arxiv_2511_17718.pmfExpect_subDecoder12CondErr_nonop_le`,
  `Papers.arxiv_2511_17718.pmfExpect_subDecoder12CondErr_le`.

## Source correspondence

In `ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`):
- Appendix A (`\label{AppGEP12}`, lines 415–525): collision and miss-detection expectation bounds
  and per-vector conditional error decomposition for `D_{12}`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

section JointCondBound

variable {X₁ G₁ X₂ G₂ Y : Type*} {N : ℕ}

/-- Union bound for collision events over a finset `s` of threshold coding vectors. -/
theorem coll_expect_le [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    [DecidableEq G₁] [DecidableEq G₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (g : G₁ × G₂) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2))
    (s : Finset (G₁ × G₂)) (Q : (G₁ × G₂) → (Fin N → X₁) → (Fin N → X₂) → (Fin N → Y) → Prop) :
    (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        ∑ y : Fin N → Y, by
          classical
          exact if ∃ gTilde ∈ s, Q gTilde (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y then
            (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal
          else 0) ≤
    ∑ gTilde ∈ s, syncJointChanExp W E₁ E₂ g fun x₁ x₂ y ↦
      by classical exact if Q gTilde x₁ x₂ y then 1 else 0 := by
  classical
  have hin : ∀ C₁ : UserCodebook E₁,
      (∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        ∑ y : Fin N → Y, if ∃ gTilde ∈ s, Q gTilde (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y
          then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0) =
      ∑ x₂ : Fin N → X₂, (E₂.wordPMF g.2 x₂).toReal *
        ∑ y : Fin N → Y, if ∃ gTilde ∈ s, Q gTilde (C₁ ⟨g.1, w₁⟩) x₂ y
          then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) x₂ y).toReal else 0 := fun C₁ ↦
    sum_userCodebook_single_at E₂ ⟨g.2, w₂⟩ fun x₂ ↦
      ∑ y : Fin N → Y, if ∃ gTilde ∈ s, Q gTilde (C₁ ⟨g.1, w₁⟩) x₂ y
        then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) x₂ y).toReal else 0
  simp_rw [hin]
  rw [sum_userCodebook_single_at E₁ ⟨g.1, w₁⟩ fun x₁ ↦
    ∑ x₂, (E₂.wordPMF g.2 x₂).toReal * ∑ y, if ∃ gTilde ∈ s, Q gTilde x₁ x₂ y
      then (syncBlockChannel W N x₁ x₂ y).toReal else 0]
  calc
    (∑ x₁ : Fin N → X₁, (E₁.wordPMF g.1 x₁).toReal *
        ∑ x₂ : Fin N → X₂, (E₂.wordPMF g.2 x₂).toReal *
          ∑ y : Fin N → Y, if ∃ gTilde ∈ s, Q gTilde x₁ x₂ y
            then (syncBlockChannel W N x₁ x₂ y).toReal else 0)
      ≤ ∑ x₁ : Fin N → X₁, (E₁.wordPMF g.1 x₁).toReal *
          ∑ x₂ : Fin N → X₂, (E₂.wordPMF g.2 x₂).toReal *
            ∑ y : Fin N → Y, ∑ gTilde ∈ s,
              if Q gTilde x₁ x₂ y then (syncBlockChannel W N x₁ x₂ y).toReal else 0 :=
          Finset.sum_le_sum fun x₁ _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x₂ _ ↦ mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun y _ ↦
                ite_exists_mem_le_sum s (fun gTilde ↦ Q gTilde x₁ x₂ y) ENNReal.toReal_nonneg)
              ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    _ = ∑ gTilde ∈ s, syncJointChanExp W E₁ E₂ g fun x₁ x₂ y ↦
          if Q gTilde x₁ x₂ y then 1 else 0 := by
          simp_rw [syncJointChanExp_def]
          have h1 : ∀ x₁ x₂ y, (∑ gTilde ∈ s,
              if Q gTilde x₁ x₂ y then (syncBlockChannel W N x₁ x₂ y).toReal else 0) =
              ∑ gTilde ∈ s, (syncBlockChannel W N x₁ x₂ y).toReal *
                if Q gTilde x₁ x₂ y then 1 else 0 :=
            fun x₁ x₂ y ↦ Finset.sum_congr rfl fun gTilde _ ↦ by split_ifs <;> ring
          simp_rw [h1, Finset.mul_sum]
          conv_lhs => arg 2; ext x₁; arg 2; ext x₂; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext x₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun gTilde _ ↦ Finset.sum_congr rfl fun x₁ _ ↦
            Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private lemma coll_expect_le_dec [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    [DecidableEq G₁] [DecidableEq G₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (g : G₁ × G₂) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2))
    (s : Finset (G₁ × G₂)) (Q : (G₁ × G₂) → (Fin N → X₁) → (Fin N → X₂) → (Fin N → Y) → Prop)
    (d : ∀ (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) (y : Fin N → Y),
      Decidable (∃ gTilde ∈ s, Q gTilde (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y)) :
    (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        ∑ y : Fin N → Y, @ite ℝ (∃ gTilde ∈ s, Q gTilde (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y)
          (d C₁ C₂ y) (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal 0) ≤
    ∑ gTilde ∈ s, syncJointChanExp W E₁ E₂ g fun x₁ x₂ y ↦
      by classical exact if Q gTilde x₁ x₂ y then 1 else 0 := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun C₁ _ ↦ ?_) (coll_expect_le W E₁ E₂ g w₁ w₂ s Q)
  congr 1; refine Finset.sum_congr rfl fun C₂ _ ↦ ?_
  congr 1; exact Finset.sum_congr rfl fun y _ ↦ by convert rfl

private lemma sum_filter_fst_eq' {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β]
    (s : Finset (α × β)) (a : α) (h : α × β → ℝ) :
    (∑ b : β, if (a, b) ∈ s then h (a, b) else 0) = ∑ p ∈ s, if p.1 = a then h p else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun b _ ↦ (a, b))
    (fun b hb ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, rfl⟩)
    (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).2)
    (fun p hp ↦ ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hm := Finset.mem_filter.mp hp
      rw [show (a, p.2) = p from Prod.ext hm.2.symm rfl]; exact hm.1⟩,
      Prod.ext (Finset.mem_filter.mp hp).2.symm rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_filter_snd_eq' {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (s : Finset (α × β)) (b : β) (h : α × β → ℝ) :
    (∑ a : α, if (a, b) ∈ s then h (a, b) else 0) = ∑ p ∈ s, if p.2 = b then h p else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ ↦ (a, b))
    (fun a ha ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, rfl⟩)
    (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).1)
    (fun p hp ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hm := Finset.mem_filter.mp hp
      rw [show (p.1, b) = p from Prod.ext rfl hm.2.symm]; exact hm.1⟩,
      Prod.ext rfl (Finset.mem_filter.mp hp).2.symm⟩) (fun _ _ ↦ rfl)

/-- Ensemble miss-detection bound for Case `{1}`. -/
theorem miss_expect_one_le [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    [DecidableEq G₁] [DecidableEq G₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂))
    (g : G₁ × G₂) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) :
    (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        ∑ y : Fin N → Y, by
          classical
          exact if ∃ p₂' : MsgCode E₂, (g.1, p₂'.1) ∈ P₁₂.op ∧ p₂' ≠ ⟨g.2, w₂⟩ ∧
              syncJointThreshOne W E₁ E₂ prior g (C₁ ⟨g.1, w₁⟩) y <
                syncJointLikelihood W E₁ E₂ prior (g.1, p₂'.1) (C₁ ⟨g.1, w₁⟩) (C₂ p₂') y
            then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0) ≤
    ∑ gOp ∈ P₁₂.op, by
      classical
      exact if gOp.1 = g.1 then (2 : ℝ) ^ ((N : ℝ) * E₂.rate gOp.2) *
        jointMiss1Sum W E₁ E₂ prior gOp g else 0 := by
  classical
  have hin : ∀ x₁ : Fin N → X₁,
      (∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        ∑ y : Fin N → Y,
          if ∃ p₂' : MsgCode E₂, (g.1, p₂'.1) ∈ P₁₂.op ∧ p₂' ≠ ⟨g.2, w₂⟩ ∧
              syncJointThreshOne W E₁ E₂ prior g x₁ y <
                syncJointLikelihood W E₁ E₂ prior (g.1, p₂'.1) x₁ (C₂ p₂') y
          then (syncBlockChannel W N x₁ (C₂ ⟨g.2, w₂⟩) y).toReal else 0) ≤
      ∑ gOp ∈ P₁₂.op, if gOp.1 = g.1 then (2 : ℝ) ^ ((N : ℝ) * E₂.rate gOp.2) *
        ∑ x₂' : Fin N → X₂, ∑ y : Fin N → Y,
          (E₂.wordPMF gOp.2 x₂').toReal * (syncCondOutGivenX1PMF W E₂ g.2 x₁ y).toReal *
            if syncJointThreshOne W E₁ E₂ prior g x₁ y <
              syncJointLikelihood W E₁ E₂ prior gOp x₁ x₂' y then 1 else 0 else 0 := fun x₁ ↦ by
    refine (userCodebook_miss_le E₂ ⟨g.2, w₂⟩ (fun g₂' ↦ (g.1, g₂') ∈ P₁₂.op)
      (fun g₂' x₂' y ↦ syncJointThreshOne W E₁ E₂ prior g x₁ y <
        syncJointLikelihood W E₁ E₂ prior (g.1, g₂') x₁ x₂' y)
      (fun x₂ y ↦ (syncBlockChannel W N x₁ x₂ y).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg)).trans_eq ?_
    simp_rw [← toReal_syncCondOutGivenX1PMF_apply]
    exact sum_filter_fst_eq' P₁₂.op g.1 fun p ↦ (2 : ℝ) ^ ((N : ℝ) * E₂.rate p.2) *
      ∑ x₂' : Fin N → X₂, ∑ y : Fin N → Y,
        (E₂.wordPMF p.2 x₂').toReal * (syncCondOutGivenX1PMF W E₂ g.2 x₁ y).toReal *
          if syncJointThreshOne W E₁ E₂ prior g x₁ y <
            syncJointLikelihood W E₁ E₂ prior p x₁ x₂' y then 1 else 0
  refine (Finset.sum_le_sum fun C₁ _ ↦
    mul_le_mul_of_nonneg_left (hin (C₁ ⟨g.1, w₁⟩)) ENNReal.toReal_nonneg).trans_eq ?_
  rw [sum_userCodebook_single_at E₁ ⟨g.1, w₁⟩ fun x₁ ↦
    ∑ gOp ∈ P₁₂.op, if gOp.1 = g.1 then (2 : ℝ) ^ ((N : ℝ) * E₂.rate gOp.2) *
      ∑ x₂', ∑ y, (E₂.wordPMF gOp.2 x₂').toReal * (syncCondOutGivenX1PMF W E₂ g.2 x₁ y).toReal *
        if syncJointThreshOne W E₁ E₂ prior g x₁ y <
          syncJointLikelihood W E₁ E₂ prior gOp x₁ x₂' y then 1 else 0 else 0]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun gOp _ ↦ ?_
  by_cases hg1 : gOp.1 = g.1
  · simp only [hg1, ↓reduceIte, jointMiss1Sum_def, syncJointMissExp_def]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂' _ ↦
      Finset.sum_congr rfl fun y _ ↦ by ring
  · simp [hg1]

/-- Ensemble miss-detection bound for Case `{2}`. -/
theorem miss_expect_two_le [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    [DecidableEq G₁] [DecidableEq G₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂))
    (g : G₁ × G₂) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) :
    (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        ∑ y : Fin N → Y, by
          classical
          exact if ∃ p₁' : MsgCode E₁, (p₁'.1, g.2) ∈ P₁₂.op ∧ p₁' ≠ ⟨g.1, w₁⟩ ∧
              syncJointThreshTwo W E₁ E₂ prior g (C₂ ⟨g.2, w₂⟩) y <
                syncJointLikelihood W E₁ E₂ prior (p₁'.1, g.2) (C₁ p₁') (C₂ ⟨g.2, w₂⟩) y
            then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0) ≤
    ∑ gOp ∈ P₁₂.op, by
      classical
      exact if gOp.2 = g.2 then (2 : ℝ) ^ ((N : ℝ) * E₁.rate gOp.1) *
        jointMiss2Sum W E₁ E₂ prior gOp g else 0 := by
  classical
  have hin : ∀ x₂ : Fin N → X₂,
      (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
        ∑ y : Fin N → Y,
          if ∃ p₁' : MsgCode E₁, (p₁'.1, g.2) ∈ P₁₂.op ∧ p₁' ≠ ⟨g.1, w₁⟩ ∧
              syncJointThreshTwo W E₁ E₂ prior g x₂ y <
                syncJointLikelihood W E₁ E₂ prior (p₁'.1, g.2) (C₁ p₁') x₂ y
          then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) x₂ y).toReal else 0) ≤
      ∑ gOp ∈ P₁₂.op, if gOp.2 = g.2 then (2 : ℝ) ^ ((N : ℝ) * E₁.rate gOp.1) *
        ∑ x₁' : Fin N → X₁, ∑ y : Fin N → Y,
          (E₁.wordPMF gOp.1 x₁').toReal * (syncCondOutGivenX2PMF W E₁ g.1 x₂ y).toReal *
            if syncJointThreshTwo W E₁ E₂ prior g x₂ y <
              syncJointLikelihood W E₁ E₂ prior gOp x₁' x₂ y then 1 else 0 else 0 := fun x₂ ↦ by
    refine (userCodebook_miss_le E₁ ⟨g.1, w₁⟩ (fun g₁' ↦ (g₁', g.2) ∈ P₁₂.op)
      (fun g₁' x₁' y ↦ syncJointThreshTwo W E₁ E₂ prior g x₂ y <
        syncJointLikelihood W E₁ E₂ prior (g₁', g.2) x₁' x₂ y)
      (fun x₁ y ↦ (syncBlockChannel W N x₁ x₂ y).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg)).trans_eq ?_
    simp_rw [← toReal_syncCondOutGivenX2PMF_apply]
    exact sum_filter_snd_eq' P₁₂.op g.2 fun p ↦ (2 : ℝ) ^ ((N : ℝ) * E₁.rate p.1) *
      ∑ x₁' : Fin N → X₁, ∑ y : Fin N → Y,
        (E₁.wordPMF p.1 x₁').toReal * (syncCondOutGivenX2PMF W E₁ g.1 x₂ y).toReal *
          if syncJointThreshTwo W E₁ E₂ prior g x₂ y <
            syncJointLikelihood W E₁ E₂ prior p x₁' x₂ y then 1 else 0
  rw [sum_syncCodebook_comm]
  refine (Finset.sum_le_sum fun C₂ _ ↦
    mul_le_mul_of_nonneg_left (hin (C₂ ⟨g.2, w₂⟩)) ENNReal.toReal_nonneg).trans_eq ?_
  rw [sum_userCodebook_single_at E₂ ⟨g.2, w₂⟩ fun x₂ ↦
    ∑ gOp ∈ P₁₂.op, if gOp.2 = g.2 then (2 : ℝ) ^ ((N : ℝ) * E₁.rate gOp.1) *
      ∑ x₁', ∑ y, (E₁.wordPMF gOp.1 x₁').toReal * (syncCondOutGivenX2PMF W E₁ g.1 x₂ y).toReal *
        if syncJointThreshTwo W E₁ E₂ prior g x₂ y <
          syncJointLikelihood W E₁ E₂ prior gOp x₁' x₂ y then 1 else 0 else 0]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun gOp _ ↦ ?_
  by_cases hg2 : gOp.2 = g.2
  · simp only [hg2, ↓reduceIte, jointMiss2Sum_def, syncJointMissExp_def]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x₁' _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
      Finset.sum_congr rfl fun y _ ↦ by ring
  · simp [hg2]

/-- Ensemble miss-detection bound for Case `{}`. -/
theorem miss_expect_empty_le [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    [DecidableEq G₁] [DecidableEq G₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂))
    (g : G₁ × G₂) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) :
    (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        ∑ y : Fin N → Y, by
          classical
          exact if ∃ p₁' : MsgCode E₁, ∃ p₂' : MsgCode E₂,
              (p₁'.1, p₂'.1) ∈ P₁₂.op ∧ p₁' ≠ ⟨g.1, w₁⟩ ∧ p₂' ≠ ⟨g.2, w₂⟩ ∧
                syncJointThreshEmpty W E₁ E₂ prior g y <
                  syncJointLikelihood W E₁ E₂ prior (p₁'.1, p₂'.1) (C₁ p₁') (C₂ p₂') y
            then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0) ≤
    ∑ gOp ∈ P₁₂.op, (2 : ℝ) ^ ((N : ℝ) * (E₁.rate gOp.1 + E₂.rate gOp.2)) *
      jointMiss0Sum W E₁ E₂ prior gOp g := by
  classical
  let p₁ : MsgCode E₁ := ⟨g.1, w₁⟩; let p₂ : MsgCode E₂ := ⟨g.2, w₂⟩
  let T₁ : Finset (MsgCode E₁) := Finset.univ.erase p₁
  let T₂ : Finset (MsgCode E₂) := Finset.univ.erase p₂
  let S : Finset (MsgCode E₁ × MsgCode E₂) := (T₁ ×ˢ T₂).filter fun q ↦ (q.1.1, q.2.1) ∈ P₁₂.op
  have heqv : ∀ (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) (y : Fin N → Y),
      (∃ p₁' : MsgCode E₁, ∃ p₂' : MsgCode E₂, (p₁'.1, p₂'.1) ∈ P₁₂.op ∧ p₁' ≠ p₁ ∧ p₂' ≠ p₂ ∧
        syncJointThreshEmpty W E₁ E₂ prior g y <
          syncJointLikelihood W E₁ E₂ prior (p₁'.1, p₂'.1) (C₁ p₁') (C₂ p₂') y) ↔
      ∃ q ∈ S, syncJointThreshEmpty W E₁ E₂ prior g y <
        syncJointLikelihood W E₁ E₂ prior (q.1.1, q.2.1) (C₁ q.1) (C₂ q.2) y :=
    fun C₁ C₂ y ↦
      ⟨fun ⟨p₁', p₂', hop, h1, h2, hlt⟩ ↦ ⟨(p₁', p₂'), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩,
            Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩⟩, hop⟩, hlt⟩,
       fun ⟨q, hq, hlt⟩ ↦ let hq' := Finset.mem_filter.mp hq; let hp := Finset.mem_product.mp hq'.1
          ⟨q.1, q.2, hq'.2, (Finset.mem_erase.mp hp.1).1, (Finset.mem_erase.mp hp.2).1, hlt⟩⟩
  have hpt : ∀ (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂),
      (∑ y : Fin N → Y, if ∃ p₁' : MsgCode E₁, ∃ p₂' : MsgCode E₂,
          (p₁'.1, p₂'.1) ∈ P₁₂.op ∧ p₁' ≠ p₁ ∧ p₂' ≠ p₂ ∧
          syncJointThreshEmpty W E₁ E₂ prior g y <
            syncJointLikelihood W E₁ E₂ prior (p₁'.1, p₂'.1) (C₁ p₁') (C₂ p₂') y
        then (syncBlockChannel W N (C₁ p₁) (C₂ p₂) y).toReal else 0) ≤
      ∑ q ∈ S, ∑ y : Fin N → Y, if syncJointThreshEmpty W E₁ E₂ prior g y <
          syncJointLikelihood W E₁ E₂ prior (q.1.1, q.2.1) (C₁ q.1) (C₂ q.2) y
        then (syncBlockChannel W N (C₁ p₁) (C₂ p₂) y).toReal else 0 := fun C₁ C₂ ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [if_congr (heqv C₁ C₂ y) rfl rfl]; exact ite_exists_mem_le_sum S _ ENNReal.toReal_nonneg
  have hsum :
      (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
        ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
          ∑ y : Fin N → Y, if ∃ p₁' : MsgCode E₁, ∃ p₂' : MsgCode E₂,
              (p₁'.1, p₂'.1) ∈ P₁₂.op ∧ p₁' ≠ p₁ ∧ p₂' ≠ p₂ ∧
              syncJointThreshEmpty W E₁ E₂ prior g y <
                syncJointLikelihood W E₁ E₂ prior (p₁'.1, p₂'.1) (C₁ p₁') (C₂ p₂') y
            then (syncBlockChannel W N (C₁ p₁) (C₂ p₂) y).toReal else 0) ≤
      ∑ q ∈ S, ∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
        ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
          ∑ y : Fin N → Y, if syncJointThreshEmpty W E₁ E₂ prior g y <
              syncJointLikelihood W E₁ E₂ prior (q.1.1, q.2.1) (C₁ q.1) (C₂ q.2) y
            then (syncBlockChannel W N (C₁ p₁) (C₂ p₂) y).toReal else 0 := by
    refine (Finset.sum_le_sum fun C₁ _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun C₂ _ ↦
      mul_le_mul_of_nonneg_left (hpt C₁ C₂) ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg).trans_eq ?_
    simp_rw [Finset.mul_sum]; conv_lhs => arg 2; ext C₁; rw [Finset.sum_comm]
    exact Finset.sum_comm
  have heval : ∀ q ∈ S,
      (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
        ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
          ∑ y : Fin N → Y, if syncJointThreshEmpty W E₁ E₂ prior g y <
              syncJointLikelihood W E₁ E₂ prior (q.1.1, q.2.1) (C₁ q.1) (C₂ q.2) y
            then (syncBlockChannel W N (C₁ p₁) (C₂ p₂) y).toReal else 0) =
      jointMiss0Sum W E₁ E₂ prior (q.1.1, q.2.1) g := fun q hq ↦ by
    have hp := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    rw [jointMiss0Sum_def]
    exact sum_syncCodebook_miss_pair W E₁ E₂ (Finset.mem_erase.mp hp.1).1.symm
      (Finset.mem_erase.mp hp.2).1.symm fun x₁ x₂ y ↦
        syncJointThreshEmpty W E₁ E₂ prior g y <
          syncJointLikelihood W E₁ E₂ prior (q.1.1, q.2.1) x₁ x₂ y
  refine (hsum.trans_eq (Finset.sum_congr rfl heval)).trans ?_
  have hS : (∑ q ∈ S, jointMiss0Sum W E₁ E₂ prior (q.1.1, q.2.1) g) =
      ∑ q₁ ∈ T₁, ∑ q₂ ∈ T₂, if (q₁.1, q₂.1) ∈ P₁₂.op then
        jointMiss0Sum W E₁ E₂ prior (q₁.1, q₂.1) g else 0 := by
    simp only [S, Finset.sum_filter, Finset.sum_product]
  rw [hS]
  convert sum_msgCode_pred_empty_le E₁ E₂ P₁₂ T₁ T₂
    (f := fun g₁ g₂ ↦ jointMiss0Sum W E₁ E₂ prior (g₁, g₂) g) fun _ _ ↦ by
    rw [jointMiss0Sum_def, syncJointMissExp_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> positivity

/-- Combined grouped RCU incorrect-decoding expectation term for `g ∈ P₁₂.op`. -/
def inc12Sum [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (g : G₁ × G₂) : ℝ := by
  classical
  exact syncJointChanExp W E₁ E₂ g fun x₁ x₂ y ↦
    min 1 (∑ gTilde ∈ P₁₂.op, if gTilde.1 = g.1 then (2 : ℝ) ^ ((N : ℝ) * E₂.rate gTilde.2) *
        rcuJointProbOne W E₁ E₂ prior g gTilde x₁ x₂ y else 0) +
      min 1 (∑ gTilde ∈ P₁₂.op, if gTilde.2 = g.2 then (2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
        rcuJointProbTwo W E₁ E₂ prior g gTilde x₁ x₂ y else 0) +
      min 1 (∑ gTilde ∈ P₁₂.op, (2 : ℝ) ^ ((N : ℝ) * (E₁.rate gTilde.1 + E₂.rate gTilde.2)) *
        rcuJointProbEmpty W E₁ E₂ prior g gTilde x₁ x₂ y)

lemma inc12Sum_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (g : G₁ × G₂) :
    inc12Sum W E₁ E₂ P₁₂ prior g = by
      classical
      exact syncJointChanExp W E₁ E₂ g fun x₁ x₂ y ↦
        min 1 (∑ gTilde ∈ P₁₂.op, if gTilde.1 = g.1 then (2 : ℝ) ^ ((N : ℝ) * E₂.rate gTilde.2) *
            rcuJointProbOne W E₁ E₂ prior g gTilde x₁ x₂ y else 0) +
          min 1 (∑ gTilde ∈ P₁₂.op, if gTilde.2 = g.2 then (2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
            rcuJointProbTwo W E₁ E₂ prior g gTilde x₁ x₂ y else 0) +
          min 1 (∑ gTilde ∈ P₁₂.op, (2 : ℝ) ^ ((N : ℝ) * (E₁.rate gTilde.1 + E₂.rate gTilde.2)) *
            rcuJointProbEmpty W E₁ E₂ prior g gTilde x₁ x₂ y) := by
  rw [inc12Sum]

/-- Intermediate per-coding-vector bound on `E[P_{e12}(g)]` before weight multiplication and
threshold optimization. -/
def condErr12Bound [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (g : G₁ × G₂) : ℝ := by
  classical
  exact
    (if g ∈ P₁₂.op then
      inc12Sum W E₁ E₂ P₁₂ prior g +
      (∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, if gTilde.1 = g.1 then
        jointColl1Sum W E₁ E₂ prior g gTilde else 0) +
      (∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, if gTilde.2 = g.2 then
        jointColl2Sum W E₁ E₂ prior g gTilde else 0) +
      (∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, jointColl0Sum W E₁ E₂ prior g gTilde)
    else 0) +
    (if g ∈ P₁₂.margin ∪ P₁₂.collision then
      (∑ gOp ∈ P₁₂.op, if gOp.1 = g.1 then
        (2 : ℝ) ^ ((N : ℝ) * E₂.rate gOp.2) * jointMiss1Sum W E₁ E₂ prior gOp g else 0) +
      (∑ gOp ∈ P₁₂.op, if gOp.2 = g.2 then
        (2 : ℝ) ^ ((N : ℝ) * E₁.rate gOp.1) * jointMiss2Sum W E₁ E₂ prior gOp g else 0) +
      (∑ gOp ∈ P₁₂.op,
        (2 : ℝ) ^ ((N : ℝ) * (E₁.rate gOp.1 + E₂.rate gOp.2)) *
          jointMiss0Sum W E₁ E₂ prior gOp g)
    else 0)

lemma condErr12Bound_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (g : G₁ × G₂) :
    condErr12Bound W E₁ E₂ P₁₂ prior g = by
      classical
      exact
        (if g ∈ P₁₂.op then
          inc12Sum W E₁ E₂ P₁₂ prior g +
          (∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, if gTilde.1 = g.1 then
            jointColl1Sum W E₁ E₂ prior g gTilde else 0) +
          (∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, if gTilde.2 = g.2 then
            jointColl2Sum W E₁ E₂ prior g gTilde else 0) +
          (∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, jointColl0Sum W E₁ E₂ prior g gTilde)
        else 0) +
        (if g ∈ P₁₂.margin ∪ P₁₂.collision then
          (∑ gOp ∈ P₁₂.op, if gOp.1 = g.1 then
            (2 : ℝ) ^ ((N : ℝ) * E₂.rate gOp.2) * jointMiss1Sum W E₁ E₂ prior gOp g else 0) +
          (∑ gOp ∈ P₁₂.op, if gOp.2 = g.2 then
            (2 : ℝ) ^ ((N : ℝ) * E₁.rate gOp.1) * jointMiss2Sum W E₁ E₂ prior gOp g else 0) +
          (∑ gOp ∈ P₁₂.op,
            (2 : ℝ) ^ ((N : ℝ) * (E₁.rate gOp.1 + E₂.rate gOp.2)) *
              jointMiss0Sum W E₁ E₂ prior gOp g)
        else 0) := by
  rw [condErr12Bound]

/-- Conditional error expectation bound for `subDecoder12Rule` on margin and collision vectors. -/
theorem pmfExpect_subDecoder12CondErr_nonop_le
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    [DecidableEq G₁] [DecidableEq G₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) {g : G₁ × G₂}
    (hg : g ∈ P₁₂.margin ∨ g ∈ P₁₂.collision)
    (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) :
    (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        ∑ y : Fin N → Y, by
          classical
          exact if regionErrorEvent P₁₂ g (⟨g.1, w₁⟩, ⟨g.2, w₂⟩)
              (subDecoder12Rule W E₁ E₂ P₁₂ prior (C₁, C₂) y) then
              (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0) ≤
    (∑ gOp ∈ P₁₂.op, by classical exact if gOp.1 = g.1 then
        (2 : ℝ) ^ ((N : ℝ) * E₂.rate gOp.2) * jointMiss1Sum W E₁ E₂ prior gOp g else 0) +
    (∑ gOp ∈ P₁₂.op, by classical exact if gOp.2 = g.2 then
        (2 : ℝ) ^ ((N : ℝ) * E₁.rate gOp.1) * jointMiss2Sum W E₁ E₂ prior gOp g else 0) +
    (∑ gOp ∈ P₁₂.op,
      (2 : ℝ) ^ ((N : ℝ) * (E₁.rate gOp.1 + E₂.rate gOp.2)) *
        jointMiss0Sum W E₁ E₂ prior gOp g) := by
  classical
  let M1 := fun (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) (y : Fin N → Y) ↦
    ∃ p₂' : MsgCode E₂, (g.1, p₂'.1) ∈ P₁₂.op ∧ p₂' ≠ ⟨g.2, w₂⟩ ∧
      syncJointThreshOne W E₁ E₂ prior g (C₁ ⟨g.1, w₁⟩) y <
        syncJointLikelihood W E₁ E₂ prior (g.1, p₂'.1) (C₁ ⟨g.1, w₁⟩) (C₂ p₂') y
  let M2 := fun (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) (y : Fin N → Y) ↦
    ∃ p₁' : MsgCode E₁, (p₁'.1, g.2) ∈ P₁₂.op ∧ p₁' ≠ ⟨g.1, w₁⟩ ∧
      syncJointThreshTwo W E₁ E₂ prior g (C₂ ⟨g.2, w₂⟩) y <
        syncJointLikelihood W E₁ E₂ prior (p₁'.1, g.2) (C₁ p₁') (C₂ ⟨g.2, w₂⟩) y
  let M0 := fun (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) (y : Fin N → Y) ↦
    ∃ p₁' : MsgCode E₁, ∃ p₂' : MsgCode E₂,
      (p₁'.1, p₂'.1) ∈ P₁₂.op ∧ p₁' ≠ ⟨g.1, w₁⟩ ∧ p₂' ≠ ⟨g.2, w₂⟩ ∧
        syncJointThreshEmpty W E₁ E₂ prior g y <
          syncJointLikelihood W E₁ E₂ prior (p₁'.1, p₂'.1) (C₁ p₁') (C₂ p₂') y
  have hpt : ∀ C₁ C₂, (∑ y : Fin N → Y, if regionErrorEvent P₁₂ g (⟨g.1, w₁⟩, ⟨g.2, w₂⟩)
      (subDecoder12Rule W E₁ E₂ P₁₂ prior (C₁, C₂) y) then
      (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0) ≤
      (∑ y, if M1 C₁ C₂ y then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal
        else 0) +
      (∑ y, if M2 C₁ C₂ y then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal
        else 0) +
      (∑ y, if M0 C₁ C₂ y then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal
        else 0) := fun C₁ C₂ ↦
    sum_ite_le_add3 Finset.univ (fun _ ↦ ENNReal.toReal_nonneg) fun y herr ↦
      regionErrorEvent_subDecoder12_of_mem_nonop W E₁ E₂ P₁₂ prior (C₁, C₂) y hg w₁ w₂ herr
  refine (Finset.sum_le_sum fun C₁ _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun C₂ _ ↦
    mul_le_mul_of_nonneg_left (hpt C₁ C₂) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans ?_
  rw [sum_syncCodebook_add3 E₁ E₂
    (fun C₁ C₂ ↦ ∑ y, if M1 C₁ C₂ y then
      (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0)
    (fun C₁ C₂ ↦ ∑ y, if M2 C₁ C₂ y then
      (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0)
    (fun C₁ C₂ ↦ ∑ y, if M0 C₁ C₂ y then
      (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0)]
  exact add_le_add (add_le_add (miss_expect_one_le W E₁ E₂ P₁₂ prior g w₁ w₂)
    (miss_expect_two_le W E₁ E₂ P₁₂ prior g w₁ w₂))
    (miss_expect_empty_le W E₁ E₂ P₁₂ prior g w₁ w₂)

private lemma pmfExpect_subDecoder12CondErr_op_le
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    [DecidableEq G₁] [DecidableEq G₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) {g : G₁ × G₂}
    (hop : g ∈ P₁₂.op) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) :
    (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        ∑ y : Fin N → Y, by
          classical
          exact if regionErrorEvent P₁₂ g (⟨g.1, w₁⟩, ⟨g.2, w₂⟩)
              (subDecoder12Rule W E₁ E₂ P₁₂ prior (C₁, C₂) y) then
            (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0) ≤
      inc12Sum W E₁ E₂ P₁₂ prior g +
      (∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, if gTilde.1 = g.1 then
        jointColl1Sum W E₁ E₂ prior g gTilde else 0) +
      (∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, if gTilde.2 = g.2 then
        jointColl2Sum W E₁ E₂ prior g gTilde else 0) +
      (∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, jointColl0Sum W E₁ E₂ prior g gTilde) := by
  classical
  let E1 := fun (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) (y : Fin N → Y) ↦
    ∃ p₂' : MsgCode E₂, (g.1, p₂'.1) ∈ P₁₂.op ∧ p₂' ≠ ⟨g.2, w₂⟩ ∧
      syncJointLikelihood W E₁ E₂ prior g (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y ≤
        syncJointLikelihood W E₁ E₂ prior (g.1, p₂'.1) (C₁ ⟨g.1, w₁⟩) (C₂ p₂') y
  let E2 := fun (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) (y : Fin N → Y) ↦
    ∃ p₁' : MsgCode E₁, (p₁'.1, g.2) ∈ P₁₂.op ∧ p₁' ≠ ⟨g.1, w₁⟩ ∧
      syncJointLikelihood W E₁ E₂ prior g (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y ≤
        syncJointLikelihood W E₁ E₂ prior (p₁'.1, g.2) (C₁ p₁') (C₂ ⟨g.2, w₂⟩) y
  let E0 := fun (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) (y : Fin N → Y) ↦
    ∃ p₁' : MsgCode E₁, ∃ p₂' : MsgCode E₂,
      (p₁'.1, p₂'.1) ∈ P₁₂.op ∧ p₁' ≠ ⟨g.1, w₁⟩ ∧ p₂' ≠ ⟨g.2, w₂⟩ ∧
        syncJointLikelihood W E₁ E₂ prior g (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y ≤
          syncJointLikelihood W E₁ E₂ prior (p₁'.1, p₂'.1) (C₁ p₁') (C₂ p₂') y
  let K1 := fun (gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) ↦
    gTilde.1 = g.1 ∧ syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
      syncJointThreshOne W E₁ E₂ prior gTilde x₁ y
  let K2 := fun (gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) ↦
    gTilde.2 = g.2 ∧ syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
      syncJointThreshTwo W E₁ E₂ prior gTilde x₂ y
  let K0 := fun (gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) ↦
    syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
      syncJointThreshEmpty W E₁ E₂ prior gTilde y
  let s1 := fun (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) ↦ ∑ y, if E1 C₁ C₂ y then
    (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0
  let s2 := fun (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) ↦ ∑ y, if E2 C₁ C₂ y then
    (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0
  let s0 := fun (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) ↦ ∑ y, if E0 C₁ C₂ y then
    (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0
  let k1 := fun (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) ↦
    ∑ y, if ∃ gt ∈ P₁₂.margin ∪ P₁₂.collision, K1 gt (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y
    then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0
  let k2 := fun (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) ↦
    ∑ y, if ∃ gt ∈ P₁₂.margin ∪ P₁₂.collision, K2 gt (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y
    then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0
  let k0 := fun (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) ↦
    ∑ y, if ∃ gt ∈ P₁₂.margin ∪ P₁₂.collision, K0 gt (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y
    then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0
  have hpt : ∀ C₁ C₂, (∑ y : Fin N → Y, if regionErrorEvent P₁₂ g (⟨g.1, w₁⟩, ⟨g.2, w₂⟩)
        (subDecoder12Rule W E₁ E₂ P₁₂ prior (C₁, C₂) y) then
        (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0) ≤
      s1 C₁ C₂ + s2 C₁ C₂ + s0 C₁ C₂ + k1 C₁ C₂ + k2 C₁ C₂ + k0 C₁ C₂ := fun C₁ C₂ ↦
    sum_ite_le_add6 Finset.univ (fun _ ↦ ENNReal.toReal_nonneg) fun y herr ↦ by
      rcases regionErrorEvent_subDecoder12_of_mem_op W E₁ E₂ P₁₂ prior (C₁, C₂) y hop w₁ w₂
          herr with h | h | h | ⟨gt, hgt, h1, h2⟩ | ⟨gt, hgt, h1, h2⟩ | ⟨gt, hgt, h1⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨gt, Finset.mem_union.mpr hgt, h1, h2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨gt, Finset.mem_union.mpr hgt, h1, h2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨gt, Finset.mem_union.mpr hgt, h1⟩))))
  refine (Finset.sum_le_sum fun C₁ _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun C₂ _ ↦
    mul_le_mul_of_nonneg_left (hpt C₁ C₂) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans ?_
  rw [sum_syncCodebook_add6 E₁ E₂ s1 s2 s0 k1 k2 k0]
  have hinc :
      (∑ C₁, (E₁.userCodebookPMF C₁).toReal * ∑ C₂, (E₂.userCodebookPMF C₂).toReal * s1 C₁ C₂) +
      (∑ C₁, (E₁.userCodebookPMF C₁).toReal * ∑ C₂, (E₂.userCodebookPMF C₂).toReal * s2 C₁ C₂) +
      (∑ C₁, (E₁.userCodebookPMF C₁).toReal *
        ∑ C₂, (E₂.userCodebookPMF C₂).toReal * s0 C₁ C₂) ≤
      inc12Sum W E₁ E₂ P₁₂ prior g := by
    refine (add_le_add (add_le_add (rcu_expect_one_le W E₁ E₂ P₁₂ prior g w₁ w₂)
      (rcu_expect_two_le W E₁ E₂ P₁₂ prior g w₁ w₂))
      (rcu_expect_empty_le W E₁ E₂ P₁₂ prior g w₁ w₂)).trans_eq ?_
    have hdist : ∀ a b c d : ℝ, a * (b + c + d) = a * b + a * c + a * d := fun _ _ _ _ ↦ by ring
    simp_rw [inc12Sum_def, syncJointChanExp_def, hdist, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
          Finset.sum_congr rfl fun y _ ↦ congrArg _ (congrArg (min 1)
            (Finset.sum_congr rfl fun gT _ ↦ by convert rfl))
      · refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
          Finset.sum_congr rfl fun y _ ↦ congrArg _ (congrArg (min 1)
            (Finset.sum_congr rfl fun gT _ ↦ by convert rfl))
  have hc1 : (∑ C₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂, (E₂.userCodebookPMF C₂).toReal * k1 C₁ C₂) ≤
      ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, if gTilde.1 = g.1 then
        jointColl1Sum W E₁ E₂ prior g gTilde else 0 := by
    dsimp only [k1]
    refine (coll_expect_le_dec W E₁ E₂ g w₁ w₂ (P₁₂.margin ∪ P₁₂.collision) K1 _).trans_eq ?_
    refine Finset.sum_congr rfl fun gTilde _ ↦ ?_
    by_cases hg1 : gTilde.1 = g.1
    · simp only [hg1, ↓reduceIte, jointColl1Sum_def, syncJointChanExp_def]
      refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
        Finset.sum_congr rfl fun y _ ↦ congrArg _ ?_
      dsimp only [K1]; simp only [hg1, true_and]
    · simp only [hg1, ↓reduceIte, syncJointChanExp_def]
      refine Finset.sum_eq_zero fun x₁ _ ↦ Finset.sum_eq_zero fun x₂ _ ↦
        Finset.sum_eq_zero fun y _ ↦ ?_
      dsimp only [K1]
      simp only [hg1, false_and, ↓reduceIte, mul_zero]
  have hc2 : (∑ C₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂, (E₂.userCodebookPMF C₂).toReal * k2 C₁ C₂) ≤
      ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, if gTilde.2 = g.2 then
        jointColl2Sum W E₁ E₂ prior g gTilde else 0 := by
    dsimp only [k2]
    refine (coll_expect_le_dec W E₁ E₂ g w₁ w₂ (P₁₂.margin ∪ P₁₂.collision) K2 _).trans_eq ?_
    refine Finset.sum_congr rfl fun gTilde _ ↦ ?_
    by_cases hg2 : gTilde.2 = g.2
    · simp only [hg2, ↓reduceIte, jointColl2Sum_def, syncJointChanExp_def]
      refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
        Finset.sum_congr rfl fun y _ ↦ congrArg _ ?_
      dsimp only [K2]; simp only [hg2, true_and]
    · simp only [hg2, ↓reduceIte, syncJointChanExp_def]
      refine Finset.sum_eq_zero fun x₁ _ ↦ Finset.sum_eq_zero fun x₂ _ ↦
        Finset.sum_eq_zero fun y _ ↦ ?_
      dsimp only [K2]
      simp only [hg2, false_and, ↓reduceIte, mul_zero]
  have hc0 : (∑ C₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂, (E₂.userCodebookPMF C₂).toReal * k0 C₁ C₂) ≤
      ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, jointColl0Sum W E₁ E₂ prior g gTilde := by
    dsimp only [k0]
    refine (coll_expect_le_dec W E₁ E₂ g w₁ w₂ (P₁₂.margin ∪ P₁₂.collision) K0 _).trans_eq ?_
    refine Finset.sum_congr rfl fun gTilde _ ↦ ?_
    rw [jointColl0Sum_def]
  linarith

/-- Ensemble expectation of conditional error probability `P_{e12}(g)` under `subDecoder12Rule` is
at most `condErr12Bound`. -/
theorem pmfExpect_subDecoder12CondErr_le
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (g : G₁ × G₂)
    (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) :
    pmfExpect (syncCodebookPMF E₁ E₂)
        (fun C ↦ subDecoder12CondErr W E₁ E₂ P₁₂ C (subDecoder12Rule W E₁ E₂ P₁₂ prior C) g w₁ w₂) ≤
      condErr12Bound W E₁ E₂ P₁₂ prior g := by
  classical
  let _ : DecidableEq G₁ := Classical.decEq G₁
  let _ : DecidableEq G₂ := Classical.decEq G₂
  rw [pmfExpect_syncCodebook_eq, condErr12Bound_def]
  simp_rw [subDecoder12CondErr_def, regionCondErr_def]
  rcases P₁₂.mem_trichotomy g with hop | hmar | hcol
  · have hnonop : g ∉ P₁₂.margin ∪ P₁₂.collision := by
      simp [P₁₂.notMem_margin_of_mem_op hop, P₁₂.notMem_collision_of_mem_op hop]
    simp only [hop, hnonop, ↓reduceIte, add_zero]
    exact pmfExpect_subDecoder12CondErr_op_le W E₁ E₂ P₁₂ prior hop w₁ w₂
  · have hnonop : g ∈ P₁₂.margin ∪ P₁₂.collision := Finset.mem_union_left _ hmar
    simp only [P₁₂.notMem_op_of_mem_margin hmar, hnonop, ↓reduceIte, zero_add]
    exact pmfExpect_subDecoder12CondErr_nonop_le W E₁ E₂ P₁₂ prior (Or.inl hmar) w₁ w₂
  · have hnonop : g ∈ P₁₂.margin ∪ P₁₂.collision := Finset.mem_union_right _ hcol
    simp only [P₁₂.notMem_op_of_mem_collision hcol, hnonop, ↓reduceIte, zero_add]
    exact pmfExpect_subDecoder12CondErr_nonop_le W E₁ E₂ P₁₂ prior (Or.inr hcol) w₁ w₂

end JointCondBound
end Papers.arxiv_2511_17718

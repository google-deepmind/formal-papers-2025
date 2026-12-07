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

public import Papers.arxiv_2511_17718.Defs

import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Receiver Decision Synthesis (Theorem 3) and Temporary User ID Collision Bound

Formalizes Section II-C (`\label{UltimateOutput}`, Theorem 3 `\label{THM}`) and Section IV
(temporary user identification collision probability bound, Eq. (28)) of Mirhosseini and Luo
(`arXiv:2511.17718v2`):

- Four-case receiver synthesis rule `combineSubDecoders` combining joint sub-decoder `D_{12}` and
  single-user sub-decoder `D_1`.
- Pointwise conditional error subadditivity `P_e(g) ≤ P_{e1}(g) + P_{e12}(g)`, fixed-partition
  subadditivity `GEP ≤ GEP_1 + GEP_{12}`, and Theorem 3 (`\label{THM}`, `syncGEP_le_sup_opSplit`
  and `syncAvgGEP_le_sup_opSplit`).
- Section IV temporary user ID collision probability `tempIDCollisionProb` (`P_{IDC}`) and the
  birthday-type bound `P_{IDC} ≤ K.choose 2 / |ID|` (`tempIDCollisionProb_le`), together with
  exact attainment `P_{IDC} = 1 / |ID|` for `K = 2` (`tempIDCollisionProb_two`).

## Main declarations

- `Papers.arxiv_2511_17718.combineSubDecoders`,
  `Papers.arxiv_2511_17718.regionErrorEvent_combineSubDecoders_imp`,
  `Papers.arxiv_2511_17718.syncReceiverCondErr_combine_le`,
  `Papers.arxiv_2511_17718.syncGEP_combine_le_add`,
  `Papers.arxiv_2511_17718.syncAvgGEP_combine_le_add`,
  `Papers.arxiv_2511_17718.opSplitGEPSumSet`,
  `Papers.arxiv_2511_17718.syncGEP_le_sup_opSplit`,
  `Papers.arxiv_2511_17718.opSplitAvgGEPSumSet`,
  `Papers.arxiv_2511_17718.syncAvgGEP_le_sup_opSplit`.
- `Papers.arxiv_2511_17718.tempIDAssignPMF`,
  `Papers.arxiv_2511_17718.tempIDCollisionProb`,
  `Papers.arxiv_2511_17718.tempIDCollisionProb_le`,
  `Papers.arxiv_2511_17718.tempIDCollisionProb_two`.

## Source correspondence

In `ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`):
- Section II-C (`\label{UltimateOutput}`, lines 198–209, Theorem 3 `\label{THM}`):
  `combineSubDecoders`, `syncReceiverCondErr_combine_le`, `syncGEP_combine_le_add`,
  `syncGEP_le_sup_opSplit`, `syncAvgGEP_le_sup_opSplit`.
- Section IV (lines 303–311, Eq. (28)): `tempIDAssignPMF`, `tempIDCollisionProb`,
  `tempIDCollisionProb_le`, `tempIDCollisionProb_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

/-! ### Ultimate receiver output and Theorem 3 -/

/-- Four-case receiver synthesis rule combining joint sub-decoder `D_{12}` and single-user
sub-decoder `D_1` (`\label{UltimateOutput}`, Section II-C):
1. if both output message-code pairs and agree on user 1, output that user-1 pair;
2. if both output message-code pairs that disagree on user 1, report `.collision`;
3. if exactly one outputs a message-code pair and the other reports `.collision`, adopt the
   non-collision user-1 pair;
4. if both report `.collision`, report `.collision`. -/
def combineSubDecoders {M₁ M₂ : Type*}
    (d₁₂ : DecoderDecision (M₁ × M₂)) (d₁ : DecoderDecision M₁) : DecoderDecision M₁ := by
  classical
  exact match d₁₂, d₁ with
    | .decoded (m₁, _), .decoded m₁' => if m₁ = m₁' then .decoded m₁ else .collision
    | .decoded (m₁, _), .collision => .decoded m₁
    | .collision, .decoded m₁' => .decoded m₁'
    | .collision, .collision => .collision

@[simp] theorem combineSubDecoders_decoded_same {M₁ M₂ : Type*} (m₁ : M₁) (m₂ : M₂) :
    combineSubDecoders (.decoded (m₁, m₂)) (.decoded m₁) = .decoded m₁ := by
  classical simp [combineSubDecoders]

theorem combineSubDecoders_decoded_ne {M₁ M₂ : Type*} {m₁ m₁' : M₁} (hne : m₁ ≠ m₁') (m₂ : M₂) :
    combineSubDecoders (.decoded (m₁, m₂)) (.decoded m₁') = .collision := by
  classical simp [combineSubDecoders, hne]

@[simp] theorem combineSubDecoders_decoded_collision {M₁ M₂ : Type*} (m₁ : M₁) (m₂ : M₂) :
    combineSubDecoders (.decoded (m₁, m₂)) .collision = .decoded m₁ := by
  classical simp [combineSubDecoders]

@[simp] theorem combineSubDecoders_collision_decoded {M₁ M₂ : Type*} (m₁ : M₁) :
    combineSubDecoders (.collision : DecoderDecision (M₁ × M₂)) (.decoded m₁) = .decoded m₁ := by
  classical simp [combineSubDecoders]

@[simp] theorem combineSubDecoders_collision_collision {M₁ M₂ : Type*} :
    combineSubDecoders (.collision : DecoderDecision (M₁ × M₂)) .collision = .collision := by
  classical simp [combineSubDecoders]

/-- Sample-by-sample error inclusion: whenever `combineSubDecoders d₁₂ d₁` errs under `P` for an
operation-region split `P.IsOpSplit R₁ R₁₂`, at least one of `d₁₂` or `d₁` errs under its induced
sub-decoder partition. -/
theorem regionErrorEvent_combineSubDecoders_imp {α M₁ M₂ : Type*} (P : RegionPartition α)
    {R₁ R₁₂ : Finset α} (hSplit : P.IsOpSplit R₁ R₁₂) {g : α} {m₁ : M₁} {m₂ : M₂}
    {d₁₂ : DecoderDecision (M₁ × M₂)} {d₁ : DecoderDecision M₁} :
    regionErrorEvent P g m₁ (combineSubDecoders d₁₂ d₁) →
      regionErrorEvent (P.subPartition12 R₁₂ hSplit.subset_op_right) g (m₁, m₂) d₁₂ ∨
        regionErrorEvent (P.subPartition1 hSplit) g m₁ d₁ := by
  intro herr
  by_contra! hok
  obtain ⟨hok12, hok1⟩ := hok
  rcases P.mem_trichotomy g with hop | hmar | hcol
  · rw [regionErrorEvent_of_mem_op P hop] at herr
    rcases (hSplit.mem_op_iff g).mp hop with hg1 | hg12
    · have hmar12 : g ∈ (P.subPartition12 R₁₂ hSplit.subset_op_right).margin := by
        rw [P.mem_subPartition12_margin_iff]
        exact Or.inr ⟨hop, Finset.disjoint_left.mp hSplit.disjoint hg1⟩
      rw [regionErrorEvent_of_mem_margin _ hmar12] at hok12
      rw [regionErrorEvent_of_mem_op (P.subPartition1 hSplit) (by simpa using hg1)] at hok1
      push Not at hok12 hok1
      by_cases hc12 : d₁₂ = .collision
      · simp [hc12, hok1] at herr
      · simp [hok12 hc12, hok1] at herr
    · have hmar1 : g ∈ (P.subPartition1 hSplit).margin := by
        rw [P.mem_subPartition1_margin_iff]; exact Or.inr hg12
      rw [regionErrorEvent_of_mem_op (P.subPartition12 R₁₂ hSplit.subset_op_right)
        (by simpa using hg12)] at hok12
      rw [regionErrorEvent_of_mem_margin _ hmar1] at hok1
      push Not at hok12 hok1
      by_cases hc1 : d₁ = .collision
      · simp [hok12, hc1] at herr
      · simp [hok12, hok1 hc1] at herr
  · have hmar12 : g ∈ (P.subPartition12 R₁₂ hSplit.subset_op_right).margin := by
      rw [P.mem_subPartition12_margin_iff]; exact Or.inl hmar
    have hmar1 : g ∈ (P.subPartition1 hSplit).margin := by
      rw [P.mem_subPartition1_margin_iff]; exact Or.inl hmar
    rw [regionErrorEvent_of_mem_margin P hmar] at herr
    rw [regionErrorEvent_of_mem_margin _ hmar12] at hok12
    rw [regionErrorEvent_of_mem_margin _ hmar1] at hok1
    push Not at hok12 hok1
    by_cases hc12 : d₁₂ = .collision <;> by_cases hc1 : d₁ = .collision
    · simp [hc12, hc1] at herr
    · simp [hc12, hok1 hc1] at herr
    · simp [hok12 hc12, hc1] at herr
    · simp [hok12 hc12, hok1 hc1] at herr
  · rw [regionErrorEvent_of_mem_collision P hcol] at herr
    have hcol12 : g ∈ (P.subPartition12 R₁₂ hSplit.subset_op_right).collision := by
      simpa using hcol
    have hcol1 : g ∈ (P.subPartition1 hSplit).collision := by
      simpa using hcol
    rw [regionErrorEvent_of_mem_collision _ hcol12] at hok12
    rw [regionErrorEvent_of_mem_collision _ hcol1] at hok1
    push Not at hok12 hok1
    simp [hok12, hok1] at herr

section CondErrCombine
variable {X₁ G₁ X₂ G₂ Y : Type*} [Fintype Y] {N : ℕ}

/-- Pointwise conditional error subadditivity `P_e(g) ≤ P_{e1}(g) + P_{e12}(g)` for the synthesized
receiver under any split `(R_1, R_{12})` of `P.op`. -/
theorem syncReceiverCondErr_combine_le (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P : RegionPartition (G₁ × G₂)) {R₁ R₁₂ : Finset (G₁ × G₂)} (hSplit : P.IsOpSplit R₁ R₁₂)
    (C : SyncCodebook E₁ E₂)
    (dec₁₂ : (Fin N → Y) → DecoderDecision (MsgCode E₁ × MsgCode E₂))
    (dec₁ : (Fin N → Y) → DecoderDecision (MsgCode E₁))
    (g : G₁ × G₂) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) :
    syncReceiverCondErr W E₁ E₂ P C (fun y ↦ combineSubDecoders (dec₁₂ y) (dec₁ y)) g w₁ w₂ ≤
      subDecoder1CondErr W E₁ E₂ (P.subPartition1 hSplit) C dec₁ g w₁ w₂ +
        subDecoder12CondErr W E₁ E₂
          (P.subPartition12 R₁₂ hSplit.subset_op_right) C dec₁₂ g w₁ w₂ := by
  classical
  simp only [syncReceiverCondErr_def, subDecoder1CondErr_def, subDecoder12CondErr_def,
    regionCondErr_def]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hμ : 0 ≤ (syncBlockChannel W N (C.1 ⟨g.1, w₁⟩) (C.2 ⟨g.2, w₂⟩) y).toReal :=
    ENNReal.toReal_nonneg
  by_cases herr : regionErrorEvent P g ⟨g.1, w₁⟩ (combineSubDecoders (dec₁₂ y) (dec₁ y))
  · rcases regionErrorEvent_combineSubDecoders_imp P hSplit (m₂ := ⟨g.2, w₂⟩) herr with h12 | h1
    · simp only [herr, h12, ↓reduceIte]
      by_cases h1' : regionErrorEvent (P.subPartition1 hSplit) g ⟨g.1, w₁⟩ (dec₁ y) <;>
        simp [h1', hμ]
    · simp only [herr, h1, ↓reduceIte]
      by_cases h12' : regionErrorEvent
          (P.subPartition12 R₁₂ hSplit.subset_op_right)
          g (⟨g.1, w₁⟩, ⟨g.2, w₂⟩) (dec₁₂ y) <;>
        simp [h12', hμ]
  · simp only [herr, ↓reduceIte]
    exact add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)

end CondErrCombine

section Theorem3
variable {X₁ G₁ X₂ G₂ Y : Type*} [Fintype G₁] [Fintype G₂] [Fintype Y] {N : ℕ}

/-- Fixed-partition generalized error performance bound `GEP ≤ GEP_1 + GEP_{12}` for the
synthesized receiver. -/
theorem syncGEP_combine_le_add (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P : RegionPartition (G₁ × G₂)) {R₁ R₁₂ : Finset (G₁ × G₂)} (hSplit : P.IsOpSplit R₁ R₁₂)
    (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec₁₂ : (Fin N → Y) → DecoderDecision (MsgCode E₁ × MsgCode E₂))
    (dec₁ : (Fin N → Y) → DecoderDecision (MsgCode E₁))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    syncGEP W E₁ E₂ P prior C (fun y ↦ combineSubDecoders (dec₁₂ y) (dec₁ y)) w₁ w₂ ≤
      syncGEP1 W E₁ E₂ (P.subPartition1 hSplit) prior C dec₁ w₁ w₂ +
        syncGEP12 W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right)
          prior C dec₁₂ w₁ w₂ := by
  simp only [syncGEP_def, syncGEP1_def, syncGEP12_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right
    (syncReceiverCondErr_combine_le W E₁ E₂ P hSplit C dec₁₂ dec₁ g (w₁ g.1) (w₂ g.2))
    ENNReal.toReal_nonneg

/-- Fixed-partition message-averaged generalized error performance bound `GEP ≤ GEP_1 + GEP_{12}`.
-/
theorem syncAvgGEP_combine_le_add (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P : RegionPartition (G₁ × G₂)) {R₁ R₁₂ : Finset (G₁ × G₂)} (hSplit : P.IsOpSplit R₁ R₁₂)
    (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec₁₂ : (Fin N → Y) → DecoderDecision (MsgCode E₁ × MsgCode E₂))
    (dec₁ : (Fin N → Y) → DecoderDecision (MsgCode E₁)) :
    syncAvgGEP W E₁ E₂ P prior C (fun y ↦ combineSubDecoders (dec₁₂ y) (dec₁ y)) ≤
      syncAvgGEP1 W E₁ E₂ (P.subPartition1 hSplit) prior C dec₁ +
        syncAvgGEP12 W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right)
          prior C dec₁₂ := by
  simp only [syncAvgGEP_def, syncAvgGEP1_def, syncAvgGEP12_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  rw [← add_mul, ← add_div]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ ?_) ENNReal.toReal_nonneg
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun w₂ _ ↦
      syncReceiverCondErr_combine_le W E₁ E₂ P hSplit C dec₁₂ dec₁ g w₁ w₂
  · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Set of sums `GEP_1 + GEP_{12}` over all disjoint partitions `(R_1, R_{12})` of `P.op` (for a
family of sub-decoders indexed by the partition). -/
def opSplitGEPSumSet (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec₁₂ : ∀ R₁ R₁₂ : Finset (G₁ × G₂), P.IsOpSplit R₁ R₁₂ →
      (Fin N → Y) → DecoderDecision (MsgCode E₁ × MsgCode E₂))
    (dec₁ : ∀ R₁ R₁₂ : Finset (G₁ × G₂), P.IsOpSplit R₁ R₁₂ →
      (Fin N → Y) → DecoderDecision (MsgCode E₁))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) : Set ℝ :=
  {v : ℝ | ∃ (R₁ R₁₂ : Finset (G₁ × G₂)) (hSplit : P.IsOpSplit R₁ R₁₂),
    v = syncGEP1 W E₁ E₂ (P.subPartition1 hSplit) prior C (dec₁ R₁ R₁₂ hSplit) w₁ w₂ +
      syncGEP12 W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right)
        prior C (dec₁₂ R₁ R₁₂ hSplit) w₁ w₂}

theorem opSplitGEPSumSet_nonempty (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec₁₂ : ∀ R₁ R₁₂ : Finset (G₁ × G₂), P.IsOpSplit R₁ R₁₂ →
      (Fin N → Y) → DecoderDecision (MsgCode E₁ × MsgCode E₂))
    (dec₁ : ∀ R₁ R₁₂ : Finset (G₁ × G₂), P.IsOpSplit R₁ R₁₂ →
      (Fin N → Y) → DecoderDecision (MsgCode E₁))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    (opSplitGEPSumSet W E₁ E₂ P prior C dec₁₂ dec₁ w₁ w₂).Nonempty :=
  ⟨_, ∅, P.op, P.isOpSplit_empty_left, rfl⟩

theorem bddAbove_opSplitGEPSumSet (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec₁₂ : ∀ R₁ R₁₂ : Finset (G₁ × G₂), P.IsOpSplit R₁ R₁₂ →
      (Fin N → Y) → DecoderDecision (MsgCode E₁ × MsgCode E₂))
    (dec₁ : ∀ R₁ R₁₂ : Finset (G₁ × G₂), P.IsOpSplit R₁ R₁₂ →
      (Fin N → Y) → DecoderDecision (MsgCode E₁))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    BddAbove (opSplitGEPSumSet W E₁ E₂ P prior C dec₁₂ dec₁ w₁ w₂) := by
  refine ⟨2, ?_⟩
  rintro v ⟨R₁, R₁₂, hSplit, rfl⟩
  have h1 : syncGEP1 W E₁ E₂ (P.subPartition1 hSplit) prior C (dec₁ R₁ R₁₂ hSplit) w₁ w₂ ≤ 1 := by
    rw [syncGEP1_def]
    calc
      _ ≤ ∑ g : G₁ × G₂, 1 * (prior g).toReal :=
          Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right
            (by rw [subDecoder1CondErr_def]; exact regionCondErr_le_one _ _ _ _ _)
            ENNReal.toReal_nonneg
      _ = 1 := by simp [PMF.sum_toReal_eq_one]
  have h12 : syncGEP12 W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right)
      prior C (dec₁₂ R₁ R₁₂ hSplit) w₁ w₂ ≤ 1 := by
    rw [syncGEP12_def]
    calc
      _ ≤ ∑ g : G₁ × G₂, 1 * (prior g).toReal :=
          Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right
            (by rw [subDecoder12CondErr_def]; exact regionCondErr_le_one _ _ _ _ _)
            ENNReal.toReal_nonneg
      _ = 1 := by simp [PMF.sum_toReal_eq_one]
  linarith

/-- Theorem 3 (`\label{THM}`, Eq. (20)): for any partition `(R_1, R_{12})` of `R` (`P.op`), the
synthesized receiver's generalized error performance is bounded by the maximum of `GEP_1 + GEP_{12}`
across all disjoint partitions `R_1 ∪ R_{12} = R`, `R_1 ∩ R_{12} = ∅`. -/
theorem syncGEP_le_sup_opSplit (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P : RegionPartition (G₁ × G₂)) {R₁ R₁₂ : Finset (G₁ × G₂)} (hSplit : P.IsOpSplit R₁ R₁₂)
    (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec₁₂ : ∀ R₁' R₁₂' : Finset (G₁ × G₂), P.IsOpSplit R₁' R₁₂' →
      (Fin N → Y) → DecoderDecision (MsgCode E₁ × MsgCode E₂))
    (dec₁ : ∀ R₁' R₁₂' : Finset (G₁ × G₂), P.IsOpSplit R₁' R₁₂' →
      (Fin N → Y) → DecoderDecision (MsgCode E₁))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    syncGEP W E₁ E₂ P prior C
        (fun y ↦ combineSubDecoders (dec₁₂ R₁ R₁₂ hSplit y) (dec₁ R₁ R₁₂ hSplit y)) w₁ w₂ ≤
      sSup (opSplitGEPSumSet W E₁ E₂ P prior C dec₁₂ dec₁ w₁ w₂) := by
  refine le_trans (syncGEP_combine_le_add W E₁ E₂ P hSplit prior C
      (dec₁₂ R₁ R₁₂ hSplit) (dec₁ R₁ R₁₂ hSplit) w₁ w₂) ?_
  exact le_csSup (bddAbove_opSplitGEPSumSet W E₁ E₂ P prior C dec₁₂ dec₁ w₁ w₂)
    ⟨R₁, R₁₂, hSplit, rfl⟩

/-- Set of message-averaged sums `GEP_1 + GEP_{12}` across all disjoint partitions `(R_1, R_{12})`
of `P.op`. -/
def opSplitAvgGEPSumSet (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec₁₂ : ∀ R₁ R₁₂ : Finset (G₁ × G₂), P.IsOpSplit R₁ R₁₂ →
      (Fin N → Y) → DecoderDecision (MsgCode E₁ × MsgCode E₂))
    (dec₁ : ∀ R₁ R₁₂ : Finset (G₁ × G₂), P.IsOpSplit R₁ R₁₂ →
      (Fin N → Y) → DecoderDecision (MsgCode E₁)) : Set ℝ :=
  {v : ℝ | ∃ (R₁ R₁₂ : Finset (G₁ × G₂)) (hSplit : P.IsOpSplit R₁ R₁₂),
    v = syncAvgGEP1 W E₁ E₂ (P.subPartition1 hSplit) prior C (dec₁ R₁ R₁₂ hSplit) +
      syncAvgGEP12 W E₁ E₂ (P.subPartition12 R₁₂ hSplit.subset_op_right)
        prior C (dec₁₂ R₁ R₁₂ hSplit)}

/-- Message-averaged Theorem 3 (`\label{THM}`, Eq. (20)): `syncAvgGEP ≤ sup (GEP_1 + GEP_{12})`
over all disjoint partitions `R_1 ∪ R_{12} = R`, `R_1 ∩ R_{12} = ∅`. -/
theorem syncAvgGEP_le_sup_opSplit (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P : RegionPartition (G₁ × G₂)) {R₁ R₁₂ : Finset (G₁ × G₂)} (hSplit : P.IsOpSplit R₁ R₁₂)
    (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec₁₂ : ∀ R₁' R₁₂' : Finset (G₁ × G₂), P.IsOpSplit R₁' R₁₂' →
      (Fin N → Y) → DecoderDecision (MsgCode E₁ × MsgCode E₂))
    (dec₁ : ∀ R₁' R₁₂' : Finset (G₁ × G₂), P.IsOpSplit R₁' R₁₂' →
      (Fin N → Y) → DecoderDecision (MsgCode E₁)) :
    syncAvgGEP W E₁ E₂ P prior C
        (fun y ↦ combineSubDecoders (dec₁₂ R₁ R₁₂ hSplit y) (dec₁ R₁ R₁₂ hSplit y)) ≤
      sSup (opSplitAvgGEPSumSet W E₁ E₂ P prior C dec₁₂ dec₁) := by
  have hbdd : BddAbove (opSplitAvgGEPSumSet W E₁ E₂ P prior C dec₁₂ dec₁) := by
    refine ⟨2, ?_⟩
    rintro v ⟨R₁', R₁₂', hSplit', rfl⟩
    have hle1 : syncAvgGEP1 W E₁ E₂ (P.subPartition1 hSplit') prior C
        (dec₁ R₁' R₁₂' hSplit') ≤ 1 := by
      rw [syncAvgGEP1_def]
      calc
        _ ≤ ∑ g : G₁ × G₂, 1 * (prior g).toReal := by
            refine Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
            have hpos : (0 : ℝ) < (E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ) :=
              mul_pos (Nat.cast_pos.mpr (E₁.msgCount_pos g.1))
                (Nat.cast_pos.mpr (E₂.msgCount_pos g.2))
            rw [div_le_one hpos]
            calc
              (∑ w₁ : Fin (E₁.msgCount g.1), ∑ w₂ : Fin (E₂.msgCount g.2),
                  subDecoder1CondErr W E₁ E₂ (P.subPartition1 hSplit') C
                    (dec₁ R₁' R₁₂' hSplit') g w₁ w₂)
                ≤ ∑ _w₁ : Fin (E₁.msgCount g.1), ∑ _w₂ : Fin (E₂.msgCount g.2), (1 : ℝ) :=
                  Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
                    (by rw [subDecoder1CondErr_def]; exact regionCondErr_le_one _ _ _ _ _)
              _ = (E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ) := by simp
        _ = 1 := by simp [PMF.sum_toReal_eq_one]
    have hle12 : syncAvgGEP12 W E₁ E₂
        (P.subPartition12 R₁₂' hSplit'.subset_op_right) prior C
        (dec₁₂ R₁' R₁₂' hSplit') ≤ 1 := by
      rw [syncAvgGEP12_def]
      calc
        _ ≤ ∑ g : G₁ × G₂, 1 * (prior g).toReal := by
            refine Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
            have hpos : (0 : ℝ) < (E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ) :=
              mul_pos (Nat.cast_pos.mpr (E₁.msgCount_pos g.1))
                (Nat.cast_pos.mpr (E₂.msgCount_pos g.2))
            rw [div_le_one hpos]
            calc
              (∑ w₁ : Fin (E₁.msgCount g.1), ∑ w₂ : Fin (E₂.msgCount g.2),
                  subDecoder12CondErr W E₁ E₂
                    (P.subPartition12 R₁₂' hSplit'.subset_op_right) C
                    (dec₁₂ R₁' R₁₂' hSplit') g w₁ w₂)
                ≤ ∑ _w₁ : Fin (E₁.msgCount g.1), ∑ _w₂ : Fin (E₂.msgCount g.2), (1 : ℝ) :=
                  Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
                    (by rw [subDecoder12CondErr_def]; exact regionCondErr_le_one _ _ _ _ _)
              _ = (E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ) := by simp
        _ = 1 := by simp [PMF.sum_toReal_eq_one]
    linarith
  refine le_trans (syncAvgGEP_combine_le_add W E₁ E₂ P hSplit prior C
      (dec₁₂ R₁ R₁₂ hSplit) (dec₁ R₁ R₁₂ hSplit)) ?_
  exact le_csSup hbdd ⟨R₁, R₁₂, hSplit, rfl⟩

end Theorem3

/-! ### Section IV: Temporary user identification collision probability bound -/

section TempUserID

/-- Independent uniform selection of temporary user IDs from a finite nonempty pool `ID` by `K`
active users. -/
def tempIDAssignPMF (ID : Type*) [Fintype ID] [Nonempty ID] (K : ℕ) : PMF (Fin K → ID) :=
  PMF.pi fun _ : Fin K ↦ PMF.uniformFintype ID

/-- Temporary ID collision probability `P_{IDC}`: probability that two distinct active users in
`Fin K` select the same temporary ID from `ID`. -/
def tempIDCollisionProb (ID : Type*) [Fintype ID] [Nonempty ID] (K : ℕ) : ℝ := by
  classical
  exact ∑ f : Fin K → ID,
    if ¬ Function.Injective f then (tempIDAssignPMF ID K f).toReal else 0

/-- Pairwise collision probability under independent uniform ID selection: for distinct users
`u₁ ≠ u₂`, `P[f u₁ = f u₂] = 1 / |ID|`. -/
private lemma tempID_pair_collision_prob (ID : Type*) [Fintype ID] [Nonempty ID] {K : ℕ}
    {u₁ u₂ : Fin K} (hne : u₁ ≠ u₂) :
    (by
      classical
      exact ∑ f : Fin K → ID,
        if f u₁ = f u₂ then (tempIDAssignPMF ID K f).toReal else 0) =
      1 / (Fintype.card ID : ℝ) := by
  classical
  have h1 : (∑ f : Fin K → ID, if f u₁ = f u₂ then (tempIDAssignPMF ID K f).toReal else 0) =
      ∑ f : Fin K → ID, (tempIDAssignPMF ID K f).toReal * (if f u₁ = f u₂ then 1 else 0) := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs <;> ring
  rw [h1, tempIDAssignPMF]
  rw [sum_pi_toReal_pair_ne (fun _ : Fin K ↦ PMF.uniformFintype ID) hne
    (fun a b ↦ if a = b then (1 : ℝ) else 0)]
  have hunif : ∀ a : ID, (PMF.uniformFintype ID a).toReal = 1 / (Fintype.card ID : ℝ) := by
    intro a
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  simp_rw [hunif]
  have hcard : (0 : ℝ) < Fintype.card ID := Nat.cast_pos.mpr Fintype.card_pos
  have hinner : ∀ x₀ : ID,
      (∑ x₁ : ID, (1 / (Fintype.card ID : ℝ)) * (1 / (Fintype.card ID : ℝ)) *
        if x₀ = x₁ then 1 else 0) =
        (1 / (Fintype.card ID : ℝ)) * (1 / (Fintype.card ID : ℝ)) := by
    intro x₀
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro x₁ _ hx₁; simp [hx₁.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [ne_of_gt hcard]

private lemma two_mul_choose_two_add (m : ℕ) : 2 * m.choose 2 + m = m * m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    nlinarith

/-- Cardinality of ordered index pairs `(u₁, u₂) : Fin K × Fin K` with `u₁ < u₂` equals
`K.choose 2`. -/
private lemma card_fin_lt_pairs (K : ℕ) :
    (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).card = K.choose 2 := by
  let ltSet : Finset (Fin K × Fin K) := Finset.univ.filter fun p ↦ p.1 < p.2
  let gtSet : Finset (Fin K × Fin K) := Finset.univ.filter fun p ↦ p.2 < p.1
  let eqSet : Finset (Fin K × Fin K) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hswap : gtSet.card = ltSet.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun p hp ↦ ⟨(p.2, p.1), ?_, rfl⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  have heq_card : eqSet.card = K := by
    have hcard_univ : eqSet.card = (Finset.univ : Finset (Fin K)).card :=
      Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
          ((Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2)))
        (fun u _ ↦ ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    simpa using hcard_univ
  have hdisj1 : Disjoint ltSet gtSet := Finset.disjoint_left.mpr fun p h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdisj2 : Disjoint (ltSet ∪ gtSet) eqSet := Finset.disjoint_left.mpr fun p h12 heq ↦ by
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp heq).2
    · exact ne_of_gt (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp heq).2
  have hunion : (ltSet ∪ gtSet) ∪ eqSet = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      ltSet, gtSet, eqSet]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)
  have htot : 2 * ltSet.card + K = K * K := by
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hswap, heq_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
    omega
  have hchoose := two_mul_choose_two_add K
  have h2eq : 2 * ltSet.card = 2 * K.choose 2 := by omega
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2eq

/-- Section IV temporary user ID collision bound (`arXiv:2511.17718v2`, Eq. (28), line 309):
for `K` active users independently choosing temporary IDs from `ID`,
`P_{IDC} ≤ K.choose 2 / |ID|`. -/
theorem tempIDCollisionProb_le (ID : Type*) [Fintype ID] [Nonempty ID] (K : ℕ) :
    tempIDCollisionProb ID K ≤ (K.choose 2 : ℝ) / (Fintype.card ID : ℝ) := by
  classical
  let pairs : Finset (Fin K × Fin K) := Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2
  have hequiv : ∀ f : Fin K → ID, (¬ Function.Injective f) ↔ ∃ p ∈ pairs, f p.1 = f p.2 := by
    intro f
    constructor
    · intro hnot
      rw [Function.Injective] at hnot
      push Not at hnot
      obtain ⟨u₁, u₂, heq, hne⟩ := hnot
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(u₁, u₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, heq⟩
      · exact ⟨(u₂, u₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, heq.symm⟩
    · rintro ⟨p, hp, heq⟩ hinj
      exact (ne_of_lt (Finset.mem_filter.mp hp).2) (hinj heq)
  rw [tempIDCollisionProb]
  have hcongr : (∑ f : Fin K → ID,
      if ¬ Function.Injective f then (tempIDAssignPMF ID K f).toReal else 0) =
      ∑ f : Fin K → ID,
        if ∃ p ∈ pairs, f p.1 = f p.2 then (tempIDAssignPMF ID K f).toReal else 0 :=
    Finset.sum_congr rfl fun f _ ↦ by simp [hequiv f]
  rw [hcongr]
  calc
    (∑ f : Fin K → ID,
        if ∃ p ∈ pairs, f p.1 = f p.2 then (tempIDAssignPMF ID K f).toReal else 0)
      ≤ ∑ p ∈ pairs, ∑ f : Fin K → ID,
          if f p.1 = f p.2 then (tempIDAssignPMF ID K f).toReal else 0 :=
        pmf_prob_exists_mem_le_sum (tempIDAssignPMF ID K) pairs (fun p f ↦ f p.1 = f p.2)
    _ = ∑ _p ∈ pairs, (1 / (Fintype.card ID : ℝ)) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        exact tempID_pair_collision_prob ID (ne_of_lt (Finset.mem_filter.mp hp).2)
    _ = (pairs.card : ℝ) * (1 / (Fintype.card ID : ℝ)) := by simp
    _ = (K.choose 2 : ℝ) / (Fintype.card ID : ℝ) := by
        rw [card_fin_lt_pairs K, mul_one_div]

/-- For two active users (`K = 2`), the temporary ID collision probability equals `1 / |ID|`,
attaining the upper bound `tempIDCollisionProb_le` with equality. -/
theorem tempIDCollisionProb_two (ID : Type*) [Fintype ID] [Nonempty ID] :
    tempIDCollisionProb ID 2 = 1 / (Fintype.card ID : ℝ) := by
  classical
  have hiff : ∀ f : Fin 2 → ID, (¬ Function.Injective f) ↔ f 0 = f 1 := by
    intro f
    constructor
    · intro hnot
      rw [Function.Injective] at hnot
      push Not at hnot
      obtain ⟨u₁, u₂, heq, hne⟩ := hnot
      fin_cases u₁ <;> fin_cases u₂
      · exact False.elim (hne rfl)
      · exact heq
      · exact heq.symm
      · exact False.elim (hne rfl)
    · intro heq hinj
      have h01 : (0 : Fin 2) = 1 := hinj heq
      omega
  rw [tempIDCollisionProb]
  have hcongr : (∑ f : Fin 2 → ID,
      if ¬ Function.Injective f then (tempIDAssignPMF ID 2 f).toReal else 0) =
      ∑ f : Fin 2 → ID, if f 0 = f 1 then (tempIDAssignPMF ID 2 f).toReal else 0 :=
    Finset.sum_congr rfl fun f _ ↦ by simp [hiff f]
  rw [hcongr]
  exact tempID_pair_collision_prob ID (by decide : (0 : Fin 2) ≠ 1)

end TempUserID

end Papers.arxiv_2511_17718

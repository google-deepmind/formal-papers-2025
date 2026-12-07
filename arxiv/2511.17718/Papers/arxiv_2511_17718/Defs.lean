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

public import Papers.arxiv_2511_17718.EnsembleTools

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Synchronous Random-Access Model, Region Partitions, and Generalized Error Performance

Core carriers and error-performance definitions for Section II of Mirhosseini and
Luo (`arXiv:2511.17718v2`):

- Decoder output decisions (`decoded` vs `collision`) and three-region coding-space partitions
  `(R, R̂, R_c)` into operation, operation-margin, and collision regions, together with the induced
  sub-decoder partitions `(R_{12}, R̂_{12}, R_{12c})` and `(R_1, R̂_1, R_{1c})`.
- Single-user random blockcode ensembles `g = [P_g(X), r_g]`, deterministic multi-codebooks, and
  two-user discrete memoryless multiple-access block channels via `InformationTheory.dmcExtend`.
- Conditional error probabilities `P_e(g)`, `P_{e12}(g)`, `P_{e1}(g)` (both per-message and
  message-averaged) and generalized error performances `GEP`, `GEP_{12}`, `GEP_1`.

## Main declarations

- `Papers.arxiv_2511_17718.DecoderDecision`,
  `Papers.arxiv_2511_17718.RegionPartition`,
  `Papers.arxiv_2511_17718.RegionPartition.IsOpSplit`,
  `Papers.arxiv_2511_17718.RegionPartition.subPartition12`,
  `Papers.arxiv_2511_17718.RegionPartition.subPartition1`.
- `Papers.arxiv_2511_17718.CodeEnsemble`,
  `Papers.arxiv_2511_17718.MsgCode`,
  `Papers.arxiv_2511_17718.UserCodebook`,
  `Papers.arxiv_2511_17718.SyncCodebook`,
  `Papers.arxiv_2511_17718.syncBlockChannel`.
- `Papers.arxiv_2511_17718.regionErrorEvent`,
  `Papers.arxiv_2511_17718.regionCondErr`,
  `Papers.arxiv_2511_17718.syncReceiverCondErr`,
  `Papers.arxiv_2511_17718.subDecoder12CondErr`,
  `Papers.arxiv_2511_17718.subDecoder1CondErr`,
  `Papers.arxiv_2511_17718.syncGEP`,
  `Papers.arxiv_2511_17718.syncGEP12`,
  `Papers.arxiv_2511_17718.syncGEP1`,
  `Papers.arxiv_2511_17718.syncAvgGEP`,
  `Papers.arxiv_2511_17718.syncAvgGEP12`,
  `Papers.arxiv_2511_17718.syncAvgGEP1`.

## Source correspondence

In `ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`):
- Section II (`\label{Sec1}`, lines 73–88): `RegionPartition`,
  `CodeEnsemble`, `syncReceiverCondErr`, `syncGEP`, `syncAvgGEP`.
- Section II-A (lines 97–112): `subPartition12`,
  `subDecoder12CondErr`, `syncGEP12`, `syncAvgGEP12`.
- Section II-B (lines 152–167): `subPartition1`, `subDecoder1CondErr`, `syncGEP1`, `syncAvgGEP1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

/-! ### Decoder decisions and three-region coding-space partitions -/

/-- Output of a receiver or sub-decoder: either a decoded estimate in `α` or a collision report. -/
inductive DecoderDecision (α : Type*) : Type _
  /-- Decoded estimate `(ŵ, ĝ)` in `α`. -/
  | decoded (estimate : α) : DecoderDecision α
  /-- Declared collision. -/
  | collision : DecoderDecision α

/-- Disjoint three-region partition `(R, R̂, R_c)` of a coding-vector space `α` into operation
region `op`, operation margin `margin`, and collision region `collision`. -/
@[ext]
structure RegionPartition (α : Type*) where
  /-- Operation region `R`, where correct decoding is required. -/
  op : Finset α
  /-- Operation margin `R̂`, where either correct decoding or collision is acceptable. -/
  margin : Finset α
  /-- Collision region `R_c`, where a collision report is required. -/
  collision : Finset α
  /-- Disjointness of `op` and `margin`. -/
  disjoint_op_margin : Disjoint op margin
  /-- Disjointness of `op` and `collision`. -/
  disjoint_op_collision : Disjoint op collision
  /-- Disjointness of `margin` and `collision`. -/
  disjoint_margin_collision : Disjoint margin collision
  /-- Every coding vector lies in `op`, `margin`, or `collision`. -/
  mem_trichotomy : ∀ g : α, g ∈ op ∨ g ∈ margin ∨ g ∈ collision

namespace RegionPartition

section PartitionAPI
variable {α : Type*} (P : RegionPartition α)

/-- A coding vector in `P.op` does not lie in `P.margin`. -/
theorem notMem_margin_of_mem_op {g : α} (hg : g ∈ P.op) : g ∉ P.margin :=
  Finset.disjoint_left.mp P.disjoint_op_margin hg

/-- A coding vector in `P.op` does not lie in `P.collision`. -/
theorem notMem_collision_of_mem_op {g : α} (hg : g ∈ P.op) : g ∉ P.collision :=
  Finset.disjoint_left.mp P.disjoint_op_collision hg

/-- A coding vector in `P.margin` does not lie in `P.op`. -/
theorem notMem_op_of_mem_margin {g : α} (hg : g ∈ P.margin) : g ∉ P.op :=
  Finset.disjoint_right.mp P.disjoint_op_margin hg

/-- A coding vector in `P.margin` does not lie in `P.collision`. -/
theorem notMem_collision_of_mem_margin {g : α} (hg : g ∈ P.margin) : g ∉ P.collision :=
  Finset.disjoint_left.mp P.disjoint_margin_collision hg

/-- A coding vector in `P.collision` does not lie in `P.op`. -/
theorem notMem_op_of_mem_collision {g : α} (hg : g ∈ P.collision) : g ∉ P.op :=
  Finset.disjoint_right.mp P.disjoint_op_collision hg

/-- A coding vector in `P.collision` does not lie in `P.margin`. -/
theorem notMem_margin_of_mem_collision {g : α} (hg : g ∈ P.collision) : g ∉ P.margin :=
  Finset.disjoint_right.mp P.disjoint_margin_collision hg

/-- Predicate expressing `R_1 ∪ R_{12} = R` and `R_1 ∩ R_{12} = ∅` for `P.op`. -/
def IsOpSplit (R₁ R₁₂ : Finset α) : Prop :=
  Disjoint R₁ R₁₂ ∧ ∀ g : α, g ∈ P.op ↔ g ∈ R₁ ∨ g ∈ R₁₂

/-- Unfolding equivalence for `RegionPartition.IsOpSplit`. -/
@[simp] theorem isOpSplit_iff {R₁ R₁₂ : Finset α} :
    P.IsOpSplit R₁ R₁₂ ↔ Disjoint R₁ R₁₂ ∧ ∀ g : α, g ∈ P.op ↔ g ∈ R₁ ∨ g ∈ R₁₂ := by
  rw [IsOpSplit]

theorem IsOpSplit.disjoint {P : RegionPartition α} {R₁ R₁₂ : Finset α}
    (hSplit : P.IsOpSplit R₁ R₁₂) : Disjoint R₁ R₁₂ :=
  hSplit.1

theorem IsOpSplit.mem_op_iff {P : RegionPartition α} {R₁ R₁₂ : Finset α}
    (hSplit : P.IsOpSplit R₁ R₁₂) (g : α) : g ∈ P.op ↔ g ∈ R₁ ∨ g ∈ R₁₂ :=
  hSplit.2 g

theorem IsOpSplit.subset_op_left {P : RegionPartition α} {R₁ R₁₂ : Finset α}
    (hSplit : P.IsOpSplit R₁ R₁₂) : R₁ ⊆ P.op :=
  fun g hg ↦ (hSplit.mem_op_iff g).mpr (Or.inl hg)

theorem IsOpSplit.subset_op_right {P : RegionPartition α} {R₁ R₁₂ : Finset α}
    (hSplit : P.IsOpSplit R₁ R₁₂) : R₁₂ ⊆ P.op :=
  fun g hg ↦ (hSplit.mem_op_iff g).mpr (Or.inr hg)

theorem isOpSplit_empty_left : P.IsOpSplit ∅ P.op := by
  rw [isOpSplit_iff]
  exact ⟨Finset.disjoint_empty_left _, fun g ↦ by simp⟩

/-- Sub-decoder `D_{12}` partition `(R_{12}, R̂ ∪ (R \ R_{12}), R_c)` for `R_{12} ⊆ R`. -/
def subPartition12 (R₁₂ : Finset α) (hR₁₂ : R₁₂ ⊆ P.op) : RegionPartition α := by
  classical
  refine
    { op := R₁₂
      margin := P.margin ∪ (P.op \ R₁₂)
      collision := P.collision
      disjoint_op_margin := ?_
      disjoint_op_collision := Finset.disjoint_of_subset_left hR₁₂ P.disjoint_op_collision
      disjoint_margin_collision := ?_
      mem_trichotomy := ?_ }
  · rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_of_subset_left hR₁₂ P.disjoint_op_margin, disjoint_sdiff_self_right⟩
  · rw [Finset.disjoint_union_left]
    exact ⟨P.disjoint_margin_collision,
      Finset.disjoint_of_subset_left Finset.sdiff_subset P.disjoint_op_collision⟩
  · intro g
    rcases P.mem_trichotomy g with hop | hmar | hcol
    · by_cases hg12 : g ∈ R₁₂
      · exact Or.inl hg12
      · exact Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hop, hg12⟩)))
    · exact Or.inr (Or.inl (Finset.mem_union_left _ hmar))
    · exact Or.inr (Or.inr hcol)

@[simp] theorem subPartition12_op (R₁₂ : Finset α) (hR₁₂ : R₁₂ ⊆ P.op) :
    (P.subPartition12 R₁₂ hR₁₂).op = R₁₂ := by
  rw [subPartition12]

@[simp] theorem subPartition12_collision (R₁₂ : Finset α) (hR₁₂ : R₁₂ ⊆ P.op) :
    (P.subPartition12 R₁₂ hR₁₂).collision = P.collision := by
  rw [subPartition12]

@[simp] theorem mem_subPartition12_margin_iff (R₁₂ : Finset α) (hR₁₂ : R₁₂ ⊆ P.op) (g : α) :
    g ∈ (P.subPartition12 R₁₂ hR₁₂).margin ↔ g ∈ P.margin ∨ (g ∈ P.op ∧ g ∉ R₁₂) := by
  classical
  rw [subPartition12]
  simp [Finset.mem_union, Finset.mem_sdiff]

/-- Sub-decoder `D_1` partition `(R_1, R̂ ∪ R_{12}, R_c)` associated with a split `(R_1, R_{12})`
of `P.op`. -/
def subPartition1 {R₁ R₁₂ : Finset α} (hSplit : P.IsOpSplit R₁ R₁₂) : RegionPartition α := by
  classical
  have hR₁ : R₁ ⊆ P.op := fun g hg ↦ (hSplit.2 g).mpr (Or.inl hg)
  have hR₁₂ : R₁₂ ⊆ P.op := fun g hg ↦ (hSplit.2 g).mpr (Or.inr hg)
  refine
    { op := R₁
      margin := P.margin ∪ R₁₂
      collision := P.collision
      disjoint_op_margin := Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_of_subset_left hR₁ P.disjoint_op_margin, hSplit.1⟩
      disjoint_op_collision := Finset.disjoint_of_subset_left hR₁ P.disjoint_op_collision
      disjoint_margin_collision := Finset.disjoint_union_left.mpr
        ⟨P.disjoint_margin_collision, Finset.disjoint_of_subset_left hR₁₂ P.disjoint_op_collision⟩
      mem_trichotomy := fun g ↦ ?_ }
  rcases P.mem_trichotomy g with hop | hmar | hcol
  · rcases (hSplit.2 g).mp hop with hg1 | hg12
    · exact Or.inl hg1
    · exact Or.inr (Or.inl (Finset.mem_union_right _ hg12))
  · exact Or.inr (Or.inl (Finset.mem_union_left _ hmar))
  · exact Or.inr (Or.inr hcol)

@[simp] theorem subPartition1_op {R₁ R₁₂ : Finset α} (hSplit : P.IsOpSplit R₁ R₁₂) :
    (P.subPartition1 hSplit).op = R₁ := by
  rw [subPartition1]

@[simp] theorem subPartition1_collision {R₁ R₁₂ : Finset α} (hSplit : P.IsOpSplit R₁ R₁₂) :
    (P.subPartition1 hSplit).collision = P.collision := by
  rw [subPartition1]

@[simp] theorem mem_subPartition1_margin_iff {R₁ R₁₂ : Finset α}
    (hSplit : P.IsOpSplit R₁ R₁₂) (g : α) :
    g ∈ (P.subPartition1 hSplit).margin ↔ g ∈ P.margin ∨ g ∈ R₁₂ := by
  classical
  rw [subPartition1]
  simp [Finset.mem_union]

end PartitionAPI

end RegionPartition

/-! ### Random blockcode ensembles, multi-codebooks, and synchronous MAC channel -/

/-- Random blockcode ensemble `{g = [P_g(X), r_g] : g ∈ G}` of blocklength `N` over input alphabet
`X` and coding-index space `G`. -/
structure CodeEnsemble (X G : Type*) (N : ℕ) where
  /-- Single-letter input distribution `P_g(X)` for coding option `g`. -/
  inputDist : G → PMF X
  /-- Message-set cardinality `M_g ≥ 1` for coding option `g`. -/
  msgCount : G → ℕ
  /-- Rate parameter `r_g` (bits per channel symbol) for coding option `g`. -/
  rate : G → ℝ
  /-- Every coding option has a nonempty message set. -/
  msgCount_pos : ∀ g : G, 0 < msgCount g
  /-- Message-set size satisfies `M_g ≤ 2^{N r_g}`. -/
  msgCount_le_two_rpow : ∀ g : G, (msgCount g : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * rate g)

/-- Message-code pair `(g, w)` for `E : CodeEnsemble X G N`, with `w : Fin (E.msgCount g)`. -/
abbrev MsgCode {X G : Type*} {N : ℕ} (E : CodeEnsemble X G N) : Type _ :=
  Σ g : G, Fin (E.msgCount g)

/-- Every coding option `g` has at least one message `0 : Fin (E.msgCount g)`. -/
theorem msgFin_nonempty {X G : Type*} {N : ℕ} (E : CodeEnsemble X G N) (g : G) :
    Nonempty (Fin (E.msgCount g)) :=
  ⟨⟨0, E.msgCount_pos g⟩⟩

/-- Deterministic single-user multi-codebook assigning a length-`N` codeword `X^{(N)}(w, g)` to
every message-code pair `⟨g, w⟩ : MsgCode E`. -/
abbrev UserCodebook {X G : Type*} {N : ℕ} (E : CodeEnsemble X G N) : Type _ :=
  ∀ _ : MsgCode E, Fin N → X

/-- Deterministic two-user synchronous multi-codebook pair `(C₁, C₂)`. -/
abbrev SyncCodebook {X₁ G₁ X₂ G₂ : Type*} {N : ℕ}
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) : Type _ :=
  UserCodebook E₁ × UserCodebook E₂

/-- Independent i.i.d. length-`N` codeword distribution `P_g^{(N)}` for coding option `g`. -/
def CodeEnsemble.wordPMF {X G : Type*} {N : ℕ} (E : CodeEnsemble X G N) (g : G) :
    PMF (Fin N → X) :=
  PMF.pi fun _ : Fin N ↦ E.inputDist g

/-- Definitional unfolding of `CodeEnsemble.wordPMF`. -/
lemma CodeEnsemble.wordPMF_def {X G : Type*} {N : ℕ} (E : CodeEnsemble X G N) (g : G) :
    E.wordPMF g = PMF.pi fun _ : Fin N ↦ E.inputDist g := by
  rw [CodeEnsemble.wordPMF]

/-- Ensemble distribution over all codewords `X^{(N)}(w, g)` of `E`, drawn independently across all
`(w, g)` according to `E.wordPMF g`. -/
def CodeEnsemble.userCodebookPMF {X G : Type*} [Fintype G] {N : ℕ}
    (E : CodeEnsemble X G N) : PMF (UserCodebook E) :=
  PMF.pi fun p : MsgCode E ↦ E.wordPMF p.1

/-- Definitional unfolding of `CodeEnsemble.userCodebookPMF`. -/
lemma CodeEnsemble.userCodebookPMF_def {X G : Type*} [Fintype G] {N : ℕ}
    (E : CodeEnsemble X G N) :
    E.userCodebookPMF = PMF.pi fun p : MsgCode E ↦ E.wordPMF p.1 := by
  rw [CodeEnsemble.userCodebookPMF]

/-- Joint ensemble distribution over two-user synchronous multi-codebooks `(C₁, C₂)`, where user 1
and user 2 generate their codebooks independently. -/
def syncCodebookPMF {X₁ G₁ X₂ G₂ : Type*} [Fintype G₁] [Fintype G₂] {N : ℕ}
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) : PMF (SyncCodebook E₁ E₂) :=
  channelJointPMF E₁.userCodebookPMF fun _ ↦ E₂.userCodebookPMF

/-- Pointwise evaluation of `syncCodebookPMF E₁ E₂` at `(C₁, C₂)`. -/
@[simp] theorem syncCodebookPMF_apply {X₁ G₁ X₂ G₂ : Type*} [Fintype G₁] [Fintype G₂] {N : ℕ}
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) :
    syncCodebookPMF E₁ E₂ (C₁, C₂) = E₁.userCodebookPMF C₁ * E₂.userCodebookPMF C₂ := by
  rw [syncCodebookPMF]
  exact channelJointPMF_apply E₁.userCodebookPMF (fun _ ↦ E₂.userCodebookPMF) C₁ C₂

/-- Real-valued pointwise evaluation of `syncCodebookPMF E₁ E₂`. -/
theorem toReal_syncCodebookPMF_apply {X₁ G₁ X₂ G₂ : Type*} [Fintype G₁] [Fintype G₂]
    {N : ℕ} (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) :
    (syncCodebookPMF E₁ E₂ (C₁, C₂)).toReal =
      (E₁.userCodebookPMF C₁).toReal * (E₂.userCodebookPMF C₂).toReal := by
  rw [syncCodebookPMF_apply, ENNReal.toReal_mul]

/-- Symbol-by-symbol pairing `[X_1^{(N)}, X_2^{(N)}]^⊤ : Fin N → X₁ × X₂` of two length-`N`
codewords. -/
def pairSeq {X₁ X₂ : Type*} {N : ℕ} (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) : Fin N → X₁ × X₂ :=
  fun t ↦ (x₁ t, x₂ t)

@[simp] theorem pairSeq_apply {X₁ X₂ : Type*} {N : ℕ}
    (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (t : Fin N) :
    pairSeq x₁ x₂ t = (x₁ t, x₂ t) := by
  rw [pairSeq]

/-- Blocklength-`N` memoryless extension `P(Y^{(N)} | X_1^{(N)}, X_2^{(N)})` of a two-user discrete
memoryless multiple-access channel `W : DiscreteChannel (X₁ × X₂) Y`. -/
def syncBlockChannel {X₁ X₂ Y : Type*} (W : DiscreteChannel (X₁ × X₂) Y) (N : ℕ)
    (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) : PMF (Fin N → Y) :=
  dmcExtend N W (pairSeq x₁ x₂)

/-- Definitional unfolding of `syncBlockChannel`. -/
lemma syncBlockChannel_def {X₁ X₂ Y : Type*} (W : DiscreteChannel (X₁ × X₂) Y) (N : ℕ)
    (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) :
    syncBlockChannel W N x₁ x₂ = dmcExtend N W (pairSeq x₁ x₂) := by
  rw [syncBlockChannel]

/-! ### Three-region error events, conditional error probabilities, and GEP -/

/-- Sample-level error predicate for a decision `dec : DecoderDecision β` against target `target`
when the true coding vector `g : α` is evaluated under `P : RegionPartition α`:
- for `g ∈ P.op`, any decision other than `.decoded target` is an error;
- for `g ∈ P.margin`, both `.collision` and `.decoded target` are acceptable;
- for `g ∈ P.collision`, any decision other than `.collision` is an error. -/
def regionErrorEvent {α β : Type*} (P : RegionPartition α) (g : α) (target : β)
    (dec : DecoderDecision β) : Prop :=
  (g ∈ P.op ∧ dec ≠ .decoded target) ∨
    (g ∈ P.margin ∧ dec ≠ .collision ∧ dec ≠ .decoded target) ∨
    (g ∈ P.collision ∧ dec ≠ .collision)

section RegionErrorAPI
variable {α β : Type*} (P : RegionPartition α)

@[simp] theorem regionErrorEvent_of_mem_op {g : α} (hg : g ∈ P.op) (target : β)
    (dec : DecoderDecision β) :
    regionErrorEvent P g target dec ↔ dec ≠ .decoded target := by
  simp [regionErrorEvent, hg, P.notMem_margin_of_mem_op hg, P.notMem_collision_of_mem_op hg]

@[simp] theorem regionErrorEvent_of_mem_margin {g : α} (hg : g ∈ P.margin) (target : β)
    (dec : DecoderDecision β) :
    regionErrorEvent P g target dec ↔ dec ≠ .collision ∧ dec ≠ .decoded target := by
  simp [regionErrorEvent, hg, P.notMem_op_of_mem_margin hg, P.notMem_collision_of_mem_margin hg]

@[simp] theorem regionErrorEvent_of_mem_collision {g : α} (hg : g ∈ P.collision) (target : β)
    (dec : DecoderDecision β) :
    regionErrorEvent P g target dec ↔ dec ≠ .collision := by
  simp [regionErrorEvent, hg, P.notMem_op_of_mem_collision hg, P.notMem_margin_of_mem_collision hg]

end RegionErrorAPI

/-- Conditional error probability of a decision rule `dec : Ω → DecoderDecision β` under output
distribution `outLaw : PMF Ω`, coding vector `g`, region partition `P`, and true target `target`.
Matches Eqs. (1), (4), (14), and (21) of `arXiv:2511.17718v2`. -/
def regionCondErr {α β Ω : Type*} [Fintype Ω] (P : RegionPartition α) (g : α) (target : β)
    (outLaw : PMF Ω) (rule : Ω → DecoderDecision β) : ℝ := by
  classical
  exact ∑ y : Ω, if regionErrorEvent P g target (rule y) then (outLaw y).toReal else 0

/-- Definitional unfolding of `regionCondErr`. -/
lemma regionCondErr_def {α β Ω : Type*} [Fintype Ω] (P : RegionPartition α) (g : α) (target : β)
    (outLaw : PMF Ω) (rule : Ω → DecoderDecision β) :
    regionCondErr P g target outLaw rule = by
      classical
      exact ∑ y : Ω, if regionErrorEvent P g target (rule y) then (outLaw y).toReal else 0 := by
  rw [regionCondErr]

theorem regionCondErr_nonneg {α β Ω : Type*} [Fintype Ω] (P : RegionPartition α) (g : α)
    (target : β) (outLaw : PMF Ω) (rule : Ω → DecoderDecision β) :
    0 ≤ regionCondErr P g target outLaw rule := by
  classical
  rw [regionCondErr_def]
  exact Finset.sum_nonneg fun y _ ↦ by split_ifs <;> positivity

theorem regionCondErr_le_one {α β Ω : Type*} [Fintype Ω] (P : RegionPartition α) (g : α)
    (target : β) (outLaw : PMF Ω) (rule : Ω → DecoderDecision β) :
    regionCondErr P g target outLaw rule ≤ 1 := by
  classical
  rw [regionCondErr_def]
  exact pmf_prob_le_one outLaw _

/-- On `g ∈ P.op`, `regionCondErr` equals `P[rule(Y) ≠ decoded target]`. -/
theorem regionCondErr_of_mem_op {α β Ω : Type*} [Fintype Ω] (P : RegionPartition α) {g : α}
    (hg : g ∈ P.op) (target : β) (outLaw : PMF Ω) (rule : Ω → DecoderDecision β) :
    regionCondErr P g target outLaw rule = by
      classical
      exact ∑ y : Ω, if rule y ≠ .decoded target then (outLaw y).toReal else 0 := by
  classical
  rw [regionCondErr_def]
  exact Finset.sum_congr rfl fun y _ ↦ by simp [hg]

/-- On `g ∈ P.margin`, `regionCondErr` equals
`1 - P[rule(Y) = collision ∨ rule(Y) = decoded target]` (matching Eqs. (1), (4), (14), (21)). -/
theorem regionCondErr_of_mem_margin_eq_one_sub {α β Ω : Type*} [Fintype Ω] (P : RegionPartition α)
    {g : α} (hg : g ∈ P.margin) (target : β) (outLaw : PMF Ω) (rule : Ω → DecoderDecision β) :
    regionCondErr P g target outLaw rule =
      1 - (by
        classical
        exact ∑ y : Ω,
          if rule y = .collision ∨ rule y = .decoded target then (outLaw y).toReal else 0) := by
  classical
  rw [regionCondErr_def, ← PMF.sum_toReal_eq_one outLaw, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [regionErrorEvent_of_mem_margin P hg]
  by_cases hc : rule y = .collision <;> by_cases hd : rule y = .decoded target <;> simp [hc, hd]

/-- On `g ∈ P.collision`, `regionCondErr` equals `1 - P[rule(Y) = collision]`. -/
theorem regionCondErr_of_mem_collision_eq_one_sub {α β Ω : Type*} [Fintype Ω]
    (P : RegionPartition α) {g : α} (hg : g ∈ P.collision) (target : β) (outLaw : PMF Ω)
    (rule : Ω → DecoderDecision β) :
    regionCondErr P g target outLaw rule =
      1 - (by
        classical
        exact ∑ y : Ω,
          if rule y = .collision then (outLaw y).toReal else 0) := by
  classical
  rw [regionCondErr_def, ← PMF.sum_toReal_eq_one outLaw, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [regionErrorEvent_of_mem_collision P hg]
  by_cases hc : rule y = .collision <;> simp [hc]

section SyncCondErr
variable {X₁ G₁ X₂ G₂ Y : Type*} [Fintype Y] {N : ℕ}

/-- Conditional error probability `P_e(g)` of the synchronous receiver given codebook `(C₁, C₂)`
and transmitted message-code pairs `(⟨g.1, w₁⟩, ⟨g.2, w₂⟩)` (Eq. (1)). -/
def syncReceiverCondErr (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P : RegionPartition (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (rule : (Fin N → Y) → DecoderDecision (MsgCode E₁))
    (g : G₁ × G₂) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) : ℝ :=
  regionCondErr P g ⟨g.1, w₁⟩ (syncBlockChannel W N (C.1 ⟨g.1, w₁⟩) (C.2 ⟨g.2, w₂⟩)) rule

lemma syncReceiverCondErr_def (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P : RegionPartition (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (rule : (Fin N → Y) → DecoderDecision (MsgCode E₁))
    (g : G₁ × G₂) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) :
    syncReceiverCondErr W E₁ E₂ P C rule g w₁ w₂ =
      regionCondErr P g ⟨g.1, w₁⟩ (syncBlockChannel W N (C.1 ⟨g.1, w₁⟩) (C.2 ⟨g.2, w₂⟩)) rule := by
  rw [syncReceiverCondErr]

/-- Conditional error probability `P_{e12}(g)` of joint sub-decoder `D_{12}` (Eq. (4)). -/
def subDecoder12CondErr (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (rule₁₂ : (Fin N → Y) → DecoderDecision (MsgCode E₁ × MsgCode E₂))
    (g : G₁ × G₂) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) : ℝ :=
  regionCondErr P₁₂ g (⟨g.1, w₁⟩, ⟨g.2, w₂⟩)
    (syncBlockChannel W N (C.1 ⟨g.1, w₁⟩) (C.2 ⟨g.2, w₂⟩)) rule₁₂

lemma subDecoder12CondErr_def (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (rule₁₂ : (Fin N → Y) → DecoderDecision (MsgCode E₁ × MsgCode E₂))
    (g : G₁ × G₂) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) :
    subDecoder12CondErr W E₁ E₂ P₁₂ C rule₁₂ g w₁ w₂ =
      regionCondErr P₁₂ g (⟨g.1, w₁⟩, ⟨g.2, w₂⟩)
        (syncBlockChannel W N (C.1 ⟨g.1, w₁⟩) (C.2 ⟨g.2, w₂⟩)) rule₁₂ := by
  rw [subDecoder12CondErr]

/-- Conditional error probability `P_{e1}(g)` of single-user sub-decoder `D_1` (Eq. (14)). -/
def subDecoder1CondErr (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (rule₁ : (Fin N → Y) → DecoderDecision (MsgCode E₁))
    (g : G₁ × G₂) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) : ℝ :=
  regionCondErr P₁ g ⟨g.1, w₁⟩ (syncBlockChannel W N (C.1 ⟨g.1, w₁⟩) (C.2 ⟨g.2, w₂⟩)) rule₁

lemma subDecoder1CondErr_def (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (rule₁ : (Fin N → Y) → DecoderDecision (MsgCode E₁))
    (g : G₁ × G₂) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) :
    subDecoder1CondErr W E₁ E₂ P₁ C rule₁ g w₁ w₂ =
      regionCondErr P₁ g ⟨g.1, w₁⟩
        (syncBlockChannel W N (C.1 ⟨g.1, w₁⟩) (C.2 ⟨g.2, w₂⟩)) rule₁ := by
  rw [subDecoder1CondErr]

end SyncCondErr

section SyncPerformance
variable {X₁ G₁ X₂ G₂ Y : Type*} [Fintype G₁] [Fintype G₂] [Fintype Y] {N : ℕ}

/-- Generalized error performance `GEP = ∑_g P_e(g) P(g)` of the synchronous receiver for a message
selection `(w₁, w₂)` per coding option (Eq. (2)). -/
def syncGEP (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec : (Fin N → Y) → DecoderDecision (MsgCode E₁))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) : ℝ :=
  ∑ g : G₁ × G₂, syncReceiverCondErr W E₁ E₂ P C dec g (w₁ g.1) (w₂ g.2) * (prior g).toReal

lemma syncGEP_def (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec : (Fin N → Y) → DecoderDecision (MsgCode E₁))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    syncGEP W E₁ E₂ P prior C dec w₁ w₂ =
      ∑ g : G₁ × G₂,
        syncReceiverCondErr W E₁ E₂ P C dec g (w₁ g.1) (w₂ g.2) * (prior g).toReal := by
  rw [syncGEP]

/-- Generalized error performance `GEP_{12}` of sub-decoder `D_{12}`
(Eq. (5)). -/
def syncGEP12 (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec₁₂ : (Fin N → Y) → DecoderDecision (MsgCode E₁ × MsgCode E₂))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) : ℝ :=
  ∑ g : G₁ × G₂, subDecoder12CondErr W E₁ E₂ P₁₂ C dec₁₂ g (w₁ g.1) (w₂ g.2) * (prior g).toReal

lemma syncGEP12_def (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec₁₂ : (Fin N → Y) → DecoderDecision (MsgCode E₁ × MsgCode E₂))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    syncGEP12 W E₁ E₂ P₁₂ prior C dec₁₂ w₁ w₂ =
      ∑ g : G₁ × G₂,
        subDecoder12CondErr W E₁ E₂ P₁₂ C dec₁₂ g (w₁ g.1) (w₂ g.2) * (prior g).toReal := by
  rw [syncGEP12]

/-- Generalized error performance `GEP_1` of sub-decoder `D_1` (Eq. (15)). -/
def syncGEP1 (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec₁ : (Fin N → Y) → DecoderDecision (MsgCode E₁))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) : ℝ :=
  ∑ g : G₁ × G₂, subDecoder1CondErr W E₁ E₂ P₁ C dec₁ g (w₁ g.1) (w₂ g.2) * (prior g).toReal

lemma syncGEP1_def (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec₁ : (Fin N → Y) → DecoderDecision (MsgCode E₁))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    syncGEP1 W E₁ E₂ P₁ prior C dec₁ w₁ w₂ =
      ∑ g : G₁ × G₂,
        subDecoder1CondErr W E₁ E₂ P₁ C dec₁ g (w₁ g.1) (w₂ g.2) * (prior g).toReal := by
  rw [syncGEP1]

/-- Message-averaged generalized error performance `GEP` of the synchronous receiver for a fixed
deterministic codebook `C`. -/
def syncAvgGEP (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec : (Fin N → Y) → DecoderDecision (MsgCode E₁)) : ℝ :=
  ∑ g : G₁ × G₂,
    ((∑ w₁ : Fin (E₁.msgCount g.1), ∑ w₂ : Fin (E₂.msgCount g.2),
        syncReceiverCondErr W E₁ E₂ P C dec g w₁ w₂) /
      ((E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ))) * (prior g).toReal

lemma syncAvgGEP_def (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec : (Fin N → Y) → DecoderDecision (MsgCode E₁)) :
    syncAvgGEP W E₁ E₂ P prior C dec =
      ∑ g : G₁ × G₂,
        ((∑ w₁ : Fin (E₁.msgCount g.1), ∑ w₂ : Fin (E₂.msgCount g.2),
            syncReceiverCondErr W E₁ E₂ P C dec g w₁ w₂) /
          ((E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ))) * (prior g).toReal := by
  rw [syncAvgGEP]

/-- Message-averaged generalized error performance `GEP_{12}` of sub-decoder `D_{12}`. -/
def syncAvgGEP12 (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec₁₂ : (Fin N → Y) → DecoderDecision (MsgCode E₁ × MsgCode E₂)) : ℝ :=
  ∑ g : G₁ × G₂,
    ((∑ w₁ : Fin (E₁.msgCount g.1), ∑ w₂ : Fin (E₂.msgCount g.2),
        subDecoder12CondErr W E₁ E₂ P₁₂ C dec₁₂ g w₁ w₂) /
      ((E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ))) * (prior g).toReal

lemma syncAvgGEP12_def (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec₁₂ : (Fin N → Y) → DecoderDecision (MsgCode E₁ × MsgCode E₂)) :
    syncAvgGEP12 W E₁ E₂ P₁₂ prior C dec₁₂ =
      ∑ g : G₁ × G₂,
        ((∑ w₁ : Fin (E₁.msgCount g.1), ∑ w₂ : Fin (E₂.msgCount g.2),
            subDecoder12CondErr W E₁ E₂ P₁₂ C dec₁₂ g w₁ w₂) /
          ((E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ))) * (prior g).toReal := by
  rw [syncAvgGEP12]

/-- Message-averaged generalized error performance `GEP_1` of sub-decoder `D_1`. -/
def syncAvgGEP1 (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec₁ : (Fin N → Y) → DecoderDecision (MsgCode E₁)) : ℝ :=
  ∑ g : G₁ × G₂,
    ((∑ w₁ : Fin (E₁.msgCount g.1), ∑ w₂ : Fin (E₂.msgCount g.2),
        subDecoder1CondErr W E₁ E₂ P₁ C dec₁ g w₁ w₂) /
      ((E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ))) * (prior g).toReal

lemma syncAvgGEP1_def (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂)
    (dec₁ : (Fin N → Y) → DecoderDecision (MsgCode E₁)) :
    syncAvgGEP1 W E₁ E₂ P₁ prior C dec₁ =
      ∑ g : G₁ × G₂,
        ((∑ w₁ : Fin (E₁.msgCount g.1), ∑ w₂ : Fin (E₂.msgCount g.2),
            subDecoder1CondErr W E₁ E₂ P₁ C dec₁ g w₁ w₂) /
          ((E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ))) * (prior g).toReal := by
  rw [syncAvgGEP1]

end SyncPerformance

end Papers.arxiv_2511_17718

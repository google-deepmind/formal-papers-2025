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

public import Papers.arxiv_2511_17718.SyncJointEnsemble

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Case Decomposition and RCU Ensemble Bounds for Sub-Decoder `D_{12}`

Provides finite sum-partition helpers (`ite_exists_mem_le_sum`, `sum_ite_le_add3`,
`sum_ite_le_add6`), event-decomposition lemmas (`regionErrorEvent_subDecoder12_of_mem_op`,
`regionErrorEvent_subDecoder12_of_mem_nonop`), joint collision/miss-detection shorthand terms
(`jointColl1Sum`, `jointColl2Sum`, `jointColl0Sum`, `jointMiss1Sum`, `jointMiss2Sum`,
`jointMiss0Sum`), and the three random-coding union expectation bounds (`rcu_expect_one_le`,
`rcu_expect_two_le`, `rcu_expect_empty_le`) for Appendix A of Mirhosseini
and Luo (`arXiv:2511.17718v2`).

## Main declarations

- `Papers.arxiv_2511_17718.ite_exists_mem_le_sum`,
  `Papers.arxiv_2511_17718.sum_ite_le_add3`,
  `Papers.arxiv_2511_17718.sum_ite_le_add6`.
- `Papers.arxiv_2511_17718.regionErrorEvent_subDecoder12_of_mem_op`,
  `Papers.arxiv_2511_17718.regionErrorEvent_subDecoder12_of_mem_nonop`.
- `Papers.arxiv_2511_17718.jointColl1Sum`, `Papers.arxiv_2511_17718.jointColl2Sum`,
  `Papers.arxiv_2511_17718.jointColl0Sum`, `Papers.arxiv_2511_17718.jointMiss1Sum`,
  `Papers.arxiv_2511_17718.jointMiss2Sum`, `Papers.arxiv_2511_17718.jointMiss0Sum`.
- `Papers.arxiv_2511_17718.rcu_expect_one_le`,
  `Papers.arxiv_2511_17718.rcu_expect_two_le`,
  `Papers.arxiv_2511_17718.rcu_expect_empty_le`.

## Source correspondence

In `ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`):
- Appendix A (`\label{AppGEP12}`, lines 350–460): error-event partition into Cases `{1}`, `{2}`,
  `{}` and RCU ensemble bounds.

## Formalization Notes

See `README.md#formalization-notes`: non-strict `≤` in RCU tail comparison and `min 1 ...`
instead of `min (1 / |R|)` when bounding the union over coding vectors.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

section JointCases

variable {X₁ G₁ X₂ G₂ Y : Type*} {N : ℕ}

/-- Indicator union bound for a nonnegative weight `c` over a finite existential event. -/
theorem ite_exists_mem_le_sum {β : Type*} (s : Finset β) (Q : β → Prop)
    {c : ℝ} (hc : 0 ≤ c) [Decidable (∃ b ∈ s, Q b)] [∀ b, Decidable (Q b)] :
    (if ∃ b ∈ s, Q b then c else 0) ≤ ∑ b ∈ s, if Q b then c else 0 := by
  split_ifs with h
  · obtain ⟨b₀, hb₀, hQb₀⟩ := h
    calc c = if Q b₀ then c else 0 := by simp [hQb₀]
      _ ≤ ∑ b ∈ s, if Q b then c else 0 :=
          Finset.single_le_sum (f := fun b ↦ if Q b then c else 0)
            (fun _ _ ↦ by split_ifs <;> linarith) hb₀
  · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> linarith

private lemma sum_toReal_mul_ite_exists {α β : Type*} [Fintype α]
    (μ : PMF α) (s : Finset β) (Q : β → α → Prop)
    [DecidablePred fun a ↦ ∃ b ∈ s, Q b a] [∀ b, DecidablePred (Q b)] :
    (∑ a : α, (μ a).toReal * (if ∃ b ∈ s, Q b a then 1 else 0)) ≤
      min 1 (∑ b ∈ s, ∑ a : α, (μ a).toReal * (if Q b a then 1 else 0)) := by
  have h1 : (∑ a : α, (μ a).toReal * (if ∃ b ∈ s, Q b a then 1 else 0)) =
      ∑ a : α, if ∃ b ∈ s, Q b a then (μ a).toReal else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [h1]
  refine (pmf_prob_exists_mem_le_min_one_sum μ s Q).trans_eq ?_
  congr 1; exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private lemma sum_filter_fst_eq {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β]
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

private lemma sum_filter_snd_eq {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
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

/-- Three-way pointwise indicator union bound over a finset. -/
theorem sum_ite_le_add3 {α : Type*} (s : Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {E P Q R : α → Prop} {dE : ∀ a, Decidable (E a)} {dP : ∀ a, Decidable (P a)}
    {dQ : ∀ a, Decidable (Q a)} {dR : ∀ a, Decidable (R a)}
    (h : ∀ a, E a → P a ∨ Q a ∨ R a) :
    (∑ a ∈ s, @ite ℝ (E a) (dE a) (f a) 0) ≤ (∑ a ∈ s, @ite ℝ (P a) (dP a) (f a) 0) +
      (∑ a ∈ s, @ite ℝ (Q a) (dQ a) (f a) 0) + (∑ a ∈ s, @ite ℝ (R a) (dR a) (f a) 0) := by
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hn : ∀ (S : Prop) (dS : Decidable S), 0 ≤ @ite ℝ S dS (f a) 0 := fun S dS ↦ by
    cases dS with
    | isFalse _ => exact le_rfl
    | isTrue _ => exact hf a
  have hle : ∀ (S : Prop) (dS : Decidable S), S → f a ≤ @ite ℝ S dS (f a) 0 := fun S dS hs ↦ by
    cases dS with
    | isFalse hn' => exact absurd hs hn'
    | isTrue _ => exact le_rfl
  cases dE a with
  | isFalse _ =>
      change (0 : ℝ) ≤ _
      exact add_nonneg (add_nonneg (hn _ (dP a)) (hn _ (dQ a))) (hn _ (dR a))
  | isTrue ha =>
      change f a ≤ _
      have := hn _ (dP a); have := hn _ (dQ a); have := hn _ (dR a)
      rcases h a ha with hp | hq | hr
      · have := hle _ (dP a) hp; linarith
      · have := hle _ (dQ a) hq; linarith
      · have := hle _ (dR a) hr; linarith

/-- Six-way pointwise indicator union bound over a finset. -/
theorem sum_ite_le_add6 {α : Type*} (s : Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {E P₁ P₂ P₃ P₄ P₅ P₆ : α → Prop} {dE : ∀ a, Decidable (E a)} {d₁ : ∀ a, Decidable (P₁ a)}
    {d₂ : ∀ a, Decidable (P₂ a)} {d₃ : ∀ a, Decidable (P₃ a)} {d₄ : ∀ a, Decidable (P₄ a)}
    {d₅ : ∀ a, Decidable (P₅ a)} {d₆ : ∀ a, Decidable (P₆ a)}
    (h : ∀ a, E a → P₁ a ∨ P₂ a ∨ P₃ a ∨ P₄ a ∨ P₅ a ∨ P₆ a) :
    (∑ a ∈ s, @ite ℝ (E a) (dE a) (f a) 0) ≤
      (∑ a ∈ s, @ite ℝ (P₁ a) (d₁ a) (f a) 0) + (∑ a ∈ s, @ite ℝ (P₂ a) (d₂ a) (f a) 0) +
      (∑ a ∈ s, @ite ℝ (P₃ a) (d₃ a) (f a) 0) + (∑ a ∈ s, @ite ℝ (P₄ a) (d₄ a) (f a) 0) +
      (∑ a ∈ s, @ite ℝ (P₅ a) (d₅ a) (f a) 0) + (∑ a ∈ s, @ite ℝ (P₆ a) (d₆ a) (f a) 0) := by
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hn : ∀ (S : Prop) (dS : Decidable S), 0 ≤ @ite ℝ S dS (f a) 0 := fun S dS ↦ by
    cases dS with
    | isFalse _ => exact le_rfl
    | isTrue _ => exact hf a
  have hle : ∀ (S : Prop) (dS : Decidable S), S → f a ≤ @ite ℝ S dS (f a) 0 := fun S dS hs ↦ by
    cases dS with
    | isFalse hn' => exact absurd hs hn'
    | isTrue _ => exact le_rfl
  cases dE a with
  | isFalse _ =>
      change (0 : ℝ) ≤ _
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hn _ (d₁ a)) (hn _ (d₂ a)))
        (hn _ (d₃ a))) (hn _ (d₄ a))) (hn _ (d₅ a))) (hn _ (d₆ a))
  | isTrue ha =>
      change f a ≤ _
      have := hn _ (d₁ a); have := hn _ (d₂ a); have := hn _ (d₃ a)
      have := hn _ (d₄ a); have := hn _ (d₅ a); have := hn _ (d₆ a)
      rcases h a ha with h1 | h2 | h3 | h4 | h5 | h6
      · have := hle _ (d₁ a) h1; linarith
      · have := hle _ (d₂ a) h2; linarith
      · have := hle _ (d₃ a) h3; linarith
      · have := hle _ (d₄ a) h4; linarith
      · have := hle _ (d₅ a) h5; linarith
      · have := hle _ (d₆ a) h6; linarith

/-- Operation-region error decomposition for `subDecoder12Rule` into the six Case `{1}`, `{2}`,
`{}` incorrect-decoding and collision events. -/
theorem regionErrorEvent_subDecoder12_of_mem_op [Fintype G₁] [Fintype G₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂))
    (C : SyncCodebook E₁ E₂) (y : Fin N → Y)
    {g : G₁ × G₂} (hg : g ∈ P₁₂.op) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2))
    (herr : regionErrorEvent P₁₂ g (⟨g.1, w₁⟩, ⟨g.2, w₂⟩)
      (subDecoder12Rule W E₁ E₂ P₁₂ prior C y)) :
    (∃ p₂' : MsgCode E₂, (g.1, p₂'.1) ∈ P₁₂.op ∧ p₂' ≠ ⟨g.2, w₂⟩ ∧
      syncJointLikelihood W E₁ E₂ prior g (C.1 ⟨g.1, w₁⟩) (C.2 ⟨g.2, w₂⟩) y ≤
        syncJointLikelihood W E₁ E₂ prior (g.1, p₂'.1) (C.1 ⟨g.1, w₁⟩) (C.2 p₂') y) ∨
    (∃ p₁' : MsgCode E₁, (p₁'.1, g.2) ∈ P₁₂.op ∧ p₁' ≠ ⟨g.1, w₁⟩ ∧
      syncJointLikelihood W E₁ E₂ prior g (C.1 ⟨g.1, w₁⟩) (C.2 ⟨g.2, w₂⟩) y ≤
        syncJointLikelihood W E₁ E₂ prior (p₁'.1, g.2) (C.1 p₁') (C.2 ⟨g.2, w₂⟩) y) ∨
    (∃ p₁' : MsgCode E₁, ∃ p₂' : MsgCode E₂,
      (p₁'.1, p₂'.1) ∈ P₁₂.op ∧ p₁' ≠ ⟨g.1, w₁⟩ ∧ p₂' ≠ ⟨g.2, w₂⟩ ∧
      syncJointLikelihood W E₁ E₂ prior g (C.1 ⟨g.1, w₁⟩) (C.2 ⟨g.2, w₂⟩) y ≤
        syncJointLikelihood W E₁ E₂ prior (p₁'.1, p₂'.1) (C.1 p₁') (C.2 p₂') y) ∨
    (∃ gTilde : G₁ × G₂, (gTilde ∈ P₁₂.margin ∨ gTilde ∈ P₁₂.collision) ∧ gTilde.1 = g.1 ∧
      syncJointLikelihood W E₁ E₂ prior g (C.1 ⟨g.1, w₁⟩) (C.2 ⟨g.2, w₂⟩) y ≤
        syncJointThreshOne W E₁ E₂ prior gTilde (C.1 ⟨g.1, w₁⟩) y) ∨
    (∃ gTilde : G₁ × G₂, (gTilde ∈ P₁₂.margin ∨ gTilde ∈ P₁₂.collision) ∧ gTilde.2 = g.2 ∧
      syncJointLikelihood W E₁ E₂ prior g (C.1 ⟨g.1, w₁⟩) (C.2 ⟨g.2, w₂⟩) y ≤
        syncJointThreshTwo W E₁ E₂ prior gTilde (C.2 ⟨g.2, w₂⟩) y) ∨
    (∃ gTilde : G₁ × G₂, (gTilde ∈ P₁₂.margin ∨ gTilde ∈ P₁₂.collision) ∧
      syncJointLikelihood W E₁ E₂ prior g (C.1 ⟨g.1, w₁⟩) (C.2 ⟨g.2, w₂⟩) y ≤
        syncJointThreshEmpty W E₁ E₂ prior gTilde y) := by
  let p₁ : MsgCode E₁ := ⟨g.1, w₁⟩; let p₂ : MsgCode E₂ := ⟨g.2, w₂⟩
  let S := syncJointConstraintSet W E₁ E₂ P₁₂ prior C y
  rw [regionErrorEvent_of_mem_op P₁₂ hg, subDecoder12Rule_def] at herr
  change (if hS : S.Nonempty then _ else DecoderDecision.collision) ≠
    DecoderDecision.decoded (p₁, p₂) at herr
  by_cases hmem : (p₁, p₂) ∈ S
  · have hS : S.Nonempty := ⟨(p₁, p₂), hmem⟩
    simp only [hS, ↓reduceDIte, ne_eq, DecoderDecision.decoded.injEq] at herr
    let score : MsgCode E₁ × MsgCode E₂ → ℝ := fun cand ↦
      syncJointLikelihood W E₁ E₂ prior (cand.1.1, cand.2.1) (C.1 cand.1) (C.2 cand.2) y
    let cand := finsetArgmax S hS score
    have hcand_op : (cand.1.1, cand.2.1) ∈ P₁₂.op :=
      ((mem_syncJointConstraintSet_iff W E₁ E₂ P₁₂ prior C y cand).mp
        (finsetArgmax_mem S hS score)).1
    have hle : score (p₁, p₂) ≤ score cand := le_score_finsetArgmax S hS score hmem
    change syncJointLikelihood W E₁ E₂ prior g (C.1 p₁) (C.2 p₂) y ≤
      syncJointLikelihood W E₁ E₂ prior (cand.1.1, cand.2.1) (C.1 cand.1) (C.2 cand.2) y at hle
    by_cases h1 : cand.1 = p₁ <;> by_cases h2 : cand.2 = p₂
    · exact False.elim (herr (Prod.ext h1 h2))
    · exact Or.inl ⟨cand.2, by simpa [h1, p₁] using hcand_op, h2, by simpa [h1, p₁] using hle⟩
    · exact Or.inr (Or.inl
        ⟨cand.1, by simpa [h2, p₂] using hcand_op, h1, by simpa [h2, p₂] using hle⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨cand.1, cand.2, hcand_op, h1, h2, hle⟩))
  · rw [mem_syncJointConstraintSet_iff] at hmem; push Not at hmem
    obtain ⟨gTilde, hgTilde, hfail⟩ := hmem (by simpa [p₁, p₂] using hg)
    by_cases h0 : syncJointLikelihood W E₁ E₂ prior g (C.1 p₁) (C.2 p₂) y ≤
        syncJointThreshEmpty W E₁ E₂ prior gTilde y
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨gTilde, hgTilde, h0⟩))))
    · have h12 := hfail (by simpa [p₁, p₂] using lt_of_not_ge h0)
      by_cases h1 : gTilde.1 = g.1 ∧ syncJointLikelihood W E₁ E₂ prior g (C.1 p₁) (C.2 p₂) y ≤
          syncJointThreshOne W E₁ E₂ prior gTilde (C.1 p₁) y
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨gTilde, hgTilde, h1.1, h1.2⟩)))
      · push Not at h1
        obtain ⟨hg2, h2le⟩ := h12 fun hg1 ↦ by simpa [p₁, p₂] using h1 (by simpa [p₁] using hg1)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨gTilde, hgTilde, by simpa [p₂] using hg2, by simpa [p₁, p₂] using h2le⟩))))

/-- Margin/collision-region error decomposition for `subDecoder12Rule` into the three Case
`{1}`, `{2}`, `{}` miss-detection events. -/
theorem regionErrorEvent_subDecoder12_of_mem_nonop [Fintype G₁] [Fintype G₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂))
    (C : SyncCodebook E₁ E₂) (y : Fin N → Y)
    {g : G₁ × G₂} (hg : g ∈ P₁₂.margin ∨ g ∈ P₁₂.collision)
    (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2))
    (herr : regionErrorEvent P₁₂ g (⟨g.1, w₁⟩, ⟨g.2, w₂⟩)
      (subDecoder12Rule W E₁ E₂ P₁₂ prior C y)) :
    (∃ p₂' : MsgCode E₂, (g.1, p₂'.1) ∈ P₁₂.op ∧ p₂' ≠ ⟨g.2, w₂⟩ ∧
      syncJointThreshOne W E₁ E₂ prior g (C.1 ⟨g.1, w₁⟩) y <
        syncJointLikelihood W E₁ E₂ prior (g.1, p₂'.1) (C.1 ⟨g.1, w₁⟩) (C.2 p₂') y) ∨
    (∃ p₁' : MsgCode E₁, (p₁'.1, g.2) ∈ P₁₂.op ∧ p₁' ≠ ⟨g.1, w₁⟩ ∧
      syncJointThreshTwo W E₁ E₂ prior g (C.2 ⟨g.2, w₂⟩) y <
        syncJointLikelihood W E₁ E₂ prior (p₁'.1, g.2) (C.1 p₁') (C.2 ⟨g.2, w₂⟩) y) ∨
    (∃ p₁' : MsgCode E₁, ∃ p₂' : MsgCode E₂,
      (p₁'.1, p₂'.1) ∈ P₁₂.op ∧ p₁' ≠ ⟨g.1, w₁⟩ ∧ p₂' ≠ ⟨g.2, w₂⟩ ∧
      syncJointThreshEmpty W E₁ E₂ prior g y <
        syncJointLikelihood W E₁ E₂ prior (p₁'.1, p₂'.1) (C.1 p₁') (C.2 p₂') y) := by
  let p₁ : MsgCode E₁ := ⟨g.1, w₁⟩; let p₂ : MsgCode E₂ := ⟨g.2, w₂⟩
  have hnc : subDecoder12Rule W E₁ E₂ P₁₂ prior C y ≠ .collision := by
    rcases hg with hmar | hcol
    · rw [regionErrorEvent_of_mem_margin P₁₂ hmar] at herr; exact herr.1
    · rw [regionErrorEvent_of_mem_collision P₁₂ hcol] at herr; exact herr
  let S := syncJointConstraintSet W E₁ E₂ P₁₂ prior C y
  rw [subDecoder12Rule_def] at hnc
  change (if hS : S.Nonempty then _ else DecoderDecision.collision) ≠
    DecoderDecision.collision at hnc
  have hS : S.Nonempty := by by_contra hne; simp [hne] at hnc
  let score : MsgCode E₁ × MsgCode E₂ → ℝ := fun cand ↦
    syncJointLikelihood W E₁ E₂ prior (cand.1.1, cand.2.1) (C.1 cand.1) (C.2 cand.2) y
  let cand := finsetArgmax S hS score
  obtain ⟨hcand_op, hcand_tests⟩ := (mem_syncJointConstraintSet_iff W E₁ E₂ P₁₂ prior C y cand).mp
    (finsetArgmax_mem S hS score)
  obtain ⟨ht0, ht1, ht2⟩ := hcand_tests g hg
  have hg_not_op : g ∉ P₁₂.op :=
    hg.elim P₁₂.notMem_op_of_mem_margin P₁₂.notMem_op_of_mem_collision
  have hne_pair : cand ≠ (p₁, p₂) := fun heq ↦ hg_not_op <| by
    have : (cand.1.1, cand.2.1) = g := by simp [heq, p₁, p₂]
    rwa [this] at hcand_op
  by_cases h1 : cand.1 = p₁ <;> by_cases h2 : cand.2 = p₂
  · exact False.elim (hne_pair (Prod.ext h1 h2))
  · exact Or.inl ⟨cand.2, by simpa [h1, p₁] using hcand_op, h2,
      by simpa [h1, p₁] using ht1 (by simp [h1, p₁])⟩
  · exact Or.inr (Or.inl ⟨cand.1, by simpa [h2, p₂] using hcand_op, h1,
      by simpa [h2, p₂] using ht2 (by simp [h2, p₂])⟩)
  · exact Or.inr (Or.inr ⟨cand.1, cand.2, hcand_op, h1, h2, ht0⟩)

/-- Case `{1}` collision indicator expectation under coding vector `g` against `gTilde`. -/
def jointColl1Sum [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) : ℝ := by
  classical
  exact syncJointChanExp W E₁ E₂ g fun x₁ x₂ y ↦
    if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
      syncJointThreshOne W E₁ E₂ prior gTilde x₁ y then 1 else 0

lemma jointColl1Sum_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) :
    jointColl1Sum W E₁ E₂ prior g gTilde = by
      classical
      exact syncJointChanExp W E₁ E₂ g fun x₁ x₂ y ↦
        if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
          syncJointThreshOne W E₁ E₂ prior gTilde x₁ y then 1 else 0 := by
  rw [jointColl1Sum]

/-- Case `{2}` collision indicator expectation under coding vector `g` against `gTilde`. -/
def jointColl2Sum [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) : ℝ := by
  classical
  exact syncJointChanExp W E₁ E₂ g fun x₁ x₂ y ↦
    if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
      syncJointThreshTwo W E₁ E₂ prior gTilde x₂ y then 1 else 0

lemma jointColl2Sum_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) :
    jointColl2Sum W E₁ E₂ prior g gTilde = by
      classical
      exact syncJointChanExp W E₁ E₂ g fun x₁ x₂ y ↦
        if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
          syncJointThreshTwo W E₁ E₂ prior gTilde x₂ y then 1 else 0 := by
  rw [jointColl2Sum]

/-- Case `{}` collision indicator expectation under coding vector `g` against `gTilde`. -/
def jointColl0Sum [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) : ℝ := by
  classical
  exact syncJointChanExp W E₁ E₂ g fun x₁ x₂ y ↦
    if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
      syncJointThreshEmpty W E₁ E₂ prior gTilde y then 1 else 0

lemma jointColl0Sum_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) :
    jointColl0Sum W E₁ E₂ prior g gTilde = by
      classical
      exact syncJointChanExp W E₁ E₂ g fun x₁ x₂ y ↦
        if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
          syncJointThreshEmpty W E₁ E₂ prior gTilde y then 1 else 0 := by
  rw [jointColl0Sum]

/-- Case `{1}` miss-detection sum under change of measure for `gOp ∈ P₁₂.op` and `g`. -/
def jointMiss1Sum [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (gOp g : G₁ × G₂) : ℝ :=
  syncJointMissExp E₁ E₂ gOp (fun x₁ _ y ↦ (syncCondOutGivenX1PMF W E₂ g.2 x₁ y).toReal)
    fun x₁ x₂ y ↦ syncJointThreshOne W E₁ E₂ prior g x₁ y <
      syncJointLikelihood W E₁ E₂ prior gOp x₁ x₂ y

lemma jointMiss1Sum_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (gOp g : G₁ × G₂) :
    jointMiss1Sum W E₁ E₂ prior gOp g =
      syncJointMissExp E₁ E₂ gOp (fun x₁ _ y ↦ (syncCondOutGivenX1PMF W E₂ g.2 x₁ y).toReal)
        fun x₁ x₂ y ↦ syncJointThreshOne W E₁ E₂ prior g x₁ y <
          syncJointLikelihood W E₁ E₂ prior gOp x₁ x₂ y := by
  rw [jointMiss1Sum]

/-- Case `{2}` miss-detection sum under change of measure for `gOp ∈ P₁₂.op` and `g`. -/
def jointMiss2Sum [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (gOp g : G₁ × G₂) : ℝ :=
  syncJointMissExp E₁ E₂ gOp (fun _ x₂ y ↦ (syncCondOutGivenX2PMF W E₁ g.1 x₂ y).toReal)
    fun x₁ x₂ y ↦ syncJointThreshTwo W E₁ E₂ prior g x₂ y <
      syncJointLikelihood W E₁ E₂ prior gOp x₁ x₂ y

lemma jointMiss2Sum_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (gOp g : G₁ × G₂) :
    jointMiss2Sum W E₁ E₂ prior gOp g =
      syncJointMissExp E₁ E₂ gOp (fun _ x₂ y ↦ (syncCondOutGivenX2PMF W E₁ g.1 x₂ y).toReal)
        fun x₁ x₂ y ↦ syncJointThreshTwo W E₁ E₂ prior g x₂ y <
          syncJointLikelihood W E₁ E₂ prior gOp x₁ x₂ y := by
  rw [jointMiss2Sum]

/-- Case `{}` miss-detection sum under change of measure for `gOp ∈ P₁₂.op` and `g`. -/
def jointMiss0Sum [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (gOp g : G₁ × G₂) : ℝ :=
  syncJointMissExp E₁ E₂ gOp (fun _ _ y ↦ (syncMarginalOutPMF W E₁ E₂ g y).toReal)
    fun x₁ x₂ y ↦ syncJointThreshEmpty W E₁ E₂ prior g y <
      syncJointLikelihood W E₁ E₂ prior gOp x₁ x₂ y

lemma jointMiss0Sum_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (gOp g : G₁ × G₂) :
    jointMiss0Sum W E₁ E₂ prior gOp g =
      syncJointMissExp E₁ E₂ gOp (fun _ _ y ↦ (syncMarginalOutPMF W E₁ E₂ g y).toReal)
        fun x₁ x₂ y ↦ syncJointThreshEmpty W E₁ E₂ prior g y <
          syncJointLikelihood W E₁ E₂ prior gOp x₁ x₂ y := by
  rw [jointMiss0Sum]

/-- Ensemble RCU bound for Case `{1}` incorrect decoding. -/
theorem rcu_expect_one_le [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    [DecidableEq G₁] [DecidableEq G₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂))
    (g : G₁ × G₂) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) :
    (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        ∑ y : Fin N → Y, by
          classical
          exact if ∃ p₂' : MsgCode E₂, (g.1, p₂'.1) ∈ P₁₂.op ∧ p₂' ≠ ⟨g.2, w₂⟩ ∧
              syncJointLikelihood W E₁ E₂ prior g (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y ≤
                syncJointLikelihood W E₁ E₂ prior (g.1, p₂'.1) (C₁ ⟨g.1, w₁⟩) (C₂ p₂') y
            then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0) ≤
    syncJointChanExp W E₁ E₂ g fun x₁ x₂ y ↦ min 1 (∑ gTilde ∈ P₁₂.op, by
      classical
      exact if gTilde.1 = g.1 then (2 : ℝ) ^ ((N : ℝ) * E₂.rate gTilde.2) *
        rcuJointProbOne W E₁ E₂ prior g gTilde x₁ x₂ y else 0) := by
  classical
  have hin : ∀ x₁ : Fin N → X₁,
      (∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        ∑ y : Fin N → Y,
          if ∃ p₂' : MsgCode E₂, (g.1, p₂'.1) ∈ P₁₂.op ∧ p₂' ≠ ⟨g.2, w₂⟩ ∧
              syncJointLikelihood W E₁ E₂ prior g x₁ (C₂ ⟨g.2, w₂⟩) y ≤
                syncJointLikelihood W E₁ E₂ prior (g.1, p₂'.1) x₁ (C₂ p₂') y
          then (syncBlockChannel W N x₁ (C₂ ⟨g.2, w₂⟩) y).toReal else 0) ≤
      ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
        (E₂.wordPMF g.2 x₂).toReal * (syncBlockChannel W N x₁ x₂ y).toReal *
          min 1 (∑ gTilde ∈ P₁₂.op, if gTilde.1 = g.1 then
            (2 : ℝ) ^ ((N : ℝ) * E₂.rate gTilde.2) *
              rcuJointProbOne W E₁ E₂ prior g gTilde x₁ x₂ y else 0) := fun x₁ ↦ by
    refine (userCodebook_rcu_le E₂ ⟨g.2, w₂⟩ (fun g₂' ↦ (g.1, g₂') ∈ P₁₂.op)
      (fun g₂' x₂ x₂' y ↦ syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
        syncJointLikelihood W E₁ E₂ prior (g.1, g₂') x₁ x₂' y)
      (fun x₂ y ↦ (syncBlockChannel W N x₁ x₂ y).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg)).trans_eq ?_
    refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    congr 2; simp_rw [← rcuJointProbOne_def]
    exact sum_filter_fst_eq P₁₂.op g.1 fun p ↦
      (2 : ℝ) ^ ((N : ℝ) * E₂.rate p.2) * rcuJointProbOne W E₁ E₂ prior g p x₁ x₂ y
  refine (Finset.sum_le_sum fun C₁ _ ↦
    mul_le_mul_of_nonneg_left (hin (C₁ ⟨g.1, w₁⟩)) ENNReal.toReal_nonneg).trans_eq ?_
  rw [sum_userCodebook_single_at E₁ ⟨g.1, w₁⟩ fun x₁ ↦
    ∑ x₂, ∑ y, (E₂.wordPMF g.2 x₂).toReal * (syncBlockChannel W N x₁ x₂ y).toReal *
      min 1 (∑ gTilde ∈ P₁₂.op, if gTilde.1 = g.1 then (2 : ℝ) ^ ((N : ℝ) * E₂.rate gTilde.2) *
        rcuJointProbOne W E₁ E₂ prior g gTilde x₁ x₂ y else 0)]
  rw [syncJointChanExp_def]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Ensemble RCU bound for Case `{2}` incorrect decoding. -/
theorem rcu_expect_two_le [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    [DecidableEq G₁] [DecidableEq G₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂))
    (g : G₁ × G₂) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) :
    (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        ∑ y : Fin N → Y, by
          classical
          exact if ∃ p₁' : MsgCode E₁, (p₁'.1, g.2) ∈ P₁₂.op ∧ p₁' ≠ ⟨g.1, w₁⟩ ∧
              syncJointLikelihood W E₁ E₂ prior g (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y ≤
                syncJointLikelihood W E₁ E₂ prior (p₁'.1, g.2) (C₁ p₁') (C₂ ⟨g.2, w₂⟩) y
            then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0) ≤
    syncJointChanExp W E₁ E₂ g fun x₁ x₂ y ↦ min 1 (∑ gTilde ∈ P₁₂.op, by
      classical
      exact if gTilde.2 = g.2 then (2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
        rcuJointProbTwo W E₁ E₂ prior g gTilde x₁ x₂ y else 0) := by
  classical
  have hin : ∀ x₂ : Fin N → X₂,
      (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
        ∑ y : Fin N → Y,
          if ∃ p₁' : MsgCode E₁, (p₁'.1, g.2) ∈ P₁₂.op ∧ p₁' ≠ ⟨g.1, w₁⟩ ∧
              syncJointLikelihood W E₁ E₂ prior g (C₁ ⟨g.1, w₁⟩) x₂ y ≤
                syncJointLikelihood W E₁ E₂ prior (p₁'.1, g.2) (C₁ p₁') x₂ y
          then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) x₂ y).toReal else 0) ≤
      ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
        (E₁.wordPMF g.1 x₁).toReal * (syncBlockChannel W N x₁ x₂ y).toReal *
          min 1 (∑ gTilde ∈ P₁₂.op, if gTilde.2 = g.2 then
            (2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
              rcuJointProbTwo W E₁ E₂ prior g gTilde x₁ x₂ y else 0) := fun x₂ ↦ by
    refine (userCodebook_rcu_le E₁ ⟨g.1, w₁⟩ (fun g₁' ↦ (g₁', g.2) ∈ P₁₂.op)
      (fun g₁' x₁ x₁' y ↦ syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
        syncJointLikelihood W E₁ E₂ prior (g₁', g.2) x₁' x₂ y)
      (fun x₁ y ↦ (syncBlockChannel W N x₁ x₂ y).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg)).trans_eq ?_
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    congr 2; simp_rw [← rcuJointProbTwo_def]
    exact sum_filter_snd_eq P₁₂.op g.2 fun p ↦
      (2 : ℝ) ^ ((N : ℝ) * E₁.rate p.1) * rcuJointProbTwo W E₁ E₂ prior g p x₁ x₂ y
  rw [sum_syncCodebook_comm]
  refine (Finset.sum_le_sum fun C₂ _ ↦
    mul_le_mul_of_nonneg_left (hin (C₂ ⟨g.2, w₂⟩)) ENNReal.toReal_nonneg).trans_eq ?_
  rw [sum_userCodebook_single_at E₂ ⟨g.2, w₂⟩ fun x₂ ↦
    ∑ x₁, ∑ y, (E₁.wordPMF g.1 x₁).toReal * (syncBlockChannel W N x₁ x₂ y).toReal *
      min 1 (∑ gTilde ∈ P₁₂.op, if gTilde.2 = g.2 then (2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
        rcuJointProbTwo W E₁ E₂ prior g gTilde x₁ x₂ y else 0)]
  rw [syncJointChanExp_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Ensemble RCU bound for Case `{}` incorrect decoding. -/
theorem rcu_expect_empty_le [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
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
                syncJointLikelihood W E₁ E₂ prior g (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y ≤
                  syncJointLikelihood W E₁ E₂ prior (p₁'.1, p₂'.1) (C₁ p₁') (C₂ p₂') y
            then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0) ≤
    syncJointChanExp W E₁ E₂ g fun x₁ x₂ y ↦ min 1 (∑ gTilde ∈ P₁₂.op,
      (2 : ℝ) ^ ((N : ℝ) * (E₁.rate gTilde.1 + E₂.rate gTilde.2)) *
        rcuJointProbEmpty W E₁ E₂ prior g gTilde x₁ x₂ y) := by
  classical
  let p₁ : MsgCode E₁ := ⟨g.1, w₁⟩; let p₂ : MsgCode E₂ := ⟨g.2, w₂⟩
  let T₁ : Finset (MsgCode E₁) := Finset.univ.erase p₁
  let T₂ : Finset (MsgCode E₂) := Finset.univ.erase p₂
  let μ₁T : PMF (∀ _ : T₁, Fin N → X₁) := PMF.pi fun j ↦ E₁.wordPMF j.1.1
  let μ₂T : PMF (∀ _ : T₂, Fin N → X₂) := PMF.pi fun j ↦ E₂.wordPMF j.1.1
  let μ₁₂T := channelJointPMF μ₁T fun _ ↦ μ₂T
  let S : Finset (T₁ × T₂) := Finset.univ.filter fun q ↦ (q.1.1.1, q.2.1.1) ∈ P₁₂.op
  have heqv : ∀ (C₁ : UserCodebook E₁) (C₂ : UserCodebook E₂) (y : Fin N → Y),
      (∃ p₁' : MsgCode E₁, ∃ p₂' : MsgCode E₂,
        (p₁'.1, p₂'.1) ∈ P₁₂.op ∧ p₁' ≠ p₁ ∧ p₂' ≠ p₂ ∧
          syncJointLikelihood W E₁ E₂ prior g (C₁ p₁) (C₂ p₂) y ≤
            syncJointLikelihood W E₁ E₂ prior (p₁'.1, p₂'.1) (C₁ p₁') (C₂ p₂') y) ↔
      ∃ q ∈ S, syncJointLikelihood W E₁ E₂ prior g (C₁ p₁) (C₂ p₂) y ≤
        syncJointLikelihood W E₁ E₂ prior (q.1.1.1, q.2.1.1) (C₁ q.1.1) (C₂ q.2.1) y :=
    fun C₁ C₂ y ↦
      ⟨fun ⟨p₁', p₂', hop, h1, h2, hle⟩ ↦ ⟨(⟨p₁', Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩,
          ⟨p₂', Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hop⟩, hle⟩,
       fun ⟨⟨⟨p₁', h1⟩, ⟨p₂', h2⟩⟩, hq, hle⟩ ↦ ⟨p₁', p₂', (Finset.mem_filter.mp hq).2,
          (Finset.mem_erase.mp h1).1, (Finset.mem_erase.mp h2).1, hle⟩⟩
  have h1 : (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        ∑ y : Fin N → Y, by
          classical
          exact if ∃ p₁' : MsgCode E₁, ∃ p₂' : MsgCode E₂, (p₁'.1, p₂'.1) ∈ P₁₂.op ∧
              p₁' ≠ ⟨g.1, w₁⟩ ∧ p₂' ≠ ⟨g.2, w₂⟩ ∧
              syncJointLikelihood W E₁ E₂ prior g (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y ≤
                syncJointLikelihood W E₁ E₂ prior (p₁'.1, p₂'.1) (C₁ p₁') (C₂ p₂') y
          then (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) (C₂ ⟨g.2, w₂⟩) y).toReal else 0) =
      ∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        ∑ y : Fin N → Y, if ∃ q ∈ S, syncJointLikelihood W E₁ E₂ prior g (C₁ p₁) (C₂ p₂) y ≤
            syncJointLikelihood W E₁ E₂ prior (q.1.1.1, q.2.1.1) (C₁ q.1.1) (C₂ q.2.1) y
          then (syncBlockChannel W N (C₁ p₁) (C₂ p₂) y).toReal else 0 :=
    Finset.sum_congr rfl fun C₁ _ ↦ congrArg _ (Finset.sum_congr rfl fun C₂ _ ↦ congrArg _
      (Finset.sum_congr rfl fun y _ ↦ if_congr (heqv C₁ C₂ y) rfl rfl))
  rw [h1]
  rw [sum_syncCodebook_split_at E₁ E₂ p₁ p₂ fun x₁ x₂ ω ↦
    ∑ y : Fin N → Y, if ∃ q ∈ S, syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
      syncJointLikelihood W E₁ E₂ prior (q.1.1.1, q.2.1.1) (ω.1 q.1) (ω.2 q.2) y
    then (syncBlockChannel W N x₁ x₂ y).toReal else 0]
  rw [syncJointChanExp_def]
  refine Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦ ?_
  have hrw : ((E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
      ∑ ω : (∀ _ : T₁, Fin N → X₁) × (∀ _ : T₂, Fin N → X₂), (μ₁₂T ω).toReal *
        ∑ y : Fin N → Y, if ∃ q ∈ S, syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
          syncJointLikelihood W E₁ E₂ prior (q.1.1.1, q.2.1.1) (ω.1 q.1) (ω.2 q.2) y
        then (syncBlockChannel W N x₁ x₂ y).toReal else 0) =
      ∑ y : Fin N → Y, (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
        (syncBlockChannel W N x₁ x₂ y).toReal *
        ∑ ω : (∀ _ : T₁, Fin N → X₁) × (∀ _ : T₂, Fin N → X₂), (μ₁₂T ω).toReal *
          if ∃ q ∈ S, syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
            syncJointLikelihood W E₁ E₂ prior (q.1.1.1, q.2.1.1) (ω.1 q.1) (ω.2 q.2) y
          then 1 else 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
  change _ ≤ _; rw [show (E₁.wordPMF p₁.1 x₁).toReal = (E₁.wordPMF g.1 x₁).toReal from rfl,
    show (E₂.wordPMF p₂.1 x₂).toReal = (E₂.wordPMF g.2 x₂).toReal from rfl, hrw]
  refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
  let Q : (T₁ × T₂) → ((∀ _ : T₁, Fin N → X₁) × (∀ _ : T₂, Fin N → X₂)) → Prop := fun q ω ↦
    syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
      syncJointLikelihood W E₁ E₂ prior (q.1.1.1, q.2.1.1) (ω.1 q.1) (ω.2 q.2) y
  refine (sum_toReal_mul_ite_exists μ₁₂T S Q).trans (min_le_min_left 1 ?_)
  have hsingle : ∀ q ∈ S, (∑ ω : (∀ _ : T₁, Fin N → X₁) × (∀ _ : T₂, Fin N → X₂),
      (μ₁₂T ω).toReal * if Q q ω then 1 else 0) =
      rcuJointProbEmpty W E₁ E₂ prior g (q.1.1.1, q.2.1.1) x₁ x₂ y := fun q _ ↦ by
    rw [Fintype.sum_prod_type]
    simp_rw [μ₁₂T, μ₁T, channelJointPMF_apply, ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum]
    dsimp only [Q]
    rw [sum_pi_toReal_single (fun j : T₁ ↦ E₁.wordPMF j.1.1) q.1
      (fun x₁' ↦ ∑ CT₂ : ∀ _ : T₂, Fin N → X₂, (μ₂T CT₂).toReal *
        if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
          syncJointLikelihood W E₁ E₂ prior (q.1.1.1, q.2.1.1) x₁' (CT₂ q.2) y then 1 else 0)]
    have h2' : ∀ x₁' : Fin N → X₁, (∑ CT₂ : ∀ _ : T₂, Fin N → X₂, (μ₂T CT₂).toReal *
        if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
          syncJointLikelihood W E₁ E₂ prior (q.1.1.1, q.2.1.1) x₁' (CT₂ q.2) y then 1 else 0) =
        ∑ x₂' : Fin N → X₂, (E₂.wordPMF q.2.1.1 x₂').toReal *
          if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
            syncJointLikelihood W E₁ E₂ prior (q.1.1.1, q.2.1.1) x₁' x₂' y then 1 else 0 :=
      fun x₁' ↦ by
        dsimp only [μ₂T]
        exact sum_pi_toReal_single (fun j : T₂ ↦ E₂.wordPMF j.1.1) q.2
          (fun x₂' ↦ if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
            syncJointLikelihood W E₁ E₂ prior (q.1.1.1, q.2.1.1) x₁' x₂' y then 1 else 0)
    simp_rw [h2', Finset.mul_sum, rcuJointProbEmpty_def]
    exact Finset.sum_congr rfl fun x₁' _ ↦ Finset.sum_congr rfl fun x₂' _ ↦ by split_ifs <;> ring
  rw [Finset.sum_congr rfl hsingle]
  have hS : (∑ q ∈ S, rcuJointProbEmpty W E₁ E₂ prior g (q.1.1.1, q.2.1.1) x₁ x₂ y) =
      ∑ q₁ ∈ T₁, ∑ q₂ ∈ T₂, if (q₁.1, q₂.1) ∈ P₁₂.op then
        rcuJointProbEmpty W E₁ E₂ prior g (q₁.1, q₂.1) x₁ x₂ y else 0 := by
    simp only [S, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_coe_sort T₁ fun q₁ ↦ ∑ q₂ : T₂, if (q₁.1, q₂.1.1) ∈ P₁₂.op then
      rcuJointProbEmpty W E₁ E₂ prior g (q₁.1, q₂.1.1) x₁ x₂ y else 0]
    exact Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_coe_sort T₂ fun q₂ ↦
      if (q₁.1, q₂.1) ∈ P₁₂.op then rcuJointProbEmpty W E₁ E₂ prior g (q₁.1, q₂.1) x₁ x₂ y else 0
  rw [hS]
  convert sum_msgCode_pred_empty_le E₁ E₂ P₁₂ T₁ T₂
    (fun g₁ g₂ ↦ rcuJointProbEmpty_nonneg W E₁ E₂ prior g (g₁, g₂) x₁ x₂ y)

end JointCases
end Papers.arxiv_2511_17718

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

public import Papers.arxiv_2511_17718.SyncJointRules

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Codebook Ensemble Averaging Identities and RCU Expectation Tools for `D_{12}`

Provides single-user and two-user codebook averaging lemmas (`sum_userCodebook_*`,
`sum_syncCodebook_*`), generic random-coding union and miss-detection ensemble bounds
(`userCodebook_rcu_le`, `userCodebook_miss_le`, `sum_syncCodebook_miss_pair`), and expectation
operators (`syncJointChanExp`, `syncJointMissExp`) supporting Appendix A of
Mirhosseini and Luo (`arXiv:2511.17718v2`).

## Main declarations

- `Papers.arxiv_2511_17718.sum_userCodebook_single_at`,
  `Papers.arxiv_2511_17718.sum_userCodebook_pair_ne`,
  `Papers.arxiv_2511_17718.sum_userCodebook_split_at`,
  `Papers.arxiv_2511_17718.sum_syncCodebook_split_at`.
- `Papers.arxiv_2511_17718.sum_msgCode_pred_le`,
  `Papers.arxiv_2511_17718.sum_msgCode_pred_empty_le`,
  `Papers.arxiv_2511_17718.userCodebook_rcu_le`,
  `Papers.arxiv_2511_17718.userCodebook_miss_le`.
- `Papers.arxiv_2511_17718.syncJointChanExp`,
  `Papers.arxiv_2511_17718.syncJointMissExp`,
  `Papers.arxiv_2511_17718.sum_syncCodebook_miss_pair`,
  `Papers.arxiv_2511_17718.pmfExpect_syncCodebook_eq`,
  `Papers.arxiv_2511_17718.sum_syncCodebook_comm`,
  `Papers.arxiv_2511_17718.sum_syncCodebook_add3`,
  `Papers.arxiv_2511_17718.sum_syncCodebook_add6`.

## Source correspondence

In `ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`):
- Appendix A (`\label{AppGEP12}`, lines 424–544): ensemble averaging over independent random
  codebooks and RCU / miss-detection union bounds.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

section CodebookEnsembleTools

variable {X₁ G₁ X₂ G₂ Y : Type*} {N : ℕ}

private lemma ite_exists_mem_le_sum {β : Type*} (s : Finset β) (Q : β → Prop)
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

/-- Marginalizing `userCodebookPMF` onto a single message-code pair `p₀`. -/
theorem sum_userCodebook_single_at [Fintype G₁] [DecidableEq G₁] [Fintype X₁]
    (E : CodeEnsemble X₁ G₁ N) (p₀ : MsgCode E) (φ : (Fin N → X₁) → ℝ) :
    (∑ C : UserCodebook E, (E.userCodebookPMF C).toReal * φ (C p₀)) =
      ∑ x : Fin N → X₁, (E.wordPMF p₀.1 x).toReal * φ x := by
  rw [CodeEnsemble.userCodebookPMF_def]
  exact sum_pi_toReal_single (fun p : MsgCode E ↦ E.wordPMF p.1) p₀ φ

/-- Marginalizing `userCodebookPMF` onto two distinct message-code pairs `p₀ ≠ p₁`. -/
theorem sum_userCodebook_pair_ne [Fintype G₁] [DecidableEq G₁] [Fintype X₁]
    (E : CodeEnsemble X₁ G₁ N) {p₀ p₁ : MsgCode E} (hne : p₀ ≠ p₁)
    (φ : (Fin N → X₁) → (Fin N → X₁) → ℝ) :
    (∑ C : UserCodebook E, (E.userCodebookPMF C).toReal * φ (C p₀) (C p₁)) =
      ∑ x₀ : Fin N → X₁, ∑ x₁ : Fin N → X₁,
        (E.wordPMF p₀.1 x₀).toReal * (E.wordPMF p₁.1 x₁).toReal * φ x₀ x₁ := by
  rw [CodeEnsemble.userCodebookPMF_def]
  exact sum_pi_toReal_pair_ne (fun p : MsgCode E ↦ E.wordPMF p.1) hne φ

/-- Splitting an expectation over `UserCodebook E` into the codeword at `p₀` and all remaining
message-code pairs in `univ.erase p₀`. -/
theorem sum_userCodebook_split_at [Fintype G₁] [DecidableEq G₁] [Fintype X₁]
    (E : CodeEnsemble X₁ G₁ N) (p₀ : MsgCode E)
    (φ : (Fin N → X₁) →
      (∀ _ : (Finset.univ.erase p₀ : Finset (MsgCode E)), Fin N → X₁) → ℝ) :
    (∑ C : UserCodebook E, (E.userCodebookPMF C).toReal * φ (C p₀) (fun j ↦ C j.1)) =
      ∑ x : Fin N → X₁,
        ∑ CT : (∀ _ : (Finset.univ.erase p₀ : Finset (MsgCode E)), Fin N → X₁),
          (E.wordPMF p₀.1 x).toReal *
            (PMF.pi (fun j : (Finset.univ.erase p₀ : Finset (MsgCode E)) ↦
              E.wordPMF j.1.1) CT).toReal * φ x CT := by
  have hDisj : Disjoint ({p₀} : Finset (MsgCode E)) (Finset.univ.erase p₀) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase p₀ _)
  rw [CodeEnsemble.userCodebookPMF_def]
  have h := sum_pi_toReal_disjoint_sets (fun p : MsgCode E ↦ E.wordPMF p.1) hDisj
    (fun xS CT ↦ φ (xS ⟨p₀, Finset.mem_singleton_self p₀⟩) CT)
  dsimp only at h; rw [h]
  let e : (Fin N → X₁) ≃ ∀ _ : ({p₀} : Finset (MsgCode E)), Fin N → X₁ :=
    { toFun := fun x _ ↦ x
      invFun := fun xS ↦ xS ⟨p₀, Finset.mem_singleton_self p₀⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun xS ↦ by funext ⟨i, hi⟩; cases Finset.mem_singleton.mp hi; rfl }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun CT _ ↦ ?_
  rw [toReal_pi_apply, Finset.prod_eq_single ⟨p₀, Finset.mem_singleton_self p₀⟩]
  · rfl
  · intro ⟨j, hj⟩ _ hjne; exact False.elim (hjne (Subtype.ext (Finset.mem_singleton.mp hj)))
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Splitting a joint expectation over `UserCodebook E₁` and `UserCodebook E₂` at a target pair
`(p₁, p₂)`. -/
theorem sum_syncCodebook_split_at [Fintype G₁] [Fintype G₂] [Fintype X₁] [Fintype X₂]
    [DecidableEq G₁] [DecidableEq G₂] (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (p₁ : MsgCode E₁) (p₂ : MsgCode E₂)
    (φ : (Fin N → X₁) → (Fin N → X₂) →
      ((∀ _ : (Finset.univ.erase p₁ : Finset (MsgCode E₁)), Fin N → X₁) ×
       (∀ _ : (Finset.univ.erase p₂ : Finset (MsgCode E₂)), Fin N → X₂)) → ℝ) :
    (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        φ (C₁ p₁) (C₂ p₂) (fun j ↦ C₁ j.1, fun j ↦ C₂ j.1)) =
      ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂,
        (E₁.wordPMF p₁.1 x₁).toReal * (E₂.wordPMF p₂.1 x₂).toReal *
          ∑ ω : (∀ _ : (Finset.univ.erase p₁ : Finset (MsgCode E₁)), Fin N → X₁) ×
              (∀ _ : (Finset.univ.erase p₂ : Finset (MsgCode E₂)), Fin N → X₂),
            (channelJointPMF
              (PMF.pi fun j : (Finset.univ.erase p₁ : Finset (MsgCode E₁)) ↦ E₁.wordPMF j.1.1)
              (fun _ ↦ PMF.pi fun j : (Finset.univ.erase p₂ : Finset (MsgCode E₂)) ↦
                E₂.wordPMF j.1.1) ω).toReal * φ x₁ x₂ ω := by
  have h2 : ∀ C₁ : UserCodebook E₁,
      (∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        φ (C₁ p₁) (C₂ p₂) (fun j ↦ C₁ j.1, fun j ↦ C₂ j.1)) =
      ∑ x₂ : Fin N → X₂, ∑ CT₂, (E₂.wordPMF p₂.1 x₂).toReal *
        (PMF.pi (fun j : (Finset.univ.erase p₂ : Finset (MsgCode E₂)) ↦
          E₂.wordPMF j.1.1) CT₂).toReal * φ (C₁ p₁) x₂ (fun j ↦ C₁ j.1, CT₂) := fun C₁ ↦
    sum_userCodebook_split_at E₂ p₂ fun x₂ CT₂ ↦ φ (C₁ p₁) x₂ (fun j ↦ C₁ j.1, CT₂)
  simp_rw [h2]
  rw [sum_userCodebook_split_at E₁ p₁ fun x₁ CT₁ ↦ ∑ x₂, ∑ CT₂,
    (E₂.wordPMF p₂.1 x₂).toReal * (PMF.pi (fun j : (Finset.univ.erase p₂ : Finset (MsgCode E₂)) ↦
      E₂.wordPMF j.1.1) CT₂).toReal * φ x₁ x₂ (CT₁, CT₂)]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  conv_lhs => arg 2; ext CT₁; rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun CT₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun CT₂ _ ↦ ?_
  rw [channelJointPMF_apply, ENNReal.toReal_mul]; ring

/-- Bounding a sum over a subset `T : Finset (MsgCode E)` of a nonnegative function of `q.1` by
`∑ g, 2^{N r_g} f g`. -/
theorem sum_msgCode_pred_le [Fintype G₁]
    (E : CodeEnsemble X₁ G₁ N) (T : Finset (MsgCode E)) (P : G₁ → Prop) [DecidablePred P]
    {f : G₁ → ℝ} (hf : ∀ g, 0 ≤ f g) :
    (∑ q ∈ T, if P q.1 then f q.1 else 0) ≤
      ∑ g : G₁, if P g then (2 : ℝ) ^ ((N : ℝ) * E.rate g) * f g else 0 := by
  classical
  calc (∑ q ∈ T, if P q.1 then f q.1 else 0)
      ≤ ∑ q : MsgCode E, if P q.1 then f q.1 else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun q _ _ ↦ by
          by_cases h : P q.1 <;> simp [h, hf q.1]
    _ = ∑ g : G₁, ∑ _w : Fin (E.msgCount g), if P g then f g else 0 :=
        Fintype.sum_sigma (f := fun q : MsgCode E ↦ if P q.1 then f q.1 else 0)
    _ = ∑ g : G₁, if P g then (E.msgCount g : ℝ) * f g else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    _ ≤ ∑ g : G₁, if P g then (2 : ℝ) ^ ((N : ℝ) * E.rate g) * f g else 0 :=
        Finset.sum_le_sum fun g _ ↦ by
          split_ifs
          · exact mul_le_mul_of_nonneg_right (E.msgCount_le_two_rpow g) (hf g)
          · exact le_rfl

/-- Bounding a two-user product sum over `T₁ × T₂` restricted to `P₁₂.op` by
`∑ g ∈ P₁₂.op, 2^{N (r_{g₁} + r_{g₂})} f g₁ g₂`. -/
theorem sum_msgCode_pred_empty_le [Finite G₁] [Finite G₂]
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁₂ : RegionPartition (G₁ × G₂))
    (T₁ : Finset (MsgCode E₁)) (T₂ : Finset (MsgCode E₂))
    {f : G₁ → G₂ → ℝ} (hf : ∀ g₁ g₂, 0 ≤ f g₁ g₂) :
    (∑ q₁ ∈ T₁, ∑ q₂ ∈ T₂, by
      classical exact if (q₁.1, q₂.1) ∈ P₁₂.op then f q₁.1 q₂.1 else 0) ≤
      ∑ g ∈ P₁₂.op, (2 : ℝ) ^ ((N : ℝ) * (E₁.rate g.1 + E₂.rate g.2)) * f g.1 g.2 := by
  classical
  cases nonempty_fintype G₁
  cases nonempty_fintype G₂
  calc (∑ q₁ ∈ T₁, ∑ q₂ ∈ T₂, if (q₁.1, q₂.1) ∈ P₁₂.op then f q₁.1 q₂.1 else 0)
      ≤ ∑ q₁ : MsgCode E₁, ∑ q₂ : MsgCode E₂,
          if (q₁.1, q₂.1) ∈ P₁₂.op then f q₁.1 q₂.1 else 0 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T₁) fun q₁ _ _ ↦
          Finset.sum_nonneg fun q₂ _ ↦ by by_cases h : (q₁.1, q₂.1) ∈ P₁₂.op <;>
            simp [h, hf _ _]).trans (Finset.sum_le_sum fun q₁ _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T₂) fun q₂ _ _ ↦ by
            by_cases h : (q₁.1, q₂.1) ∈ P₁₂.op <;> simp [h, hf _ _])
    _ = ∑ g₁ : G₁, ∑ _w₁ : Fin (E₁.msgCount g₁), ∑ g₂ : G₂, ∑ _w₂ : Fin (E₂.msgCount g₂),
          if (g₁, g₂) ∈ P₁₂.op then f g₁ g₂ else 0 := by
        rw [Fintype.sum_sigma (f := fun q₁ : MsgCode E₁ ↦
          ∑ q₂ : MsgCode E₂, if (q₁.1, q₂.1) ∈ P₁₂.op then f q₁.1 q₂.1 else 0)]
        exact Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Fintype.sum_sigma (f := fun q₂ : MsgCode E₂ ↦
            if (g₁, q₂.1) ∈ P₁₂.op then f g₁ q₂.1 else 0)
    _ = ∑ g₁ : G₁, ∑ g₂ : G₂, if (g₁, g₂) ∈ P₁₂.op then
          (E₁.msgCount g₁ : ℝ) * (E₂.msgCount g₂ : ℝ) * f g₁ g₂ else 0 := by
        refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
        have hconst : (∑ _w₁ : Fin (E₁.msgCount g₁), ∑ g₂ : G₂, ∑ _w₂ : Fin (E₂.msgCount g₂),
              if (g₁, g₂) ∈ P₁₂.op then f g₁ g₂ else 0) = (E₁.msgCount g₁ : ℝ) *
            ∑ g₂ : G₂, ∑ _w₂ : Fin (E₂.msgCount g₂), if (g₁, g₂) ∈ P₁₂.op then f g₁ g₂ else 0 := by
          simp [Finset.sum_const, nsmul_eq_mul]
        rw [hconst, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g₂ _ ↦ by split_ifs <;> simp [mul_assoc]
    _ ≤ ∑ g₁ : G₁, ∑ g₂ : G₂, if (g₁, g₂) ∈ P₁₂.op then
          (2 : ℝ) ^ ((N : ℝ) * (E₁.rate g₁ + E₂.rate g₂)) * f g₁ g₂ else 0 :=
        Finset.sum_le_sum fun g₁ _ ↦ Finset.sum_le_sum fun g₂ _ ↦ by
          split_ifs
          · have h2 : (E₁.msgCount g₁ : ℝ) * (E₂.msgCount g₂ : ℝ) ≤
                (2 : ℝ) ^ ((N : ℝ) * (E₁.rate g₁ + E₂.rate g₂)) := by
              rw [mul_add, Real.rpow_add two_pos]
              exact mul_le_mul (E₁.msgCount_le_two_rpow g₁) (E₂.msgCount_le_two_rpow g₂)
                (Nat.cast_nonneg _) (Real.rpow_nonneg zero_le_two _)
            exact mul_le_mul_of_nonneg_right h2 (hf g₁ g₂)
          · exact le_rfl
    _ = ∑ g ∈ P₁₂.op, (2 : ℝ) ^ ((N : ℝ) * (E₁.rate g.1 + E₂.rate g.2)) * f g.1 g.2 := by
        have hop : P₁₂.op = Finset.univ.filter (· ∈ P₁₂.op) := by ext; simp
        conv_rhs => rw [hop, Finset.sum_filter, Fintype.sum_prod_type]

/-- Single-user random-coding union bound over `UserCodebook E` conditioned on `C p₀` and `y`. -/
theorem userCodebook_rcu_le [Fintype X₁] [Fintype G₁] [Fintype Y] [DecidableEq G₁]
    (E : CodeEnsemble X₁ G₁ N) (p₀ : MsgCode E) (P : G₁ → Prop) [DecidablePred P]
    (Q : G₁ → (Fin N → X₁) → (Fin N → X₁) → (Fin N → Y) → Prop)
    [∀ g x x' y, Decidable (Q g x x' y)] (q : (Fin N → X₁) → (Fin N → Y) → ℝ)
    (hq : ∀ x y, 0 ≤ q x y) :
    (∑ C : UserCodebook E, (E.userCodebookPMF C).toReal *
      ∑ y : Fin N → Y, by
        classical
        exact if ∃ p' : MsgCode E, P p'.1 ∧ p' ≠ p₀ ∧ Q p'.1 (C p₀) (C p') y then
          q (C p₀) y
        else 0) ≤
    ∑ x : Fin N → X₁, ∑ y : Fin N → Y, (E.wordPMF p₀.1 x).toReal * q x y *
      min 1 (∑ g' : G₁, if P g' then (2 : ℝ) ^ ((N : ℝ) * E.rate g') *
        ∑ x' : Fin N → X₁, if Q g' x x' y then (E.wordPMF g' x').toReal else 0 else 0) := by
  classical
  let T : Finset (MsgCode E) := Finset.univ.erase p₀
  let μT : PMF (∀ _ : T, Fin N → X₁) := PMF.pi fun j ↦ E.wordPMF j.1.1
  let s : Finset T := Finset.univ.filter fun j : T ↦ P j.1.1
  have hiff : ∀ C : UserCodebook E, ∀ y,
      (∃ p' : MsgCode E, P p'.1 ∧ p' ≠ p₀ ∧ Q p'.1 (C p₀) (C p') y) ↔
      (∃ j ∈ s, Q j.1.1 (C p₀) (C j.1) y) := fun C y ↦
    ⟨fun ⟨p', hP, hne, hQ⟩ ↦ ⟨⟨p', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p'⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, hQ⟩,
     fun ⟨⟨p', hp'⟩, hj, hQ⟩ ↦
        ⟨p', (Finset.mem_filter.mp hj).2, (Finset.mem_erase.mp hp').1, hQ⟩⟩
  have hex : ∀ C : UserCodebook E,
      (∑ y : Fin N → Y,
        if ∃ p' : MsgCode E, P p'.1 ∧ p' ≠ p₀ ∧ Q p'.1 (C p₀) (C p') y then q (C p₀) y else 0) =
      ∑ y : Fin N → Y,
        if ∃ j ∈ s, Q j.1.1 (C p₀) (C j.1) y then q (C p₀) y else 0 :=
    fun C ↦ Finset.sum_congr rfl fun y _ ↦ if_congr (hiff C y) rfl rfl
  simp_rw [hex]
  rw [sum_userCodebook_split_at E p₀ (fun x CT ↦
    ∑ y : Fin N → Y, if ∃ j ∈ s, Q j.1.1 x (CT j) y then q x y else 0)]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hrw : (∑ CT : ∀ _ : T, Fin N → X₁, (E.wordPMF p₀.1 x).toReal * (μT CT).toReal *
        ∑ y, if ∃ j ∈ s, Q j.1.1 x (CT j) y then q x y else 0) =
      ∑ y, (E.wordPMF p₀.1 x).toReal * q x y * ∑ CT : ∀ _ : T, Fin N → X₁,
        (μT CT).toReal * (if ∃ j ∈ s, Q j.1.1 x (CT j) y then 1 else 0) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun CT _ ↦ ?_; split_ifs <;> ring
  rw [hrw]
  refine Finset.sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg (hq x y))
  have hrcu := sum_toReal_mul_ite_exists μT s (fun j CT ↦ Q j.1.1 x (CT j) y)
  have hsingle : ∀ j ∈ s, (∑ CT : ∀ _ : T, Fin N → X₁,
      (μT CT).toReal * (if Q j.1.1 x (CT j) y then 1 else 0)) =
      ∑ x' : Fin N → X₁, if Q j.1.1 x x' y then (E.wordPMF j.1.1 x').toReal else 0 := by
    intro j _
    rw [sum_pi_toReal_single (fun j : T ↦ E.wordPMF j.1.1) j
      (fun x' ↦ if Q j.1.1 x x' y then (1 : ℝ) else 0)]
    exact Finset.sum_congr rfl fun x' _ ↦ by split_ifs <;> simp
  refine (hrcu.trans_eq (by rw [Finset.sum_congr rfl hsingle])).trans (min_le_min_left 1 ?_)
  let f : G₁ → ℝ := fun g' ↦ ∑ x' : Fin N → X₁, if Q g' x x' y then (E.wordPMF g' x').toReal else 0
  have hT : (∑ j ∈ s, f j.1.1) = ∑ p' ∈ T, if P p'.1 then f p'.1 else 0 := by
    change (∑ j ∈ Finset.univ.filter fun j : T ↦ P j.1.1, f j.1.1) = _
    rw [Finset.sum_filter, Finset.sum_coe_sort T (fun p' ↦ if P p'.1 then f p'.1 else 0)]
  rw [show (∑ j ∈ s, ∑ x', if Q j.1.1 x x' y then (E.wordPMF j.1.1 x').toReal else 0) =
      ∑ j ∈ s, f j.1.1 from rfl, hT]
  exact sum_msgCode_pred_le E T P fun g' ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Single-user miss-detection union bound over `UserCodebook E` with independent marginalization
over `C p₀` and `C p'`. -/
theorem userCodebook_miss_le [Fintype X₁] [Fintype G₁] [Fintype Y] [DecidableEq G₁]
    (E : CodeEnsemble X₁ G₁ N) (p₀ : MsgCode E) (P : G₁ → Prop) [DecidablePred P]
    (Q : G₁ → (Fin N → X₁) → (Fin N → Y) → Prop) [∀ g x y, Decidable (Q g x y)]
    (q : (Fin N → X₁) → (Fin N → Y) → ℝ) (hq : ∀ x y, 0 ≤ q x y) :
    (∑ C : UserCodebook E, (E.userCodebookPMF C).toReal *
      ∑ y : Fin N → Y, by
        classical
        exact if ∃ p' : MsgCode E, P p'.1 ∧ p' ≠ p₀ ∧ Q p'.1 (C p') y then
          q (C p₀) y
        else 0) ≤
    ∑ g' : G₁, if P g' then (2 : ℝ) ^ ((N : ℝ) * E.rate g') *
      ∑ x' : Fin N → X₁, ∑ y : Fin N → Y, (E.wordPMF g' x').toReal *
        (∑ x : Fin N → X₁, (E.wordPMF p₀.1 x).toReal * q x y) *
        (if Q g' x' y then 1 else 0) else 0 := by
  classical
  let T : Finset (MsgCode E) := Finset.univ.erase p₀
  have hpt : ∀ C : UserCodebook E,
      (∑ y : Fin N → Y,
        if ∃ p' : MsgCode E, P p'.1 ∧ p' ≠ p₀ ∧ Q p'.1 (C p') y then q (C p₀) y else 0) ≤
      ∑ p' ∈ T, ∑ y : Fin N → Y,
        if P p'.1 ∧ Q p'.1 (C p') y then q (C p₀) y else 0 := fun C ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have heqv : (∃ p' : MsgCode E, P p'.1 ∧ p' ≠ p₀ ∧ Q p'.1 (C p') y) ↔
        ∃ p' ∈ T, P p'.1 ∧ Q p'.1 (C p') y :=
      ⟨fun ⟨p', hP, hne, hQ⟩ ↦ ⟨p', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hP, hQ⟩,
       fun ⟨p', hp', hP, hQ⟩ ↦ ⟨p', hP, (Finset.mem_erase.mp hp').1, hQ⟩⟩
    rw [if_congr heqv rfl rfl]
    exact ite_exists_mem_le_sum T (fun p' ↦ P p'.1 ∧ Q p'.1 (C p') y) (hq (C p₀) y)
  have hsum1 :
      (∑ C : UserCodebook E, (E.userCodebookPMF C).toReal *
        ∑ y, if ∃ p' : MsgCode E, P p'.1 ∧ p' ≠ p₀ ∧ Q p'.1 (C p') y then q (C p₀) y else 0) ≤
      ∑ p' ∈ T, ∑ C : UserCodebook E, (E.userCodebookPMF C).toReal *
        ∑ y, if P p'.1 ∧ Q p'.1 (C p') y then q (C p₀) y else 0 := by
    refine (Finset.sum_le_sum fun C _ ↦
      mul_le_mul_of_nonneg_left (hpt C) ENNReal.toReal_nonneg).trans_eq ?_
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  let f : G₁ → ℝ := fun g' ↦
    ∑ x' : Fin N → X₁, ∑ y : Fin N → Y, (E.wordPMF g' x').toReal *
      (∑ x : Fin N → X₁, (E.wordPMF p₀.1 x).toReal * q x y) * (if Q g' x' y then 1 else 0)
  have heval : ∀ p' ∈ T,
      (∑ C : UserCodebook E, (E.userCodebookPMF C).toReal *
        ∑ y, if P p'.1 ∧ Q p'.1 (C p') y then q (C p₀) y else 0) =
      if P p'.1 then f p'.1 else 0 := fun p' hp' ↦ by
    rw [sum_userCodebook_pair_ne E (Finset.mem_erase.mp hp').1.symm
      (fun x x' ↦ ∑ y : Fin N → Y, if P p'.1 ∧ Q p'.1 x' y then q x y else 0)]
    by_cases hP : P p'.1
    · simp only [hP, true_and, ↓reduceIte, f]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
    · simp [hP]
  refine (hsum1.trans_eq (Finset.sum_congr rfl heval)).trans ?_
  exact sum_msgCode_pred_le E T P fun g' ↦ Finset.sum_nonneg fun x' _ ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hq x y)))
      (by split_ifs <;> norm_num)

/-- Joint channel expectation under `g : G₁ × G₂` of a function `f x₁ x₂ y`. -/
def syncJointChanExp [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (g : G₁ × G₂) (f : (Fin N → X₁) → (Fin N → X₂) → (Fin N → Y) → ℝ) : ℝ :=
  ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
    (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
      (syncBlockChannel W N x₁ x₂ y).toReal * f x₁ x₂ y

/-- Definitional unfolding of `syncJointChanExp`. -/
lemma syncJointChanExp_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (g : G₁ × G₂) (f : (Fin N → X₁) → (Fin N → X₂) → (Fin N → Y) → ℝ) :
    syncJointChanExp W E₁ E₂ g f =
      ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
        (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
          (syncBlockChannel W N x₁ x₂ y).toReal * f x₁ x₂ y := by
  rw [syncJointChanExp]

/-- Joint miss-detection expectation weighted by `q x₁ x₂ y` over candidate codewords under
`gOp` and indicator `Q`. -/
def syncJointMissExp [Fintype X₁] [Fintype X₂] [Fintype Y]
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (gOp : G₁ × G₂)
    (q : (Fin N → X₁) → (Fin N → X₂) → (Fin N → Y) → ℝ)
    (Q : (Fin N → X₁) → (Fin N → X₂) → (Fin N → Y) → Prop) : ℝ := by
  classical
  exact ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
    (E₁.wordPMF gOp.1 x₁).toReal * (E₂.wordPMF gOp.2 x₂).toReal * q x₁ x₂ y *
      if Q x₁ x₂ y then 1 else 0

/-- Definitional unfolding of `syncJointMissExp`. -/
lemma syncJointMissExp_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (gOp : G₁ × G₂)
    (q : (Fin N → X₁) → (Fin N → X₂) → (Fin N → Y) → ℝ)
    (Q : (Fin N → X₁) → (Fin N → X₂) → (Fin N → Y) → Prop) :
    syncJointMissExp E₁ E₂ gOp q Q = by
      classical
      exact ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
        (E₁.wordPMF gOp.1 x₁).toReal * (E₂.wordPMF gOp.2 x₂).toReal * q x₁ x₂ y *
          if Q x₁ x₂ y then 1 else 0 := by
  rw [syncJointMissExp]

/-- Pairwise miss-detection identity over independent random codebooks `(C₁, C₂)` for distinct
candidate messages `p₁ ≠ q₁` and `p₂ ≠ q₂`. -/
theorem sum_syncCodebook_miss_pair
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    [DecidableEq G₁] [DecidableEq G₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    {p₁ q₁ : MsgCode E₁} (hne1 : p₁ ≠ q₁) {p₂ q₂ : MsgCode E₂} (hne2 : p₂ ≠ q₂)
    (Q : (Fin N → X₁) → (Fin N → X₂) → (Fin N → Y) → Prop) [∀ x₁ x₂ y, Decidable (Q x₁ x₂ y)] :
    (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        ∑ y : Fin N → Y,
          if Q (C₁ q₁) (C₂ q₂) y then (syncBlockChannel W N (C₁ p₁) (C₂ p₂) y).toReal else 0) =
      syncJointMissExp E₁ E₂ (q₁.1, q₂.1)
        (fun _ _ y ↦ (syncMarginalOutPMF W E₁ E₂ (p₁.1, p₂.1) y).toReal) Q := by
  classical
  have hswap : (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        ∑ y : Fin N → Y,
          if Q (C₁ q₁) (C₂ q₂) y then (syncBlockChannel W N (C₁ p₁) (C₂ p₂) y).toReal else 0) =
      ∑ y : Fin N → Y, ∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
        ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
          if Q (C₁ q₁) (C₂ q₂) y then (syncBlockChannel W N (C₁ p₁) (C₂ p₂) y).toReal
          else 0 := by
    simp_rw [Finset.mul_sum]
    conv_lhs => arg 2; ext C₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswap]
  have hy : ∀ y : Fin N → Y,
      (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
        ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
          if Q (C₁ q₁) (C₂ q₂) y then (syncBlockChannel W N (C₁ p₁) (C₂ p₂) y).toReal else 0) =
      ∑ x₁' : Fin N → X₁, ∑ x₂' : Fin N → X₂,
        (E₁.wordPMF q₁.1 x₁').toReal * (E₂.wordPMF q₂.1 x₂').toReal *
          (syncMarginalOutPMF W E₁ E₂ (p₁.1, p₂.1) y).toReal *
          if Q x₁' x₂' y then 1 else 0 := fun y ↦ by
    have hc2 : ∀ C₁ : UserCodebook E₁,
        (∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
          if Q (C₁ q₁) (C₂ q₂) y then (syncBlockChannel W N (C₁ p₁) (C₂ p₂) y).toReal else 0) =
        ∑ x₂, ∑ x₂', (E₂.wordPMF p₂.1 x₂).toReal * (E₂.wordPMF q₂.1 x₂').toReal *
          if Q (C₁ q₁) x₂' y then (syncBlockChannel W N (C₁ p₁) x₂ y).toReal else 0 := fun C₁ ↦
      sum_userCodebook_pair_ne E₂ hne2 fun x₂ x₂' ↦
        if Q (C₁ q₁) x₂' y then (syncBlockChannel W N (C₁ p₁) x₂ y).toReal else 0
    simp_rw [hc2, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap1 : (∑ x₂ : Fin N → X₂, ∑ C₁ : UserCodebook E₁, ∑ x₂' : Fin N → X₂,
        (E₁.userCodebookPMF C₁).toReal * ((E₂.wordPMF p₂.1 x₂).toReal *
          (E₂.wordPMF q₂.1 x₂').toReal *
          if Q (C₁ q₁) x₂' y then (syncBlockChannel W N (C₁ p₁) x₂ y).toReal else 0)) =
        ∑ x₂ : Fin N → X₂, ∑ x₂' : Fin N → X₂,
          (E₂.wordPMF p₂.1 x₂).toReal * (E₂.wordPMF q₂.1 x₂').toReal *
            ∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
              if Q (C₁ q₁) x₂' y then (syncBlockChannel W N (C₁ p₁) x₂ y).toReal else 0 := by
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂' _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun C₁ _ ↦ by ring
    have hc1 : ∀ x₂ x₂', (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
          if Q (C₁ q₁) x₂' y then (syncBlockChannel W N (C₁ p₁) x₂ y).toReal else 0) =
        ∑ x₁, ∑ x₁', (E₁.wordPMF p₁.1 x₁).toReal * (E₁.wordPMF q₁.1 x₁').toReal *
          if Q x₁' x₂' y then (syncBlockChannel W N x₁ x₂ y).toReal else 0 := fun x₂ x₂' ↦
      sum_userCodebook_pair_ne E₁ hne1 fun x₁ x₁' ↦
        if Q x₁' x₂' y then (syncBlockChannel W N x₁ x₂ y).toReal else 0
    rw [hswap1]
    simp_rw [hc1, Finset.mul_sum, toReal_syncMarginalOutPMF_apply]
    conv_lhs => arg 2; ext x₂; arg 2; ext x₂'; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x₂; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x₁'; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁' _ ↦ Finset.sum_congr rfl fun x₂' _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hy, syncJointMissExp_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁' _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x₂' _ ↦ Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> rfl

/-- Expanding `pmfExpect (syncCodebookPMF E₁ E₂)` as an iterated expectation over `C₁` and `C₂`.
-/
theorem pmfExpect_syncCodebook_eq [Fintype G₁] [Fintype G₂] [Fintype X₁] [Fintype X₂]
    [DecidableEq G₁] [DecidableEq G₂]
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (φ : SyncCodebook E₁ E₂ → ℝ) :
    pmfExpect (syncCodebookPMF E₁ E₂) φ =
      ∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
        ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal * φ (C₁, C₂) := by
  rw [pmfExpect_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
  simp_rw [toReal_syncCodebookPMF_apply, mul_assoc, ← Finset.mul_sum]

/-- Exchanging the order of integration over `UserCodebook E₁` and `UserCodebook E₂`. -/
theorem sum_syncCodebook_comm [Fintype G₁] [Fintype G₂] [Fintype X₁] [Fintype X₂]
    [DecidableEq G₁] [DecidableEq G₂] (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (φ : UserCodebook E₁ → UserCodebook E₂ → ℝ) :
    (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal * φ C₁ C₂) =
    ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
      ∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal * φ C₁ C₂ := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm ..

/-- Linearity of the iterated codebook sum over a three-term sum. -/
theorem sum_syncCodebook_add3 [Fintype G₁] [Fintype G₂] [Fintype X₁] [Fintype X₂]
    [DecidableEq G₁] [DecidableEq G₂] (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (f₁ f₂ f₃ : UserCodebook E₁ → UserCodebook E₂ → ℝ) :
    (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal * (f₁ C₁ C₂ + f₂ C₁ C₂ + f₃ C₁ C₂)) =
      (∑ C₁, (E₁.userCodebookPMF C₁).toReal * ∑ C₂, (E₂.userCodebookPMF C₂).toReal * f₁ C₁ C₂) +
      (∑ C₁, (E₁.userCodebookPMF C₁).toReal * ∑ C₂, (E₂.userCodebookPMF C₂).toReal * f₂ C₁ C₂) +
      (∑ C₁, (E₁.userCodebookPMF C₁).toReal * ∑ C₂, (E₂.userCodebookPMF C₂).toReal * f₃ C₁ C₂) := by
  simp only [mul_add, Finset.sum_add_distrib]

/-- Linearity of the iterated codebook sum over a six-term sum. -/
theorem sum_syncCodebook_add6 [Fintype G₁] [Fintype G₂] [Fintype X₁] [Fintype X₂]
    [DecidableEq G₁] [DecidableEq G₂] (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (f₁ f₂ f₃ f₄ f₅ f₆ : UserCodebook E₁ → UserCodebook E₂ → ℝ) :
    (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ C₂ : UserCodebook E₂, (E₂.userCodebookPMF C₂).toReal *
        (f₁ C₁ C₂ + f₂ C₁ C₂ + f₃ C₁ C₂ + f₄ C₁ C₂ + f₅ C₁ C₂ + f₆ C₁ C₂)) =
      (∑ C₁, (E₁.userCodebookPMF C₁).toReal * ∑ C₂, (E₂.userCodebookPMF C₂).toReal * f₁ C₁ C₂) +
      (∑ C₁, (E₁.userCodebookPMF C₁).toReal * ∑ C₂, (E₂.userCodebookPMF C₂).toReal * f₂ C₁ C₂) +
      (∑ C₁, (E₁.userCodebookPMF C₁).toReal * ∑ C₂, (E₂.userCodebookPMF C₂).toReal * f₃ C₁ C₂) +
      (∑ C₁, (E₁.userCodebookPMF C₁).toReal * ∑ C₂, (E₂.userCodebookPMF C₂).toReal * f₄ C₁ C₂) +
      (∑ C₁, (E₁.userCodebookPMF C₁).toReal * ∑ C₂, (E₂.userCodebookPMF C₂).toReal * f₅ C₁ C₂) +
      (∑ C₁, (E₁.userCodebookPMF C₁).toReal * ∑ C₂, (E₂.userCodebookPMF C₂).toReal * f₆ C₁ C₂) := by
  simp only [mul_add, Finset.sum_add_distrib]

end CodebookEnsembleTools
end Papers.arxiv_2511_17718

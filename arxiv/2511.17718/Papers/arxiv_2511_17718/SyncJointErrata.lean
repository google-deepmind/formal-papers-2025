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

public import Papers.arxiv_2511_17718.SyncJointBound

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# `README.md#formalization-notes` Counterexamples for Theorem 1

Formalizes the literal Theorem 1 (`\label{GEP12}`, lines 118–146 of
`ISIT2026_Arxiv_Version.tex`, `arXiv:2511.17718v2`) bound variants
and exhibits genuine-carrier universal counterexamples (holding over all codebooks `C` and all
decoder rules `dec`) refuting both literal discrepancies:

1. `syncJointLiteralCapBound_counterexample`: replacing union-bound cap `1` with `1 / |R_{12*}|`
   (even with repaired non-strict `≤` in the RCU tail probabilities) yields
   `23 / 27 < 29 / 32 ≤ syncAvgGEP12`.
2. `syncJointLiteralStrictBound_counterexample`: using strict `<` (`ℓ_g < ℓ_{g̃}`) instead of
   non-strict `≤` in the RCU tail probabilities (even with cap `1`) yields
   `0 < 1 / 2 ≤ syncAvgGEP12`.
3. `syncJointLiteralPaperBound_counterexample`: refutes the full literal Theorem 1 RHS on both
   mechanisms.

## Main declarations

- `Papers.arxiv_2511_17718.rcuJointStrictOne`,
  `Papers.arxiv_2511_17718.rcuJointStrictTwo`,
  `Papers.arxiv_2511_17718.rcuJointStrictEmpty`,
  `Papers.arxiv_2511_17718.syncJointLiteralCapBound`,
  `Papers.arxiv_2511_17718.syncJointLiteralStrictBound`,
  `Papers.arxiv_2511_17718.syncJointLiteralPaperBound`.
- `Papers.arxiv_2511_17718.syncJointLiteralCapBound_counterexample`,
  `Papers.arxiv_2511_17718.syncJointLiteralStrictBound_counterexample`,
  `Papers.arxiv_2511_17718.syncJointLiteralPaperBound_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

section Helpers

private def jointRealPrior {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw a), hsum, ENNReal.ofReal_one])

@[simp] private theorem toReal_jointRealPrior {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1) (a : α) :
    (jointRealPrior w hw hsum a).toReal = w a := by
  rw [jointRealPrior, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw a)]

private theorem joint_toReal_pmf_eq_one_of_unique {α : Type*} [Unique α]
    (μ : PMF α) (x : α) : (μ x).toReal = 1 := by
  let _ : Fintype α := Fintype.ofFinite α
  have h := PMF.sum_toReal_eq_one μ
  rw [Fintype.sum_unique] at h
  simpa [Subsingleton.elim x default] using h

private lemma joint_inv_card_le_one {α : Type*} (s : Finset α) :
    1 / (s.card : ℝ) ≤ 1 := by
  rcases s.card.eq_zero_or_pos with h0 | hpos
  · simp [h0]
  · exact div_le_self zero_le_one (by exact_mod_cast hpos)

end Helpers

section Thm1LiteralExpressions

variable {X₁ G₁ X₂ G₂ Y : Type*} {N : ℕ}

/-- Strict `<` RCU tail probability for Case `{1}` (`ℓ_g < ℓ_{g̃}` as literally written in
`ISIT2026_Arxiv_Version.tex` line 127). -/
def rcuJointStrictOne [Fintype X₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) : ℝ := by
  classical
  exact ∑ x₂' : Fin N → X₂, if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y <
      syncJointLikelihood W E₁ E₂ prior gTilde x₁ x₂' y
    then (E₂.wordPMF gTilde.2 x₂').toReal else 0

/-- Strict `<` RCU tail probability for Case `{2}` (`ℓ_g < ℓ_{g̃}`, line 129). -/
def rcuJointStrictTwo [Fintype X₁] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) : ℝ := by
  classical
  exact ∑ x₁' : Fin N → X₁, if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y <
      syncJointLikelihood W E₁ E₂ prior gTilde x₁' x₂ y
    then (E₁.wordPMF gTilde.1 x₁').toReal else 0

/-- Strict `<` RCU tail probability for Case `{}` (`ℓ_g < ℓ_{g̃}`, line 131). -/
def rcuJointStrictEmpty [Fintype X₁] [Fintype X₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) : ℝ := by
  classical
  exact ∑ x₁' : Fin N → X₁, ∑ x₂' : Fin N → X₂,
    if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y <
        syncJointLikelihood W E₁ E₂ prior gTilde x₁' x₂' y
    then (E₁.wordPMF gTilde.1 x₁').toReal * (E₂.wordPMF gTilde.2 x₂').toReal else 0

/-- Theorem 1 bound with the literal `1 / |R_{12*}|` union-bound caps (even with repaired non-strict
`≤` in the RCU tail probabilities). -/
def syncJointLiteralCapBound [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) : ℝ := by
  classical
  exact ∑ g ∈ P₁₂.op,
    ((∑ gTilde ∈ P₁₂.op.filter (·.1 = g.1),
        (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
            (syncBlockChannel W N x₁ x₂ y).toReal *
            min (1 / ((P₁₂.op.filter (·.1 = g.1)).card : ℝ))
              ((2 : ℝ) ^ ((N : ℝ) * E₂.rate gTilde.2) *
                rcuJointProbOne W E₁ E₂ prior g gTilde x₁ x₂ y)) +
      (∑ gTilde ∈ P₁₂.op.filter (·.2 = g.2),
        (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
            (syncBlockChannel W N x₁ x₂ y).toReal *
            min (1 / ((P₁₂.op.filter (·.2 = g.2)).card : ℝ))
              ((2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
                rcuJointProbTwo W E₁ E₂ prior g gTilde x₁ x₂ y)) +
      (∑ gTilde ∈ P₁₂.op,
        (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
            (syncBlockChannel W N x₁ x₂ y).toReal *
            min (1 / (P₁₂.op.card : ℝ))
              ((2 : ℝ) ^ ((N : ℝ) * (E₁.rate gTilde.1 + E₂.rate gTilde.2)) *
                rcuJointProbEmpty W E₁ E₂ prior g gTilde x₁ x₂ y)) +
      2 * ∑ gTilde ∈ (P₁₂.margin ∪ P₁₂.collision).filter (·.1 = g.1),
        jointMissCollBoundOne W E₁ E₂ prior g gTilde +
      2 * ∑ gTilde ∈ (P₁₂.margin ∪ P₁₂.collision).filter (·.2 = g.2),
        jointMissCollBoundTwo W E₁ E₂ prior g gTilde +
      2 * ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, jointMissCollBoundEmpty W E₁ E₂ prior g gTilde)

/-- Theorem 1 bound with strict `<` in the RCU tail probabilities (even with cap `1`). -/
def syncJointLiteralStrictBound [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) : ℝ := by
  classical
  exact ∑ g ∈ P₁₂.op,
    ((∑ gTilde ∈ P₁₂.op.filter (·.1 = g.1),
        (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
            (syncBlockChannel W N x₁ x₂ y).toReal *
            min 1 ((2 : ℝ) ^ ((N : ℝ) * E₂.rate gTilde.2) *
              rcuJointStrictOne W E₁ E₂ prior g gTilde x₁ x₂ y)) +
      (∑ gTilde ∈ P₁₂.op.filter (·.2 = g.2),
        (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
            (syncBlockChannel W N x₁ x₂ y).toReal *
            min 1 ((2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
              rcuJointStrictTwo W E₁ E₂ prior g gTilde x₁ x₂ y)) +
      (∑ gTilde ∈ P₁₂.op,
        (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
            (syncBlockChannel W N x₁ x₂ y).toReal *
            min 1 ((2 : ℝ) ^ ((N : ℝ) * (E₁.rate gTilde.1 + E₂.rate gTilde.2)) *
              rcuJointStrictEmpty W E₁ E₂ prior g gTilde x₁ x₂ y)) +
      2 * ∑ gTilde ∈ (P₁₂.margin ∪ P₁₂.collision).filter (·.1 = g.1),
        jointMissCollBoundOne W E₁ E₂ prior g gTilde +
      2 * ∑ gTilde ∈ (P₁₂.margin ∪ P₁₂.collision).filter (·.2 = g.2),
        jointMissCollBoundTwo W E₁ E₂ prior g gTilde +
      2 * ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, jointMissCollBoundEmpty W E₁ E₂ prior g gTilde)

/-- Full literal RHS of Theorem 1 (`\label{GEP12}`, lines 118–146 of
`ISIT2026_Arxiv_Version.tex`): both `1 / |R|` caps and strict `<` RCU tail probabilities. -/
def syncJointLiteralPaperBound [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) : ℝ := by
  classical
  exact ∑ g ∈ P₁₂.op,
    ((∑ gTilde ∈ P₁₂.op.filter (·.1 = g.1),
        (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
            (syncBlockChannel W N x₁ x₂ y).toReal *
            min (1 / ((P₁₂.op.filter (·.1 = g.1)).card : ℝ))
              ((2 : ℝ) ^ ((N : ℝ) * E₂.rate gTilde.2) *
                rcuJointStrictOne W E₁ E₂ prior g gTilde x₁ x₂ y)) +
      (∑ gTilde ∈ P₁₂.op.filter (·.2 = g.2),
        (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
            (syncBlockChannel W N x₁ x₂ y).toReal *
            min (1 / ((P₁₂.op.filter (·.2 = g.2)).card : ℝ))
              ((2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
                rcuJointStrictTwo W E₁ E₂ prior g gTilde x₁ x₂ y)) +
      (∑ gTilde ∈ P₁₂.op,
        (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
            (syncBlockChannel W N x₁ x₂ y).toReal *
            min (1 / (P₁₂.op.card : ℝ))
              ((2 : ℝ) ^ ((N : ℝ) * (E₁.rate gTilde.1 + E₂.rate gTilde.2)) *
                rcuJointStrictEmpty W E₁ E₂ prior g gTilde x₁ x₂ y)) +
      2 * ∑ gTilde ∈ (P₁₂.margin ∪ P₁₂.collision).filter (·.1 = g.1),
        jointMissCollBoundOne W E₁ E₂ prior g gTilde +
      2 * ∑ gTilde ∈ (P₁₂.margin ∪ P₁₂.collision).filter (·.2 = g.2),
        jointMissCollBoundTwo W E₁ E₂ prior g gTilde +
      2 * ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, jointMissCollBoundEmpty W E₁ E₂ prior g gTilde)

private lemma rcuJointStrictOne_le_prob [Fintype X₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) :
    rcuJointStrictOne W E₁ E₂ prior g gTilde x₁ x₂ y ≤
      rcuJointProbOne W E₁ E₂ prior g gTilde x₁ x₂ y := by
  classical
  rw [rcuJointStrictOne, rcuJointProbOne_def]
  refine Finset.sum_le_sum fun x₂' _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact False.elim (h2 (le_of_lt h1))
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

private lemma rcuJointStrictTwo_le_prob [Fintype X₁] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) :
    rcuJointStrictTwo W E₁ E₂ prior g gTilde x₁ x₂ y ≤
      rcuJointProbTwo W E₁ E₂ prior g gTilde x₁ x₂ y := by
  classical
  rw [rcuJointStrictTwo, rcuJointProbTwo_def]
  refine Finset.sum_le_sum fun x₁' _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact False.elim (h2 (le_of_lt h1))
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

private lemma rcuJointStrictEmpty_le_prob [Fintype X₁] [Fintype X₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂)
    (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) :
    rcuJointStrictEmpty W E₁ E₂ prior g gTilde x₁ x₂ y ≤
      rcuJointProbEmpty W E₁ E₂ prior g gTilde x₁ x₂ y := by
  classical
  rw [rcuJointStrictEmpty, rcuJointProbEmpty_def]
  refine Finset.sum_le_sum fun x₁' _ ↦ Finset.sum_le_sum fun x₂' _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact False.elim (h2 (le_of_lt h1))
  · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · exact le_rfl

private lemma syncJointLiteralPaperBound_le_cap [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) :
    syncJointLiteralPaperBound W E₁ E₂ P₁₂ prior ≤
      syncJointLiteralCapBound W E₁ E₂ P₁₂ prior := by
  classical
  rw [syncJointLiteralPaperBound, syncJointLiteralCapBound]
  refine Finset.sum_le_sum fun g _ ↦ add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add ?_ ?_) ?_) le_rfl) le_rfl) le_rfl
  · refine Finset.sum_le_sum fun gTilde _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x₁ _ ↦
      Finset.sum_le_sum fun x₂ _ ↦ Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        (min_le_min_left _ (mul_le_mul_of_nonneg_left
          (rcuJointStrictOne_le_prob W E₁ E₂ prior g gTilde x₁ x₂ y)
          (Real.rpow_nonneg zero_le_two _)))
        (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))
      ENNReal.toReal_nonneg
  · refine Finset.sum_le_sum fun gTilde _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x₁ _ ↦
      Finset.sum_le_sum fun x₂ _ ↦ Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        (min_le_min_left _ (mul_le_mul_of_nonneg_left
          (rcuJointStrictTwo_le_prob W E₁ E₂ prior g gTilde x₁ x₂ y)
          (Real.rpow_nonneg zero_le_two _)))
        (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))
      ENNReal.toReal_nonneg
  · refine Finset.sum_le_sum fun gTilde _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x₁ _ ↦
      Finset.sum_le_sum fun x₂ _ ↦ Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        (min_le_min_left _ (mul_le_mul_of_nonneg_left
          (rcuJointStrictEmpty_le_prob W E₁ E₂ prior g gTilde x₁ x₂ y)
          (Real.rpow_nonneg zero_le_two _)))
        (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))
      ENNReal.toReal_nonneg

private lemma syncJointLiteralPaperBound_le_strict [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) :
    syncJointLiteralPaperBound W E₁ E₂ P₁₂ prior ≤
      syncJointLiteralStrictBound W E₁ E₂ P₁₂ prior := by
  classical
  rw [syncJointLiteralPaperBound, syncJointLiteralStrictBound]
  refine Finset.sum_le_sum fun g _ ↦ add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add ?_ ?_) ?_) le_rfl) le_rfl) le_rfl
  · refine Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
        (min_le_min_right _ (joint_inv_card_le_one _))
        (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))
      ENNReal.toReal_nonneg
  · refine Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
        (min_le_min_right _ (joint_inv_card_le_one _))
        (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))
      ENNReal.toReal_nonneg
  · refine Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
        (min_le_min_right _ (joint_inv_card_le_one _))
        (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))
      ENNReal.toReal_nonneg

end Thm1LiteralExpressions

/-- Universal counterexample refuting the `1 / |R|` union-bound cap in Theorem 1 (`\label{GEP12}`,
even with non-strict `≤` in RCU): on a canonical `Unit`-output channel (`N = 1`, `G₁ = G₂ = Fin 3`),
`syncJointLiteralCapBound ≤ 23 / 27 < 29 / 32 ≤ syncAvgGEP12` for every codebook and decoder. -/
theorem syncJointLiteralCapBound_counterexample :
    ∃ (W : DiscreteChannel (Unit × Unit) Unit)
      (E₁ : CodeEnsemble Unit (Fin 3) 1) (E₂ : CodeEnsemble Unit (Fin 3) 1)
      (P₁₂ : RegionPartition (Fin 3 × Fin 3)) (prior : PMF (Fin 3 × Fin 3)),
      syncJointLiteralCapBound W E₁ E₂ P₁₂ prior ≤ 23 / 27 ∧
        (23 : ℝ) / 27 < 29 / 32 ∧
        (∀ C : SyncCodebook E₁ E₂,
          ∀ dec : (Fin 1 → Unit) → DecoderDecision (MsgCode E₁ × MsgCode E₂),
            29 / 32 ≤ syncAvgGEP12 W E₁ E₂ P₁₂ prior C dec) ∧
        (¬ ∃ C : SyncCodebook E₁ E₂,
          syncAvgGEP12 W E₁ E₂ P₁₂ prior C (subDecoder12Rule W E₁ E₂ P₁₂ prior C) ≤
            syncJointLiteralCapBound W E₁ E₂ P₁₂ prior) := by
  classical
  let W : DiscreteChannel (Unit × Unit) Unit := fun _ ↦ PMF.pure ()
  let E₁ : CodeEnsemble Unit (Fin 3) 1 :=
    { inputDist := fun _ ↦ PMF.pure ()
      msgCount := fun g ↦ if g = 0 then 16 else 1
      rate := fun g ↦ if g = 0 then 4 else 0
      msgCount_pos := fun g ↦ by split_ifs <;> omega
      msgCount_le_two_rpow := fun g ↦ by split_ifs <;> norm_num }
  let E₂ : CodeEnsemble Unit (Fin 3) 1 :=
    { inputDist := fun _ ↦ PMF.pure ()
      msgCount := fun _ ↦ 1
      rate := fun _ ↦ 0
      msgCount_pos := fun _ ↦ by omega
      msgCount_le_two_rpow := fun _ ↦ by simp }
  let P₁₂ : RegionPartition (Fin 3 × Fin 3) :=
    { op := Finset.univ
      margin := ∅
      collision := ∅
      disjoint_op_margin := Finset.disjoint_empty_right _
      disjoint_op_collision := Finset.disjoint_empty_right _
      disjoint_margin_collision := Finset.disjoint_empty_left _
      mem_trichotomy := fun g ↦ Or.inl (Finset.mem_univ g) }
  let w : Fin 3 × Fin 3 → ℝ := fun g ↦ if g = (0, 0) then 29 / 30 else 1 / 240
  have hw : ∀ g, 0 ≤ w g := fun g ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hsum : ∑ g : Fin 3 × Fin 3, w g = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, w, Prod.mk.injEq, Fin.reduceEq, and_true, and_false,
      ↓reduceIte]
    norm_num
  let prior : PMF (Fin 3 × Fin 3) := jointRealPrior w hw hsum
  have hlik0 : ∀ x₁ x₂ y, syncJointLikelihood W E₁ E₂ prior (0, 0) x₁ x₂ y = 29 / 480 := by
    intro x₁ x₂ y
    rw [syncJointLikelihood_def, joint_toReal_pmf_eq_one_of_unique, toReal_jointRealPrior]
    simp only [w, ↓reduceIte, E₁, E₂, Nat.cast_one, one_mul, add_zero]
    norm_num
  have hlikNe_lt : ∀ g : Fin 3 × Fin 3, g ≠ (0, 0) → ∀ x₁ x₂ y,
      syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y < 29 / 480 := by
    intro g hg x₁ x₂ y
    rw [syncJointLikelihood_def, joint_toReal_pmf_eq_one_of_unique, toReal_jointRealPrior]
    have hrate : 0 ≤ (1 : ℝ) * (E₁.rate g.1 + E₂.rate g.2) := by
      have : 0 ≤ E₁.rate g.1 := by dsimp [E₁]; split_ifs <;> norm_num
      have : 0 ≤ E₂.rate g.2 := by dsimp [E₂]; norm_num
      linarith
    have hrpow : (2 : ℝ) ^ (-((1 : ℝ) * (E₁.rate g.1 + E₂.rate g.2))) ≤ 1 := by
      simpa using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (neg_nonpos.mpr hrate)
    have hwg : w g = 1 / 240 := by simp [w, hg]
    rw [one_mul, hwg, Nat.cast_one]
    linarith
  have hcard1' : ∀ (g : Fin 3 × Fin 3)
      {inst : DecidablePred (fun p : Fin 3 × Fin 3 ↦ p.1 = g.1)},
      (((@Finset.filter (Fin 3 × Fin 3) (fun p ↦ p.1 = g.1) inst Finset.univ).card : ℝ)) =
        3 := by
    intro g inst
    have hset : @Finset.filter (Fin 3 × Fin 3) (fun p ↦ p.1 = g.1) inst Finset.univ =
        Finset.univ.image (fun j : Fin 3 ↦ (g.1, j)) := by
      ext p; simp [eq_comm, Prod.ext_iff]
    rw [hset, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).2)]
    simp
  have hcard2' : ∀ (g : Fin 3 × Fin 3)
      {inst : DecidablePred (fun p : Fin 3 × Fin 3 ↦ p.2 = g.2)},
      (((@Finset.filter (Fin 3 × Fin 3) (fun p ↦ p.2 = g.2) inst Finset.univ).card : ℝ)) =
        3 := by
    intro g inst
    have hset : @Finset.filter (Fin 3 × Fin 3) (fun p ↦ p.2 = g.2) inst Finset.univ =
        Finset.univ.image (fun i : Fin 3 ↦ (i, g.2)) := by
      ext p; simp [eq_comm, Prod.ext_iff]
    rw [hset, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1)]
    simp
  have hbound : syncJointLiteralCapBound W E₁ E₂ P₁₂ prior ≤ 23 / 27 := by
    rw [syncJointLiteralCapBound]
    simp only [P₁₂, Finset.empty_union, Finset.filter_empty, Finset.sum_empty, mul_zero,
      add_zero, Nat.cast_one]
    calc
      _ ≤ ∑ g : Fin 3 × Fin 3,
          (if g = ((0, 0) : Fin 3 × Fin 3) then (203 : ℝ) / 270 else 3 / 240) := by
        refine Finset.sum_le_sum fun g _ ↦ ?_
        by_cases hg : g = (0, 0)
        · subst hg
          refine le_trans (add_le_add (add_le_add ?_ ?_) ?_) (by norm_num :
            (29 : ℝ) / 90 + 29 / 90 + 29 / 270 ≤ if (0, 0) = ((0, 0) : Fin 3 × Fin 3)
              then 203 / 270 else 3 / 240)
          · refine le_trans (Finset.sum_le_sum (N := ℝ)
                (g := fun gTilde ↦ if gTilde = (0, 0) then (29 : ℝ) / 90 else 0)
                fun gTilde _ ↦ ?_) ?_
            · rw [hcard1' (0, 0), toReal_jointRealPrior, Fintype.sum_unique, Fintype.sum_unique,
                Fintype.sum_unique, joint_toReal_pmf_eq_one_of_unique,
                joint_toReal_pmf_eq_one_of_unique, joint_toReal_pmf_eq_one_of_unique,
                rcuJointProbOne_def, Fintype.sum_unique, joint_toReal_pmf_eq_one_of_unique]
              by_cases hgt : gTilde = (0, 0)
              · subst hgt
                simp only [w, ↓reduceIte, one_mul, le_refl, E₂, mul_zero, Real.rpow_zero]
                norm_num
              · have hnot : ¬ syncJointLikelihood W E₁ E₂ prior (0, 0) default default default ≤
                    syncJointLikelihood W E₁ E₂ prior gTilde default default default := by
                  rw [hlik0]; exact not_le.mpr (hlikNe_lt gTilde hgt _ _ _)
                simp only [w, hgt, ↓reduceIte, one_mul, hnot, mul_zero]
                norm_num
            · rw [Finset.sum_ite_eq']
              simp [Finset.mem_filter]
          · refine le_trans (Finset.sum_le_sum (N := ℝ)
                (g := fun gTilde ↦ if gTilde = (0, 0) then (29 : ℝ) / 90 else 0)
                fun gTilde _ ↦ ?_) ?_
            · rw [hcard2' (0, 0), toReal_jointRealPrior, Fintype.sum_unique, Fintype.sum_unique,
                Fintype.sum_unique, joint_toReal_pmf_eq_one_of_unique,
                joint_toReal_pmf_eq_one_of_unique, joint_toReal_pmf_eq_one_of_unique,
                rcuJointProbTwo_def, Fintype.sum_unique, joint_toReal_pmf_eq_one_of_unique]
              by_cases hgt : gTilde = (0, 0)
              · subst hgt
                simp only [w, ↓reduceIte, one_mul, le_refl, E₁]
                norm_num
              · have hnot : ¬ syncJointLikelihood W E₁ E₂ prior (0, 0) default default default ≤
                    syncJointLikelihood W E₁ E₂ prior gTilde default default default := by
                  rw [hlik0]; exact not_le.mpr (hlikNe_lt gTilde hgt _ _ _)
                simp only [w, hgt, ↓reduceIte, one_mul, hnot, mul_zero]
                norm_num
            · rw [Finset.sum_ite_eq']
              simp [Finset.mem_filter]
          · calc
              _ ≤ ∑ gTilde : Fin 3 × Fin 3,
                  (if gTilde = (0, 0) then (29 : ℝ) / 270 else 0) := by
                refine Finset.sum_le_sum fun gTilde _ ↦ ?_
                have hc : ((Finset.univ : Finset (Fin 3 × Fin 3)).card : ℝ) = 9 := by simp
                rw [hc, toReal_jointRealPrior, Fintype.sum_unique, Fintype.sum_unique,
                  Fintype.sum_unique, joint_toReal_pmf_eq_one_of_unique,
                  joint_toReal_pmf_eq_one_of_unique, joint_toReal_pmf_eq_one_of_unique,
                  rcuJointProbEmpty_def, Fintype.sum_unique, Fintype.sum_unique,
                  joint_toReal_pmf_eq_one_of_unique, joint_toReal_pmf_eq_one_of_unique]
                by_cases hgt : gTilde = (0, 0)
                · subst hgt
                  simp only [w, ↓reduceIte, one_mul, le_refl, E₁, E₂, add_zero]
                  norm_num
                · have hnot : ¬ syncJointLikelihood W E₁ E₂ prior (0, 0) default default default ≤
                      syncJointLikelihood W E₁ E₂ prior gTilde default default default := by
                    rw [hlik0]; exact not_le.mpr (hlikNe_lt gTilde hgt _ _ _)
                  simp only [w, hgt, ↓reduceIte, one_mul, hnot, mul_zero]
                  norm_num
              _ ≤ 29 / 270 := by simp
        · have hprior : (prior g).toReal = 1 / 240 := by simp [prior, w, hg]
          simp only [hg, ↓reduceIte]
          refine le_trans (add_le_add (add_le_add ?_ ?_) ?_) (by norm_num :
            (1 : ℝ) / 240 + 1 / 240 + 1 / 240 ≤ 3 / 240)
          · refine le_trans (Finset.sum_le_sum (N := ℝ)
                (g := fun _ ↦ (1 : ℝ) / 240 * (1 / 3)) fun gTilde _ ↦ ?_) ?_
            · rw [hprior, Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique,
                joint_toReal_pmf_eq_one_of_unique, joint_toReal_pmf_eq_one_of_unique,
                joint_toReal_pmf_eq_one_of_unique, one_mul, one_mul, one_mul, hcard1' g]
              exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
            · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard1' g]; norm_num
          · refine le_trans (Finset.sum_le_sum (N := ℝ)
                (g := fun _ ↦ (1 : ℝ) / 240 * (1 / 3)) fun gTilde _ ↦ ?_) ?_
            · rw [hprior, Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique,
                joint_toReal_pmf_eq_one_of_unique, joint_toReal_pmf_eq_one_of_unique,
                joint_toReal_pmf_eq_one_of_unique, one_mul, one_mul, one_mul, hcard2' g]
              exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
            · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard2' g]; norm_num
          · calc
              _ ≤ ∑ _gTilde : Fin 3 × Fin 3, ((1 : ℝ) / 240 * (1 / 9)) := by
                refine Finset.sum_le_sum fun gTilde _ ↦ ?_
                rw [hprior, Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique,
                  joint_toReal_pmf_eq_one_of_unique, joint_toReal_pmf_eq_one_of_unique,
                  joint_toReal_pmf_eq_one_of_unique, one_mul, one_mul, one_mul]
                have hc9 : ((Finset.univ : Finset (Fin 3 × Fin 3)).card : ℝ) = 9 := by simp
                rw [hc9]
                exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
              _ ≤ 1 / 240 := by simp; norm_num
      _ ≤ 23 / 27 := by
        rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_three, Prod.mk.injEq, Fin.reduceEq, and_true, and_false,
          ↓reduceIte]
        norm_num
  have hgap : (23 : ℝ) / 27 < 29 / 32 := by norm_num
  have hgep : ∀ C : SyncCodebook E₁ E₂,
      ∀ dec : (Fin 1 → Unit) → DecoderDecision (MsgCode E₁ × MsgCode E₂),
        29 / 32 ≤ syncAvgGEP12 W E₁ E₂ P₁₂ prior C dec := by
    intro C dec
    rw [syncAvgGEP12_def]
    have h00_nonneg : ∀ g : Fin 3 × Fin 3,
        0 ≤ ((∑ w₁ : Fin (E₁.msgCount g.1), ∑ w₂ : Fin (E₂.msgCount g.2),
            subDecoder12CondErr W E₁ E₂ P₁₂ C dec g w₁ w₂) /
          ((E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ))) * (prior g).toReal := fun g ↦
      mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        by rw [subDecoder12CondErr_def]; exact regionCondErr_nonneg _ _ _ _ _)
        (by positivity)) ENNReal.toReal_nonneg
    have hge00 : (29 : ℝ) / 32 ≤
        ((∑ w₁ : Fin (E₁.msgCount 0), ∑ w₂ : Fin (E₂.msgCount 0),
            subDecoder12CondErr W E₁ E₂ P₁₂ C dec (0, 0) w₁ w₂) /
          ((E₁.msgCount 0 : ℝ) * (E₂.msgCount 0 : ℝ))) * (prior (0, 0)).toReal := by
      have hcard0 : E₁.msgCount 0 = 16 := by simp [E₁]
      have hcard20 : E₂.msgCount 0 = 1 := by simp [E₂]
      rw [toReal_jointRealPrior]
      simp only [w, ↓reduceIte, hcard20, Nat.cast_one, mul_one, Fintype.sum_unique]
      have hsub : (15 : ℝ) ≤ ∑ w₁ : Fin (E₁.msgCount 0),
          subDecoder12CondErr W E₁ E₂ P₁₂ C dec (0, 0) w₁ default := by
        have hcond : ∀ w₁ : Fin (E₁.msgCount 0),
            subDecoder12CondErr W E₁ E₂ P₁₂ C dec (0, 0) w₁ default =
              if dec default ≠ .decoded (⟨0, w₁⟩, ⟨0, default⟩) then 1 else 0 := by
          intro w₁
          rw [subDecoder12CondErr_def, regionCondErr_of_mem_op P₁₂ (Finset.mem_univ _),
            Fintype.sum_unique, joint_toReal_pmf_eq_one_of_unique]
        simp_rw [hcond]
        cases hd : dec default with
        | collision =>
          simp [hcard0]; norm_num
        | decoded est =>
          rcases est with ⟨⟨k₁, w₁'⟩, est₂⟩
          fin_cases k₁
          · calc
              (15 : ℝ) = ((Finset.univ.erase w₁' : Finset (Fin (E₁.msgCount 0))).card : ℝ) := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fin, hcard0]
                norm_num
              _ = ∑ _w₁ ∈ Finset.univ.erase w₁', (1 : ℝ) := by simp
              _ ≤ ∑ w₁ ∈ Finset.univ.erase w₁',
                  if DecoderDecision.decoded ((⟨0, w₁'⟩ : MsgCode E₁), est₂) ≠
                      .decoded (⟨0, w₁⟩, ⟨0, default⟩)
                  then (1 : ℝ) else 0 := by
                refine Finset.sum_le_sum fun w₁ hw₁ ↦ ?_
                simp [(Finset.ne_of_mem_erase hw₁).symm]
              _ ≤ ∑ w₁ : Fin (E₁.msgCount 0),
                  if DecoderDecision.decoded ((⟨0, w₁'⟩ : MsgCode E₁), est₂) ≠
                      .decoded (⟨0, w₁⟩, ⟨0, default⟩)
                  then (1 : ℝ) else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun _ _ _ ↦ by split_ifs <;> norm_num)
          · simp [hcard0]; norm_num
          · simp [hcard0]; norm_num
      have hden : (E₁.msgCount 0 : ℝ) = 16 := by simp [hcard0]
      rw [hden]
      linarith
    have h00_le :
        ((∑ w₁ : Fin (E₁.msgCount (0, 0).1), ∑ w₂ : Fin (E₂.msgCount (0, 0).2),
            subDecoder12CondErr W E₁ E₂ P₁₂ C dec (0, 0) w₁ w₂) /
          ((E₁.msgCount (0, 0).1 : ℝ) * (E₂.msgCount (0, 0).2 : ℝ))) *
          (prior (0, 0)).toReal ≤
        ∑ g : Fin 3 × Fin 3,
          ((∑ w₁ : Fin (E₁.msgCount g.1), ∑ w₂ : Fin (E₂.msgCount g.2),
              subDecoder12CondErr W E₁ E₂ P₁₂ C dec g w₁ w₂) /
            ((E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ))) * (prior g).toReal :=
      Finset.single_le_sum (fun g _ ↦ h00_nonneg g) (Finset.mem_univ (0, 0))
    exact le_trans hge00 h00_le
  refine ⟨W, E₁, E₂, P₁₂, prior, hbound, hgap, hgep, ?_⟩
  rintro ⟨C, hC⟩
  have h1 := hgep C (subDecoder12Rule W E₁ E₂ P₁₂ prior C)
  linarith

/-- Universal counterexample refuting strict `>` in Theorem 1's RCU tail probabilities (even with
cap `1`): on a `Unit`-output channel (`N = 1`, `G₁ = Fin 2`, `G₂ = Unit`),
`syncJointLiteralStrictBound = 0 < 1 / 2 ≤ syncAvgGEP12` for every codebook and decoder. -/
theorem syncJointLiteralStrictBound_counterexample :
    ∃ (W : DiscreteChannel (Unit × Unit) Unit)
      (E₁ : CodeEnsemble Unit (Fin 2) 1) (E₂ : CodeEnsemble Unit Unit 1)
      (P₁₂ : RegionPartition (Fin 2 × Unit)) (prior : PMF (Fin 2 × Unit)),
      syncJointLiteralStrictBound W E₁ E₂ P₁₂ prior = 0 ∧
        (∀ C : SyncCodebook E₁ E₂,
          ∀ dec : (Fin 1 → Unit) → DecoderDecision (MsgCode E₁ × MsgCode E₂),
            1 / 2 ≤ syncAvgGEP12 W E₁ E₂ P₁₂ prior C dec) ∧
        (¬ ∃ C : SyncCodebook E₁ E₂,
          syncAvgGEP12 W E₁ E₂ P₁₂ prior C (subDecoder12Rule W E₁ E₂ P₁₂ prior C) ≤
            syncJointLiteralStrictBound W E₁ E₂ P₁₂ prior) := by
  classical
  let W : DiscreteChannel (Unit × Unit) Unit := fun _ ↦ PMF.pure ()
  let E₁ : CodeEnsemble Unit (Fin 2) 1 :=
    { inputDist := fun _ ↦ PMF.pure ()
      msgCount := fun _ ↦ 1
      rate := fun _ ↦ 0
      msgCount_pos := fun _ ↦ by omega
      msgCount_le_two_rpow := fun _ ↦ by simp }
  let E₂ : CodeEnsemble Unit Unit 1 :=
    { inputDist := fun _ ↦ PMF.pure ()
      msgCount := fun _ ↦ 1
      rate := fun _ ↦ 0
      msgCount_pos := fun _ ↦ by omega
      msgCount_le_two_rpow := fun _ ↦ by simp }
  let P₁₂ : RegionPartition (Fin 2 × Unit) :=
    { op := Finset.univ
      margin := ∅
      collision := ∅
      disjoint_op_margin := Finset.disjoint_empty_right _
      disjoint_op_collision := Finset.disjoint_empty_right _
      disjoint_margin_collision := Finset.disjoint_empty_left _
      mem_trichotomy := fun g ↦ Or.inl (Finset.mem_univ g) }
  let prior : PMF (Fin 2 × Unit) := PMF.uniformFintype (Fin 2 × Unit)
  have hprior : ∀ g : Fin 2 × Unit, (prior g).toReal = 1 / 2 := fun g ↦ by
    simp [prior]
  have hlik : ∀ g x₁ x₂ y, syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y = 1 / 2 := by
    intro g x₁ x₂ y
    rw [syncJointLikelihood_def, joint_toReal_pmf_eq_one_of_unique, hprior]
    simp [E₁, E₂]
  have hzero : syncJointLiteralStrictBound W E₁ E₂ P₁₂ prior = 0 := by
    rw [syncJointLiteralStrictBound]
    simp only [P₁₂, Finset.empty_union, Finset.filter_empty, Finset.sum_empty, mul_zero,
      add_zero]
    simp [rcuJointStrictOne, rcuJointStrictTwo, rcuJointStrictEmpty, hlik]
  have hgep : ∀ C : SyncCodebook E₁ E₂,
      ∀ dec : (Fin 1 → Unit) → DecoderDecision (MsgCode E₁ × MsgCode E₂),
        1 / 2 ≤ syncAvgGEP12 W E₁ E₂ P₁₂ prior C dec := by
    intro C dec
    rw [syncAvgGEP12_def, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_unique]
    rw [Fin.sum_univ_two]
    have hc : ∀ i : Fin 2,
        ((subDecoder12CondErr W E₁ E₂ P₁₂ C dec (i, default) default default) /
          ((E₁.msgCount i : ℝ) * (E₂.msgCount (default : Unit) : ℝ))) *
            (prior (i, default)).toReal =
        (if dec default ≠ .decoded (⟨i, default⟩, ⟨(), default⟩) then (1 : ℝ) / 2 else 0) := by
      intro i
      have hi1 : E₁.msgCount i = 1 := rfl
      have hi2 : E₂.msgCount (default : Unit) = 1 := rfl
      simp only [hi1, hi2, Nat.cast_one, mul_one, div_one, hprior]
      rw [subDecoder12CondErr_def, regionCondErr_of_mem_op P₁₂ (Finset.mem_univ _),
        Fintype.sum_unique, joint_toReal_pmf_eq_one_of_unique]
      have h0d : (default : Fin (E₁.msgCount i)) = 0 := Subsingleton.elim _ _
      have hud : (default : Fin 1 → Unit) = fun _ ↦ () := Subsingleton.elim _ _
      simp [h0d, hud]
    rw [hc 0, hc 1]
    cases hd : dec default with
    | collision => simp
    | decoded est =>
      by_cases h0 : est = (⟨0, default⟩, ⟨(), default⟩)
      · have hne : DecoderDecision.decoded est ≠
            .decoded (⟨1, default⟩, ⟨(), default⟩) := by
          intro h
          rw [h0] at h
          have h1 := congrArg Sigma.fst (Prod.mk.inj (DecoderDecision.decoded.inj h)).1
          simp at h1
        rw [ite_eq_right (not_not.mpr (congrArg DecoderDecision.decoded h0)), ite_eq_left hne]
        norm_num
      · have hne0 : DecoderDecision.decoded est ≠
            .decoded (⟨0, default⟩, ⟨(), default⟩) :=
          fun h ↦ h0 (DecoderDecision.decoded.inj h)
        rw [ite_eq_left hne0]
        have h1_nn : 0 ≤ (if DecoderDecision.decoded est ≠
            .decoded (⟨1, default⟩, ⟨(), default⟩) then (1 : ℝ) / 2 else 0) := by
          split_ifs <;> norm_num
        linarith
  refine ⟨W, E₁, E₂, P₁₂, prior, hzero, hgep, ?_⟩
  rintro ⟨C, hC⟩
  have h1 := hgep C (subDecoder12Rule W E₁ E₂ P₁₂ prior C)
  linarith

/-- Universal counterexample refuting the full literal Theorem 1 formula
`syncJointLiteralPaperBound` (lines 118–146 of `ISIT2026_Arxiv_Version.tex`), via both the
`1 / |R|` discrepancy (`29 / 32 > 23 / 27`) and the strict `<` discrepancy (`1 / 2 > 0`). -/
theorem syncJointLiteralPaperBound_counterexample :
    (∃ (W : DiscreteChannel (Unit × Unit) Unit)
        (E₁ : CodeEnsemble Unit (Fin 3) 1) (E₂ : CodeEnsemble Unit (Fin 3) 1)
        (P₁₂ : RegionPartition (Fin 3 × Fin 3)) (prior : PMF (Fin 3 × Fin 3)),
        syncJointLiteralPaperBound W E₁ E₂ P₁₂ prior ≤ 23 / 27 ∧
          ∀ C : SyncCodebook E₁ E₂,
            ∀ dec : (Fin 1 → Unit) → DecoderDecision (MsgCode E₁ × MsgCode E₂),
              29 / 32 ≤ syncAvgGEP12 W E₁ E₂ P₁₂ prior C dec) ∧
    (∃ (W : DiscreteChannel (Unit × Unit) Unit)
        (E₁ : CodeEnsemble Unit (Fin 2) 1) (E₂ : CodeEnsemble Unit Unit 1)
        (P₁₂ : RegionPartition (Fin 2 × Unit)) (prior : PMF (Fin 2 × Unit)),
        syncJointLiteralPaperBound W E₁ E₂ P₁₂ prior ≤ 0 ∧
          ∀ C : SyncCodebook E₁ E₂,
            ∀ dec : (Fin 1 → Unit) → DecoderDecision (MsgCode E₁ × MsgCode E₂),
              1 / 2 ≤ syncAvgGEP12 W E₁ E₂ P₁₂ prior C dec) := by
  constructor
  · obtain ⟨W, E₁, E₂, P₁₂, prior, hcap, _, hgep, _⟩ :=
      syncJointLiteralCapBound_counterexample
    exact ⟨W, E₁, E₂, P₁₂, prior,
      le_trans (syncJointLiteralPaperBound_le_cap W E₁ E₂ P₁₂ prior) hcap, hgep⟩
  · obtain ⟨W, E₁, E₂, P₁₂, prior, hzero, hgep, _⟩ :=
      syncJointLiteralStrictBound_counterexample
    exact ⟨W, E₁, E₂, P₁₂, prior,
      le_trans (syncJointLiteralPaperBound_le_strict W E₁ E₂ P₁₂ prior) hzero.le, hgep⟩

end Papers.arxiv_2511_17718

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

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Joint Sub-Decoder `D_{12}` Decision Rule and Bound Expressions

Defines the weighted likelihood, marginalized output distributions, optimal Neyman–Pearson
thresholds, constraint set, deterministic sub-decoder rule `subDecoder12Rule`, and repaired
grouped and pairwise upper bounds (`syncJointBoundGrouped`, `syncJointBound`) for Section II-A
(`Theorem 1`) and Appendix A of Mirhosseini and Luo
(`arXiv:2511.17718v2`).

## Main declarations

- `Papers.arxiv_2511_17718.syncJointLikelihood`,
  `Papers.arxiv_2511_17718.syncMarginalOutPMF`,
  `Papers.arxiv_2511_17718.syncCondOutGivenX1PMF`,
  `Papers.arxiv_2511_17718.syncCondOutGivenX2PMF`.
- `Papers.arxiv_2511_17718.syncJointThreshEmpty`,
  `Papers.arxiv_2511_17718.syncJointThreshOne`,
  `Papers.arxiv_2511_17718.syncJointThreshTwo`,
  `Papers.arxiv_2511_17718.syncJointConstraintSet`,
  `Papers.arxiv_2511_17718.subDecoder12Rule`.
- `Papers.arxiv_2511_17718.rcuJointProbOne`,
  `Papers.arxiv_2511_17718.rcuJointProbTwo`,
  `Papers.arxiv_2511_17718.rcuJointProbEmpty`,
  `Papers.arxiv_2511_17718.jointIncorrectBoundOne`,
  `Papers.arxiv_2511_17718.jointIncorrectBoundTwo`,
  `Papers.arxiv_2511_17718.jointIncorrectBoundEmpty`,
  `Papers.arxiv_2511_17718.jointMissCollBoundOne`,
  `Papers.arxiv_2511_17718.jointMissCollBoundTwo`,
  `Papers.arxiv_2511_17718.jointMissCollBoundEmpty`,
  `Papers.arxiv_2511_17718.syncJointBoundGrouped`,
  `Papers.arxiv_2511_17718.syncJointBound`,
  `Papers.arxiv_2511_17718.syncJointBoundGrouped_le_syncJointBound`.

## Source correspondence

In `ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`):
- Section II-A (`Theorem 1`, lines 115–147): pairwise bound terms.
- Appendix A (`\label{AppGEP12}`, lines 319–544): weighted likelihood, constraint sets, optimal
  thresholds, and `D_{12}` decoding rule.

## Formalization Notes

See `README.md#formalization-notes`:
1. The RCU tail event uses non-strict `≤` (`ℓ_g ≤ ℓ_{g̃}`) rather than strict `<` to handle ties in
   `argmax`.
2. Pulling `min` inside the RCU sum requires cap `1` (or grouped `min 1 (∑ ...)`), not `1 / |R|`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

/-! ### Weighted likelihood and channel output marginals -/

section LikelihoodAndMarginals

variable {X₁ G₁ X₂ G₂ Y : Type*} {N : ℕ}

/-- Weighted likelihood `\ell_g(x_1, x_2, y) = P(y | x_1, x_2) P(g) 2^{-N(r_{g_1} + r_{g_2})}`
for joint sub-decoder `D_{12}`. -/
def syncJointLikelihood (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (g : G₁ × G₂)
    (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) : ℝ :=
  (syncBlockChannel W N x₁ x₂ y).toReal * (prior g).toReal *
    (2 : ℝ) ^ (-((N : ℝ) * (E₁.rate g.1 + E₂.rate g.2)))

lemma syncJointLikelihood_def (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (g : G₁ × G₂)
    (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) :
    syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y = (syncBlockChannel W N x₁ x₂ y).toReal *
      (prior g).toReal * (2 : ℝ) ^ (-((N : ℝ) * (E₁.rate g.1 + E₂.rate g.2))) := by
  rw [syncJointLikelihood]

/-- Nonnegativity of `syncJointLikelihood`. -/
theorem syncJointLikelihood_nonneg (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (g : G₁ × G₂)
    (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) :
    0 ≤ syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y := by
  rw [syncJointLikelihood_def]
  exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (Real.rpow_nonneg zero_le_two _)

/-- Marginal output distribution `P_g(Y^{(N)})` under coding vector `g`. -/
def syncMarginalOutPMF (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (g : G₁ × G₂) : PMF (Fin N → Y) :=
  (E₁.wordPMF g.1).bind fun x₁ ↦ (E₂.wordPMF g.2).bind fun x₂ ↦ syncBlockChannel W N x₁ x₂

lemma syncMarginalOutPMF_def (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (g : G₁ × G₂) :
    syncMarginalOutPMF W E₁ E₂ g =
      (E₁.wordPMF g.1).bind fun x₁ ↦ (E₂.wordPMF g.2).bind fun x₂ ↦ syncBlockChannel W N x₁ x₂ := by
  rw [syncMarginalOutPMF]

/-- Conditional output distribution `P_{g_2}(Y^{(N)} | X_1^{(N)})` given `x₁` when user 2 uses
coding option `g₂`. -/
def syncCondOutGivenX1PMF (W : DiscreteChannel (X₁ × X₂) Y) (E₂ : CodeEnsemble X₂ G₂ N)
    (g₂ : G₂) (x₁ : Fin N → X₁) : PMF (Fin N → Y) :=
  (E₂.wordPMF g₂).bind fun x₂ ↦ syncBlockChannel W N x₁ x₂

lemma syncCondOutGivenX1PMF_def (W : DiscreteChannel (X₁ × X₂) Y) (E₂ : CodeEnsemble X₂ G₂ N)
    (g₂ : G₂) (x₁ : Fin N → X₁) :
    syncCondOutGivenX1PMF W E₂ g₂ x₁ =
      (E₂.wordPMF g₂).bind fun x₂ ↦ syncBlockChannel W N x₁ x₂ := by
  rw [syncCondOutGivenX1PMF]

/-- Conditional output distribution `P_{g_1}(Y^{(N)} | X_2^{(N)})` given `x₂` when user 1 uses
coding option `g₁`. -/
def syncCondOutGivenX2PMF (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (g₁ : G₁) (x₂ : Fin N → X₂) : PMF (Fin N → Y) :=
  (E₁.wordPMF g₁).bind fun x₁ ↦ syncBlockChannel W N x₁ x₂

lemma syncCondOutGivenX2PMF_def (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (g₁ : G₁) (x₂ : Fin N → X₂) :
    syncCondOutGivenX2PMF W E₁ g₁ x₂ =
      (E₁.wordPMF g₁).bind fun x₁ ↦ syncBlockChannel W N x₁ x₂ := by
  rw [syncCondOutGivenX2PMF]

/-- Pointwise real probability mass of `syncCondOutGivenX1PMF` as a sum over user 2 codewords. -/
theorem toReal_syncCondOutGivenX1PMF_apply [Fintype X₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₂ : CodeEnsemble X₂ G₂ N) (g₂ : G₂) (x₁ : Fin N → X₁) (y : Fin N → Y) :
    (syncCondOutGivenX1PMF W E₂ g₂ x₁ y).toReal =
      ∑ x₂ : Fin N → X₂, (E₂.wordPMF g₂ x₂).toReal * (syncBlockChannel W N x₁ x₂ y).toReal := by
  rw [syncCondOutGivenX1PMF_def]
  exact toReal_channelOutputPMF_apply (E₂.wordPMF g₂) (fun x₂ ↦ syncBlockChannel W N x₁ x₂) y

/-- Pointwise real probability mass of `syncCondOutGivenX2PMF` as a sum over user 1 codewords. -/
theorem toReal_syncCondOutGivenX2PMF_apply [Fintype X₁] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (g₁ : G₁) (x₂ : Fin N → X₂) (y : Fin N → Y) :
    (syncCondOutGivenX2PMF W E₁ g₁ x₂ y).toReal =
      ∑ x₁ : Fin N → X₁, (E₁.wordPMF g₁ x₁).toReal * (syncBlockChannel W N x₁ x₂ y).toReal := by
  rw [syncCondOutGivenX2PMF_def]
  exact toReal_channelOutputPMF_apply (E₁.wordPMF g₁) (fun x₁ ↦ syncBlockChannel W N x₁ x₂) y

/-- Pointwise real probability mass of `syncMarginalOutPMF` as an iterated codeword sum. -/
theorem toReal_syncMarginalOutPMF_apply [Fintype X₁] [Fintype X₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (g : G₁ × G₂) (y : Fin N → Y) :
    (syncMarginalOutPMF W E₁ E₂ g y).toReal =
      ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂,
        (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
          (syncBlockChannel W N x₁ x₂ y).toReal := by
  rw [syncMarginalOutPMF_def, ← channelOutputPMF_def, toReal_channelOutputPMF_apply]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  change (E₁.wordPMF g.1 x₁).toReal * (syncCondOutGivenX1PMF W E₂ g.2 x₁ y).toReal = _
  simp_rw [toReal_syncCondOutGivenX1PMF_apply, Finset.mul_sum, mul_assoc]

end LikelihoodAndMarginals

/-! ### Optimal thresholds and sub-decoder `D_{12}` -/

section SubDecoder12

variable {X₁ G₁ X₂ G₂ Y : Type*} {N : ℕ}

/-- Optimal Case `{}` threshold `\gamma_{\{\}}^*(\tilde{g}, y) = P(\tilde{g}) P_{\tilde{g}}(y)`.
-/
def syncJointThreshEmpty (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (gTilde : G₁ × G₂)
    (y : Fin N → Y) : ℝ :=
  (prior gTilde).toReal * (syncMarginalOutPMF W E₁ E₂ gTilde y).toReal

lemma syncJointThreshEmpty_def (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (gTilde : G₁ × G₂) (y : Fin N → Y) :
    syncJointThreshEmpty W E₁ E₂ prior gTilde y =
      (prior gTilde).toReal * (syncMarginalOutPMF W E₁ E₂ gTilde y).toReal := by
  rw [syncJointThreshEmpty]

/-- Nonnegativity of `syncJointThreshEmpty`. -/
theorem syncJointThreshEmpty_nonneg (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (gTilde : G₁ × G₂) (y : Fin N → Y) :
    0 ≤ syncJointThreshEmpty W E₁ E₂ prior gTilde y := by
  rw [syncJointThreshEmpty_def]; exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Optimal Case `{1}` threshold `\gamma_{\{1\}}^*(\tilde{g}, x_1, y) = 2^{-N r_{\tilde{g}_1}}
P(\tilde{g}) P_{\tilde{g}_2}(y | x_1)`. -/
def syncJointThreshOne (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (gTilde : G₁ × G₂)
    (x₁ : Fin N → X₁) (y : Fin N → Y) : ℝ :=
  (2 : ℝ) ^ (-((N : ℝ) * E₁.rate gTilde.1)) * (prior gTilde).toReal *
    (syncCondOutGivenX1PMF W E₂ gTilde.2 x₁ y).toReal

lemma syncJointThreshOne_def (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (gTilde : G₁ × G₂)
    (x₁ : Fin N → X₁) (y : Fin N → Y) :
    syncJointThreshOne W E₁ E₂ prior gTilde x₁ y = (2 : ℝ) ^ (-((N : ℝ) * E₁.rate gTilde.1)) *
      (prior gTilde).toReal * (syncCondOutGivenX1PMF W E₂ gTilde.2 x₁ y).toReal := by
  rw [syncJointThreshOne]

/-- Nonnegativity of `syncJointThreshOne`. -/
theorem syncJointThreshOne_nonneg (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (gTilde : G₁ × G₂)
    (x₁ : Fin N → X₁) (y : Fin N → Y) :
    0 ≤ syncJointThreshOne W E₁ E₂ prior gTilde x₁ y := by
  rw [syncJointThreshOne_def]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg

/-- Optimal Case `{2}` threshold `\gamma_{\{2\}}^*(\tilde{g}, x_2, y) = 2^{-N r_{\tilde{g}_2}}
P(\tilde{g}) P_{\tilde{g}_1}(y | x_2)`. -/
def syncJointThreshTwo (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (gTilde : G₁ × G₂)
    (x₂ : Fin N → X₂) (y : Fin N → Y) : ℝ :=
  (2 : ℝ) ^ (-((N : ℝ) * E₂.rate gTilde.2)) * (prior gTilde).toReal *
    (syncCondOutGivenX2PMF W E₁ gTilde.1 x₂ y).toReal

lemma syncJointThreshTwo_def (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (gTilde : G₁ × G₂)
    (x₂ : Fin N → X₂) (y : Fin N → Y) :
    syncJointThreshTwo W E₁ E₂ prior gTilde x₂ y = (2 : ℝ) ^ (-((N : ℝ) * E₂.rate gTilde.2)) *
      (prior gTilde).toReal * (syncCondOutGivenX2PMF W E₁ gTilde.1 x₂ y).toReal := by
  rw [syncJointThreshTwo]

/-- Nonnegativity of `syncJointThreshTwo`. -/
theorem syncJointThreshTwo_nonneg (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (gTilde : G₁ × G₂)
    (x₂ : Fin N → X₂) (y : Fin N → Y) :
    0 ≤ syncJointThreshTwo W E₁ E₂ prior gTilde x₂ y := by
  rw [syncJointThreshTwo_def]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg

/-- Candidate constraint set `\mathcal{S}_I^{(D_{12})}` for joint sub-decoder `D_{12}`: message-code
pairs `(cand₁, cand₂)` with `(cand₁.1, cand₂.1) ∈ P₁₂.op` whose weighted likelihood strictly beats
every active threshold over `P₁₂.margin ∪ P₁₂.collision`. -/
def syncJointConstraintSet [Fintype G₁] [Fintype G₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁₂ : RegionPartition (G₁ × G₂))
    (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂) (y : Fin N → Y) :
    Finset (MsgCode E₁ × MsgCode E₂) := by
  classical
  exact Finset.univ.filter fun cand ↦ (cand.1.1, cand.2.1) ∈ P₁₂.op ∧
    ∀ gTilde : G₁ × G₂, gTilde ∈ P₁₂.margin ∨ gTilde ∈ P₁₂.collision →
      syncJointThreshEmpty W E₁ E₂ prior gTilde y <
        syncJointLikelihood W E₁ E₂ prior (cand.1.1, cand.2.1) (C.1 cand.1) (C.2 cand.2) y ∧
      (gTilde.1 = cand.1.1 → syncJointThreshOne W E₁ E₂ prior gTilde (C.1 cand.1) y <
        syncJointLikelihood W E₁ E₂ prior (cand.1.1, cand.2.1) (C.1 cand.1) (C.2 cand.2) y) ∧
      (gTilde.2 = cand.2.1 → syncJointThreshTwo W E₁ E₂ prior gTilde (C.2 cand.2) y <
        syncJointLikelihood W E₁ E₂ prior (cand.1.1, cand.2.1) (C.1 cand.1) (C.2 cand.2) y)

lemma syncJointConstraintSet_def [Fintype G₁] [Fintype G₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁₂ : RegionPartition (G₁ × G₂))
    (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂) (y : Fin N → Y) :
    syncJointConstraintSet W E₁ E₂ P₁₂ prior C y = by
      classical
      exact Finset.univ.filter fun cand ↦ (cand.1.1, cand.2.1) ∈ P₁₂.op ∧
        ∀ gTilde : G₁ × G₂, gTilde ∈ P₁₂.margin ∨ gTilde ∈ P₁₂.collision →
          syncJointThreshEmpty W E₁ E₂ prior gTilde y <
            syncJointLikelihood W E₁ E₂ prior (cand.1.1, cand.2.1) (C.1 cand.1) (C.2 cand.2) y ∧
          (gTilde.1 = cand.1.1 → syncJointThreshOne W E₁ E₂ prior gTilde (C.1 cand.1) y <
            syncJointLikelihood W E₁ E₂ prior (cand.1.1, cand.2.1)
              (C.1 cand.1) (C.2 cand.2) y) ∧
          (gTilde.2 = cand.2.1 → syncJointThreshTwo W E₁ E₂ prior gTilde (C.2 cand.2) y <
            syncJointLikelihood W E₁ E₂ prior (cand.1.1, cand.2.1)
              (C.1 cand.1) (C.2 cand.2) y) := by
  rw [syncJointConstraintSet]

@[simp] theorem mem_syncJointConstraintSet_iff [Fintype G₁] [Fintype G₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂))
    (C : SyncCodebook E₁ E₂) (y : Fin N → Y) (cand : MsgCode E₁ × MsgCode E₂) :
    cand ∈ syncJointConstraintSet W E₁ E₂ P₁₂ prior C y ↔
      (cand.1.1, cand.2.1) ∈ P₁₂.op ∧
        ∀ gTilde : G₁ × G₂, gTilde ∈ P₁₂.margin ∨ gTilde ∈ P₁₂.collision →
          syncJointThreshEmpty W E₁ E₂ prior gTilde y <
            syncJointLikelihood W E₁ E₂ prior (cand.1.1, cand.2.1) (C.1 cand.1) (C.2 cand.2) y ∧
          (gTilde.1 = cand.1.1 → syncJointThreshOne W E₁ E₂ prior gTilde (C.1 cand.1) y <
            syncJointLikelihood W E₁ E₂ prior (cand.1.1, cand.2.1)
              (C.1 cand.1) (C.2 cand.2) y) ∧
          (gTilde.2 = cand.2.1 → syncJointThreshTwo W E₁ E₂ prior gTilde (C.2 cand.2) y <
            syncJointLikelihood W E₁ E₂ prior (cand.1.1, cand.2.1)
              (C.1 cand.1) (C.2 cand.2) y) := by
  classical rw [syncJointConstraintSet_def]; simp

/-- Joint sub-decoder rule `D_{12}`: outputs the weighted-likelihood maximizer over
`syncJointConstraintSet` when nonempty, and declares `.collision` otherwise. -/
def subDecoder12Rule [Fintype G₁] [Fintype G₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁₂ : RegionPartition (G₁ × G₂))
    (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂) (y : Fin N → Y) :
    DecoderDecision (MsgCode E₁ × MsgCode E₂) :=
  let S := syncJointConstraintSet W E₁ E₂ P₁₂ prior C y
  if hS : S.Nonempty then
    .decoded (finsetArgmax S hS fun cand ↦
      syncJointLikelihood W E₁ E₂ prior (cand.1.1, cand.2.1) (C.1 cand.1) (C.2 cand.2) y)
  else .collision

lemma subDecoder12Rule_def [Fintype G₁] [Fintype G₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁₂ : RegionPartition (G₁ × G₂))
    (prior : PMF (G₁ × G₂)) (C : SyncCodebook E₁ E₂) (y : Fin N → Y) :
    subDecoder12Rule W E₁ E₂ P₁₂ prior C y =
      let S := syncJointConstraintSet W E₁ E₂ P₁₂ prior C y
      if hS : S.Nonempty then
        .decoded (finsetArgmax S hS fun cand ↦
          syncJointLikelihood W E₁ E₂ prior (cand.1.1, cand.2.1) (C.1 cand.1) (C.2 cand.2) y)
      else .collision := by
  rw [subDecoder12Rule]

end SubDecoder12

/-! ### Repaired RCU probabilities and upper bound expressions -/

section BoundDefinitions

variable {X₁ G₁ X₂ G₂ Y : Type*} {N : ℕ}

/-- RCU conditional tail probability for Case `{1}` (`\ell_g(x_1, x_2, y) \le
\ell_{\tilde{g}}(x_1, \tilde{X}_2, y)`). Uses non-strict `≤` to handle `argmax` ties. -/
def rcuJointProbOne [Fintype X₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) : ℝ := by
  classical
  exact ∑ x₂' : Fin N → X₂, if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
      syncJointLikelihood W E₁ E₂ prior gTilde x₁ x₂' y
    then (E₂.wordPMF gTilde.2 x₂').toReal else 0

lemma rcuJointProbOne_def [Fintype X₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) :
    rcuJointProbOne W E₁ E₂ prior g gTilde x₁ x₂ y = by
      classical
      exact ∑ x₂' : Fin N → X₂, if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
          syncJointLikelihood W E₁ E₂ prior gTilde x₁ x₂' y
        then (E₂.wordPMF gTilde.2 x₂').toReal else 0 := by
  rw [rcuJointProbOne]

/-- Nonnegativity of `rcuJointProbOne`. -/
theorem rcuJointProbOne_nonneg [Fintype X₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) :
    0 ≤ rcuJointProbOne W E₁ E₂ prior g gTilde x₁ x₂ y := by
  classical rw [rcuJointProbOne_def]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- RCU conditional tail probability for Case `{2}` (`\ell_g(x_1, x_2, y) \le
\ell_{\tilde{g}}(\tilde{X}_1, x_2, y)`). Uses non-strict `≤` to handle `argmax` ties. -/
def rcuJointProbTwo [Fintype X₁] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) : ℝ := by
  classical
  exact ∑ x₁' : Fin N → X₁, if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
      syncJointLikelihood W E₁ E₂ prior gTilde x₁' x₂ y
    then (E₁.wordPMF gTilde.1 x₁').toReal else 0

lemma rcuJointProbTwo_def [Fintype X₁] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) :
    rcuJointProbTwo W E₁ E₂ prior g gTilde x₁ x₂ y = by
      classical
      exact ∑ x₁' : Fin N → X₁, if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
          syncJointLikelihood W E₁ E₂ prior gTilde x₁' x₂ y
        then (E₁.wordPMF gTilde.1 x₁').toReal else 0 := by
  rw [rcuJointProbTwo]

/-- Nonnegativity of `rcuJointProbTwo`. -/
theorem rcuJointProbTwo_nonneg [Fintype X₁] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) :
    0 ≤ rcuJointProbTwo W E₁ E₂ prior g gTilde x₁ x₂ y := by
  classical rw [rcuJointProbTwo_def]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- RCU conditional tail probability for Case `{}` (`\ell_g(x_1, x_2, y) \le
\ell_{\tilde{g}}(\tilde{X}_1, \tilde{X}_2, y)`). Uses non-strict `≤` to handle `argmax` ties. -/
def rcuJointProbEmpty [Fintype X₁] [Fintype X₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) : ℝ := by
  classical
  exact ∑ x₁' : Fin N → X₁, ∑ x₂' : Fin N → X₂,
    if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
        syncJointLikelihood W E₁ E₂ prior gTilde x₁' x₂' y
    then (E₁.wordPMF gTilde.1 x₁').toReal * (E₂.wordPMF gTilde.2 x₂').toReal else 0

lemma rcuJointProbEmpty_def [Fintype X₁] [Fintype X₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) :
    rcuJointProbEmpty W E₁ E₂ prior g gTilde x₁ x₂ y = by
      classical
      exact ∑ x₁' : Fin N → X₁, ∑ x₂' : Fin N → X₂,
        if syncJointLikelihood W E₁ E₂ prior g x₁ x₂ y ≤
            syncJointLikelihood W E₁ E₂ prior gTilde x₁' x₂' y
        then (E₁.wordPMF gTilde.1 x₁').toReal * (E₂.wordPMF gTilde.2 x₂').toReal else 0 := by
  rw [rcuJointProbEmpty]

/-- Nonnegativity of `rcuJointProbEmpty`. -/
theorem rcuJointProbEmpty_nonneg [Fintype X₁] [Fintype X₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y : Fin N → Y) :
    0 ≤ rcuJointProbEmpty W E₁ E₂ prior g gTilde x₁ x₂ y := by
  classical rw [rcuJointProbEmpty_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- Repaired pairwise incorrect-decoding bound `B_{i\{1\}}^{(D_{12})}(\tilde{g}, g)` using cap `1`.
-/
def jointIncorrectBoundOne [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) : ℝ :=
  (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
    (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
      (syncBlockChannel W N x₁ x₂ y).toReal *
      min 1 ((2 : ℝ) ^ ((N : ℝ) * E₂.rate gTilde.2) *
        rcuJointProbOne W E₁ E₂ prior g gTilde x₁ x₂ y)

lemma jointIncorrectBoundOne_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) :
    jointIncorrectBoundOne W E₁ E₂ prior g gTilde =
      (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
        (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
          (syncBlockChannel W N x₁ x₂ y).toReal *
          min 1 ((2 : ℝ) ^ ((N : ℝ) * E₂.rate gTilde.2) *
            rcuJointProbOne W E₁ E₂ prior g gTilde x₁ x₂ y) := by
  rw [jointIncorrectBoundOne]

/-- Repaired pairwise incorrect-decoding bound `B_{i\{2\}}^{(D_{12})}(\tilde{g}, g)` using cap `1`.
-/
def jointIncorrectBoundTwo [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) : ℝ :=
  (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
    (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
      (syncBlockChannel W N x₁ x₂ y).toReal *
      min 1 ((2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
        rcuJointProbTwo W E₁ E₂ prior g gTilde x₁ x₂ y)

lemma jointIncorrectBoundTwo_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) :
    jointIncorrectBoundTwo W E₁ E₂ prior g gTilde =
      (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
        (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
          (syncBlockChannel W N x₁ x₂ y).toReal *
          min 1 ((2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
            rcuJointProbTwo W E₁ E₂ prior g gTilde x₁ x₂ y) := by
  rw [jointIncorrectBoundTwo]

/-- Repaired pairwise incorrect-decoding bound `B_{i\{\}}^{(D_{12})}(\tilde{g}, g)` using cap `1`.
-/
def jointIncorrectBoundEmpty [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) : ℝ :=
  (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
    (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
      (syncBlockChannel W N x₁ x₂ y).toReal *
      min 1 ((2 : ℝ) ^ ((N : ℝ) * (E₁.rate gTilde.1 + E₂.rate gTilde.2)) *
        rcuJointProbEmpty W E₁ E₂ prior g gTilde x₁ x₂ y)

lemma jointIncorrectBoundEmpty_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) :
    jointIncorrectBoundEmpty W E₁ E₂ prior g gTilde =
      (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
        (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
          (syncBlockChannel W N x₁ x₂ y).toReal *
          min 1 ((2 : ℝ) ^ ((N : ℝ) * (E₁.rate gTilde.1 + E₂.rate gTilde.2)) *
            rcuJointProbEmpty W E₁ E₂ prior g gTilde x₁ x₂ y) := by
  rw [jointIncorrectBoundEmpty]

/-- Miss-detection and collision bound `B_{mc\{1\}}^{(D_{12})}(\tilde{g}, g)` for Case `{1}`. -/
def jointMissCollBoundOne [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) : ℝ :=
  min (prior g).toReal ((prior gTilde).toReal * (2 : ℝ) ^ ((N : ℝ) * E₂.rate g.2) *
    ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
      (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
        (syncBlockChannel W N x₁ x₂ y).toReal *
        ((syncCondOutGivenX1PMF W E₂ gTilde.2 x₁ y).toReal /
          (syncBlockChannel W N x₁ x₂ y).toReal))

lemma jointMissCollBoundOne_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) :
    jointMissCollBoundOne W E₁ E₂ prior g gTilde =
      min (prior g).toReal ((prior gTilde).toReal * (2 : ℝ) ^ ((N : ℝ) * E₂.rate g.2) *
        ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
            (syncBlockChannel W N x₁ x₂ y).toReal *
            ((syncCondOutGivenX1PMF W E₂ gTilde.2 x₁ y).toReal /
              (syncBlockChannel W N x₁ x₂ y).toReal)) := by
  rw [jointMissCollBoundOne]

/-- Miss-detection and collision bound `B_{mc\{2\}}^{(D_{12})}(\tilde{g}, g)` for Case `{2}`. -/
def jointMissCollBoundTwo [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) : ℝ :=
  min (prior g).toReal ((prior gTilde).toReal * (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) *
    ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
      (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
        (syncBlockChannel W N x₁ x₂ y).toReal *
        ((syncCondOutGivenX2PMF W E₁ gTilde.1 x₂ y).toReal /
          (syncBlockChannel W N x₁ x₂ y).toReal))

lemma jointMissCollBoundTwo_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) :
    jointMissCollBoundTwo W E₁ E₂ prior g gTilde =
      min (prior g).toReal ((prior gTilde).toReal * (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) *
        ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
            (syncBlockChannel W N x₁ x₂ y).toReal *
            ((syncCondOutGivenX2PMF W E₁ gTilde.1 x₂ y).toReal /
              (syncBlockChannel W N x₁ x₂ y).toReal)) := by
  rw [jointMissCollBoundTwo]

/-- Miss-detection and collision bound `B_{mc\{\}}^{(D_{12})}(\tilde{g}, g)` for Case `{}`. -/
def jointMissCollBoundEmpty [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) : ℝ :=
  min (prior g).toReal ((prior gTilde).toReal * (2 : ℝ) ^ ((N : ℝ) * (E₁.rate g.1 + E₂.rate g.2)) *
    ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
      (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
        (syncBlockChannel W N x₁ x₂ y).toReal *
        ((syncMarginalOutPMF W E₁ E₂ gTilde y).toReal /
          (syncBlockChannel W N x₁ x₂ y).toReal))

lemma jointMissCollBoundEmpty_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) :
    jointMissCollBoundEmpty W E₁ E₂ prior g gTilde = min (prior g).toReal
      ((prior gTilde).toReal * (2 : ℝ) ^ ((N : ℝ) * (E₁.rate g.1 + E₂.rate g.2)) *
        ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
            (syncBlockChannel W N x₁ x₂ y).toReal *
            ((syncMarginalOutPMF W E₁ E₂ gTilde y).toReal /
              (syncBlockChannel W N x₁ x₂ y).toReal)) := by
  rw [jointMissCollBoundEmpty]

/-- Sharp grouped RCU upper bound on `GEP_{12}` before pulling `min` inside the sum over
operation-region coding vectors. -/
def syncJointBoundGrouped [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) : ℝ := by
  classical
  exact ∑ g ∈ P₁₂.op, ((prior g).toReal *
      ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
        (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
          (syncBlockChannel W N x₁ x₂ y).toReal *
          (min 1 (∑ gTilde ∈ P₁₂.op, if gTilde.1 = g.1 then (2 : ℝ) ^ ((N : ℝ) * E₂.rate gTilde.2) *
              rcuJointProbOne W E₁ E₂ prior g gTilde x₁ x₂ y else 0) +
            min 1 (∑ gTilde ∈ P₁₂.op, if gTilde.2 = g.2 then
              (2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
                rcuJointProbTwo W E₁ E₂ prior g gTilde x₁ x₂ y else 0) +
            min 1 (∑ gTilde ∈ P₁₂.op, (2 : ℝ) ^ ((N : ℝ) * (E₁.rate gTilde.1 + E₂.rate gTilde.2)) *
              rcuJointProbEmpty W E₁ E₂ prior g gTilde x₁ x₂ y)) +
    2 * ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision,
      (if gTilde.1 = g.1 then jointMissCollBoundOne W E₁ E₂ prior g gTilde else 0) +
    2 * ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision,
      (if gTilde.2 = g.2 then jointMissCollBoundTwo W E₁ E₂ prior g gTilde else 0) +
    2 * ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, jointMissCollBoundEmpty W E₁ E₂ prior g gTilde)

lemma syncJointBoundGrouped_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) :
    syncJointBoundGrouped W E₁ E₂ P₁₂ prior = by
      classical
      exact ∑ g ∈ P₁₂.op, ((prior g).toReal *
          ∑ x₁ : Fin N → X₁, ∑ x₂ : Fin N → X₂, ∑ y : Fin N → Y,
            (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal *
              (syncBlockChannel W N x₁ x₂ y).toReal *
              (min 1 (∑ gTilde ∈ P₁₂.op, if gTilde.1 = g.1 then
                  (2 : ℝ) ^ ((N : ℝ) * E₂.rate gTilde.2) *
                    rcuJointProbOne W E₁ E₂ prior g gTilde x₁ x₂ y else 0) +
                min 1 (∑ gTilde ∈ P₁₂.op, if gTilde.2 = g.2 then
                  (2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
                    rcuJointProbTwo W E₁ E₂ prior g gTilde x₁ x₂ y else 0) +
                min 1 (∑ gTilde ∈ P₁₂.op,
                  (2 : ℝ) ^ ((N : ℝ) * (E₁.rate gTilde.1 + E₂.rate gTilde.2)) *
                    rcuJointProbEmpty W E₁ E₂ prior g gTilde x₁ x₂ y)) +
        2 * ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision,
          (if gTilde.1 = g.1 then jointMissCollBoundOne W E₁ E₂ prior g gTilde else 0) +
        2 * ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision,
          (if gTilde.2 = g.2 then jointMissCollBoundTwo W E₁ E₂ prior g gTilde else 0) +
        2 * ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision,
          jointMissCollBoundEmpty W E₁ E₂ prior g gTilde) := by
  rw [syncJointBoundGrouped]

/-- Repaired pairwise upper bound on `GEP_{12}` for joint sub-decoder `D_{12}`. -/
def syncJointBound [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) : ℝ := by
  classical
  exact ∑ g ∈ P₁₂.op,
    ((∑ gTilde ∈ P₁₂.op,
        if gTilde.1 = g.1 then jointIncorrectBoundOne W E₁ E₂ prior g gTilde else 0) +
      (∑ gTilde ∈ P₁₂.op,
        if gTilde.2 = g.2 then jointIncorrectBoundTwo W E₁ E₂ prior g gTilde else 0) +
      (∑ gTilde ∈ P₁₂.op, jointIncorrectBoundEmpty W E₁ E₂ prior g gTilde) +
      2 * ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision,
        (if gTilde.1 = g.1 then jointMissCollBoundOne W E₁ E₂ prior g gTilde else 0) +
      2 * ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision,
        (if gTilde.2 = g.2 then jointMissCollBoundTwo W E₁ E₂ prior g gTilde else 0) +
      2 * ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision, jointMissCollBoundEmpty W E₁ E₂ prior g gTilde)

lemma syncJointBound_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) :
    syncJointBound W E₁ E₂ P₁₂ prior = by
      classical
      exact ∑ g ∈ P₁₂.op,
        ((∑ gTilde ∈ P₁₂.op,
            if gTilde.1 = g.1 then jointIncorrectBoundOne W E₁ E₂ prior g gTilde else 0) +
          (∑ gTilde ∈ P₁₂.op,
            if gTilde.2 = g.2 then jointIncorrectBoundTwo W E₁ E₂ prior g gTilde else 0) +
          (∑ gTilde ∈ P₁₂.op, jointIncorrectBoundEmpty W E₁ E₂ prior g gTilde) +
          2 * ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision,
            (if gTilde.1 = g.1 then jointMissCollBoundOne W E₁ E₂ prior g gTilde else 0) +
          2 * ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision,
            (if gTilde.2 = g.2 then jointMissCollBoundTwo W E₁ E₂ prior g gTilde else 0) +
          2 * ∑ gTilde ∈ P₁₂.margin ∪ P₁₂.collision,
            jointMissCollBoundEmpty W E₁ E₂ prior g gTilde) := by
  rw [syncJointBound]

private lemma sum_triple_mul_sum {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (w : α → β → γ → ℝ) (s : Finset δ) (g : δ → α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, w a b c * ∑ d ∈ s, g d a b c) =
      ∑ d ∈ s, ∑ a : α, ∑ b : β, ∑ c : γ, w a b c * g d a b c := by
  simp_rw [Finset.mul_sum]
  calc
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d ∈ s, w a b c * g d a b c)
      = ∑ a : α, ∑ b : β, ∑ d ∈ s, ∑ c : γ, w a b c * g d a b c :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a : α, ∑ d ∈ s, ∑ b : β, ∑ c : γ, w a b c * g d a b c :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ d ∈ s, ∑ a : α, ∑ b : β, ∑ c : γ, w a b c * g d a b c := Finset.sum_comm

/-- The grouped joint sub-decoder bound `syncJointBoundGrouped` is at most the summed pairwise
bound `syncJointBound`. -/
theorem syncJointBoundGrouped_le_syncJointBound
    [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁₂ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) :
    syncJointBoundGrouped W E₁ E₂ P₁₂ prior ≤ syncJointBound W E₁ E₂ P₁₂ prior := by
  classical
  rw [syncJointBoundGrouped_def, syncJointBound_def]
  refine Finset.sum_le_sum fun g _ ↦ add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
  let w : (Fin N → X₁) → (Fin N → X₂) → (Fin N → Y) → ℝ := fun x₁ x₂ y ↦
    (E₁.wordPMF g.1 x₁).toReal * (E₂.wordPMF g.2 x₂).toReal * (syncBlockChannel W N x₁ x₂ y).toReal
  have hw : ∀ x₁ x₂ y, 0 ≤ w x₁ x₂ y := fun _ _ _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have h1 : ∀ x₁ x₂ y, min 1 (∑ gTilde ∈ P₁₂.op, if gTilde.1 = g.1 then
      (2 : ℝ) ^ ((N : ℝ) * E₂.rate gTilde.2) * rcuJointProbOne W E₁ E₂ prior g gTilde x₁ x₂ y
      else 0) ≤ ∑ gTilde ∈ P₁₂.op, if gTilde.1 = g.1 then
        min 1 ((2 : ℝ) ^ ((N : ℝ) * E₂.rate gTilde.2) *
          rcuJointProbOne W E₁ E₂ prior g gTilde x₁ x₂ y) else 0 := fun x₁ x₂ y ↦ by
    refine (min_one_sum_le_sum_min_one P₁₂.op fun gTilde _ ↦ ?_).trans_eq
      (Finset.sum_congr rfl fun gTilde _ ↦ by split_ifs <;> simp)
    split_ifs <;> [exact mul_nonneg (Real.rpow_nonneg zero_le_two _) (rcuJointProbOne_nonneg ..);
      exact le_rfl]
  have h2 : ∀ x₁ x₂ y, min 1 (∑ gTilde ∈ P₁₂.op, if gTilde.2 = g.2 then
      (2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) * rcuJointProbTwo W E₁ E₂ prior g gTilde x₁ x₂ y
      else 0) ≤ ∑ gTilde ∈ P₁₂.op, if gTilde.2 = g.2 then
        min 1 ((2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
          rcuJointProbTwo W E₁ E₂ prior g gTilde x₁ x₂ y) else 0 := fun x₁ x₂ y ↦ by
    refine (min_one_sum_le_sum_min_one P₁₂.op fun gTilde _ ↦ ?_).trans_eq
      (Finset.sum_congr rfl fun gTilde _ ↦ by split_ifs <;> simp)
    split_ifs <;> [exact mul_nonneg (Real.rpow_nonneg zero_le_two _) (rcuJointProbTwo_nonneg ..);
      exact le_rfl]
  have h0 : ∀ x₁ x₂ y, min 1 (∑ gTilde ∈ P₁₂.op,
      (2 : ℝ) ^ ((N : ℝ) * (E₁.rate gTilde.1 + E₂.rate gTilde.2)) *
        rcuJointProbEmpty W E₁ E₂ prior g gTilde x₁ x₂ y) ≤ ∑ gTilde ∈ P₁₂.op,
      min 1 ((2 : ℝ) ^ ((N : ℝ) * (E₁.rate gTilde.1 + E₂.rate gTilde.2)) *
        rcuJointProbEmpty W E₁ E₂ prior g gTilde x₁ x₂ y) := fun x₁ x₂ y ↦
    min_one_sum_le_sum_min_one P₁₂.op fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg zero_le_two _) (rcuJointProbEmpty_nonneg ..)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦
    Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (h1 x₁ x₂ y) (h2 x₁ x₂ y)) (h0 x₁ x₂ y)) (hw x₁ x₂ y))
    ENNReal.toReal_nonneg).trans_eq ?_
  have hdist : ∀ x₁ x₂ y (a b c : ℝ),
      w x₁ x₂ y * (a + b + c) = w x₁ x₂ y * a + w x₁ x₂ y * b + w x₁ x₂ y * c :=
    fun _ _ _ _ _ _ ↦ by ring
  change (prior g).toReal * ∑ x₁, ∑ x₂, ∑ y, w x₁ x₂ y * _ = _
  simp_rw [hdist, Finset.sum_add_distrib, mul_add, sum_triple_mul_sum]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  dsimp only [w]
  simp only [jointIncorrectBoundOne_def, jointIncorrectBoundTwo_def, jointIncorrectBoundEmpty_def]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun gTilde _ ↦ by by_cases hg1 : gTilde.1 = g.1 <;> simp [hg1]
    · exact Finset.sum_congr rfl fun gTilde _ ↦ by by_cases hg2 : gTilde.2 = g.2 <;> simp [hg2]
  · exact Finset.sum_congr rfl fun gTilde _ ↦ by rw [mul_add]

end BoundDefinitions
end Papers.arxiv_2511_17718

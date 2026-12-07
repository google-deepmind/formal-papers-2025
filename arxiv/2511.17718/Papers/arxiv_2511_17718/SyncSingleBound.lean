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
# Single-User Sub-Decoder `D_1` and Generalized Error Performance Bound (Theorem 2)

Formalizes Section II-B (`Theorem 2`) and Appendix B of
Mirhosseini and Luo (`arXiv:2511.17718v2`):

- Single-user marginalized channel laws `singleUserCondOutPMF`, `singleUserMarginalOutPMF`, and
  weighted likelihood `syncSingleLikelihood`.
- Optimal thresholds `syncSingleThreshEmpty`, `syncSingleThreshOne`, constraint set
  `syncSingleConstraintSet`, and single-user sub-decoder `subDecoder1Rule` (depending solely on
  user 1's codebook `C₁`).
- Repaired RCU bound `singleIncorrectBoundEmpty`, miss/collision bounds
  `singleMissCollBoundEmpty` and `singleMissCollBoundOne`, and grouped/pairwise Theorem 2 bounds
  `syncSingleBoundGrouped` and `syncSingleBound`.
- Ensemble bounds and deterministic codebook existence (`exists_syncAvgGEP1_le`,
  `exists_syncGEP1_le`).

## Main declarations

- `Papers.arxiv_2511_17718.singleUserCondOutPMF`,
  `Papers.arxiv_2511_17718.singleUserMarginalOutPMF`,
  `Papers.arxiv_2511_17718.syncSingleLikelihood`.
- `Papers.arxiv_2511_17718.syncSingleThreshEmpty`,
  `Papers.arxiv_2511_17718.syncSingleThreshOne`,
  `Papers.arxiv_2511_17718.syncSingleConstraintSet`,
  `Papers.arxiv_2511_17718.subDecoder1Rule`.
- `Papers.arxiv_2511_17718.rcuSingleProbEmpty`,
  `Papers.arxiv_2511_17718.singleIncorrectBoundEmpty`,
  `Papers.arxiv_2511_17718.singleMissCollBoundEmpty`,
  `Papers.arxiv_2511_17718.singleMissCollBoundOne`,
  `Papers.arxiv_2511_17718.syncSingleBoundGrouped`,
  `Papers.arxiv_2511_17718.syncSingleBound`.
- `Papers.arxiv_2511_17718.syncSingleBoundGrouped_le_syncSingleBound`,
  `Papers.arxiv_2511_17718.pmfExpect_syncGEP1_le_grouped`,
  `Papers.arxiv_2511_17718.pmfExpect_syncGEP1_le`,
  `Papers.arxiv_2511_17718.pmfExpect_syncAvgGEP1_le_grouped`,
  `Papers.arxiv_2511_17718.pmfExpect_syncAvgGEP1_le`,
  `Papers.arxiv_2511_17718.exists_syncAvgGEP1_le`,
  `Papers.arxiv_2511_17718.exists_syncGEP1_le`.

## Source correspondence

In `ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`):
- Section II-B (lines 152–196, Theorem 2 `\label{GEP1}`): single-user sub-decoder bound.
- Appendix B (`\label{AppGEP1}`, lines 547–646): `subDecoder1Rule`, thresholds, and proof.

## Formalization Notes

See `README.md#formalization-notes` for the RCU non-strict inequality repair (`≥` vs `>`)
and the union-bound cap repair (`min 1 ...` instead of `min (1 / |R₁|) ...`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

/-! ### Single-user marginalized channels and weighted likelihood -/

section SingleChannels

variable {X₁ G₁ X₂ G₂ Y : Type*} {N : ℕ}

/-- Marginalized channel output law `P(Y^{(N)} | X_1^{(N)}, g_2)` averaged over user 2's
i.i.d. random codeword distribution `E₂.wordPMF g₂`. -/
def singleUserCondOutPMF (W : DiscreteChannel (X₁ × X₂) Y)
    (E₂ : CodeEnsemble X₂ G₂ N) (g₂ : G₂) (x₁ : Fin N → X₁) : PMF (Fin N → Y) :=
  (E₂.wordPMF g₂).bind fun x₂ ↦ syncBlockChannel W N x₁ x₂

lemma singleUserCondOutPMF_def (W : DiscreteChannel (X₁ × X₂) Y)
    (E₂ : CodeEnsemble X₂ G₂ N) (g₂ : G₂) (x₁ : Fin N → X₁) :
    singleUserCondOutPMF W E₂ g₂ x₁ =
      (E₂.wordPMF g₂).bind fun x₂ ↦ syncBlockChannel W N x₁ x₂ := by
  rw [singleUserCondOutPMF]

/-- Pointwise real probability mass of `singleUserCondOutPMF` as a sum over user 2 codewords. -/
theorem toReal_singleUserCondOutPMF_apply [Fintype X₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₂ : CodeEnsemble X₂ G₂ N) (g₂ : G₂) (x₁ : Fin N → X₁) (y : Fin N → Y) :
    (singleUserCondOutPMF W E₂ g₂ x₁ y).toReal =
      ∑ x₂ : Fin N → X₂, (E₂.wordPMF g₂ x₂).toReal * (syncBlockChannel W N x₁ x₂ y).toReal := by
  rw [singleUserCondOutPMF_def]
  exact toReal_channelOutputPMF_apply (E₂.wordPMF g₂) (fun x₂ ↦ syncBlockChannel W N x₁ x₂) y

/-- Marginal output law `P_g(Y^{(N)})` averaged over user 1's codeword law `E₁.wordPMF g.1`. -/
def singleUserMarginalOutPMF (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (g : G₁ × G₂) : PMF (Fin N → Y) :=
  (E₁.wordPMF g.1).bind fun x₁ ↦ singleUserCondOutPMF W E₂ g.2 x₁

lemma singleUserMarginalOutPMF_def (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (g : G₁ × G₂) :
    singleUserMarginalOutPMF W E₁ E₂ g =
      (E₁.wordPMF g.1).bind fun x₁ ↦ singleUserCondOutPMF W E₂ g.2 x₁ := by
  rw [singleUserMarginalOutPMF]

/-- Pointwise real probability mass of `singleUserMarginalOutPMF` over user 1 codewords. -/
theorem toReal_singleUserMarginalOutPMF_apply [Fintype X₁] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (g : G₁ × G₂) (y : Fin N → Y) :
    (singleUserMarginalOutPMF W E₁ E₂ g y).toReal =
      ∑ x₁ : Fin N → X₁,
        (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal := by
  rw [singleUserMarginalOutPMF_def]
  exact toReal_channelOutputPMF_apply (E₁.wordPMF g.1)
    (fun x₁ ↦ singleUserCondOutPMF W E₂ g.2 x₁) y

/-- Weighted single-user likelihood
`ℓ_g(X_1^{(N)}, Y^{(N)}) = P(Y^{(N)} | X_1^{(N)}, g_2) P(g) 2^{-N r_{g_1}}` (Theorem 2). -/
def syncSingleLikelihood (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (g : G₁ × G₂)
    (x₁ : Fin N → X₁) (y : Fin N → Y) : ℝ :=
  (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal * (prior g).toReal *
    (2 : ℝ) ^ (-((N : ℝ) * E₁.rate g.1))

lemma syncSingleLikelihood_def (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (g : G₁ × G₂)
    (x₁ : Fin N → X₁) (y : Fin N → Y) :
    syncSingleLikelihood W E₁ E₂ prior g x₁ y =
      (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal * (prior g).toReal *
        (2 : ℝ) ^ (-((N : ℝ) * E₁.rate g.1)) := by
  rw [syncSingleLikelihood]

theorem syncSingleLikelihood_nonneg (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (g : G₁ × G₂)
    (x₁ : Fin N → X₁) (y : Fin N → Y) :
    0 ≤ syncSingleLikelihood W E₁ E₂ prior g x₁ y := by
  rw [syncSingleLikelihood_def]
  exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (Real.rpow_nonneg zero_le_two _)

end SingleChannels

/-! ### Optimal thresholds and sub-decoder `D_1` -/

section SubDecoder1

variable {X₁ G₁ X₂ G₂ Y : Type*} {N : ℕ}

/-- Optimal Case `{}` threshold `γ_{}^*(g̃, Y^{(N)}) = P(g̃) P_{g̃}(Y^{(N)})` (Appendix B). -/
def syncSingleThreshEmpty (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (gTilde : G₁ × G₂) (y : Fin N → Y) : ℝ :=
  (prior gTilde).toReal * (singleUserMarginalOutPMF W E₁ E₂ gTilde y).toReal

lemma syncSingleThreshEmpty_def (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (gTilde : G₁ × G₂) (y : Fin N → Y) :
    syncSingleThreshEmpty W E₁ E₂ prior gTilde y =
      (prior gTilde).toReal * (singleUserMarginalOutPMF W E₁ E₂ gTilde y).toReal := by
  rw [syncSingleThreshEmpty]

theorem syncSingleThreshEmpty_nonneg (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (gTilde : G₁ × G₂) (y : Fin N → Y) :
    0 ≤ syncSingleThreshEmpty W E₁ E₂ prior gTilde y := by
  rw [syncSingleThreshEmpty_def]
  exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Optimal Case `{1}` threshold
`γ_{1}^*(g̃, X_1^{(N)}, Y^{(N)}) = 2^{-N r_{g̃_1}} P(g̃) P_{g̃}(Y^{(N)} | X_1^{(N)})`
(Appendix B). -/
def syncSingleThreshOne (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (gTilde : G₁ × G₂)
    (x₁ : Fin N → X₁) (y : Fin N → Y) : ℝ :=
  (2 : ℝ) ^ (-((N : ℝ) * E₁.rate gTilde.1)) * (prior gTilde).toReal *
    (singleUserCondOutPMF W E₂ gTilde.2 x₁ y).toReal

lemma syncSingleThreshOne_def (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (gTilde : G₁ × G₂)
    (x₁ : Fin N → X₁) (y : Fin N → Y) :
    syncSingleThreshOne W E₁ E₂ prior gTilde x₁ y =
      (2 : ℝ) ^ (-((N : ℝ) * E₁.rate gTilde.1)) * (prior gTilde).toReal *
        (singleUserCondOutPMF W E₂ gTilde.2 x₁ y).toReal := by
  rw [syncSingleThreshOne]

theorem syncSingleThreshOne_nonneg (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂)) (gTilde : G₁ × G₂)
    (x₁ : Fin N → X₁) (y : Fin N → Y) :
    0 ≤ syncSingleThreshOne W E₁ E₂ prior gTilde x₁ y := by
  rw [syncSingleThreshOne_def]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg

/-- Admissible candidate set `S_{{}}^{(D_1)} ∩ S_{{1}}^{(D_1)}` for sub-decoder `D_1` given
user 1's codebook `C₁` and channel output `y`. -/
def syncSingleConstraintSet [Fintype G₁] [Fintype G₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁ : RegionPartition (G₁ × G₂))
    (prior : PMF (G₁ × G₂)) (C₁ : UserCodebook E₁) (y : Fin N → Y) :
    Finset (MsgCode E₁ × G₂) := by
  classical
  exact Finset.univ.filter fun cand ↦
    (cand.1.1, cand.2) ∈ P₁.op ∧
      (∀ gTilde ∈ P₁.margin ∪ P₁.collision,
        syncSingleThreshEmpty W E₁ E₂ prior gTilde y <
          syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y) ∧
      (∀ gTilde ∈ P₁.collision, gTilde.1 = cand.1.1 →
        syncSingleThreshOne W E₁ E₂ prior gTilde (C₁ cand.1) y <
          syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y)

/-- Membership characterization for `syncSingleConstraintSet`. -/
@[simp] theorem mem_syncSingleConstraintSet_iff [Fintype G₁] [Fintype G₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (C₁ : UserCodebook E₁)
    (y : Fin N → Y) (cand : MsgCode E₁ × G₂) :
    cand ∈ syncSingleConstraintSet W E₁ E₂ P₁ prior C₁ y ↔
      (cand.1.1, cand.2) ∈ P₁.op ∧
        (∀ gTilde, gTilde ∈ P₁.margin ∨ gTilde ∈ P₁.collision →
          syncSingleThreshEmpty W E₁ E₂ prior gTilde y <
            syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y) ∧
        (∀ gTilde ∈ P₁.collision, gTilde.1 = cand.1.1 →
          syncSingleThreshOne W E₁ E₂ prior gTilde (C₁ cand.1) y <
            syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y) := by
  classical
  rw [syncSingleConstraintSet, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.mem_union]

/-- Sub-decoder `D_1` decision rule (Appendix B): using only user 1's codebook `C₁`, maximizes
`syncSingleLikelihood` over `syncSingleConstraintSet` if nonempty, else declares `.collision`. -/
def subDecoder1Rule [Fintype G₁] [Fintype G₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁ : RegionPartition (G₁ × G₂))
    (prior : PMF (G₁ × G₂)) (C₁ : UserCodebook E₁) (y : Fin N → Y) :
    DecoderDecision (MsgCode E₁) := by
  classical
  let S := syncSingleConstraintSet W E₁ E₂ P₁ prior C₁ y
  exact if hS : S.Nonempty then
    .decoded (finsetArgmax S hS fun cand ↦
      syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y).1
  else .collision

lemma subDecoder1Rule_def [Fintype G₁] [Fintype G₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁ : RegionPartition (G₁ × G₂))
    (prior : PMF (G₁ × G₂)) (C₁ : UserCodebook E₁) (y : Fin N → Y) :
    subDecoder1Rule W E₁ E₂ P₁ prior C₁ y = by
      classical
      let S := syncSingleConstraintSet W E₁ E₂ P₁ prior C₁ y
      exact if hS : S.Nonempty then
        .decoded (finsetArgmax S hS fun cand ↦
          syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y).1
      else .collision := by
  rw [subDecoder1Rule]

end SubDecoder1

/-! ### Repaired RCU and miss/collision bound expressions -/

section BoundExpressions

variable {X₁ G₁ X₂ G₂ Y : Type*} {N : ℕ}

/-- Pairwise RCU tail probability
`P[ℓ_{g̃}(X̃_1^{(N)}, Y^{(N)}) ≥ ℓ_g(X_1^{(N)}, Y^{(N)}) | X_1^{(N)}, Y^{(N)}]`
(with non-strict inequality `≤` per `README.md#formalization-notes`). -/
def rcuSingleProbEmpty [Fintype X₁] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (y : Fin N → Y) : ℝ := by
  classical
  exact ∑ x₁' : Fin N → X₁,
    if syncSingleLikelihood W E₁ E₂ prior g x₁ y ≤
        syncSingleLikelihood W E₁ E₂ prior gTilde x₁' y
    then (E₁.wordPMF gTilde.1 x₁').toReal else 0

lemma rcuSingleProbEmpty_def [Fintype X₁] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (y : Fin N → Y) :
    rcuSingleProbEmpty W E₁ E₂ prior g gTilde x₁ y = by
      classical
      exact ∑ x₁' : Fin N → X₁,
        if syncSingleLikelihood W E₁ E₂ prior g x₁ y ≤
            syncSingleLikelihood W E₁ E₂ prior gTilde x₁' y
        then (E₁.wordPMF gTilde.1 x₁').toReal else 0 := by
  rw [rcuSingleProbEmpty]

theorem rcuSingleProbEmpty_nonneg [Fintype X₁] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (y : Fin N → Y) :
    0 ≤ rcuSingleProbEmpty W E₁ E₂ prior g gTilde x₁ y := by
  classical
  rw [rcuSingleProbEmpty_def]
  exact Finset.sum_nonneg fun x₁' _ ↦ by split_ifs <;> positivity

/-- Repaired Case `{}` incorrect-decoding bound `B_{i{}}^{(D_1)}(g̃, g)` with cap `1` and
non-strict likelihood comparison. -/
def singleIncorrectBoundEmpty [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) : ℝ :=
  (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
    (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
      min 1 ((2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
        rcuSingleProbEmpty W E₁ E₂ prior g gTilde x₁ y)

lemma singleIncorrectBoundEmpty_def [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) :
    singleIncorrectBoundEmpty W E₁ E₂ prior g gTilde =
      (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
        (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
          min 1 ((2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
            rcuSingleProbEmpty W E₁ E₂ prior g gTilde x₁ y) := by
  rw [singleIncorrectBoundEmpty]

theorem singleIncorrectBoundEmpty_nonneg [Fintype X₁] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (prior : PMF (G₁ × G₂)) (g gTilde : G₁ × G₂) :
    0 ≤ singleIncorrectBoundEmpty W E₁ E₂ prior g gTilde := by
  rw [singleIncorrectBoundEmpty_def]
  refine mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun x₁ _ ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg) (le_min zero_le_one (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (rcuSingleProbEmpty_nonneg W E₁ E₂ prior g gTilde x₁ y))))

/-- Case `{}` miss-detection and collision bound `B_{mc{}}^{(D_1)}(g̃, g)` (Theorem 2). -/
def singleMissCollBoundEmpty [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) : ℝ :=
  min (prior g).toReal ((prior gTilde).toReal * (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) *
    ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
      (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
        ((singleUserMarginalOutPMF W E₁ E₂ gTilde y).toReal /
          (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal))

lemma singleMissCollBoundEmpty_def [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) :
    singleMissCollBoundEmpty W E₁ E₂ prior g gTilde =
      min (prior g).toReal ((prior gTilde).toReal * (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) *
        ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
            ((singleUserMarginalOutPMF W E₁ E₂ gTilde y).toReal /
              (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal)) := by
  rw [singleMissCollBoundEmpty]

theorem singleMissCollBoundEmpty_nonneg [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) :
    0 ≤ singleMissCollBoundEmpty W E₁ E₂ prior g gTilde := by
  rw [singleMissCollBoundEmpty_def]
  exact le_min ENNReal.toReal_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg zero_le_two _)) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))

/-- Case `{1}` miss-detection and collision bound `B_{mc{1}}^{(D_1)}(g̃, g)` (Theorem 2). -/
def singleMissCollBoundOne [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) : ℝ :=
  min (prior g).toReal ((prior gTilde).toReal *
    ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
      (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
        ((singleUserCondOutPMF W E₂ gTilde.2 x₁ y).toReal /
          (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal))

lemma singleMissCollBoundOne_def [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) :
    singleMissCollBoundOne W E₁ E₂ prior g gTilde =
      min (prior g).toReal ((prior gTilde).toReal *
        ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
            ((singleUserCondOutPMF W E₂ gTilde.2 x₁ y).toReal /
              (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal)) := by
  rw [singleMissCollBoundOne]

theorem singleMissCollBoundOne_nonneg [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) :
    0 ≤ singleMissCollBoundOne W E₁ E₂ prior g gTilde := by
  rw [singleMissCollBoundOne_def]
  exact le_min ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))

/-- Sharp grouped upper bound on `GEP_1`, retaining `min 1 (∑_{g̃ ∈ R₁} ...)` inside the
expectation over `(X_1^{(N)}, Y^{(N)})`. -/
def syncSingleBoundGrouped [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁ : RegionPartition (G₁ × G₂))
    (prior : PMF (G₁ × G₂)) : ℝ := by
  classical
  exact ∑ g ∈ P₁.op,
    ((prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
      (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
        min 1 (∑ gTilde ∈ P₁.op,
          (2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
            rcuSingleProbEmpty W E₁ E₂ prior g gTilde x₁ y) +
      2 * ∑ gTilde ∈ P₁.margin ∪ P₁.collision,
        singleMissCollBoundEmpty W E₁ E₂ prior g gTilde +
      2 * ∑ gTilde ∈ P₁.collision.filter (fun gTilde ↦ gTilde.1 = g.1),
        singleMissCollBoundOne W E₁ E₂ prior g gTilde)

lemma syncSingleBoundGrouped_def [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁ : RegionPartition (G₁ × G₂))
    (prior : PMF (G₁ × G₂)) :
    syncSingleBoundGrouped W E₁ E₂ P₁ prior = by
      classical
      exact ∑ g ∈ P₁.op,
        ((prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
            min 1 (∑ gTilde ∈ P₁.op,
              (2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
                rcuSingleProbEmpty W E₁ E₂ prior g gTilde x₁ y) +
          2 * ∑ gTilde ∈ P₁.margin ∪ P₁.collision,
            singleMissCollBoundEmpty W E₁ E₂ prior g gTilde +
          2 * ∑ gTilde ∈ P₁.collision.filter (fun gTilde ↦ gTilde.1 = g.1),
            singleMissCollBoundOne W E₁ E₂ prior g gTilde) := by
  rw [syncSingleBoundGrouped]

/-- Repaired pairwise Theorem 2 upper bound on `GEP_1`. -/
def syncSingleBound [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁ : RegionPartition (G₁ × G₂))
    (prior : PMF (G₁ × G₂)) : ℝ := by
  classical
  exact ∑ g ∈ P₁.op,
    ((∑ gTilde ∈ P₁.op, singleIncorrectBoundEmpty W E₁ E₂ prior g gTilde) +
      2 * ∑ gTilde ∈ P₁.margin ∪ P₁.collision,
        singleMissCollBoundEmpty W E₁ E₂ prior g gTilde +
      2 * ∑ gTilde ∈ P₁.collision.filter (fun gTilde ↦ gTilde.1 = g.1),
        singleMissCollBoundOne W E₁ E₂ prior g gTilde)

lemma syncSingleBound_def [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁ : RegionPartition (G₁ × G₂))
    (prior : PMF (G₁ × G₂)) :
    syncSingleBound W E₁ E₂ P₁ prior = by
      classical
      exact ∑ g ∈ P₁.op,
        ((∑ gTilde ∈ P₁.op, singleIncorrectBoundEmpty W E₁ E₂ prior g gTilde) +
          2 * ∑ gTilde ∈ P₁.margin ∪ P₁.collision,
            singleMissCollBoundEmpty W E₁ E₂ prior g gTilde +
          2 * ∑ gTilde ∈ P₁.collision.filter (fun gTilde ↦ gTilde.1 = g.1),
            singleMissCollBoundOne W E₁ E₂ prior g gTilde) := by
  rw [syncSingleBound]

/-- The grouped Theorem 2 bound is at most the summed pairwise Theorem 2 bound. -/
theorem syncSingleBoundGrouped_le_syncSingleBound [Fintype X₁] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) :
    syncSingleBoundGrouped W E₁ E₂ P₁ prior ≤ syncSingleBound W E₁ E₂ P₁ prior := by
  classical
  rw [syncSingleBoundGrouped_def, syncSingleBound_def]
  refine Finset.sum_le_sum fun g _ ↦ add_le_add (add_le_add ?_ le_rfl) le_rfl
  calc
    (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
        (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
          min 1 (∑ gTilde ∈ P₁.op, (2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
            rcuSingleProbEmpty W E₁ E₂ prior g gTilde x₁ y)
      ≤ (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
            (∑ gTilde ∈ P₁.op, min 1 ((2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
              rcuSingleProbEmpty W E₁ E₂ prior g gTilde x₁ y)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x₁ _ ↦
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg
          exact min_one_sum_le_sum_min_one P₁.op fun gTilde _ ↦
            mul_nonneg (Real.rpow_nonneg zero_le_two _)
              (rcuSingleProbEmpty_nonneg W E₁ E₂ prior g gTilde x₁ y)
    _ = ∑ gTilde ∈ P₁.op, singleIncorrectBoundEmpty W E₁ E₂ prior g gTilde := by
          simp_rw [singleIncorrectBoundEmpty_def, Finset.mul_sum]
          conv_lhs => arg 2; ext x₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]

end BoundExpressions

/-! ### Ensemble expectation decomposition and case bounds -/

section EnsembleProofHelpers

variable {X₁ G₁ X₂ G₂ Y : Type*} {N : ℕ}

private def incSum [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁ : RegionPartition (G₁ × G₂))
    (prior : PMF (G₁ × G₂)) (g : G₁ × G₂) : ℝ := by
  classical
  exact ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
    (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
      min 1 (∑ gTilde ∈ P₁.op, (2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
        rcuSingleProbEmpty W E₁ E₂ prior g gTilde x₁ y)

private def collESum [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) : ℝ := by
  classical
  exact ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
    (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
      if syncSingleLikelihood W E₁ E₂ prior g x₁ y ≤
          syncSingleThreshEmpty W E₁ E₂ prior gTilde y then 1 else 0

private def collOSum [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) : ℝ := by
  classical
  exact ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
    (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
      if syncSingleLikelihood W E₁ E₂ prior g x₁ y ≤
          syncSingleThreshOne W E₁ E₂ prior gTilde x₁ y then 1 else 0

private def missESum [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) : ℝ := by
  classical
  exact ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
    (E₁.wordPMF g.1 x₁).toReal * (singleUserMarginalOutPMF W E₁ E₂ gTilde y).toReal *
      if syncSingleThreshEmpty W E₁ E₂ prior gTilde y <
          syncSingleLikelihood W E₁ E₂ prior g x₁ y then 1 else 0

private def missOSum [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) : ℝ := by
  classical
  exact ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
    (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ gTilde.2 x₁ y).toReal *
      if syncSingleThreshOne W E₁ E₂ prior gTilde x₁ y <
          syncSingleLikelihood W E₁ E₂ prior g x₁ y then 1 else 0

private lemma ite_exists_mem_le_sum {β : Type*} (s : Finset β) (Q : β → Prop)
    {c : ℝ} (hc : 0 ≤ c) [Decidable (∃ b ∈ s, Q b)] [∀ b, Decidable (Q b)] :
    (if ∃ b ∈ s, Q b then c else 0) ≤ ∑ b ∈ s, if Q b then c else 0 := by
  split_ifs with h
  · obtain ⟨b₀, hb₀, hQb₀⟩ := h
    calc
      c = if Q b₀ then c else 0 := by simp [hQb₀]
      _ ≤ ∑ b ∈ s, if Q b then c else 0 :=
          Finset.single_le_sum (f := fun b ↦ if Q b then c else 0)
            (fun b _ ↦ by split_ifs <;> linarith) hb₀
  · exact Finset.sum_nonneg fun b _ ↦ by split_ifs <;> linarith

private lemma sum_validCands_le [Finite G₁] [Finite G₂]
    (E₁ : CodeEnsemble X₁ G₁ N) (P₁ : RegionPartition (G₁ × G₂)) (s : Finset (MsgCode E₁ × G₂))
    (hs : ∀ cand ∈ s, (cand.1.1, cand.2) ∈ P₁.op) (f : G₁ × G₂ → ℝ)
    (hf : ∀ g ∈ P₁.op, 0 ≤ f g) :
    (∑ cand ∈ s, f (cand.1.1, cand.2)) ≤ ∑ g ∈ P₁.op, (E₁.msgCount g.1 : ℝ) * f g := by
  classical
  cases nonempty_fintype G₁
  cases nonempty_fintype G₂
  let _ : DecidableEq G₁ := Classical.decEq G₁
  let _ : DecidableEq G₂ := Classical.decEq G₂
  have hsub : s ⊆ Finset.univ.filter fun cand : MsgCode E₁ × G₂ ↦ (cand.1.1, cand.2) ∈ P₁.op :=
    fun cand hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs cand hc⟩
  have hprod : (∑ g : G₁ × G₂, if g ∈ P₁.op then (E₁.msgCount g.1 : ℝ) * f g else 0) =
      ∑ g₁ : G₁, ∑ g₂ : G₂,
        if (g₁, g₂) ∈ P₁.op then (E₁.msgCount g₁ : ℝ) * f (g₁, g₂) else 0 :=
    Fintype.sum_prod_type _
  calc
    (∑ cand ∈ s, f (cand.1.1, cand.2))
      ≤ ∑ cand ∈ Finset.univ.filter fun cand : MsgCode E₁ × G₂ ↦ (cand.1.1, cand.2) ∈ P₁.op,
          f (cand.1.1, cand.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun cand hc _ ↦
          hf _ (Finset.mem_filter.mp hc).2
    _ = ∑ g₁ : G₁, ∑ g₂ : G₂,
          if (g₁, g₂) ∈ P₁.op then (E₁.msgCount g₁ : ℝ) * f (g₁, g₂) else 0 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
        split_ifs <;> simp [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ g ∈ P₁.op, (E₁.msgCount g.1 : ℝ) * f g := by
        rw [← hprod, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma pmfExpect_subDecoder1CondErr_eq
    [Finite X₁] [Finite X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂))
    (rule₁ : UserCodebook E₁ → (Fin N → Y) → DecoderDecision (MsgCode E₁))
    (g : G₁ × G₂) (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) :
    pmfExpect (syncCodebookPMF E₁ E₂)
        (fun C ↦ subDecoder1CondErr W E₁ E₂ P₁ C (rule₁ C.1) g w₁ w₂) =
      pmfExpect E₁.userCodebookPMF fun C₁ ↦
        ∑ y : Fin N → Y, by
          classical
          exact if regionErrorEvent P₁ g ⟨g.1, w₁⟩ (rule₁ C₁ y) then
            (singleUserCondOutPMF W E₂ g.2 (C₁ ⟨g.1, w₁⟩) y).toReal
          else 0 := by
  classical
  cases nonempty_fintype X₁; cases nonempty_fintype X₂
  let _ : DecidableEq G₁ := Classical.decEq G₁
  let _ : DecidableEq G₂ := Classical.decEq G₂
  rw [pmfExpect_eq_sum, pmfExpect_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
  simp_rw [toReal_syncCodebookPMF_apply, subDecoder1CondErr_def, regionCondErr_def, mul_assoc,
    ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases herr : regionErrorEvent P₁ g ⟨g.1, w₁⟩ (rule₁ C₁ y)
  · simp only [herr, ↓reduceIte]
    have hsingle := sum_pi_toReal_single (fun p : MsgCode E₂ ↦ E₂.wordPMF p.1) ⟨g.2, w₂⟩
      (fun x₂ ↦ (syncBlockChannel W N (C₁ ⟨g.1, w₁⟩) x₂ y).toReal)
    rw [← E₂.userCodebookPMF_def] at hsingle
    rw [hsingle, toReal_singleUserCondOutPMF_apply]
  · simp [herr]

private lemma pmfExpect_userCodebook_single_le [Fintype X₁] [Fintype G₁] [Fintype Y] {β : Type*}
    (E₁ : CodeEnsemble X₁ G₁ N) (g₁ : G₁) (w₁ : Fin (E₁.msgCount g₁)) (s : Finset β)
    (P : (Fin N → X₁) → (Fin N → Y) → Prop) (Q : β → (Fin N → X₁) → (Fin N → Y) → Prop)
    [∀ x₁ y, Decidable (P x₁ y)]
    (w : (Fin N → X₁) → (Fin N → Y) → ℝ) (hw : ∀ x₁ y, 0 ≤ w x₁ y)
    (hP : ∀ x₁ y, P x₁ y → ∃ b ∈ s, Q b x₁ y) :
    (pmfExpect E₁.userCodebookPMF fun C₁ ↦
      ∑ y : Fin N → Y, if P (C₁ ⟨g₁, w₁⟩) y then w (C₁ ⟨g₁, w₁⟩) y else 0) ≤
      ∑ b ∈ s, ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
        (E₁.wordPMF g₁ x₁).toReal * w x₁ y * by classical exact if Q b x₁ y then 1 else 0 := by
  classical
  let _ : DecidableEq G₁ := Classical.decEq G₁
  rw [pmfExpect_eq_sum]
  have hsingle := sum_pi_toReal_single (fun p : MsgCode E₁ ↦ E₁.wordPMF p.1) ⟨g₁, w₁⟩
    (fun x₁ ↦ ∑ y : Fin N → Y, if P x₁ y then w x₁ y else 0)
  rw [← E₁.userCodebookPMF_def] at hsingle
  calc
    (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
        ∑ y : Fin N → Y, if P (C₁ ⟨g₁, w₁⟩) y then w (C₁ ⟨g₁, w₁⟩) y else 0)
      = ∑ x₁ : Fin N → X₁, (E₁.wordPMF g₁ x₁).toReal *
          ∑ y : Fin N → Y, if P x₁ y then w x₁ y else 0 := hsingle
    _ ≤ ∑ x₁ : Fin N → X₁, (E₁.wordPMF g₁ x₁).toReal *
          ∑ y : Fin N → Y, ∑ b ∈ s, if Q b x₁ y then w x₁ y else 0 := by
        refine Finset.sum_le_sum fun x₁ _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun y _ ↦ ?_) ENNReal.toReal_nonneg
        by_cases hp : P x₁ y
        · simp only [hp, ↓reduceIte]
          calc
            w x₁ y = if ∃ b ∈ s, Q b x₁ y then w x₁ y else 0 := by simp [hP x₁ y hp]
            _ ≤ ∑ b ∈ s, if Q b x₁ y then w x₁ y else 0 :=
                ite_exists_mem_le_sum s (fun b ↦ Q b x₁ y) (hw x₁ y)
        · simp only [hp, ↓reduceIte]
          exact Finset.sum_nonneg fun b _ ↦ by split_ifs <;> [exact hw x₁ y; exact le_rfl]
    _ = ∑ b ∈ s, ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
          (E₁.wordPMF g₁ x₁).toReal * w x₁ y * if Q b x₁ y then 1 else 0 := by
        simp_rw [Finset.mul_sum]
        conv_lhs => arg 2; ext x₁; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun x₁ _ ↦
          Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> ring

private def incCondEmpty (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂))
    (g : G₁ × G₂) (w₁ : Fin (E₁.msgCount g.1)) (C₁ : UserCodebook E₁) (y : Fin N → Y) : Prop :=
  ∃ cand : MsgCode E₁ × G₂, (cand.1.1, cand.2) ∈ P₁.op ∧ cand.1 ≠ ⟨g.1, w₁⟩ ∧
    syncSingleLikelihood W E₁ E₂ prior g (C₁ ⟨g.1, w₁⟩) y ≤
      syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y

private def missCondEmpty (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂))
    (gTilde : G₁ × G₂) (w₁ : Fin (E₁.msgCount gTilde.1))
    (C₁ : UserCodebook E₁) (y : Fin N → Y) : Prop :=
  ∃ cand : MsgCode E₁ × G₂, (cand.1.1, cand.2) ∈ P₁.op ∧ cand.1 ≠ ⟨gTilde.1, w₁⟩ ∧
    syncSingleThreshEmpty W E₁ E₂ prior gTilde y <
      syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y

private lemma expect_incCondEmpty_le [Fintype X₁] [Fintype G₁] [Finite G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (g : G₁ × G₂)
    (w₁ : Fin (E₁.msgCount g.1)) :
    (pmfExpect E₁.userCodebookPMF fun C₁ ↦ ∑ y : Fin N → Y, by
        classical
        exact if incCondEmpty W E₁ E₂ P₁ prior g w₁ C₁ y then
          (singleUserCondOutPMF W E₂ g.2 (C₁ ⟨g.1, w₁⟩) y).toReal else 0) ≤
      incSum W E₁ E₂ P₁ prior g := by
  classical
  cases nonempty_fintype G₂
  let _ : DecidableEq G₁ := Classical.decEq G₁
  let _ : DecidableEq G₂ := Classical.decEq G₂
  rw [pmfExpect_eq_sum, incSum]
  let p₁ : MsgCode E₁ := ⟨g.1, w₁⟩
  let S : Finset (MsgCode E₁) := {p₁}
  let T : Finset (MsgCode E₁) := Finset.univ.erase p₁
  have hDisj : Disjoint S T := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase p₁ _)
  let validCands : Finset (MsgCode E₁ × G₂) :=
    Finset.univ.filter fun cand ↦ (cand.1.1, cand.2) ∈ P₁.op ∧ cand.1 ≠ p₁
  let eS : (∀ _ : S, Fin N → X₁) ≃ (Fin N → X₁) :=
    { toFun := fun ωS ↦ ωS ⟨p₁, Finset.mem_singleton_self p₁⟩
      invFun := fun x₁ _ ↦ x₁
      left_inv := fun ωS ↦ by funext ⟨i, hi⟩; cases Finset.mem_singleton.mp hi; rfl
      right_inv := fun _ ↦ rfl }
  let φ : (∀ _ : S, Fin N → X₁) → (∀ _ : T, Fin N → X₁) → ℝ := fun ωS ωT ↦
    ∑ y : Fin N → Y, if ∃ cand ∈ validCands,
        if h : cand.1 ∈ T then
          syncSingleLikelihood W E₁ E₂ prior g (eS ωS) y ≤
            syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (ωT ⟨cand.1, h⟩) y
        else False
      then (singleUserCondOutPMF W E₂ g.2 (eS ωS) y).toReal else 0
  have hφ : ∀ C₁ : UserCodebook E₁,
      (∑ y : Fin N → Y, if incCondEmpty W E₁ E₂ P₁ prior g w₁ C₁ y then
        (singleUserCondOutPMF W E₂ g.2 (C₁ p₁) y).toReal else 0) =
        φ (fun i : S ↦ C₁ i.1) (fun j : T ↦ C₁ j.1) := by
    intro C₁
    dsimp only [φ]
    have heS : eS (fun i : S ↦ C₁ i.1) = C₁ p₁ := rfl
    rw [heS]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have heqv : incCondEmpty W E₁ E₂ P₁ prior g w₁ C₁ y ↔
        ∃ cand ∈ validCands, if h : cand.1 ∈ T then
          syncSingleLikelihood W E₁ E₂ prior g (C₁ p₁) y ≤
            syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y
        else False := by
      constructor
      · rintro ⟨cand, hop, hne, hle⟩
        have hm : cand.1 ∈ T := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        refine ⟨cand, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hop, hne⟩, ?_⟩
        simp only [hm, ↓reduceDIte]
        exact hle
      · rintro ⟨cand, hc, hcond⟩
        have hc' := (Finset.mem_filter.mp hc).2
        have hm : cand.1 ∈ T := Finset.mem_erase.mpr ⟨hc'.2, Finset.mem_univ _⟩
        simp only [hm, ↓reduceDIte] at hcond
        exact ⟨cand, hc'.1, hc'.2, hcond⟩
    rw [if_congr heqv rfl rfl]
  have hrew0 : (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ y : Fin N → Y, if incCondEmpty W E₁ E₂ P₁ prior g w₁ C₁ y then
        (singleUserCondOutPMF W E₂ g.2 (C₁ ⟨g.1, w₁⟩) y).toReal else 0) =
      ∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
        φ (fun i : S ↦ C₁ i.1) (fun j : T ↦ C₁ j.1) :=
    Finset.sum_congr rfl fun C₁ _ ↦ by rw [← hφ C₁]
  rw [hrew0, E₁.userCodebookPMF_def,
    sum_pi_toReal_disjoint_sets (fun p : MsgCode E₁ ↦ E₁.wordPMF p.1) hDisj φ,
    ← Equiv.sum_comp eS.symm]
  refine Finset.sum_le_sum fun x₁ _ ↦ ?_
  have hpS : (PMF.pi (fun i : S ↦ E₁.wordPMF i.1.1) (eS.symm x₁)).toReal =
      (E₁.wordPMF g.1 x₁).toReal := by
    rw [toReal_pi_apply, Finset.prod_eq_single ⟨p₁, Finset.mem_singleton_self p₁⟩]
    · rfl
    · intro ⟨j, hj⟩ _ hne; exact False.elim (hne (Subtype.ext (Finset.mem_singleton.mp hj)))
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  simp_rw [hpS, mul_assoc, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  dsimp only [φ]
  simp_rw [eS.apply_symm_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hswap : (∑ ωT : ∀ _ : T, Fin N → X₁,
      (PMF.pi (fun j : T ↦ E₁.wordPMF j.1.1) ωT).toReal *
        if ∃ cand ∈ validCands,
            if h : cand.1 ∈ T then
              syncSingleLikelihood W E₁ E₂ prior g x₁ y ≤
                syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (ωT ⟨cand.1, h⟩) y
            else False
          then (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal else 0) =
      (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
        ∑ ωT : ∀ _ : T, Fin N → X₁,
          if ∃ cand ∈ validCands,
              if h : cand.1 ∈ T then
                syncSingleLikelihood W E₁ E₂ prior g x₁ y ≤
                  syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (ωT ⟨cand.1, h⟩) y
              else False
          then (PMF.pi (fun j : T ↦ E₁.wordPMF j.1.1) ωT).toReal else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ωT _ ↦ ?_
    split_ifs <;> ring
  rw [hswap]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  let Q : (MsgCode E₁ × G₂) → (∀ _ : T, Fin N → X₁) → Prop := fun cand ωT ↦
    if h : cand.1 ∈ T then
      syncSingleLikelihood W E₁ E₂ prior g x₁ y ≤
        syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (ωT ⟨cand.1, h⟩) y
    else False
  calc
    (∑ ωT : ∀ _ : T, Fin N → X₁,
        if ∃ cand ∈ validCands, Q cand ωT then
          (PMF.pi (fun j : T ↦ E₁.wordPMF j.1.1) ωT).toReal else 0)
      ≤ min 1 (∑ cand ∈ validCands, ∑ ωT : ∀ _ : T, Fin N → X₁,
          if Q cand ωT then (PMF.pi (fun j : T ↦ E₁.wordPMF j.1.1) ωT).toReal else 0) :=
        pmf_prob_exists_mem_le_min_one_sum _ validCands Q
    _ ≤ min 1 (∑ gTilde ∈ P₁.op, (2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
          rcuSingleProbEmpty W E₁ E₂ prior g gTilde x₁ y) := by
        refine min_le_min_left 1 ?_
        have hsingle : ∀ cand ∈ validCands,
            (∑ ωT : ∀ _ : T, Fin N → X₁,
              if Q cand ωT then (PMF.pi (fun j : T ↦ E₁.wordPMF j.1.1) ωT).toReal else 0) =
              rcuSingleProbEmpty W E₁ E₂ prior g (cand.1.1, cand.2) x₁ y := by
          intro cand hc
          have hmT : cand.1 ∈ T :=
            Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hc).2.2, Finset.mem_univ _⟩
          have hrew : (∑ ωT : ∀ _ : T, Fin N → X₁,
              if Q cand ωT then (PMF.pi (fun j : T ↦ E₁.wordPMF j.1.1) ωT).toReal else 0) =
              ∑ ωT : ∀ _ : T, Fin N → X₁,
                (PMF.pi (fun j : T ↦ E₁.wordPMF j.1.1) ωT).toReal *
                  if syncSingleLikelihood W E₁ E₂ prior g x₁ y ≤
                      syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2)
                        (ωT ⟨cand.1, hmT⟩) y
                  then 1 else 0 :=
            Finset.sum_congr rfl fun ωT _ ↦ by simp only [Q, hmT, ↓reduceDIte]; split_ifs <;> ring
          rw [hrew, sum_pi_toReal_single (fun j : T ↦ E₁.wordPMF j.1.1) ⟨cand.1, hmT⟩
            (fun x₁' ↦ if syncSingleLikelihood W E₁ E₂ prior g x₁ y ≤
                syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) x₁' y then 1 else 0),
            rcuSingleProbEmpty_def]
          exact Finset.sum_congr rfl fun x₁' _ ↦ by split_ifs <;> ring
        rw [Finset.sum_congr rfl hsingle]
        calc
          (∑ cand ∈ validCands, rcuSingleProbEmpty W E₁ E₂ prior g (cand.1.1, cand.2) x₁ y)
            ≤ ∑ gTilde ∈ P₁.op, (E₁.msgCount gTilde.1 : ℝ) *
                rcuSingleProbEmpty W E₁ E₂ prior g gTilde x₁ y :=
              sum_validCands_le E₁ P₁ validCands
                (fun cand hc ↦ (Finset.mem_filter.mp hc).2.1)
                (fun gTilde ↦ rcuSingleProbEmpty W E₁ E₂ prior g gTilde x₁ y)
                (fun gTilde _ ↦ rcuSingleProbEmpty_nonneg W E₁ E₂ prior g gTilde x₁ y)
          _ ≤ ∑ gTilde ∈ P₁.op, (2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
                rcuSingleProbEmpty W E₁ E₂ prior g gTilde x₁ y :=
              Finset.sum_le_sum fun gTilde _ ↦ mul_le_mul_of_nonneg_right
                (E₁.msgCount_le_two_rpow gTilde.1)
                (rcuSingleProbEmpty_nonneg W E₁ E₂ prior g gTilde x₁ y)

private lemma expect_missCondEmpty_le [Fintype X₁] [Fintype G₁] [Finite G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (gTilde : G₁ × G₂)
    (w₁ : Fin (E₁.msgCount gTilde.1)) :
    (pmfExpect E₁.userCodebookPMF fun C₁ ↦ ∑ y : Fin N → Y, by
        classical
        exact if missCondEmpty W E₁ E₂ P₁ prior gTilde w₁ C₁ y then
          (singleUserCondOutPMF W E₂ gTilde.2 (C₁ ⟨gTilde.1, w₁⟩) y).toReal else 0) ≤
      ∑ g ∈ P₁.op, (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) * missESum W E₁ E₂ prior g gTilde := by
  classical
  cases nonempty_fintype G₂
  let _ : DecidableEq G₁ := Classical.decEq G₁
  let _ : DecidableEq G₂ := Classical.decEq G₂
  rw [pmfExpect_eq_sum]
  let p₁ : MsgCode E₁ := ⟨gTilde.1, w₁⟩
  let validCands : Finset (MsgCode E₁ × G₂) :=
    Finset.univ.filter fun cand ↦ (cand.1.1, cand.2) ∈ P₁.op ∧ cand.1 ≠ p₁
  have h1 : (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
      ∑ y : Fin N → Y, if missCondEmpty W E₁ E₂ P₁ prior gTilde w₁ C₁ y then
        (singleUserCondOutPMF W E₂ gTilde.2 (C₁ p₁) y).toReal else 0) ≤
      ∑ cand ∈ validCands, ∑ y : Fin N → Y, ∑ C₁ : UserCodebook E₁,
        (E₁.userCodebookPMF C₁).toReal *
          if syncSingleThreshEmpty W E₁ E₂ prior gTilde y <
              syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y
          then (singleUserCondOutPMF W E₂ gTilde.2 (C₁ p₁) y).toReal else 0 := by
    calc
      _ ≤ ∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
            ∑ y : Fin N → Y, ∑ cand ∈ validCands,
              if syncSingleThreshEmpty W E₁ E₂ prior gTilde y <
                  syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y
              then (singleUserCondOutPMF W E₂ gTilde.2 (C₁ p₁) y).toReal else 0 := by
          refine Finset.sum_le_sum fun C₁ _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun y _ ↦ ?_) ENNReal.toReal_nonneg
          have heqv : missCondEmpty W E₁ E₂ P₁ prior gTilde w₁ C₁ y ↔
              ∃ cand ∈ validCands, syncSingleThreshEmpty W E₁ E₂ prior gTilde y <
                syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y := by
            refine exists_congr fun cand ↦ ?_
            rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and]
            dsimp only [p₁]
            tauto
          rw [if_congr heqv rfl rfl]
          exact ite_exists_mem_le_sum validCands _ ENNReal.toReal_nonneg
      _ = _ := by
          simp_rw [Finset.mul_sum]
          conv_lhs => arg 2; ext C₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun cand _ ↦ Finset.sum_comm
  have h2 : ∀ cand ∈ validCands,
      (∑ y : Fin N → Y, ∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
        if syncSingleThreshEmpty W E₁ E₂ prior gTilde y <
            syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y
        then (singleUserCondOutPMF W E₂ gTilde.2 (C₁ p₁) y).toReal else 0) =
        missESum W E₁ E₂ prior (cand.1.1, cand.2) gTilde := by
    intro cand hc
    have hne : p₁ ≠ cand.1 := (Finset.mem_filter.mp hc).2.2.symm
    have hterm : ∀ y : Fin N → Y,
        (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
          if syncSingleThreshEmpty W E₁ E₂ prior gTilde y <
              syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y
          then (singleUserCondOutPMF W E₂ gTilde.2 (C₁ p₁) y).toReal else 0) =
          ∑ x₁ : Fin N → X₁,
            (E₁.wordPMF cand.1.1 x₁).toReal * (singleUserMarginalOutPMF W E₁ E₂ gTilde y).toReal *
              if syncSingleThreshEmpty W E₁ E₂ prior gTilde y <
                  syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) x₁ y
              then 1 else 0 := by
      intro y
      have hrew : (∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
          if syncSingleThreshEmpty W E₁ E₂ prior gTilde y <
              syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y
          then (singleUserCondOutPMF W E₂ gTilde.2 (C₁ p₁) y).toReal else 0) =
          ∑ C₁ : UserCodebook E₁, (E₁.userCodebookPMF C₁).toReal *
            ((singleUserCondOutPMF W E₂ gTilde.2 (C₁ p₁) y).toReal *
              if syncSingleThreshEmpty W E₁ E₂ prior gTilde y <
                  syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y
              then 1 else 0) :=
        Finset.sum_congr rfl fun C₁ _ ↦ by split_ifs <;> ring
      rw [hrew, E₁.userCodebookPMF_def,
        sum_pi_toReal_pair_ne (fun p : MsgCode E₁ ↦ E₁.wordPMF p.1) hne
          (fun x₀ x₁ ↦ (singleUserCondOutPMF W E₂ gTilde.2 x₀ y).toReal *
            if syncSingleThreshEmpty W E₁ E₂ prior gTilde y <
                syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) x₁ y then 1 else 0),
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      have hfac : (∑ x₀ : Fin N → X₁, (E₁.wordPMF gTilde.1 x₀).toReal *
          (E₁.wordPMF cand.1.1 x₁).toReal *
            ((singleUserCondOutPMF W E₂ gTilde.2 x₀ y).toReal *
              if syncSingleThreshEmpty W E₁ E₂ prior gTilde y <
                  syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) x₁ y then 1 else 0)) =
          (∑ x₀ : Fin N → X₁, (E₁.wordPMF gTilde.1 x₀).toReal *
            (singleUserCondOutPMF W E₂ gTilde.2 x₀ y).toReal) *
            ((E₁.wordPMF cand.1.1 x₁).toReal *
              if syncSingleThreshEmpty W E₁ E₂ prior gTilde y <
                  syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) x₁ y then 1 else 0) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x₀ _ ↦ by ring
      rw [hfac, ← toReal_singleUserMarginalOutPMF_apply]
      ring
    simp_rw [hterm]
    exact Finset.sum_comm
  refine le_trans h1 ?_
  rw [Finset.sum_congr rfl h2]
  have hmiss_nonneg : ∀ g : G₁ × G₂, 0 ≤ missESum W E₁ E₂ prior g gTilde := fun g ↦ by
    dsimp only [missESum]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  calc
    (∑ cand ∈ validCands, missESum W E₁ E₂ prior (cand.1.1, cand.2) gTilde)
      ≤ ∑ g ∈ P₁.op, (E₁.msgCount g.1 : ℝ) * missESum W E₁ E₂ prior g gTilde :=
        sum_validCands_le E₁ P₁ validCands (fun cand hc ↦ (Finset.mem_filter.mp hc).2.1)
          (fun g ↦ missESum W E₁ E₂ prior g gTilde) (fun g _ ↦ hmiss_nonneg g)
    _ ≤ ∑ g ∈ P₁.op, (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) * missESum W E₁ E₂ prior g gTilde :=
        Finset.sum_le_sum fun g hg ↦
          mul_le_mul_of_nonneg_right (E₁.msgCount_le_two_rpow g.1) (hmiss_nonneg g)

private def subDecoder1CondErrBound [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁ : RegionPartition (G₁ × G₂))
    (prior : PMF (G₁ × G₂)) (g : G₁ × G₂) : ℝ := by
  classical
  exact
    (if g ∈ P₁.op then
      incSum W E₁ E₂ P₁ prior g +
      (∑ gTilde ∈ P₁.margin ∪ P₁.collision, collESum W E₁ E₂ prior g gTilde) +
      (∑ gTilde ∈ P₁.collision.filter (fun gTilde : G₁ × G₂ ↦ gTilde.1 = g.1),
        collOSum W E₁ E₂ prior g gTilde)
    else 0) +
    (if g ∈ P₁.margin ∪ P₁.collision then
      ∑ gOp ∈ P₁.op, (2 : ℝ) ^ ((N : ℝ) * E₁.rate gOp.1) * missESum W E₁ E₂ prior gOp g
    else 0) +
    (if g ∈ P₁.collision then
      ∑ gOp ∈ (P₁.op.filter (fun gOp : G₁ × G₂ ↦ gOp.1 = g.1) : Finset (G₁ × G₂)),
        missOSum W E₁ E₂ prior gOp g
    else 0)

private lemma pmfExpect_subDecoder1CondErr_le
    [Fintype X₁] [Finite X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) (g : G₁ × G₂)
    (w₁ : Fin (E₁.msgCount g.1)) (w₂ : Fin (E₂.msgCount g.2)) :
    pmfExpect (syncCodebookPMF E₁ E₂)
        (fun C ↦ subDecoder1CondErr W E₁ E₂ P₁ C (subDecoder1Rule W E₁ E₂ P₁ prior C.1) g w₁ w₂) ≤
      subDecoder1CondErrBound W E₁ E₂ P₁ prior g := by
  classical
  let _ : DecidableEq G₁ := Classical.decEq G₁
  let _ : DecidableEq G₂ := Classical.decEq G₂
  rw [pmfExpect_subDecoder1CondErr_eq, subDecoder1CondErrBound]
  rcases P₁.mem_trichotomy g with hop | hmar | hcol
  · have hmar0 : g ∉ P₁.margin := P₁.notMem_margin_of_mem_op hop
    have hcol0 : g ∉ P₁.collision := P₁.notMem_collision_of_mem_op hop
    simp only [hop, hmar0, hcol0, Finset.mem_union, or_self, ↓reduceIte, add_zero]
    let QCE : (G₁ × G₂) → (Fin N → X₁) → (Fin N → Y) → Prop := fun gTilde x₁ y ↦
      syncSingleLikelihood W E₁ E₂ prior g x₁ y ≤ syncSingleThreshEmpty W E₁ E₂ prior gTilde y
    let QCO : (G₁ × G₂) → (Fin N → X₁) → (Fin N → Y) → Prop := fun gTilde x₁ y ↦
      syncSingleLikelihood W E₁ E₂ prior g x₁ y ≤ syncSingleThreshOne W E₁ E₂ prior gTilde x₁ y
    let PCE : (Fin N → X₁) → (Fin N → Y) → Prop := fun x₁ y ↦
      ∃ gTilde ∈ P₁.margin ∪ P₁.collision, QCE gTilde x₁ y
    let PCO : (Fin N → X₁) → (Fin N → Y) → Prop := fun x₁ y ↦
      ∃ gTilde ∈ P₁.collision.filter (fun gTilde : G₁ × G₂ ↦ gTilde.1 = g.1), QCO gTilde x₁ y
    have h1 : pmfExpect E₁.userCodebookPMF (fun C₁ ↦ ∑ y : Fin N → Y,
        if regionErrorEvent P₁ g ⟨g.1, w₁⟩ (subDecoder1Rule W E₁ E₂ P₁ prior C₁ y) then
          (singleUserCondOutPMF W E₂ g.2 (C₁ ⟨g.1, w₁⟩) y).toReal else 0) ≤
        pmfExpect E₁.userCodebookPMF fun C₁ ↦
          (∑ y : Fin N → Y, if incCondEmpty W E₁ E₂ P₁ prior g w₁ C₁ y then
            (singleUserCondOutPMF W E₂ g.2 (C₁ ⟨g.1, w₁⟩) y).toReal else 0) +
          (∑ y : Fin N → Y, if PCE (C₁ ⟨g.1, w₁⟩) y then
            (singleUserCondOutPMF W E₂ g.2 (C₁ ⟨g.1, w₁⟩) y).toReal else 0) +
          (∑ y : Fin N → Y, if PCO (C₁ ⟨g.1, w₁⟩) y then
            (singleUserCondOutPMF W E₂ g.2 (C₁ ⟨g.1, w₁⟩) y).toReal else 0) := by
      refine pmfExpect_mono _ fun C₁ ↦ ?_
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases herr : regionErrorEvent P₁ g ⟨g.1, w₁⟩ (subDecoder1Rule W E₁ E₂ P₁ prior C₁ y)
      · simp only [herr, ↓reduceIte]
        have hdisj : incCondEmpty W E₁ E₂ P₁ prior g w₁ C₁ y ∨
            PCE (C₁ ⟨g.1, w₁⟩) y ∨ PCO (C₁ ⟨g.1, w₁⟩) y := by
          rw [regionErrorEvent_of_mem_op P₁ hop] at herr
          let S := syncSingleConstraintSet W E₁ E₂ P₁ prior C₁ y
          by_cases hmem : (⟨g.1, w₁⟩, g.2) ∈ S
          · have hS : S.Nonempty := ⟨_, hmem⟩
            let score : MsgCode E₁ × G₂ → ℝ := fun cand ↦
              syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y
            have hdec : subDecoder1Rule W E₁ E₂ P₁ prior C₁ y =
                .decoded (finsetArgmax S hS score).1 := by
              rw [subDecoder1Rule_def]; dsimp only
              split_ifs with hS' <;> [rfl; exact False.elim (hS' hS)]
            rw [hdec] at herr
            have hmax := (mem_syncSingleConstraintSet_iff W E₁ E₂ P₁ prior C₁ y _).mp
              (finsetArgmax_mem S hS score)
            exact Or.inl ⟨_, hmax.1, fun h ↦ herr (congrArg _ h),
              le_score_finsetArgmax S hS score hmem⟩
          · rw [mem_syncSingleConstraintSet_iff] at hmem
            push Not at hmem
            have hfail := hmem hop
            by_cases hE : ∀ gTilde, gTilde ∈ P₁.margin ∨ gTilde ∈ P₁.collision →
                syncSingleThreshEmpty W E₁ E₂ prior gTilde y <
                  syncSingleLikelihood W E₁ E₂ prior g (C₁ ⟨g.1, w₁⟩) y
            · obtain ⟨gTilde, hgT, hcol', hle⟩ := hfail hE
              exact Or.inr (Or.inr ⟨gTilde, Finset.mem_filter.mpr ⟨hgT, hcol'⟩, hle⟩)
            · push Not at hE
              obtain ⟨gTilde, hgT, hle⟩ := hE
              exact Or.inr (Or.inl ⟨gTilde, Finset.mem_union.mpr hgT, hle⟩)
        have hA : 0 ≤ if incCondEmpty W E₁ E₂ P₁ prior g w₁ C₁ y then
            (singleUserCondOutPMF W E₂ g.2 (C₁ ⟨g.1, w₁⟩) y).toReal else 0 := by
          split_ifs <;> positivity
        have hB : 0 ≤ if PCE (C₁ ⟨g.1, w₁⟩) y then
            (singleUserCondOutPMF W E₂ g.2 (C₁ ⟨g.1, w₁⟩) y).toReal else 0 := by
          split_ifs <;> positivity
        have hC : 0 ≤ if PCO (C₁ ⟨g.1, w₁⟩) y then
            (singleUserCondOutPMF W E₂ g.2 (C₁ ⟨g.1, w₁⟩) y).toReal else 0 := by
          split_ifs <;> positivity
        rcases hdisj with h | h | h
        · simp only [h, ↓reduceIte]; linarith
        · simp only [h, ↓reduceIte]; linarith
        · simp only [h, ↓reduceIte]; linarith
      · simp only [herr, ↓reduceIte]
        exact add_nonneg (add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))
          (by split_ifs <;> positivity)
    refine le_trans h1 ?_
    rw [pmfExpect_add, pmfExpect_add]
    refine add_le_add (add_le_add (expect_incCondEmpty_le W E₁ E₂ P₁ prior g w₁) ?_) ?_
    · exact pmfExpect_userCodebook_single_le E₁ g.1 w₁ (P₁.margin ∪ P₁.collision) PCE QCE
        (fun x₁ y ↦ (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ h ↦ h)
    · exact pmfExpect_userCodebook_single_le E₁ g.1 w₁
        (P₁.collision.filter fun gTilde : G₁ × G₂ ↦ gTilde.1 = g.1) PCO QCO
        (fun x₁ y ↦ (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ h ↦ h)
  · have hop0 : g ∉ P₁.op := P₁.notMem_op_of_mem_margin hmar
    have hcol0 : g ∉ P₁.collision := P₁.notMem_collision_of_mem_margin hmar
    simp only [hop0, hmar, hcol0, Finset.mem_union, true_or, ↓reduceIte, zero_add, add_zero]
    refine le_trans (pmfExpect_mono _ fun C₁ ↦ Finset.sum_le_sum fun y _ ↦ ?_)
      (expect_missCondEmpty_le W E₁ E₂ P₁ prior g w₁)
    by_cases herr : regionErrorEvent P₁ g ⟨g.1, w₁⟩ (subDecoder1Rule W E₁ E₂ P₁ prior C₁ y)
    · have hm : missCondEmpty W E₁ E₂ P₁ prior g w₁ C₁ y := by
        rw [regionErrorEvent_of_mem_margin P₁ hmar, subDecoder1Rule_def] at herr
        dsimp only at herr
        split_ifs at herr with hS
        · let score : MsgCode E₁ × G₂ → ℝ := fun cand ↦
            syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y
          let cand := finsetArgmax (syncSingleConstraintSet W E₁ E₂ P₁ prior C₁ y) hS score
          have hmem := (mem_syncSingleConstraintSet_iff W E₁ E₂ P₁ prior C₁ y cand).mp
            (finsetArgmax_mem _ hS score)
          exact ⟨cand, hmem.1, fun h ↦ herr.2 (congrArg _ h), hmem.2.1 g (Or.inl hmar)⟩
        · exact False.elim (herr.1 rfl)
      simp only [herr, hm, ↓reduceIte, le_refl]
    · simp only [herr, ↓reduceIte]; split_ifs <;> positivity
  · have hop0 : g ∉ P₁.op := P₁.notMem_op_of_mem_collision hcol
    simp only [hop0, hcol, Finset.mem_union, or_true, ↓reduceIte, zero_add]
    let QMO : (G₁ × G₂) → (Fin N → X₁) → (Fin N → Y) → Prop := fun gOp x₁ y ↦
      syncSingleThreshOne W E₁ E₂ prior g x₁ y <
        syncSingleLikelihood W E₁ E₂ prior gOp x₁ y
    let PMO : (Fin N → X₁) → (Fin N → Y) → Prop := fun x₁ y ↦
      ∃ gOp ∈ P₁.op.filter (fun gOp : G₁ × G₂ ↦ gOp.1 = g.1), QMO gOp x₁ y
    have h1 : pmfExpect E₁.userCodebookPMF (fun C₁ ↦ ∑ y : Fin N → Y,
        if regionErrorEvent P₁ g ⟨g.1, w₁⟩ (subDecoder1Rule W E₁ E₂ P₁ prior C₁ y) then
          (singleUserCondOutPMF W E₂ g.2 (C₁ ⟨g.1, w₁⟩) y).toReal else 0) ≤
        pmfExpect E₁.userCodebookPMF fun C₁ ↦
          (∑ y : Fin N → Y, if missCondEmpty W E₁ E₂ P₁ prior g w₁ C₁ y then
            (singleUserCondOutPMF W E₂ g.2 (C₁ ⟨g.1, w₁⟩) y).toReal else 0) +
          (∑ y : Fin N → Y, if PMO (C₁ ⟨g.1, w₁⟩) y then
            (singleUserCondOutPMF W E₂ g.2 (C₁ ⟨g.1, w₁⟩) y).toReal else 0) := by
      refine pmfExpect_mono _ fun C₁ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases herr : regionErrorEvent P₁ g ⟨g.1, w₁⟩ (subDecoder1Rule W E₁ E₂ P₁ prior C₁ y)
      · simp only [herr, ↓reduceIte]
        have hdisj : missCondEmpty W E₁ E₂ P₁ prior g w₁ C₁ y ∨ PMO (C₁ ⟨g.1, w₁⟩) y := by
          rw [regionErrorEvent_of_mem_collision P₁ hcol, subDecoder1Rule_def] at herr
          dsimp only at herr
          split_ifs at herr with hS
          · let score : MsgCode E₁ × G₂ → ℝ := fun cand ↦
              syncSingleLikelihood W E₁ E₂ prior (cand.1.1, cand.2) (C₁ cand.1) y
            let cand := finsetArgmax (syncSingleConstraintSet W E₁ E₂ P₁ prior C₁ y) hS score
            have hmem := (mem_syncSingleConstraintSet_iff W E₁ E₂ P₁ prior C₁ y cand).mp
              (finsetArgmax_mem _ hS score)
            by_cases hne : cand.1 = ⟨g.1, w₁⟩
            · refine Or.inr ⟨(cand.1.1, cand.2),
                Finset.mem_filter.mpr ⟨hmem.1, congrArg Sigma.fst hne⟩, ?_⟩
              have hlt := hmem.2.2 g hcol (congrArg Sigma.fst hne).symm
              simpa [QMO, hne] using hlt
            · exact Or.inl ⟨cand, hmem.1, hne, hmem.2.1 g (Or.inr hcol)⟩
          · exact False.elim (herr rfl)
        have hm0 : 0 ≤ if missCondEmpty W E₁ E₂ P₁ prior g w₁ C₁ y then
            (singleUserCondOutPMF W E₂ g.2 (C₁ ⟨g.1, w₁⟩) y).toReal else 0 := by
          split_ifs <;> positivity
        have ho0 : 0 ≤ if PMO (C₁ ⟨g.1, w₁⟩) y then
            (singleUserCondOutPMF W E₂ g.2 (C₁ ⟨g.1, w₁⟩) y).toReal else 0 := by
          split_ifs <;> positivity
        rcases hdisj with hm | ho
        · simp only [hm, ↓reduceIte]; linarith
        · simp only [ho, ↓reduceIte]; linarith
      · simp only [herr, ↓reduceIte]
        exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    refine le_trans h1 ?_
    rw [pmfExpect_add]
    refine add_le_add (expect_missCondEmpty_le W E₁ E₂ P₁ prior g w₁) ?_
    have hmo := pmfExpect_userCodebook_single_le E₁ g.1 w₁
      (P₁.op.filter fun gOp : G₁ × G₂ ↦ gOp.1 = g.1) PMO QMO
      (fun x₁ y ↦ (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ h ↦ h)
    refine le_trans hmo (Finset.sum_le_sum fun gOp hgOp ↦ ?_)
    dsimp only [missOSum]
    rw [(Finset.mem_filter.mp hgOp).2]

private lemma sum_subDecoder1CondErrBound_le_grouped
    [Fintype X₁] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) :
    (∑ g : G₁ × G₂, subDecoder1CondErrBound W E₁ E₂ P₁ prior g * (prior g).toReal) ≤
      syncSingleBoundGrouped W E₁ E₂ P₁ prior := by
  classical
  rw [syncSingleBoundGrouped_def]
  have hrew : (∑ g : G₁ × G₂, subDecoder1CondErrBound W E₁ E₂ P₁ prior g * (prior g).toReal) =
      (∑ g ∈ P₁.op, (prior g).toReal * incSum W E₁ E₂ P₁ prior g) +
      (∑ g ∈ P₁.op, ∑ gTilde ∈ P₁.margin ∪ P₁.collision,
        ((prior g).toReal * collESum W E₁ E₂ prior g gTilde +
          (prior gTilde).toReal * (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) *
            missESum W E₁ E₂ prior g gTilde)) +
      (∑ g ∈ P₁.op, ∑ gTilde ∈ P₁.collision.filter (fun gTilde : G₁ × G₂ ↦ gTilde.1 = g.1),
        ((prior g).toReal * collOSum W E₁ E₂ prior g gTilde +
          (prior gTilde).toReal * missOSum W E₁ E₂ prior g gTilde)) := by
    simp_rw [subDecoder1CondErrBound, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hA : (∑ g ∈ P₁.op,
        (incSum W E₁ E₂ P₁ prior g +
          (∑ gTilde ∈ P₁.margin ∪ P₁.collision, collESum W E₁ E₂ prior g gTilde) +
          (∑ gTilde ∈ P₁.collision.filter (fun gTilde : G₁ × G₂ ↦ gTilde.1 = g.1),
            collOSum W E₁ E₂ prior g gTilde)) * (prior g).toReal) =
        (∑ g ∈ P₁.op, (prior g).toReal * incSum W E₁ E₂ P₁ prior g) +
        (∑ g ∈ P₁.op, ∑ gTilde ∈ P₁.margin ∪ P₁.collision,
          (prior g).toReal * collESum W E₁ E₂ prior g gTilde) +
        (∑ g ∈ P₁.op, ∑ gTilde ∈ P₁.collision.filter (fun gTilde : G₁ × G₂ ↦ gTilde.1 = g.1),
          (prior g).toReal * collOSum W E₁ E₂ prior g gTilde) := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_comm _ (prior _).toReal, Finset.mul_sum]
    have hB : (∑ gTilde ∈ P₁.margin ∪ P₁.collision,
        (∑ g ∈ P₁.op, (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) * missESum W E₁ E₂ prior g gTilde) *
          (prior gTilde).toReal) =
        ∑ g ∈ P₁.op, ∑ gTilde ∈ P₁.margin ∪ P₁.collision,
          (prior gTilde).toReal * (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) *
            missESum W E₁ E₂ prior g gTilde := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun gTilde _ ↦ by ring
    have hC : (∑ gTilde ∈ P₁.collision,
        (∑ g ∈ (P₁.op.filter (fun g : G₁ × G₂ ↦ g.1 = gTilde.1) : Finset (G₁ × G₂)),
          missOSum W E₁ E₂ prior g gTilde) * (prior gTilde).toReal) =
        ∑ g ∈ P₁.op, ∑ gTilde ∈ P₁.collision.filter (fun gTilde : G₁ × G₂ ↦ gTilde.1 = g.1),
          (prior gTilde).toReal * missOSum W E₁ E₂ prior g gTilde := by
      simp_rw [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun gTilde _ ↦ ?_
      by_cases h : gTilde.1 = g.1
      · simp only [h, ↓reduceIte, mul_comm]
      · simp only [h, Ne.symm h, ↓reduceIte]
    rw [hA, hB, hC]
    ring
  have hpairE : ∀ g ∈ P₁.op, ∀ gTilde ∈ P₁.margin ∪ P₁.collision,
      (prior g).toReal * collESum W E₁ E₂ prior g gTilde +
        (prior gTilde).toReal * (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) *
          missESum W E₁ E₂ prior g gTilde ≤
        2 * singleMissCollBoundEmpty W E₁ E₂ prior g gTilde := by
    intro g _ gTilde _
    have hthr := threshold_collision_add_miss_le (E₁.wordPMF g.1)
      (p := fun x₁ y ↦ (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal)
      (q := fun x₁ y ↦ (singleUserMarginalOutPMF W E₁ E₂ gTilde y).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun x₁ ↦ PMF.sum_toReal_eq_one (singleUserCondOutPMF W E₂ g.2 x₁))
      (fun _ _ ↦ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _) (w := (prior g).toReal)
      (wTilde := (prior gTilde).toReal) (baseScale := 1)
      (rateScale := (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1))
    have hL : ∀ x₁ y, (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal * (prior g).toReal /
        (1 * (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1)) =
        syncSingleLikelihood W E₁ E₂ prior g x₁ y := fun x₁ y ↦ by
      rw [syncSingleLikelihood_def, one_mul, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
    have hT : ∀ y, (prior gTilde).toReal * (singleUserMarginalOutPMF W E₁ E₂ gTilde y).toReal / 1 =
        syncSingleThreshEmpty W E₁ E₂ prior gTilde y := fun y ↦ by
      rw [div_one, syncSingleThreshEmpty_def]
    simp_rw [hL, hT, ← singleMissCollBoundEmpty_def] at hthr
    exact hthr
  have hpairO : ∀ g ∈ P₁.op,
      ∀ gTilde ∈ P₁.collision.filter (fun gTilde : G₁ × G₂ ↦ gTilde.1 = g.1),
      (prior g).toReal * collOSum W E₁ E₂ prior g gTilde +
        (prior gTilde).toReal * missOSum W E₁ E₂ prior g gTilde ≤
        2 * singleMissCollBoundOne W E₁ E₂ prior g gTilde := by
    intro g _ gTilde hgT
    have hgeq : gTilde.1 = g.1 := (Finset.mem_filter.mp hgT).2
    have hthr := threshold_collision_add_miss_le (E₁.wordPMF g.1)
      (p := fun x₁ y ↦ (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal)
      (q := fun x₁ y ↦ (singleUserCondOutPMF W E₂ gTilde.2 x₁ y).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun x₁ ↦ PMF.sum_toReal_eq_one (singleUserCondOutPMF W E₂ g.2 x₁))
      (fun _ _ ↦ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      (Real.rpow_pos_of_pos zero_lt_two _) zero_lt_one (w := (prior g).toReal)
      (wTilde := (prior gTilde).toReal)
      (baseScale := (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1)) (rateScale := 1)
    have hL : ∀ x₁ y, (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal * (prior g).toReal /
        ((2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) * 1) =
        syncSingleLikelihood W E₁ E₂ prior g x₁ y := fun x₁ y ↦ by
      rw [syncSingleLikelihood_def, mul_one, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
    have hT : ∀ x₁ y, (prior gTilde).toReal * (singleUserCondOutPMF W E₂ gTilde.2 x₁ y).toReal /
        (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) =
        syncSingleThreshOne W E₁ E₂ prior gTilde x₁ y := fun x₁ y ↦ by
      rw [syncSingleThreshOne_def, hgeq, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]; ring
    simp_rw [hL, hT, mul_one, ← singleMissCollBoundOne_def] at hthr
    exact hthr
  rw [hrew]
  calc
    (∑ g ∈ P₁.op, (prior g).toReal * incSum W E₁ E₂ P₁ prior g) +
        (∑ g ∈ P₁.op, ∑ gTilde ∈ P₁.margin ∪ P₁.collision,
          ((prior g).toReal * collESum W E₁ E₂ prior g gTilde +
            (prior gTilde).toReal * (2 : ℝ) ^ ((N : ℝ) * E₁.rate g.1) *
              missESum W E₁ E₂ prior g gTilde)) +
        (∑ g ∈ P₁.op, ∑ gTilde ∈ P₁.collision.filter (fun gTilde : G₁ × G₂ ↦ gTilde.1 = g.1),
          ((prior g).toReal * collOSum W E₁ E₂ prior g gTilde +
            (prior gTilde).toReal * missOSum W E₁ E₂ prior g gTilde))
      ≤ (∑ g ∈ P₁.op, (prior g).toReal * incSum W E₁ E₂ P₁ prior g) +
          (∑ g ∈ P₁.op, 2 * ∑ gTilde ∈ P₁.margin ∪ P₁.collision,
            singleMissCollBoundEmpty W E₁ E₂ prior g gTilde) +
          (∑ g ∈ P₁.op, 2 * ∑ gTilde ∈ P₁.collision.filter (fun gTilde : G₁ × G₂ ↦ gTilde.1 = g.1),
            singleMissCollBoundOne W E₁ E₂ prior g gTilde) := by
        refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun g hg ↦ ?_))
          (Finset.sum_le_sum fun g hg ↦ ?_)
        · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun gTilde hgT ↦ hpairE g hg gTilde hgT
        · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun gTilde hgT ↦ hpairO g hg gTilde hgT
    _ = _ := by simp_rw [← Finset.sum_add_distrib, incSum]

end EnsembleProofHelpers

/-! ### Theorem 2: Ensemble expectation and deterministic codebook existence for `D_1` -/

section Theorem2

variable {X₁ G₁ X₂ G₂ Y : Type*} {N : ℕ}

/-- Ensemble-averaged generalized error performance `E[GEP_1]` of sub-decoder `D_1` is at most
`syncSingleBoundGrouped` for every deterministic message assignment `(w₁, w₂)`. -/
theorem pmfExpect_syncGEP1_le_grouped
    [Fintype X₁] [Finite X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    pmfExpect (syncCodebookPMF E₁ E₂)
        (fun C ↦ syncGEP1 W E₁ E₂ P₁ prior C (subDecoder1Rule W E₁ E₂ P₁ prior C.1) w₁ w₂) ≤
      syncSingleBoundGrouped W E₁ E₂ P₁ prior := by
  classical
  cases nonempty_fintype X₂
  let _ : DecidableEq G₁ := Classical.decEq G₁
  let _ : DecidableEq G₂ := Classical.decEq G₂
  simp_rw [syncGEP1_def]
  rw [pmfExpect_finset_sum]
  calc
    (∑ g : G₁ × G₂, pmfExpect (syncCodebookPMF E₁ E₂)
        (fun C ↦ subDecoder1CondErr W E₁ E₂ P₁ C
          (subDecoder1Rule W E₁ E₂ P₁ prior C.1) g (w₁ g.1) (w₂ g.2) * (prior g).toReal))
      = ∑ g : G₁ × G₂, (prior g).toReal * pmfExpect (syncCodebookPMF E₁ E₂)
          (fun C ↦ subDecoder1CondErr W E₁ E₂ P₁ C
            (subDecoder1Rule W E₁ E₂ P₁ prior C.1) g (w₁ g.1) (w₂ g.2)) := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp_rw [mul_comm _ (prior g).toReal, pmfExpect_const_mul]
    _ ≤ ∑ g : G₁ × G₂, subDecoder1CondErrBound W E₁ E₂ P₁ prior g * (prior g).toReal :=
        Finset.sum_le_sum fun g _ ↦ by
          rw [mul_comm (prior g).toReal]
          exact mul_le_mul_of_nonneg_right
            (pmfExpect_subDecoder1CondErr_le W E₁ E₂ P₁ prior g (w₁ g.1) (w₂ g.2))
            ENNReal.toReal_nonneg
    _ ≤ syncSingleBoundGrouped W E₁ E₂ P₁ prior :=
        sum_subDecoder1CondErrBound_le_grouped W E₁ E₂ P₁ prior

/-- Ensemble-averaged generalized error performance `E[GEP_1]` of sub-decoder `D_1` is at most
the repaired pairwise Theorem 2 bound `syncSingleBound`. -/
theorem pmfExpect_syncGEP1_le
    [Fintype X₁] [Finite X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    pmfExpect (syncCodebookPMF E₁ E₂)
        (fun C ↦ syncGEP1 W E₁ E₂ P₁ prior C (subDecoder1Rule W E₁ E₂ P₁ prior C.1) w₁ w₂) ≤
      syncSingleBound W E₁ E₂ P₁ prior :=
  le_trans (pmfExpect_syncGEP1_le_grouped W E₁ E₂ P₁ prior w₁ w₂)
    (syncSingleBoundGrouped_le_syncSingleBound W E₁ E₂ P₁ prior)

/-- Ensemble-averaged message-averaged generalized error performance `E[GEP_1]` of sub-decoder
`D_1` is at most `syncSingleBoundGrouped`. -/
theorem pmfExpect_syncAvgGEP1_le_grouped
    [Fintype X₁] [Finite X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) :
    pmfExpect (syncCodebookPMF E₁ E₂)
        (fun C ↦ syncAvgGEP1 W E₁ E₂ P₁ prior C (subDecoder1Rule W E₁ E₂ P₁ prior C.1)) ≤
      syncSingleBoundGrouped W E₁ E₂ P₁ prior := by
  classical
  cases nonempty_fintype X₂
  let _ : DecidableEq G₁ := Classical.decEq G₁
  let _ : DecidableEq G₂ := Classical.decEq G₂
  simp_rw [syncAvgGEP1_def]
  rw [pmfExpect_finset_sum]
  calc
    (∑ g : G₁ × G₂, pmfExpect (syncCodebookPMF E₁ E₂) fun C ↦
        ((∑ w₁ : Fin (E₁.msgCount g.1), ∑ w₂ : Fin (E₂.msgCount g.2),
          subDecoder1CondErr W E₁ E₂ P₁ C (subDecoder1Rule W E₁ E₂ P₁ prior C.1) g w₁ w₂) /
          ((E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ))) * (prior g).toReal)
      = ∑ g : G₁ × G₂,
          ((∑ w₁ : Fin (E₁.msgCount g.1), ∑ w₂ : Fin (E₂.msgCount g.2),
            pmfExpect (syncCodebookPMF E₁ E₂) fun C ↦ subDecoder1CondErr W E₁ E₂ P₁ C
              (subDecoder1Rule W E₁ E₂ P₁ prior C.1) g w₁ w₂) /
            ((E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ))) * (prior g).toReal := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp_rw [mul_comm _ (prior g).toReal, pmfExpect_const_mul, div_eq_mul_inv, mul_comm _ _⁻¹,
          pmfExpect_const_mul, pmfExpect_finset_sum]
    _ ≤ ∑ g : G₁ × G₂,
          ((∑ _w₁ : Fin (E₁.msgCount g.1), ∑ _w₂ : Fin (E₂.msgCount g.2),
            subDecoder1CondErrBound W E₁ E₂ P₁ prior g) /
            ((E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ))) * (prior g).toReal := by
        refine Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (Finset.sum_le_sum fun w₁ _ ↦ Finset.sum_le_sum fun w₂ _ ↦
            pmfExpect_subDecoder1CondErr_le W E₁ E₂ P₁ prior g w₁ w₂) (by positivity))
          ENNReal.toReal_nonneg
    _ = ∑ g : G₁ × G₂, subDecoder1CondErrBound W E₁ E₂ P₁ prior g * (prior g).toReal := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hpos : ((E₁.msgCount g.1 : ℝ) * (E₂.msgCount g.2 : ℝ)) ≠ 0 :=
          ne_of_gt (mul_pos (Nat.cast_pos.mpr (E₁.msgCount_pos g.1))
            (Nat.cast_pos.mpr (E₂.msgCount_pos g.2)))
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, mul_div_cancel_left₀ _ hpos]
    _ ≤ syncSingleBoundGrouped W E₁ E₂ P₁ prior :=
        sum_subDecoder1CondErrBound_le_grouped W E₁ E₂ P₁ prior

/-- Ensemble-averaged message-averaged generalized error performance `E[GEP_1]` of sub-decoder
`D_1` is at most the repaired pairwise Theorem 2 bound `syncSingleBound`. -/
theorem pmfExpect_syncAvgGEP1_le
    [Fintype X₁] [Finite X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) :
    pmfExpect (syncCodebookPMF E₁ E₂)
        (fun C ↦ syncAvgGEP1 W E₁ E₂ P₁ prior C (subDecoder1Rule W E₁ E₂ P₁ prior C.1)) ≤
      syncSingleBound W E₁ E₂ P₁ prior :=
  le_trans (pmfExpect_syncAvgGEP1_le_grouped W E₁ E₂ P₁ prior)
    (syncSingleBoundGrouped_le_syncSingleBound W E₁ E₂ P₁ prior)

/-- Theorem 2 (`\label{GEP1}`, message-averaged, repaired): there exists a deterministic
two-user codebook `C : SyncCodebook E₁ E₂` whose sub-decoder `D_1` generalized error performance
`syncAvgGEP1` is at most `syncSingleBound`. -/
theorem exists_syncAvgGEP1_le
    [Fintype X₁] [Finite X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) :
    ∃ C : SyncCodebook E₁ E₂,
      syncAvgGEP1 W E₁ E₂ P₁ prior C (subDecoder1Rule W E₁ E₂ P₁ prior C.1) ≤
        syncSingleBound W E₁ E₂ P₁ prior :=
  exists_le_of_pmfExpect_le (syncCodebookPMF E₁ E₂) _
    (pmfExpect_syncAvgGEP1_le W E₁ E₂ P₁ prior)

/-- Theorem 2 (`\label{GEP1}`, per-message, repaired): for any fixed message assignment
`(w₁, w₂)`, there exists a deterministic two-user codebook `C : SyncCodebook E₁ E₂` whose
sub-decoder `D_1` generalized error performance `syncGEP1` is at most `syncSingleBound`. -/
theorem exists_syncGEP1_le
    [Fintype X₁] [Finite X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂))
    (w₁ : ∀ g₁, Fin (E₁.msgCount g₁)) (w₂ : ∀ g₂, Fin (E₂.msgCount g₂)) :
    ∃ C : SyncCodebook E₁ E₂,
      syncGEP1 W E₁ E₂ P₁ prior C (subDecoder1Rule W E₁ E₂ P₁ prior C.1) w₁ w₂ ≤
        syncSingleBound W E₁ E₂ P₁ prior :=
  exists_le_of_pmfExpect_le (syncCodebookPMF E₁ E₂) _
    (pmfExpect_syncGEP1_le W E₁ E₂ P₁ prior w₁ w₂)

end Theorem2

end Papers.arxiv_2511_17718

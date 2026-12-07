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

public import Papers.arxiv_2511_17718.AsyncModel

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Asynchronous Sub-Decoder `D_D` Decision Rule and Bound Expressions

Defines the weighted subset likelihood, optimal subset threshold, admissible candidate space,
asynchronous sub-decoder rule `subDecoderDRule`, and repaired grouped/pairwise upper bounds
(`asyncBoundGrouped`, `asyncBound`) for Section III-B (`Theorem 4`)
and Appendix C of Mirhosseini and Luo (`arXiv:2511.17718v2`).

## Main declarations

- `Papers.arxiv_2511_17718.asyncLikelihood`, `Papers.arxiv_2511_17718.asyncThresh`,
  `Papers.arxiv_2511_17718.AsyncCand`, `Papers.arxiv_2511_17718.asyncCandWords`,
  `Papers.arxiv_2511_17718.asyncConstraintSet`, `Papers.arxiv_2511_17718.subDecoderDRule`.
- `Papers.arxiv_2511_17718.rcuAsyncProb`, `Papers.arxiv_2511_17718.asyncIncorrectBound`,
  `Papers.arxiv_2511_17718.asyncMissCollBoundSub`,
  `Papers.arxiv_2511_17718.asyncMissCollBoundFull`,
  `Papers.arxiv_2511_17718.asyncBoundGrouped`, `Papers.arxiv_2511_17718.asyncBound`,
  `Papers.arxiv_2511_17718.asyncBoundGrouped_le_asyncBound`.

## Source correspondence

In `ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`):
- Section III-B (`Theorem 4`, lines 263–293): bound terms on
  `GEP_D`.
- Appendix C (`\label{AppGEPD}`, lines 648–811): weighted likelihood, subset constraint sets,
  optimal thresholds, and `D_D` decoding rule.

## Formalization Notes

See `README.md#formalization-notes` for the RCU non-strict inequality repair (`≥` vs `>`)
and the union-bound cap repair (`min 1 ...` instead of `min (1 / |R_{D_{g_S}}|) ...`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

universe u v w

/-! ### Weighted likelihood and optimal subset thresholds -/

section LikelihoodAndThresh

variable {X₁ X₂ : Type u} {G₁ G₂ : Type v} {Y : Type w} {N L : ℕ}
  (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
  (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ)

section
variable (D : Finset (AsyncIdx L)) (prior : PMF (AsyncCodeVec G₁ G₂ L))
  (gU : AsyncCodeVec G₁ G₂ L) (xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1) (y : Fin (N * L + T₂) → Y)

/-- Weighted subset likelihood
`ℓ_{g_U}(X_D^{(N)}, Y^{(NL+T₂)}) = P(Y^{(NL+T₂)} | X_D^{(N)}, g_{U \ D}) P(g_U) 2^{-N ∑ r}`. -/
def asyncLikelihood : ℝ :=
  (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal * (prior gU).toReal *
    (2 : ℝ) ^ (-((N : ℝ) * ∑ u ∈ D, (asyncEns E₁ E₂ u).rate (gU u)))

lemma asyncLikelihood_def :
    asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y =
      (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal * (prior gU).toReal *
        (2 : ℝ) ^ (-((N : ℝ) * ∑ u ∈ D, (asyncEns E₁ E₂ u).rate (gU u))) := by
  rw [asyncLikelihood]

/-- Nonnegativity of `asyncLikelihood`. -/
theorem asyncLikelihood_nonneg :
    0 ≤ asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y := by
  rw [asyncLikelihood_def]
  exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (Real.rpow_nonneg zero_le_two _)
end

section
variable (S : Finset (AsyncIdx L)) (prior : PMF (AsyncCodeVec G₁ G₂ L))
  (gTildeU : AsyncCodeVec G₁ G₂ L) (xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1)
  (y : Fin (N * L + T₂) → Y)

/-- Optimal subset threshold
`γ_S^*(g̃_U, X_S^{(N)}, Y^{(NL+T₂)}) = P(g̃_U) 2^{-N ∑_{[i,j] ∈ S} r} P_{g̃_U}(Y | X_S)`. -/
def asyncThresh : ℝ :=
  (prior gTildeU).toReal *
    (2 : ℝ) ^ (-((N : ℝ) * ∑ u ∈ S, (asyncEns E₁ E₂ u).rate (gTildeU u))) *
    (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gTildeU xS y).toReal

lemma asyncThresh_def :
    asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gTildeU xS y =
      (prior gTildeU).toReal *
        (2 : ℝ) ^ (-((N : ℝ) * ∑ u ∈ S, (asyncEns E₁ E₂ u).rate (gTildeU u))) *
        (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gTildeU xS y).toReal := by
  rw [asyncThresh]

/-- Nonnegativity of `asyncThresh`. -/
theorem asyncThresh_nonneg :
    0 ≤ asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gTildeU xS y := by
  rw [asyncThresh_def]
  exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg zero_le_two _))
    ENNReal.toReal_nonneg
end

end LikelihoodAndThresh

/-! ### Candidate space and asynchronous sub-decoder `D_D` -/

section SubDecoderD

variable {X₁ X₂ : Type u} {G₁ G₂ : Type v} {Y : Type w} {N L : ℕ}

/-- Candidate pair `(g_U, w_D)` searched by asynchronous sub-decoder `D_D`. -/
abbrev AsyncCand (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (D : Finset (AsyncIdx L)) : Type _ :=
  Σ gU : AsyncCodeVec G₁ G₂ L, ∀ u : D, Fin ((asyncEns E₁ E₂ u.1).msgCount (gU u.1))

/-- Codeword tuple on `D` associated to candidate `cand` under asynchronous codebook `C`. -/
def asyncCandWords {E₁ : CodeEnsemble X₁ G₁ N} {E₂ : CodeEnsemble X₂ G₂ N}
    (C : AsyncCodebook E₁ E₂ L) {D : Finset (AsyncIdx L)} (cand : AsyncCand E₁ E₂ D) :
    ∀ u : D, AsyncWord X₁ X₂ N L u.1 :=
  fun u ↦ C u.1 ⟨cand.1 u.1, cand.2 u⟩

lemma asyncCandWords_def {E₁ : CodeEnsemble X₁ G₁ N} {E₂ : CodeEnsemble X₂ G₂ N}
    (C : AsyncCodebook E₁ E₂ L) {D : Finset (AsyncIdx L)} (cand : AsyncCand E₁ E₂ D) :
    asyncCandWords C cand = fun u ↦ C u.1 ⟨cand.1 u.1, cand.2 u⟩ := by
  funext u; rw [asyncCandWords]

/-- Coordinate evaluation of `asyncCandWords`. -/
theorem asyncCandWords_apply {E₁ : CodeEnsemble X₁ G₁ N} {E₂ : CodeEnsemble X₂ G₂ N}
    (C : AsyncCodebook E₁ E₂ L) {D : Finset (AsyncIdx L)} (cand : AsyncCand E₁ E₂ D) (u : D) :
    asyncCandWords C cand u = C u.1 ⟨cand.1 u.1, cand.2 u⟩ := by
  rw [asyncCandWords_def]

section
variable [Fintype G₁] [Fintype G₂] (W : DiscreteChannel (X₁ × X₂) Y)
  (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ)
  (D : Finset (AsyncIdx L)) (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
  (prior : PMF (AsyncCodeVec G₁ G₂ L)) (C : AsyncCodebook E₁ E₂ L) (y : Fin (N * L + T₂) → Y)

/-- Admissible candidate set `S_I^{(D_D)} = ⋂_{S ⊆ D} S_S` for asynchronous sub-decoder `D_D`. -/
def asyncConstraintSet : Finset (AsyncCand E₁ E₂ D) := by
  classical
  exact Finset.univ.filter fun cand ↦
    cand.1 ∈ P_D.op ∧
      (∀ (S : Finset (AsyncIdx L)) (hS : S ∈ D.ssubsets),
        ∀ gTildeU ∈ P_D.margin ∪ P_D.collision, (∀ u ∈ S, gTildeU u = cand.1 u) →
          asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gTildeU
            (fun u : S ↦ asyncCandWords C cand ⟨u.1, (Finset.mem_ssubsets.mp hS).1 u.2⟩) y <
            asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWords C cand) y) ∧
      (∀ gTildeU ∈ P_D.collision, (∀ u ∈ D, gTildeU u = cand.1 u) →
        asyncThresh W E₁ E₂ idle₁ idle₂ T₂ D prior gTildeU (asyncCandWords C cand) y <
          asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWords C cand) y)

/-- Membership characterization for `asyncConstraintSet`. -/
@[simp] theorem mem_asyncConstraintSet_iff (cand : AsyncCand E₁ E₂ D) :
    cand ∈ asyncConstraintSet W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C y ↔
      cand.1 ∈ P_D.op ∧
        (∀ (S : Finset (AsyncIdx L)) (hS : S ⊂ D),
          ∀ gTildeU, (gTildeU ∈ P_D.margin ∨ gTildeU ∈ P_D.collision) →
            (∀ u ∈ S, gTildeU u = cand.1 u) →
            asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gTildeU
              (fun u : S ↦ asyncCandWords C cand ⟨u.1, hS.1 u.2⟩) y <
              asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
                (asyncCandWords C cand) y) ∧
        (∀ gTildeU ∈ P_D.collision, (∀ u ∈ D, gTildeU u = cand.1 u) →
          asyncThresh W E₁ E₂ idle₁ idle₂ T₂ D prior gTildeU (asyncCandWords C cand) y <
            asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
              (asyncCandWords C cand) y) := by
  classical
  rw [asyncConstraintSet, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.mem_ssubsets, Finset.mem_union]

/-- Asynchronous sub-decoder `D_D` decision rule: maximizes `asyncLikelihood` over
`asyncConstraintSet` if nonempty, returning the restricted pair `(w_D, g_D)`, else `.collision`. -/
def subDecoderDRule : DecoderDecision (AsyncSubsetPair E₁ E₂ D) := by
  classical
  let S_I := asyncConstraintSet W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C y
  exact if hS : S_I.Nonempty then
    .decoded (let c := finsetArgmax S_I hS fun cand ↦
      asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWords C cand) y
      fun u : D ↦ ⟨c.1 u.1, c.2 u⟩)
  else .collision

lemma subDecoderDRule_def :
    subDecoderDRule W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C y = by
      classical
      let S_I := asyncConstraintSet W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C y
      exact if hS : S_I.Nonempty then
        .decoded (let c := finsetArgmax S_I hS fun cand ↦
          asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWords C cand) y
          fun u : D ↦ ⟨c.1 u.1, c.2 u⟩)
      else .collision := by
  rw [subDecoderDRule]
end

end SubDecoderD

/-! ### Repaired RCU and miss/collision bound expressions -/

section BoundExpressions

variable {X₁ X₂ : Type u} {G₁ G₂ : Type v} {Y : Type w} {N L : ℕ}

section
variable [Fintype X₁] [Fintype X₂] (W : DiscreteChannel (X₁ × X₂) Y)
  (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ)
  {D : Finset (AsyncIdx L)} (S : Finset (AsyncIdx L)) (hSD : S ⊆ D)
  (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU gTildeU : AsyncCodeVec G₁ G₂ L)
  (xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1) (y : Fin (N * L + T₂) → Y)

/-- Pairwise RCU tail probability for subset `S ⊆ D`, using non-strict `≤` to handle `argmax`
ties. -/
def rcuAsyncProb : ℝ := by
  classical
  exact ∑ xDS : ∀ u : (D \ S : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1,
    if asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y ≤
        asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gTildeU
          (combineSubsetSplit hSD (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) xDS) y
    then (PMF.pi (fun u : (D \ S : Finset (AsyncIdx L)) ↦
      (asyncEns E₁ E₂ u.1).wordPMF (gTildeU u.1)) xDS).toReal
    else 0

lemma rcuAsyncProb_def :
    rcuAsyncProb W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU xD y = by
      classical
      exact ∑ xDS : ∀ u : (D \ S : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1,
        if asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y ≤
            asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gTildeU
              (combineSubsetSplit hSD (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) xDS) y
        then (PMF.pi (fun u : (D \ S : Finset (AsyncIdx L)) ↦
          (asyncEns E₁ E₂ u.1).wordPMF (gTildeU u.1)) xDS).toReal
        else 0 := by
  rw [rcuAsyncProb]

/-- Nonnegativity of `rcuAsyncProb`. -/
theorem rcuAsyncProb_nonneg :
    0 ≤ rcuAsyncProb W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU xD y := by
  classical
  rw [rcuAsyncProb_def]
  exact Finset.sum_nonneg fun xDS _ ↦ by split_ifs <;> positivity
end

section
variable [Fintype X₁] [Fintype X₂] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
  (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ)

section
variable {D : Finset (AsyncIdx L)} (S : Finset (AsyncIdx L)) (hSD : S ⊆ D)
  (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU gTildeU : AsyncCodeVec G₁ G₂ L)

/-- Repaired incorrect-decoding bound `B_{iS}(g̃_U, g_U)` with cap `1` and non-strict RCU
likelihood comparison. -/
def asyncIncorrectBound : ℝ :=
  (prior gU).toReal *
    ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
      (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
        (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
        min 1 ((2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S, (asyncEns E₁ E₂ u).rate (gTildeU u)) *
          rcuAsyncProb W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU xD y)

lemma asyncIncorrectBound_def :
    asyncIncorrectBound W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU =
      (prior gU).toReal *
        ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
          (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
            (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
            min 1 ((2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S, (asyncEns E₁ E₂ u).rate (gTildeU u)) *
              rcuAsyncProb W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU xD y) := by
  rw [asyncIncorrectBound]

/-- Nonnegativity of `asyncIncorrectBound`. -/
theorem asyncIncorrectBound_nonneg :
    0 ≤ asyncIncorrectBound W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU := by
  rw [asyncIncorrectBound_def]
  refine mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun xD _ ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg) (le_min zero_le_one (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (rcuAsyncProb_nonneg W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU xD y))))

/-- Subset miss-detection and collision bound `B_{mcS}(g̃_U, g_U)` for `S ⊆ D`. -/
def asyncMissCollBoundSub : ℝ :=
  min (prior gU).toReal
    ((prior gTildeU).toReal *
      (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S, (asyncEns E₁ E₂ u).rate (gU u)) *
      ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
        (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
          (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
          ((asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gTildeU
            (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) y).toReal /
           (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal))

lemma asyncMissCollBoundSub_def :
    asyncMissCollBoundSub W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU =
      min (prior gU).toReal
        ((prior gTildeU).toReal *
          (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S, (asyncEns E₁ E₂ u).rate (gU u)) *
          ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
            (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
              (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
              ((asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gTildeU
                (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) y).toReal /
               (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal)) := by
  rw [asyncMissCollBoundSub]

/-- Nonnegativity of `asyncMissCollBoundSub`. -/
theorem asyncMissCollBoundSub_nonneg :
    0 ≤ asyncMissCollBoundSub W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU := by
  rw [asyncMissCollBoundSub_def]
  exact le_min ENNReal.toReal_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg zero_le_two _)) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
end

section
variable (D : Finset (AsyncIdx L)) (prior : PMF (AsyncCodeVec G₁ G₂ L))
  (gU gTildeU : AsyncCodeVec G₁ G₂ L)

/-- Full-subset miss-detection and collision bound `B_{mcD}(g̃_U, g_U)`. -/
def asyncMissCollBoundFull : ℝ :=
  min (prior gU).toReal
    ((prior gTildeU).toReal *
      ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
        (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
          (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
          ((asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gTildeU xD y).toReal /
           (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal))

lemma asyncMissCollBoundFull_def :
    asyncMissCollBoundFull W E₁ E₂ idle₁ idle₂ T₂ D prior gU gTildeU =
      min (prior gU).toReal
        ((prior gTildeU).toReal *
          ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
            (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
              (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
              ((asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gTildeU xD y).toReal /
               (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal)) := by
  rw [asyncMissCollBoundFull]

/-- Identification of `asyncMissCollBoundFull` with `asyncMissCollBoundSub` at `S = D`. -/
theorem asyncMissCollBoundFull_eq_sub :
    asyncMissCollBoundFull W E₁ E₂ idle₁ idle₂ T₂ D prior gU gTildeU =
      asyncMissCollBoundSub W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gU gTildeU := by
  rw [asyncMissCollBoundFull_def, asyncMissCollBoundSub_def]
  simp only [Finset.sdiff_self, Finset.sum_empty, mul_zero, Real.rpow_zero, mul_one]

/-- Nonnegativity of `asyncMissCollBoundFull`. -/
theorem asyncMissCollBoundFull_nonneg :
    0 ≤ asyncMissCollBoundFull W E₁ E₂ idle₁ idle₂ T₂ D prior gU gTildeU := by
  rw [asyncMissCollBoundFull_eq_sub]
  exact asyncMissCollBoundSub_nonneg W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gU gTildeU
end

section
variable (D : Finset (AsyncIdx L)) (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
  (prior : PMF (AsyncCodeVec G₁ G₂ L))

/-- Sharp grouped upper bound on `GEP_D`, keeping `min 1 (∑_{g̃_U} ...)` inside the
expectation over `(X_D^{(N)}, Y^{(NL+T₂)})` for each proper subset `S ⊂ D`. -/
def asyncBoundGrouped : ℝ := by
  classical
  exact ∑ gU ∈ P_D.op,
    ((∑ S ∈ D.ssubsets.attach,
        ((prior gU).toReal *
          ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
            (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
              (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
              min 1 (∑ gTildeU ∈ P_D.op.filter (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
                (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S.1, (asyncEns E₁ E₂ u).rate (gTildeU u)) *
                  rcuAsyncProb W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                    prior gU gTildeU xD y) +
        2 * ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
              (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
            asyncMissCollBoundSub W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
              prior gU gTildeU)) +
    2 * ∑ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
      asyncMissCollBoundFull W E₁ E₂ idle₁ idle₂ T₂ D prior gU gTildeU)

lemma asyncBoundGrouped_def :
    asyncBoundGrouped W E₁ E₂ idle₁ idle₂ T₂ D P_D prior = by
      classical
      exact ∑ gU ∈ P_D.op,
        ((∑ S ∈ D.ssubsets.attach,
            ((prior gU).toReal *
              ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
                (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
                  (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
                  min 1 (∑ gTildeU ∈ P_D.op.filter (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
                    (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S.1, (asyncEns E₁ E₂ u).rate (gTildeU u)) *
                      rcuAsyncProb W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                        prior gU gTildeU xD y) +
            2 * ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
                  (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
                asyncMissCollBoundSub W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                  prior gU gTildeU)) +
        2 * ∑ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
          asyncMissCollBoundFull W E₁ E₂ idle₁ idle₂ T₂ D prior gU gTildeU) := by
  rw [asyncBoundGrouped]

/-- Repaired pairwise upper bound on `GEP_D` for asynchronous sub-decoder `D_D`. -/
def asyncBound : ℝ := by
  classical
  exact ∑ gU ∈ P_D.op,
    ((∑ S ∈ D.ssubsets.attach,
        ((∑ gTildeU ∈ P_D.op.filter (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
            asyncIncorrectBound W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
              prior gU gTildeU) +
        2 * ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
              (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
            asyncMissCollBoundSub W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
              prior gU gTildeU)) +
    2 * ∑ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
      asyncMissCollBoundFull W E₁ E₂ idle₁ idle₂ T₂ D prior gU gTildeU)

lemma asyncBound_def :
    asyncBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior = by
      classical
      exact ∑ gU ∈ P_D.op,
        ((∑ S ∈ D.ssubsets.attach,
            ((∑ gTildeU ∈ P_D.op.filter (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
                asyncIncorrectBound W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                  prior gU gTildeU) +
            2 * ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
                  (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
                asyncMissCollBoundSub W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                  prior gU gTildeU)) +
        2 * ∑ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
          asyncMissCollBoundFull W E₁ E₂ idle₁ idle₂ T₂ D prior gU gTildeU) := by
  rw [asyncBound]

/-- The grouped asynchronous bound `asyncBoundGrouped` is at most the summed pairwise bound
`asyncBound`. -/
theorem asyncBoundGrouped_le_asyncBound :
    asyncBoundGrouped W E₁ E₂ idle₁ idle₂ T₂ D P_D prior ≤
      asyncBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior := by
  classical
  rw [asyncBoundGrouped_def, asyncBound_def]
  refine Finset.sum_le_sum fun gU _ ↦ add_le_add
    (Finset.sum_le_sum fun S _ ↦ add_le_add ?_ le_rfl) le_rfl
  let hSD := (Finset.mem_ssubsets.mp S.2).1
  calc
    (prior gU).toReal * ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
        (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
          (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
          min 1 (∑ gTildeU ∈ P_D.op.filter (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
            (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S.1, (asyncEns E₁ E₂ u).rate (gTildeU u)) *
              rcuAsyncProb W E₁ E₂ idle₁ idle₂ T₂ S.1 hSD prior gU gTildeU xD y)
      ≤ (prior gU).toReal * ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
          (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
            (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
            (∑ gTildeU ∈ P_D.op.filter (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
              min 1 ((2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S.1, (asyncEns E₁ E₂ u).rate (gTildeU u)) *
                rcuAsyncProb W E₁ E₂ idle₁ idle₂ T₂ S.1 hSD prior gU gTildeU xD y)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xD _ ↦
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg
          exact min_one_sum_le_sum_min_one _ fun gTildeU _ ↦
            mul_nonneg (Real.rpow_nonneg zero_le_two _)
              (rcuAsyncProb_nonneg W E₁ E₂ idle₁ idle₂ T₂ S.1 hSD prior gU gTildeU xD y)
    _ = ∑ gTildeU ∈ P_D.op.filter (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
          asyncIncorrectBound W E₁ E₂ idle₁ idle₂ T₂ S.1 hSD prior gU gTildeU := by
          simp_rw [asyncIncorrectBound_def, Finset.mul_sum]
          conv_lhs => arg 2; ext xD; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
end
end

end BoundExpressions
end Papers.arxiv_2511_17718

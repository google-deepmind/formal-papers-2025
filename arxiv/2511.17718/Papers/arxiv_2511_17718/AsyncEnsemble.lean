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

public import Papers.arxiv_2511_17718.AsyncRules

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Asynchronous Ensemble Marginalization, Candidate Agreement, and Incorrect-Decoding Bound

Marginalizes the ensemble expectation over inactive asynchronous codebooks (`CDc` outside `D`),
introduces the subset agreement set `candAgreeSet`, bounds candidate summation by `2^{N ∑ r}`, and
establishes the Case `S ⊂ D` incorrect-decoding expectation bound `expect_incSub_le` for
Appendix C of Mirhosseini and Luo (`arXiv:2511.17718v2`).

## Main declarations

- `Papers.arxiv_2511_17718.AsyncBookD`, `Papers.arxiv_2511_17718.asyncCandWordsD`,
  `Papers.arxiv_2511_17718.asyncConstraintSetD`, `Papers.arxiv_2511_17718.subDecoderDRuleD`,
  `Papers.arxiv_2511_17718.pmfExpect_subDecoderDCondErr_eq`.
- `Papers.arxiv_2511_17718.incSum`, `Papers.arxiv_2511_17718.collSum`,
  `Papers.arxiv_2511_17718.missSum`.
- `Papers.arxiv_2511_17718.candAgreeSet`, `Papers.arxiv_2511_17718.sum_agreeCand_le`,
  `Papers.arxiv_2511_17718.incCondSub`, `Papers.arxiv_2511_17718.expect_incSub_le`.

## Source correspondence

In `ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`):
- Appendix C (`\label{AppGEPD}`, lines 700–765): restriction of `D_D` to codebooks on `D`,
  subset candidate agreement accounting, and incorrect-decoding RCU bound on `S ⊂ D`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

universe u v w

section AsyncEnsembleHelpers

variable {X₁ X₂ : Type u} {G₁ G₂ : Type v} {Y : Type w} {N L : ℕ}

/-- Asynchronous multi-codebook restricted to slots in subset `D`. -/
abbrev AsyncBookD (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (D : Finset (AsyncIdx L)) : Type _ :=
  ∀ u : D, UserCodebook (asyncEns E₁ E₂ u.1)

/-- Candidate codewords on `D` extracted from a `D`-restricted codebook `CD`. -/
def asyncCandWordsD {E₁ : CodeEnsemble X₁ G₁ N} {E₂ : CodeEnsemble X₂ G₂ N}
    {D : Finset (AsyncIdx L)} (CD : AsyncBookD E₁ E₂ D) (cand : AsyncCand E₁ E₂ D) :
    ∀ u : D, AsyncWord X₁ X₂ N L u.1 :=
  fun u ↦ CD u ⟨cand.1 u.1, cand.2 u⟩

lemma asyncCandWordsD_def {E₁ : CodeEnsemble X₁ G₁ N} {E₂ : CodeEnsemble X₂ G₂ N}
    {D : Finset (AsyncIdx L)} (CD : AsyncBookD E₁ E₂ D) (cand : AsyncCand E₁ E₂ D) :
    asyncCandWordsD CD cand = fun u ↦ CD u ⟨cand.1 u.1, cand.2 u⟩ := by
  funext u; rw [asyncCandWordsD]

theorem asyncCandWordsD_apply {E₁ : CodeEnsemble X₁ G₁ N} {E₂ : CodeEnsemble X₂ G₂ N}
    {D : Finset (AsyncIdx L)} (CD : AsyncBookD E₁ E₂ D) (cand : AsyncCand E₁ E₂ D) (u : D) :
    asyncCandWordsD CD cand u = CD u ⟨cand.1 u.1, cand.2 u⟩ := by
  rw [asyncCandWordsD_def]

/-- Admissible candidate set for `D_D` depending only on the restricted codebook `CD`. -/
def asyncConstraintSetD [Fintype G₁] [Fintype G₂]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L))
    (CD : AsyncBookD E₁ E₂ D) (y : Fin (N * L + T₂) → Y) :
    Finset (AsyncCand E₁ E₂ D) := by
  classical
  exact Finset.univ.filter fun cand ↦
    cand.1 ∈ P_D.op ∧
      (∀ (S : Finset (AsyncIdx L)) (hS : S ∈ D.ssubsets),
        ∀ gTildeU ∈ P_D.margin ∪ P_D.collision, (∀ u ∈ S, gTildeU u = cand.1 u) →
          asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gTildeU
            (fun u : S ↦ asyncCandWordsD CD cand ⟨u.1, (Finset.mem_ssubsets.mp hS).1 u.2⟩) y <
            asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
              (asyncCandWordsD CD cand) y) ∧
      (∀ gTildeU ∈ P_D.collision, (∀ u ∈ D, gTildeU u = cand.1 u) →
        asyncThresh W E₁ E₂ idle₁ idle₂ T₂ D prior gTildeU (asyncCandWordsD CD cand) y <
          asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWordsD CD cand) y)

lemma mem_asyncConstraintSetD_iff [Fintype G₁] [Fintype G₂]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L))
    (CD : AsyncBookD E₁ E₂ D) (y : Fin (N * L + T₂) → Y)
    (cand : AsyncCand E₁ E₂ D) :
    cand ∈ asyncConstraintSetD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y ↔
      cand.1 ∈ P_D.op ∧
        (∀ (S : Finset (AsyncIdx L)) (hS : S ⊂ D),
          ∀ gTildeU, (gTildeU ∈ P_D.margin ∨ gTildeU ∈ P_D.collision) →
            (∀ u ∈ S, gTildeU u = cand.1 u) →
            asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gTildeU
              (fun u : S ↦ asyncCandWordsD CD cand ⟨u.1, hS.1 u.2⟩) y <
              asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
                (asyncCandWordsD CD cand) y) ∧
        (∀ gTildeU ∈ P_D.collision, (∀ u ∈ D, gTildeU u = cand.1 u) →
          asyncThresh W E₁ E₂ idle₁ idle₂ T₂ D prior gTildeU (asyncCandWordsD CD cand) y <
            asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
              (asyncCandWordsD CD cand) y) := by
  classical
  rw [asyncConstraintSetD, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.mem_ssubsets, Finset.mem_union]

/-- Decision rule `D_D` factored through the `D`-restricted codebook `CD`. -/
def subDecoderDRuleD [Fintype G₁] [Fintype G₂]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L))
    (CD : AsyncBookD E₁ E₂ D) (y : Fin (N * L + T₂) → Y) :
    DecoderDecision (AsyncSubsetPair E₁ E₂ D) := by
  classical
  let S_I := asyncConstraintSetD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y
  exact if hS : S_I.Nonempty then
    .decoded (let c := finsetArgmax S_I hS fun cand ↦
      asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWordsD CD cand) y
      fun u : D ↦ ⟨c.1 u.1, c.2 u⟩)
  else .collision

lemma subDecoderDRuleD_def [Fintype G₁] [Fintype G₂]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L))
    (CD : AsyncBookD E₁ E₂ D) (y : Fin (N * L + T₂) → Y) :
    subDecoderDRuleD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y = by
      classical
      let S_I := asyncConstraintSetD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y
      exact if hS : S_I.Nonempty then
        .decoded (let c := finsetArgmax S_I hS fun cand ↦
          asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWordsD CD cand) y
          fun u : D ↦ ⟨c.1 u.1, c.2 u⟩)
      else .collision := by
  rw [subDecoderDRuleD]

theorem subDecoderDRule_eq_D [Fintype G₁] [Fintype G₂]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L))
    (C : AsyncCodebook E₁ E₂ L) (y : Fin (N * L + T₂) → Y) :
    subDecoderDRule W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C y =
      subDecoderDRuleD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior (fun u : D ↦ C u.1) y := by
  classical
  rw [subDecoderDRule_def, subDecoderDRuleD_def]
  have hcw : ∀ cand : AsyncCand E₁ E₂ D,
      asyncCandWords C cand = asyncCandWordsD (fun u : D ↦ C u.1) cand := fun cand ↦ by
    funext u; rw [asyncCandWords_apply, asyncCandWordsD_apply]
  have hset : asyncConstraintSet W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C y =
      asyncConstraintSetD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior (fun u : D ↦ C u.1) y := by
    ext cand
    simp only [mem_asyncConstraintSet_iff, mem_asyncConstraintSetD_iff, hcw]
  dsimp only
  split_ifs with hA hB hB
  · congr 1
    have harg : ∀ (S₁ S₂ : Finset (AsyncCand E₁ E₂ D)) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
        (f₁ f₂ : AsyncCand E₁ E₂ D → ℝ), S₁ = S₂ → f₁ = f₂ →
        finsetArgmax S₁ h₁ f₁ = finsetArgmax S₂ h₂ f₂ := by
      rintro S _ h₁ h₂ f _ rfl rfl; rfl
    let f₁ : AsyncCand E₁ E₂ D → ℝ := fun cand ↦
      asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWords C cand) y
    let f₂ : AsyncCand E₁ E₂ D → ℝ := fun cand ↦
      asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
        (asyncCandWordsD (fun u : D ↦ C u.1) cand) y
    have heq := harg _ _ hA hB f₁ f₂ hset (funext fun cand ↦ by dsimp only [f₁, f₂]; rw [hcw cand])
    rw [heq]
  · exact False.elim (hB (hset ▸ hA))
  · exact False.elim (hA (hset ▸ hB))
  · rfl

/-- Marginalize inactive random codebooks outside `D` out of `E[P_{eD}(g_U)]`. -/
theorem pmfExpect_subDecoderDCondErr_eq
    [Finite X₁] [Finite X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L))
    (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u))) :
    pmfExpect (asyncCodebookPMF E₁ E₂ L)
        (fun C ↦ subDecoderDCondErr W E₁ E₂ idle₁ idle₂ T₂ D P_D C
          (subDecoderDRule W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C) gU wU) =
      pmfExpect (PMF.pi fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF) fun CD ↦
        ∑ y : Fin (N * L + T₂) → Y, by
          classical
          exact if regionErrorEvent P_D gU (asyncRestrictPair D gU wU)
              (subDecoderDRuleD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y) then
            (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
              (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
          else 0 := by
  classical
  let _ : Fintype X₁ := Fintype.ofFinite X₁
  let _ : Fintype X₂ := Fintype.ofFinite X₂
  rw [pmfExpect_eq_sum, pmfExpect_eq_sum, asyncCodebookPMF_def]
  have hrew : (∑ C : AsyncCodebook E₁ E₂ L,
      (PMF.pi (fun u ↦ (asyncEns E₁ E₂ u).userCodebookPMF) C).toReal *
        subDecoderDCondErr W E₁ E₂ idle₁ idle₂ T₂ D P_D C
          (subDecoderDRule W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C) gU wU) =
      ∑ C : AsyncCodebook E₁ E₂ L,
        (PMF.pi (fun u ↦ (asyncEns E₁ E₂ u).userCodebookPMF) C).toReal *
          (∑ y : Fin (N * L + T₂) → Y,
            if regionErrorEvent P_D gU (asyncRestrictPair D gU wU)
                (subDecoderDRuleD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior (fun u : D ↦ C u.1) y)
            then (asyncBlockChannel W idle₁ idle₂ T₂
              (combineSubsetWords (fun u : D ↦ C u.1 ⟨gU u.1, wU u.1⟩)
                (fun u : (Dᶜ : Finset (AsyncIdx L)) ↦ C u.1 ⟨gU u.1, wU u.1⟩)) y).toReal
            else 0) := by
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [subDecoderDCondErr_def, regionCondErr_def]
    simp_rw [subDecoderDRule_eq_D]
    rw [combineSubsetWords_restrict_self D (fun u ↦ C u ⟨gU u, wU u⟩)]
  let φ : AsyncBookD E₁ E₂ D →
      (∀ u : (Dᶜ : Finset (AsyncIdx L)), UserCodebook (asyncEns E₁ E₂ u.1)) → ℝ :=
    fun CD CDc ↦ ∑ y : Fin (N * L + T₂) → Y,
      if regionErrorEvent P_D gU (asyncRestrictPair D gU wU)
          (subDecoderDRuleD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y) then
        (asyncBlockChannel W idle₁ idle₂ T₂
          (combineSubsetWords (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩)
            (fun u : (Dᶜ : Finset (AsyncIdx L)) ↦ CDc u ⟨gU u.1, wU u.1⟩)) y).toReal
      else 0
  rw [hrew, sum_pi_toReal_disjoint_sets (fun u ↦ (asyncEns E₁ E₂ u).userCodebookPMF)
    disjoint_compl_right φ]
  refine Finset.sum_congr rfl fun CD _ ↦ ?_
  dsimp only [φ]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases herr : regionErrorEvent P_D gU (asyncRestrictPair D gU wU)
      (subDecoderDRuleD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y)
  · simp only [herr, ↓reduceIte]
    have hout := pmfExpect_asyncBlockChannel_outside W E₁ E₂ idle₁ idle₂ T₂ D gU wU
      (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y
    rw [pmfExpect_eq_sum] at hout
    exact hout
  · simp [herr]

/-- Grouped RCU incorrect-decoding sum for subset `S ⊆ D`. -/
def incSum [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) {D : Finset (AsyncIdx L)}
    (S : Finset (AsyncIdx L)) (hSD : S ⊆ D)
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L) : ℝ := by
  classical
  exact ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
    (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
      (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
      min 1 (∑ gTildeU ∈ P_D.op.filter (fun gTildeU ↦ ∀ u ∈ S, gTildeU u = gU u),
        (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S, (asyncEns E₁ E₂ u).rate (gTildeU u)) *
          rcuAsyncProb W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU xD y)

lemma incSum_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) {D : Finset (AsyncIdx L)}
    (S : Finset (AsyncIdx L)) (hSD : S ⊆ D)
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L) :
    incSum W E₁ E₂ idle₁ idle₂ T₂ S hSD P_D prior gU = by
      classical
      exact ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
        (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
          (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
          min 1 (∑ gTildeU ∈ P_D.op.filter (fun gTildeU ↦ ∀ u ∈ S, gTildeU u = gU u),
            (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S, (asyncEns E₁ E₂ u).rate (gTildeU u)) *
              rcuAsyncProb W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU xD y) := by
  rw [incSum]

/-- Shorthand collision probability integral for subset `S ⊆ D`. -/
def collSum [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) {D : Finset (AsyncIdx L)}
    (S : Finset (AsyncIdx L)) (hSD : S ⊆ D)
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU gTildeU : AsyncCodeVec G₁ G₂ L) : ℝ := by
  classical
  exact ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
    (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
      (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
      if asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y ≤
          asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gTildeU
            (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) y
      then 1 else 0

lemma collSum_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) {D : Finset (AsyncIdx L)}
    (S : Finset (AsyncIdx L)) (hSD : S ⊆ D)
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU gTildeU : AsyncCodeVec G₁ G₂ L) :
    collSum W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU = by
      classical
      exact ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
        (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
          (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
          if asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y ≤
              asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gTildeU
                (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) y
          then 1 else 0 := by
  rw [collSum]

/-- Shorthand miss-detection probability integral for subset `S ⊆ D`. -/
def missSum [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) {D : Finset (AsyncIdx L)}
    (S : Finset (AsyncIdx L)) (hSD : S ⊆ D)
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gOp gU : AsyncCodeVec G₁ G₂ L) : ℝ := by
  classical
  exact ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
    (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gOp u.1)) xD).toReal *
      (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gU
        (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) y).toReal *
      if asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gU
          (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) y <
          asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gOp xD y
      then 1 else 0

lemma missSum_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) {D : Finset (AsyncIdx L)}
    (S : Finset (AsyncIdx L)) (hSD : S ⊆ D)
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gOp gU : AsyncCodeVec G₁ G₂ L) :
    missSum W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gOp gU = by
      classical
      exact ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
        (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gOp u.1)) xD).toReal *
          (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gU
            (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) y).toReal *
          if asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gU
              (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) y <
              asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gOp xD y
          then 1 else 0 := by
  rw [missSum]

/-- Union bound on indicator weight for an existential predicate over a finite set. -/
theorem async_ite_exists_mem_le_sum {β : Type*} (s : Finset β) (Q : β → Prop)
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

/-- Subset of `D` on which candidate `cand` matches the transmitted `(g_U, w_U)` pair. -/
def candAgreeSet {E₁ : CodeEnsemble X₁ G₁ N} {E₂ : CodeEnsemble X₂ G₂ N}
    (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    {D : Finset (AsyncIdx L)} (cand : AsyncCand E₁ E₂ D) : Finset (AsyncIdx L) := by
  classical
  exact (Finset.univ.filter fun u : D ↦
    (⟨cand.1 u.1, cand.2 u⟩ : MsgCode (asyncEns E₁ E₂ u.1)) = ⟨gU u.1, wU u.1⟩).map
    ⟨Subtype.val, Subtype.val_injective⟩

theorem candAgreeSet_subset {E₁ : CodeEnsemble X₁ G₁ N} {E₂ : CodeEnsemble X₂ G₂ N}
    (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    {D : Finset (AsyncIdx L)} (cand : AsyncCand E₁ E₂ D) :
    candAgreeSet gU wU cand ⊆ D := by
  classical
  intro u hu
  rw [candAgreeSet, Finset.mem_map] at hu
  obtain ⟨v, _, hv⟩ := hu
  subst hv; exact v.2

theorem mem_candAgreeSet_iff {E₁ : CodeEnsemble X₁ G₁ N} {E₂ : CodeEnsemble X₂ G₂ N}
    (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    {D : Finset (AsyncIdx L)} (cand : AsyncCand E₁ E₂ D) (u : AsyncIdx L) :
    u ∈ candAgreeSet gU wU cand ↔ ∃ hu : u ∈ D,
      (⟨cand.1 u, cand.2 ⟨u, hu⟩⟩ : MsgCode (asyncEns E₁ E₂ u)) = ⟨gU u, wU u⟩ := by
  classical
  rw [candAgreeSet, Finset.mem_map]
  constructor
  · rintro ⟨⟨v, hvD⟩, hv, rfl⟩
    exact ⟨hvD, (Finset.mem_filter.mp hv).2⟩
  · rintro ⟨hu, heq⟩
    exact ⟨⟨u, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, rfl⟩

theorem candAgreeSet_eq_self_iff {E₁ : CodeEnsemble X₁ G₁ N} {E₂ : CodeEnsemble X₂ G₂ N}
    (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    {D : Finset (AsyncIdx L)} (cand : AsyncCand E₁ E₂ D) :
    candAgreeSet gU wU cand = D ↔
      (fun u : D ↦ (⟨cand.1 u.1, cand.2 u⟩ : MsgCode (asyncEns E₁ E₂ u.1))) =
        asyncRestrictPair D gU wU := by
  rw [Finset.Subset.antisymm_iff]
  refine ⟨fun ⟨_, hsub⟩ ↦ funext fun u ↦ ?_, fun heq ↦ ⟨candAgreeSet_subset gU wU cand, ?_⟩⟩
  · obtain ⟨hu, h⟩ := (mem_candAgreeSet_iff gU wU cand u.1).mp (hsub u.2)
    rw [asyncRestrictPair_apply]; exact h
  · intro u hu
    exact (mem_candAgreeSet_iff gU wU cand u).mpr
      ⟨hu, by simpa [asyncRestrictPair_apply] using congrFun heq ⟨u, hu⟩⟩

theorem fst_eq_of_mem_candAgreeSet {E₁ : CodeEnsemble X₁ G₁ N} {E₂ : CodeEnsemble X₂ G₂ N}
    {gU : AsyncCodeVec G₁ G₂ L}
    {wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u))}
    {D : Finset (AsyncIdx L)} {cand : AsyncCand E₁ E₂ D} {u : AsyncIdx L}
    (hu : u ∈ candAgreeSet gU wU cand) : cand.1 u = gU u := by
  obtain ⟨_, h⟩ := (mem_candAgreeSet_iff gU wU cand u).mp hu
  exact congrArg Sigma.fst h

theorem candWordsD_eq_of_mem_candAgreeSet
    {E₁ : CodeEnsemble X₁ G₁ N} {E₂ : CodeEnsemble X₂ G₂ N}
    {gU : AsyncCodeVec G₁ G₂ L}
    {wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u))}
    {D : Finset (AsyncIdx L)} (CD : AsyncBookD E₁ E₂ D) {cand : AsyncCand E₁ E₂ D}
    {u : AsyncIdx L} (hu : u ∈ candAgreeSet gU wU cand) :
    asyncCandWordsD CD cand ⟨u, candAgreeSet_subset gU wU cand hu⟩ =
      CD ⟨u, candAgreeSet_subset gU wU cand hu⟩ ⟨gU u, wU u⟩ := by
  obtain ⟨_, h⟩ := (mem_candAgreeSet_iff gU wU cand u).mp hu
  simp only [asyncCandWordsD_apply, h]

/-- Counting bound over candidates matching `(g_U, w_U)` on `S`: for each coding vector `g'`
matching `g_U` on `S`, at most `2^{N ∑_{u ∈ D \ S} r_u(g')}` message vectors lie in the fiber.
-/
theorem sum_agreeCand_le [Fintype G₁] [Fintype G₂] [DecidableEq G₁] [DecidableEq G₂]
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    {D : Finset (AsyncIdx L)} (S : Finset (AsyncIdx L)) (_hSD : S ⊆ D)
    (gSet : Finset (AsyncCodeVec G₁ G₂ L))
    (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    (f : AsyncCodeVec G₁ G₂ L → ℝ)
    (hf : ∀ g' ∈ gSet, (∀ u ∈ S, g' u = gU u) → 0 ≤ f g') :
    (∑ cand ∈ Finset.univ.filter (fun cand : AsyncCand E₁ E₂ D ↦
        cand.1 ∈ gSet ∧ candAgreeSet gU wU cand = S), f cand.1) ≤
      ∑ g' ∈ gSet.filter (fun g' ↦ ∀ u ∈ S, g' u = gU u),
        (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S, (asyncEns E₁ E₂ u).rate (g' u)) * f g' := by
  classical
  have hrew : (∑ cand ∈ Finset.univ.filter (fun cand : AsyncCand E₁ E₂ D ↦
        cand.1 ∈ gSet ∧ candAgreeSet gU wU cand = S), f cand.1) =
      ∑ g' ∈ gSet.filter (fun g' ↦ ∀ u ∈ S, g' u = gU u),
        ((Finset.univ.filter fun m :
            ∀ u : D, Fin ((asyncEns E₁ E₂ u.1).msgCount (g' u.1)) ↦
            candAgreeSet gU wU ⟨g', m⟩ = S).card : ℝ) * f g' := by
    rw [Finset.sum_filter, Fintype.sum_sigma,
      ← Finset.sum_subset (Finset.subset_univ (gSet.filter fun g' ↦ ∀ u ∈ S, g' u = gU u))]
    · refine Finset.sum_congr rfl fun g' hg' ↦ ?_
      have hg'mem := Finset.mem_filter.mp hg'
      simp only [hg'mem.1, true_and, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
    · intro g' _ hg'
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      split_ifs with h
      · exact False.elim (hg' (Finset.mem_filter.mpr ⟨h.1, fun u hu ↦ by
          have hu' : u ∈ candAgreeSet gU wU ⟨g', m⟩ := h.2 ▸ hu
          exact fst_eq_of_mem_candAgreeSet hu'⟩))
      · rfl
  rw [hrew]
  refine Finset.sum_le_sum fun g' hg' ↦ ?_
  have hg'mem := Finset.mem_filter.mp hg'
  refine mul_le_mul_of_nonneg_right ?_ (hf g' hg'mem.1 hg'mem.2)
  let Fiber := {m : ∀ u : D, Fin ((asyncEns E₁ E₂ u.1).msgCount (g' u.1)) //
    candAgreeSet gU wU ⟨g', m⟩ = S}
  let res : Fiber → ∀ u : (D \ S : Finset (AsyncIdx L)),
      Fin ((asyncEns E₁ E₂ u.1).msgCount (g' u.1)) :=
    fun m u ↦ m.1 ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩
  have hinj : Function.Injective res := by
    intro m₁ m₂ heq
    refine Subtype.ext (funext fun ⟨u, huD⟩ ↦ ?_)
    by_cases huS : u ∈ S
    · have h1 := (mem_candAgreeSet_iff gU wU ⟨g', m₁.1⟩ u).mp (by rw [m₁.2]; exact huS)
      have h2 := (mem_candAgreeSet_iff gU wU ⟨g', m₂.1⟩ u).mp (by rw [m₂.2]; exact huS)
      exact eq_of_heq (Sigma.ext_iff.mp (h1.2.trans h2.2.symm)).2
    · exact congrFun heq ⟨u, Finset.mem_sdiff.mpr ⟨huD, huS⟩⟩
  have hcard : (Finset.univ.filter fun m :
      ∀ u : D, Fin ((asyncEns E₁ E₂ u.1).msgCount (g' u.1)) ↦
      candAgreeSet gU wU ⟨g', m⟩ = S).card ≤
      ∏ u ∈ D \ S, (asyncEns E₁ E₂ u).msgCount (g' u) := by
    calc
      (Finset.univ.filter fun m :
          ∀ u : D, Fin ((asyncEns E₁ E₂ u.1).msgCount (g' u.1)) ↦
          candAgreeSet gU wU ⟨g', m⟩ = S).card
        = Fintype.card Fiber := (Fintype.card_subtype _).symm
      _ ≤ Fintype.card (∀ u : (D \ S : Finset (AsyncIdx L)),
          Fin ((asyncEns E₁ E₂ u.1).msgCount (g' u.1))) := Fintype.card_le_of_injective res hinj
      _ = ∏ u ∈ D \ S, (asyncEns E₁ E₂ u).msgCount (g' u) := by
          rw [Fintype.card_pi]
          simp only [Fintype.card_fin]
          rw [Finset.prod_coe_sort (D \ S) (fun u ↦ (asyncEns E₁ E₂ u).msgCount (g' u))]
  calc
    ((Finset.univ.filter fun m :
        ∀ u : D, Fin ((asyncEns E₁ E₂ u.1).msgCount (g' u.1)) ↦
        candAgreeSet gU wU ⟨g', m⟩ = S).card : ℝ)
      ≤ ((∏ u ∈ D \ S, (asyncEns E₁ E₂ u).msgCount (g' u) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hcard
    _ = ∏ u ∈ D \ S, ((asyncEns E₁ E₂ u).msgCount (g' u) : ℝ) := by push_cast; rfl
    _ ≤ ∏ u ∈ D \ S, (2 : ℝ) ^ ((N : ℝ) * (asyncEns E₁ E₂ u).rate (g' u)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
            fun u _ ↦ (asyncEns E₁ E₂ u).msgCount_le_two_rpow (g' u)
    _ = (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S, (asyncEns E₁ E₂ u).rate (g' u)) := by
          rw [← Real.rpow_sum_of_pos zero_lt_two, Finset.mul_sum]

/-- Flattened `(slot, message-code)` index type for restricted multi-codebooks on `D`. -/
abbrev SlotIdx (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (D : Finset (AsyncIdx L)) : Type _ :=
  Σ u : D, MsgCode (asyncEns E₁ E₂ u.1)

/-- Equivalence flattening `AsyncBookD E₁ E₂ D` to a dependent family indexed by `SlotIdx`. -/
def bookDEquiv (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (D : Finset (AsyncIdx L)) :
    AsyncBookD E₁ E₂ D ≃ ∀ p : SlotIdx E₁ E₂ D, AsyncWord X₁ X₂ N L p.1.1 :=
  { toFun := fun CD p ↦ CD p.1 p.2
    invFun := fun ω u m ↦ ω ⟨u, m⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

@[simp] theorem bookDEquiv_apply (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (D : Finset (AsyncIdx L)) (CD : AsyncBookD E₁ E₂ D) (p : SlotIdx E₁ E₂ D) :
    bookDEquiv E₁ E₂ D CD p = CD p.1 p.2 := by
  rw [bookDEquiv]; rfl

@[simp] theorem bookDEquiv_symm_apply (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (D : Finset (AsyncIdx L)) (ω : ∀ p : SlotIdx E₁ E₂ D, AsyncWord X₁ X₂ N L p.1.1)
    (u : D) (m : MsgCode (asyncEns E₁ E₂ u.1)) :
    (bookDEquiv E₁ E₂ D).symm ω u m = ω ⟨u, m⟩ := by
  rw [bookDEquiv]; rfl

lemma toReal_pi_bookDEquiv [Finite X₁] [Finite X₂] [Fintype G₁] [Fintype G₂]
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (D : Finset (AsyncIdx L))
    (ω : ∀ p : SlotIdx E₁ E₂ D, AsyncWord X₁ X₂ N L p.1.1) :
    (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF)
        ((bookDEquiv E₁ E₂ D).symm ω)).toReal =
      (PMF.pi (fun p : SlotIdx E₁ E₂ D ↦ (asyncEns E₁ E₂ p.1.1).wordPMF p.2.1) ω).toReal := by
  let _ : Fintype X₁ := Fintype.ofFinite X₁
  let _ : Fintype X₂ := Fintype.ofFinite X₂
  rw [toReal_pi_apply, toReal_pi_apply]
  simp_rw [CodeEnsemble.userCodebookPMF_def, toReal_pi_apply]
  exact (Fintype.prod_sigma (fun p : SlotIdx E₁ E₂ D ↦
    ((asyncEns E₁ E₂ p.1.1).wordPMF p.2.1 (ω p)).toReal)).symm

lemma sum_bookD_trueWords [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂]
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (D : Finset (AsyncIdx L))
    (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    (F : (∀ u : D, AsyncWord X₁ X₂ N L u.1) → ℝ) :
    pmfExpect (PMF.pi fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF)
        (fun CD ↦ F (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩)) =
      ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1,
        (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal * F xD := by
  classical
  rw [pmfExpect_eq_sum]
  let Strue : Finset (SlotIdx E₁ E₂ D) := Finset.univ.image fun u : D ↦ ⟨u, ⟨gU u.1, wU u.1⟩⟩
  let eS : (∀ u : D, AsyncWord X₁ X₂ N L u.1) ≃ (∀ p : Strue, AsyncWord X₁ X₂ N L p.1.1.1) :=
    { toFun := fun xD p ↦ xD p.1.1
      invFun := fun ωS u ↦ ωS ⟨⟨u, ⟨gU u.1, wU u.1⟩⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by
        funext ⟨_, hp⟩
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hp; cases hv; rfl }
  let q : ∀ p : SlotIdx E₁ E₂ D, PMF (AsyncWord X₁ X₂ N L p.1.1) :=
    fun p ↦ (asyncEns E₁ E₂ p.1.1).wordPMF p.2.1
  have h1 : (∑ CD : AsyncBookD E₁ E₂ D,
      (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF) CD).toReal *
        F (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩)) =
      ∑ ω : ∀ p : SlotIdx E₁ E₂ D, AsyncWord X₁ X₂ N L p.1.1,
        (PMF.pi q ω).toReal * (F ∘ eS.symm) (fun p : Strue ↦ ω p.1) := by
    rw [← Equiv.sum_comp (bookDEquiv E₁ E₂ D).symm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [toReal_pi_bookDEquiv]; rfl
  rw [h1, sum_pi_toReal_restrict q Strue (F ∘ eS.symm), ← Equiv.sum_comp eS]
  refine Finset.sum_congr rfl fun xD _ ↦ ?_
  have hpi : (PMF.pi (fun p : Strue ↦ q p.1) (eS xD)).toReal =
      (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal := by
    rw [toReal_pi_apply, toReal_pi_apply]
    let eIdx : D ≃ Strue :=
      { toFun := fun u ↦ ⟨⟨u, ⟨gU u.1, wU u.1⟩⟩, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
        invFun := fun p ↦ p.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, hp⟩ ↦ by
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hp; cases hv; rfl }
    rw [← Equiv.prod_comp eIdx]; rfl
  rw [hpi]; rfl

/-- Incorrect-decoding event where some `cand ∈ P_D.op` agreeing with `(g_U, w_U)` on `S`
achieves at least the true weighted subset likelihood. -/
def incCondSub
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) {D : Finset (AsyncIdx L)}
    (S : Finset (AsyncIdx L)) (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    (CD : AsyncBookD E₁ E₂ D) (y : Fin (N * L + T₂) → Y) : Prop :=
  ∃ cand : AsyncCand E₁ E₂ D, cand.1 ∈ P_D.op ∧ candAgreeSet gU wU cand = S ∧
    asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y ≤
      asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWordsD CD cand) y

theorem incCondSub_iff
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) {D : Finset (AsyncIdx L)}
    (S : Finset (AsyncIdx L)) (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    (CD : AsyncBookD E₁ E₂ D) (y : Fin (N * L + T₂) → Y) :
    incCondSub W E₁ E₂ idle₁ idle₂ T₂ S P_D prior gU wU CD y ↔
      ∃ cand : AsyncCand E₁ E₂ D, cand.1 ∈ P_D.op ∧ candAgreeSet gU wU cand = S ∧
        asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU
            (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y ≤
          asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWordsD CD cand) y := by
  rw [incCondSub]

/-- Ensemble RCU bound for Case `S` incorrect decoding (`incCondSub`). -/
theorem expect_incSub_le
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) {D : Finset (AsyncIdx L)}
    (S : Finset (AsyncIdx L)) (hSD : S ⊆ D)
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u))) :
    pmfExpect (PMF.pi fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF) (fun CD ↦
        ∑ y : Fin (N * L + T₂) → Y, by
          classical
          exact if incCondSub W E₁ E₂ idle₁ idle₂ T₂ S P_D prior gU wU CD y then
            (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
              (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
          else 0) ≤
      incSum W E₁ E₂ idle₁ idle₂ T₂ S hSD P_D prior gU := by
  classical
  let _ : DecidableEq G₁ := Classical.decEq G₁
  let _ : DecidableEq G₂ := Classical.decEq G₂
  rw [pmfExpect_eq_sum, incSum]
  let Strue : Finset (SlotIdx E₁ E₂ D) := Finset.univ.image fun u : D ↦ ⟨u, ⟨gU u.1, wU u.1⟩⟩
  let Ttrue : Finset (SlotIdx E₁ E₂ D) := Finset.univ \ Strue
  have hDisj : Disjoint Strue Ttrue := disjoint_sdiff_self_right
  let eS : (∀ u : D, AsyncWord X₁ X₂ N L u.1) ≃ (∀ p : Strue, AsyncWord X₁ X₂ N L p.1.1.1) :=
    { toFun := fun xD p ↦ xD p.1.1
      invFun := fun ωS u ↦ ωS ⟨⟨u, ⟨gU u.1, wU u.1⟩⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by
        funext ⟨_, hp⟩
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hp; cases hv; rfl }
  let q : ∀ p : SlotIdx E₁ E₂ D, PMF (AsyncWord X₁ X₂ N L p.1.1) :=
    fun p ↦ (asyncEns E₁ E₂ p.1.1).wordPMF p.2.1
  let validCands : Finset (AsyncCand E₁ E₂ D) :=
    Finset.univ.filter fun cand ↦ cand.1 ∈ P_D.op ∧ candAgreeSet gU wU cand = S
  let slotDS (cand : AsyncCand E₁ E₂ D) (u : (D \ S : Finset (AsyncIdx L))) : SlotIdx E₁ E₂ D :=
    ⟨⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩,
      ⟨cand.1 u.1, cand.2 ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩⟩⟩
  have hslot_mem : ∀ cand ∈ validCands, ∀ u : (D \ S : Finset (AsyncIdx L)),
      slotDS cand u ∈ Ttrue := by
    intro cand hc u
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
    have hvu : v = ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩ :=
      Subtype.ext (congrArg (fun p : SlotIdx E₁ E₂ D ↦ p.1.1) hv)
    rw [hvu] at hv
    have hmsg : (⟨cand.1 u.1, cand.2 ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩⟩ :
        MsgCode (asyncEns E₁ E₂ u.1)) = ⟨gU u.1, wU u.1⟩ :=
      eq_of_heq (Sigma.ext_iff.mp hv.symm).2
    have hu_agree : u.1 ∈ candAgreeSet gU wU cand :=
      (mem_candAgreeSet_iff gU wU cand u.1).mpr ⟨(Finset.mem_sdiff.mp u.2).1, hmsg⟩
    rw [(Finset.mem_filter.mp hc).2.2] at hu_agree
    exact (Finset.mem_sdiff.mp u.2).2 hu_agree
  let candWordsSplit (cand : AsyncCand E₁ E₂ D) (hc : cand ∈ validCands)
      (xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1)
      (ωT : ∀ p : Ttrue, AsyncWord X₁ X₂ N L p.1.1.1) :
      ∀ u : D, AsyncWord X₁ X₂ N L u.1 :=
    combineSubsetSplit hSD (fun u : S ↦ xD ⟨u.1, hSD u.2⟩)
      (fun u : (D \ S : Finset (AsyncIdx L)) ↦ ωT ⟨slotDS cand u, hslot_mem cand hc u⟩)
  have hcw : ∀ (ω : ∀ p : SlotIdx E₁ E₂ D, AsyncWord X₁ X₂ N L p.1.1)
      (cand : AsyncCand E₁ E₂ D) (hc : cand ∈ validCands),
      asyncCandWordsD ((bookDEquiv E₁ E₂ D).symm ω) cand =
        candWordsSplit cand hc (eS.symm (fun p : Strue ↦ ω p.1)) (fun p : Ttrue ↦ ω p.1) := by
    intro ω cand hc
    funext ⟨u, huD⟩
    by_cases huS : u ∈ S
    · have hu_agree : u ∈ candAgreeSet gU wU cand := (Finset.mem_filter.mp hc).2.2 ▸ huS
      rw [candWordsD_eq_of_mem_candAgreeSet _ hu_agree]
      simp [candWordsSplit, huS, eS, bookDEquiv]
    · simp [candWordsSplit, huS, asyncCandWordsD, bookDEquiv, slotDS]
  let φ : (∀ p : Strue, AsyncWord X₁ X₂ N L p.1.1.1) →
      (∀ p : Ttrue, AsyncWord X₁ X₂ N L p.1.1.1) → ℝ := fun ωS ωT ↦
    ∑ y : Fin (N * L + T₂) → Y,
      if ∃ cand : AsyncCand E₁ E₂ D, ∃ hc : cand ∈ validCands,
          asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU (eS.symm ωS) y ≤
            asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
              (candWordsSplit cand hc (eS.symm ωS) ωT) y
      then (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU (eS.symm ωS) y).toReal else 0
  have hrew0 : (∑ CD : AsyncBookD E₁ E₂ D,
      (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF) CD).toReal *
        ∑ y : Fin (N * L + T₂) → Y,
          if incCondSub W E₁ E₂ idle₁ idle₂ T₂ S P_D prior gU wU CD y then
            (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
              (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
          else 0) =
      ∑ ω : ∀ p : SlotIdx E₁ E₂ D, AsyncWord X₁ X₂ N L p.1.1,
        (PMF.pi q ω).toReal * φ (fun p : Strue ↦ ω p.1) (fun p : Ttrue ↦ ω p.1) := by
    rw [← Equiv.sum_comp (bookDEquiv E₁ E₂ D).symm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [toReal_pi_bookDEquiv]; congr 1
    have hxD : (fun u : D ↦ (bookDEquiv E₁ E₂ D).symm ω u ⟨gU u.1, wU u.1⟩) =
        eS.symm (fun p : Strue ↦ ω p.1) := rfl
    rw [hxD]; dsimp only [φ]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have heqv : incCondSub W E₁ E₂ idle₁ idle₂ T₂ S P_D prior gU wU
          ((bookDEquiv E₁ E₂ D).symm ω) y ↔
        ∃ cand : AsyncCand E₁ E₂ D, ∃ hc : cand ∈ validCands,
          asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU (eS.symm fun p : Strue ↦ ω p.1) y ≤
            asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
              (candWordsSplit cand hc (eS.symm fun p : Strue ↦ ω p.1)
                (fun p : Ttrue ↦ ω p.1)) y := by
      constructor
      · rintro ⟨cand, hop, hagr, hle⟩
        have hc : cand ∈ validCands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hop, hagr⟩
        refine ⟨cand, hc, ?_⟩
        rw [← hcw ω cand hc]; exact hle
      · rintro ⟨cand, hc, hle⟩
        have hcm := Finset.mem_filter.mp hc
        refine ⟨cand, hcm.2.1, hcm.2.2, ?_⟩
        rw [hcw ω cand hc]; exact hle
    rw [if_congr heqv rfl rfl]
  rw [hrew0, sum_pi_toReal_disjoint_sets q hDisj φ, ← Equiv.sum_comp eS]
  refine Finset.sum_le_sum fun xD _ ↦ ?_
  have hpS : (PMF.pi (fun p : Strue ↦ q p.1) (eS xD)).toReal =
      (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal := by
    rw [toReal_pi_apply, toReal_pi_apply]
    let eIdx : D ≃ Strue :=
      { toFun := fun u ↦ ⟨⟨u, ⟨gU u.1, wU u.1⟩⟩, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
        invFun := fun p ↦ p.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, hp⟩ ↦ by
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hp; cases hv; rfl }
    rw [← Equiv.prod_comp eIdx]; rfl
  simp_rw [hpS, mul_assoc, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  dsimp only [φ]
  simp_rw [eS.symm_apply_apply]
  conv_lhs => arg 2; ext ωT; rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  let Q : AsyncCand E₁ E₂ D → (∀ p : Ttrue, AsyncWord X₁ X₂ N L p.1.1.1) → Prop :=
    fun cand ωT ↦ if hc : cand ∈ validCands then
      asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y ≤
        asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
          (candWordsSplit cand hc xD ωT) y
    else False
  have hswap : (∑ ωT : ∀ p : Ttrue, AsyncWord X₁ X₂ N L p.1.1.1,
      (PMF.pi (fun p : Ttrue ↦ q p.1) ωT).toReal *
        if ∃ cand : AsyncCand E₁ E₂ D, ∃ hc : cand ∈ validCands,
            asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y ≤
              asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
                (candWordsSplit cand hc xD ωT) y
        then (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal else 0) =
      (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
        ∑ ωT : ∀ p : Ttrue, AsyncWord X₁ X₂ N L p.1.1.1,
          if ∃ cand ∈ validCands, Q cand ωT then
            (PMF.pi (fun p : Ttrue ↦ q p.1) ωT).toReal
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ωT _ ↦ ?_
    have heqv : (∃ cand : AsyncCand E₁ E₂ D, ∃ hc : cand ∈ validCands,
          asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y ≤
            asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
              (candWordsSplit cand hc xD ωT) y) ↔
        ∃ cand ∈ validCands, Q cand ωT := by
      refine exists_congr fun cand ↦ ?_
      constructor
      · rintro ⟨hc, hle⟩; exact ⟨hc, by simpa [Q, hc] using hle⟩
      · rintro ⟨hc, hle⟩; exact ⟨hc, by simpa [Q, hc] using hle⟩
    rw [if_congr heqv rfl rfl]
    split_ifs <;> ring
  rw [hswap]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  calc
    (∑ ωT : ∀ p : Ttrue, AsyncWord X₁ X₂ N L p.1.1.1,
        if ∃ cand ∈ validCands, Q cand ωT then (PMF.pi (fun p : Ttrue ↦ q p.1) ωT).toReal else 0)
      ≤ min 1 (∑ cand ∈ validCands, ∑ ωT : ∀ p : Ttrue, AsyncWord X₁ X₂ N L p.1.1.1,
          if Q cand ωT then (PMF.pi (fun p : Ttrue ↦ q p.1) ωT).toReal else 0) :=
        pmf_prob_exists_mem_le_min_one_sum _ validCands Q
    _ ≤ min 1 (∑ gTildeU ∈ P_D.op.filter (fun gTildeU ↦ ∀ u ∈ S, gTildeU u = gU u),
          (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S, (asyncEns E₁ E₂ u).rate (gTildeU u)) *
            rcuAsyncProb W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU xD y) := by
        refine min_le_min_left 1 ?_
        have hsingle : ∀ cand ∈ validCands,
            (∑ ωT : ∀ p : Ttrue, AsyncWord X₁ X₂ N L p.1.1.1,
              if Q cand ωT then (PMF.pi (fun p : Ttrue ↦ q p.1) ωT).toReal else 0) =
              rcuAsyncProb W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU cand.1 xD y := by
          intro cand hc
          let toT : (D \ S : Finset (AsyncIdx L)) → Ttrue :=
            fun u ↦ ⟨slotDS cand u, hslot_mem cand hc u⟩
          let Img : Finset Ttrue := Finset.univ.image toT
          let eImg : (∀ u : (D \ S : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1) ≃
              (∀ p : Img, AsyncWord X₁ X₂ N L p.1.1.1.1) :=
            { toFun := fun xDS p ↦ xDS ⟨p.1.1.1.1, by
                obtain ⟨u, _, hu⟩ := Finset.mem_image.mp p.2; rw [← hu]; exact u.2⟩
              invFun := fun ωI u ↦ ωI ⟨toT u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun ωI ↦ by
                funext ⟨p, hp⟩; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp; rfl }
          have hrewQ : (∑ ωT : ∀ p : Ttrue, AsyncWord X₁ X₂ N L p.1.1.1,
              if Q cand ωT then (PMF.pi (fun p : Ttrue ↦ q p.1) ωT).toReal else 0) =
              ∑ ωT : ∀ p : Ttrue, AsyncWord X₁ X₂ N L p.1.1.1,
                (PMF.pi (fun p : Ttrue ↦ q p.1) ωT).toReal *
                  (if asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y ≤
                      asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
                        (combineSubsetSplit hSD (fun u : S ↦ xD ⟨u.1, hSD u.2⟩)
                          (eImg.symm fun p : Img ↦ ωT p.1)) y
                  then 1 else 0) := by
            refine Finset.sum_congr rfl fun ωT _ ↦ ?_
            simp only [Q, hc, ↓reduceDIte, candWordsSplit]
            have he : (fun u : (D \ S : Finset (AsyncIdx L)) ↦
                ωT ⟨slotDS cand u, hslot_mem cand hc u⟩) = eImg.symm fun p : Img ↦ ωT p.1 := rfl
            rw [he]; split_ifs <;> ring
          rw [hrewQ, sum_pi_toReal_restrict (fun p : Ttrue ↦ q p.1) Img
            (fun ωI ↦ if asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y ≤
                asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
                  (combineSubsetSplit hSD (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) (eImg.symm ωI)) y
              then 1 else 0), rcuAsyncProb_def]
          convert (Equiv.sum_comp eImg (fun ωS ↦
            ((PMF.pi fun p : Img ↦ q p.1.1) ωS).toReal *
              if asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y ≤
                  asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
                    (combineSubsetSplit hSD (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) (eImg.symm ωS)) y
              then 1 else 0)).symm
          rename_i xDS _
          have hpiDS : (PMF.pi (fun p : Img ↦ q p.1.1) (eImg xDS)).toReal =
              (PMF.pi (fun u : (D \ S : Finset (AsyncIdx L)) ↦
                (asyncEns E₁ E₂ u.1).wordPMF (cand.1 u.1)) xDS).toReal := by
            rw [toReal_pi_apply, toReal_pi_apply]
            let eIdx : (D \ S : Finset (AsyncIdx L)) ≃ Img :=
              { toFun := fun u ↦ ⟨toT u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
                invFun := fun p ↦ ⟨p.1.1.1.1, by
                  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp p.2; rw [← hu]; exact u.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun ⟨p, hp⟩ ↦ by
                  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp; rfl }
            convert (Equiv.prod_comp eIdx (fun p : Img ↦ (q p.1.1 (eImg xDS p)).toReal)).symm
          rw [hpiDS, eImg.symm_apply_apply]
          by_cases hle : asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y ≤
              asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
                (combineSubsetSplit hSD (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) xDS) y <;>
            simp [hle]
        rw [Finset.sum_congr rfl hsingle]
        exact sum_agreeCand_le E₁ E₂ S hSD P_D.op gU wU
          (fun g' ↦ rcuAsyncProb W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU g' xD y)
          (fun g' _ _ ↦ rcuAsyncProb_nonneg W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU g' xD y)

end AsyncEnsembleHelpers

end Papers.arxiv_2511_17718

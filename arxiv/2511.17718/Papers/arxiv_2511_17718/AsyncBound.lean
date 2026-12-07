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

public import Papers.arxiv_2511_17718.AsyncCases

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Asynchronous Sub-Decoder `D_D` Achievable GEP Bound (Theorem 4)

Completes the per-vector conditional error expectation bound (`pmfExpect_subDecoderDCondErr_le`),
the threshold change-of-measure optimization (`sum_subDecoderDCondErrBound_le_grouped`), the
ensemble expectation bounds (`pmfExpect_asyncGEP_D_le_grouped`, `pmfExpect_asyncGEP_D_le`,
`pmfExpect_asyncAvgGEP_D_le_grouped`, `pmfExpect_asyncAvgGEP_D_le`), and deterministic
multi-codebook existence (`exists_asyncAvgGEP_D_le`, `exists_asyncGEP_D_le`) for Theorem 4
of Mirhosseini and Luo (`arXiv:2511.17718v2`).

## Main declarations

- `Papers.arxiv_2511_17718.pmfExpect_asyncGEP_D_le_grouped`,
  `Papers.arxiv_2511_17718.pmfExpect_asyncGEP_D_le`,
  `Papers.arxiv_2511_17718.pmfExpect_asyncAvgGEP_D_le_grouped`,
  `Papers.arxiv_2511_17718.pmfExpect_asyncAvgGEP_D_le`,
  `Papers.arxiv_2511_17718.exists_asyncAvgGEP_D_le`,
  `Papers.arxiv_2511_17718.exists_asyncGEP_D_le`.

## Source correspondence

In `ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`):
- Section III-B (`Theorem 4`, lines 263–293).
- Appendix C (lines 765–811): margin/collision conditional error bounds,
  threshold change-of-measure optimization, and final `GEP_D` assembly.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

universe u v w

section AsyncBoundHelpers

variable {X₁ X₂ : Type u} {G₁ G₂ : Type v} {Y : Type w} {N L : ℕ}

private lemma pmfExpect_subDecoderDCondErr_le
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u))) :
    pmfExpect (asyncCodebookPMF E₁ E₂ L)
        (fun C ↦ subDecoderDCondErr W E₁ E₂ idle₁ idle₂ T₂ D P_D C
          (subDecoderDRule W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C) gU wU) ≤
      subDecoderDCondErrBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU := by
  classical
  let _ : DecidableEq G₁ := Classical.decEq G₁
  let _ : DecidableEq G₂ := Classical.decEq G₂
  rw [pmfExpect_subDecoderDCondErr_eq, subDecoderDCondErrBound_def]
  rcases P_D.mem_trichotomy gU with hop | hmar | hcol
  · have hmar0 : gU ∉ P_D.margin := P_D.notMem_margin_of_mem_op hop
    have hcol0 : gU ∉ P_D.collision := P_D.notMem_collision_of_mem_op hop
    simp only [hop, hmar0, hcol0, Finset.mem_union, or_self, ↓reduceIte, add_zero]
    exact pmfExpect_subDecoderDCondErr_op_le W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU wU hop
  · have hop0 : gU ∉ P_D.op := P_D.notMem_op_of_mem_margin hmar
    have hcol0 : gU ∉ P_D.collision := P_D.notMem_collision_of_mem_margin hmar
    simp only [hop0, hmar, hcol0, Finset.mem_union, true_or, ↓reduceIte, zero_add, add_zero]
    have h1 : pmfExpect (PMF.pi fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF) (fun CD ↦
          ∑ y : Fin (N * L + T₂) → Y,
            if regionErrorEvent P_D gU (asyncRestrictPair D gU wU)
                (subDecoderDRuleD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y) then
              (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
                (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
            else 0) ≤
        pmfExpect (PMF.pi fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF) (fun CD ↦
          ∑ S ∈ D.ssubsets.attach, ∑ y : Fin (N * L + T₂) → Y,
            if missCond W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                P_D prior gU wU CD y then
              (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
                (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
            else 0) := by
      refine pmfExpect_mono _ fun CD ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases herr : regionErrorEvent P_D gU (asyncRestrictPair D gU wU)
          (subDecoderDRuleD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y)
      · simp only [herr, ↓reduceIte]
        rw [regionErrorEvent_of_mem_margin P_D hmar, subDecoderDRuleD_def] at herr
        dsimp only at herr
        split_ifs at herr with hS
        · let S_I := asyncConstraintSetD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y
          let score : AsyncCand E₁ E₂ D → ℝ := fun cand ↦
            asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWordsD CD cand) y
          let candHat := finsetArgmax S_I hS score
          have hne_pair : (fun u : D ↦ (⟨candHat.1 u.1, candHat.2 u⟩ :
              MsgCode (asyncEns E₁ E₂ u.1))) ≠ asyncRestrictPair D gU wU :=
            fun h ↦ herr.2 (congrArg _ h)
          have hne_D : candAgreeSet gU wU candHat ≠ D :=
            fun h ↦ hne_pair ((candAgreeSet_eq_self_iff gU wU candHat).mp h)
          have hS_ssub : candAgreeSet gU wU candHat ∈ D.ssubsets :=
            Finset.mem_ssubsets.mpr (ssubset_iff_subset_ne.mpr
              ⟨candAgreeSet_subset gU wU candHat, hne_D⟩)
          have hmem := (mem_asyncConstraintSetD_iff W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y
            candHat).mp (finsetArgmax_mem S_I hS score)
          have hlt := hmem.2.1 (candAgreeSet gU wU candHat) (Finset.mem_ssubsets.mp hS_ssub) gU
            (Or.inl hmar) (fun u hu ↦ (fst_eq_of_mem_candAgreeSet hu).symm)
          have hwords : (fun u : candAgreeSet gU wU candHat ↦
              asyncCandWordsD CD candHat ⟨u.1, (candAgreeSet_subset gU wU candHat) u.2⟩) =
              fun u : candAgreeSet gU wU candHat ↦
                CD ⟨u.1, (candAgreeSet_subset gU wU candHat) u.2⟩ ⟨gU u.1, wU u.1⟩ :=
            funext fun u ↦ candWordsD_eq_of_mem_candAgreeSet CD u.2
          rw [hwords] at hlt
          have hmiss : missCond W E₁ E₂ idle₁ idle₂ T₂ (candAgreeSet gU wU candHat)
              (candAgreeSet_subset gU wU candHat) P_D prior gU wU CD y :=
            (missCond_iff W E₁ E₂ idle₁ idle₂ T₂ (candAgreeSet gU wU candHat)
              (candAgreeSet_subset gU wU candHat) P_D prior gU wU CD y).mpr
              ⟨candHat, hmem.1, rfl, hlt⟩
          calc
            (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
                (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
              = if missCond W E₁ E₂ idle₁ idle₂ T₂ (candAgreeSet gU wU candHat)
                    (candAgreeSet_subset gU wU candHat) P_D prior gU wU CD y then
                  (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
                    (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal else 0 := by
                  simp [hmiss]
            _ ≤ ∑ S ∈ D.ssubsets.attach,
                  if missCond W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                      P_D prior gU wU CD y then
                    (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
                      (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
                  else 0 := by
                have hnonneg : ∀ S ∈ D.ssubsets.attach,
                    0 ≤ if missCond W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                        P_D prior gU wU CD y then
                      (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
                        (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
                    else 0 := fun _ _ ↦ by split_ifs <;> positivity
                exact Finset.single_le_sum hnonneg (Finset.mem_attach _ ⟨_, hS_ssub⟩)
        · exact False.elim (herr.1 rfl)
      · simp only [herr, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    refine le_trans h1 ?_
    rw [pmfExpect_finset_sum]
    exact Finset.sum_le_sum fun S _ ↦ expect_missSub_le W E₁ E₂ idle₁ idle₂ T₂ S.1
      (Finset.mem_ssubsets.mp S.2).1 P_D prior gU wU
  · have hop0 : gU ∉ P_D.op := P_D.notMem_op_of_mem_collision hcol
    simp only [hop0, hcol, Finset.mem_union, or_true, ↓reduceIte, zero_add]
    let QMD : AsyncCodeVec G₁ G₂ L →
        (∀ u : D, AsyncWord X₁ X₂ N L u.1) → (Fin (N * L + T₂) → Y) → Prop :=
      fun gOp xD y ↦
        asyncThresh W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y <
          asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gOp xD y
    let PMD : (∀ u : D, AsyncWord X₁ X₂ N L u.1) → (Fin (N * L + T₂) → Y) → Prop :=
      fun xD y ↦ ∃ gOp ∈ P_D.op.filter (fun gOp ↦ ∀ u ∈ D, gOp u = gU u), QMD gOp xD y
    have h1 : pmfExpect (PMF.pi fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF) (fun CD ↦
          ∑ y : Fin (N * L + T₂) → Y,
            if regionErrorEvent P_D gU (asyncRestrictPair D gU wU)
                (subDecoderDRuleD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y) then
              (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
                (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
            else 0) ≤
        pmfExpect (PMF.pi fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF) (fun CD ↦
          (∑ S ∈ D.ssubsets.attach, ∑ y : Fin (N * L + T₂) → Y,
            if missCond W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                P_D prior gU wU CD y then
              (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
                (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
            else 0) +
          (∑ y : Fin (N * L + T₂) → Y,
            if PMD (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y then
              (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
                (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
            else 0)) := by
      refine pmfExpect_mono _ fun CD ↦ ?_
      simp_rw [Finset.sum_comm (s := D.ssubsets.attach), ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      let wt := (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
        (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
      have hwt : 0 ≤ wt := ENNReal.toReal_nonneg
      by_cases herr : regionErrorEvent P_D gU (asyncRestrictPair D gU wU)
          (subDecoderDRuleD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y)
      · simp only [herr, ↓reduceIte]
        rw [regionErrorEvent_of_mem_collision P_D hcol, subDecoderDRuleD_def] at herr
        dsimp only at herr
        split_ifs at herr with hS
        · let S_I := asyncConstraintSetD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y
          let score : AsyncCand E₁ E₂ D → ℝ := fun cand ↦
            asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWordsD CD cand) y
          let candHat := finsetArgmax S_I hS score
          have hmem := (mem_asyncConstraintSetD_iff W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y
            candHat).mp (finsetArgmax_mem S_I hS score)
          by_cases hD_eq : candAgreeSet gU wU candHat = D
          · have hwordsD : asyncCandWordsD CD candHat =
                fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩ := by
              funext u; exact candWordsD_eq_of_mem_candAgreeSet CD (by rw [hD_eq]; exact u.2)
            have hg_eq : ∀ u ∈ D, candHat.1 u = gU u :=
              fun u hu ↦ fst_eq_of_mem_candAgreeSet (by rw [hD_eq]; exact hu)
            have hlt := hmem.2.2 gU hcol (fun u hu ↦ (hg_eq u hu).symm)
            rw [hwordsD] at hlt
            have hpmd : PMD (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y :=
              ⟨candHat.1, Finset.mem_filter.mpr ⟨hmem.1, hg_eq⟩, hlt⟩
            simp only [hpmd, ↓reduceIte]
            exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
              by split_ifs <;> first | exact hwt | exact le_rfl)
          · have hS_ssub : candAgreeSet gU wU candHat ∈ D.ssubsets :=
              Finset.mem_ssubsets.mpr (ssubset_iff_subset_ne.mpr
                ⟨candAgreeSet_subset gU wU candHat, hD_eq⟩)
            have hlt := hmem.2.1 (candAgreeSet gU wU candHat) (Finset.mem_ssubsets.mp hS_ssub) gU
              (Or.inr hcol) (fun u hu ↦ (fst_eq_of_mem_candAgreeSet hu).symm)
            have hwords : (fun u : candAgreeSet gU wU candHat ↦
                asyncCandWordsD CD candHat ⟨u.1, (candAgreeSet_subset gU wU candHat) u.2⟩) =
                fun u : candAgreeSet gU wU candHat ↦
                  CD ⟨u.1, (candAgreeSet_subset gU wU candHat) u.2⟩ ⟨gU u.1, wU u.1⟩ :=
              funext fun u ↦ candWordsD_eq_of_mem_candAgreeSet CD u.2
            rw [hwords] at hlt
            have hmiss : missCond W E₁ E₂ idle₁ idle₂ T₂ (candAgreeSet gU wU candHat)
                (candAgreeSet_subset gU wU candHat) P_D prior gU wU CD y :=
              (missCond_iff W E₁ E₂ idle₁ idle₂ T₂ (candAgreeSet gU wU candHat)
                (candAgreeSet_subset gU wU candHat) P_D prior gU wU CD y).mpr
                ⟨candHat, hmem.1, rfl, hlt⟩
            calc
              wt ≤ ∑ S ∈ D.ssubsets.attach,
                  if missCond W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                      P_D prior gU wU CD y then wt else 0 := by
                  calc
                    wt = if missCond W E₁ E₂ idle₁ idle₂ T₂ (candAgreeSet gU wU candHat)
                          (candAgreeSet_subset gU wU candHat) P_D prior gU wU CD y
                        then wt else 0 := by simp [hmiss]
                    _ ≤ ∑ S ∈ D.ssubsets.attach,
                          if missCond W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                              P_D prior gU wU CD y then wt else 0 := by
                        have hnonneg : ∀ S ∈ D.ssubsets.attach,
                            0 ≤ if missCond W E₁ E₂ idle₁ idle₂ T₂ S.1
                                (Finset.mem_ssubsets.mp S.2).1 P_D prior gU wU CD y
                              then wt else 0 :=
                          fun _ _ ↦ by split_ifs <;> first | exact hwt | exact le_rfl
                        exact Finset.single_le_sum hnonneg (Finset.mem_attach _ ⟨_, hS_ssub⟩)
              _ ≤ (∑ S ∈ D.ssubsets.attach,
                    if missCond W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                        P_D prior gU wU CD y then wt else 0) +
                  (if PMD (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y then wt else 0) :=
                  le_add_of_nonneg_right (by split_ifs <;> first | exact hwt | exact le_rfl)
        · exact False.elim (herr rfl)
      · simp only [herr, ↓reduceIte]
        exact add_nonneg (Finset.sum_nonneg fun _ _ ↦
          by split_ifs <;> first | exact hwt | exact le_rfl)
          (by split_ifs <;> first | exact hwt | exact le_rfl)
    refine le_trans h1 ?_
    rw [pmfExpect_add, pmfExpect_finset_sum]
    refine add_le_add (Finset.sum_le_sum fun S _ ↦
      expect_missSub_le W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1 P_D prior gU wU)
      ?_
    have hmd := sum_bookD_exists_mem_le W E₁ E₂ idle₁ idle₂ T₂ gU wU
      (P_D.op.filter fun gOp ↦ ∀ u ∈ D, gOp u = gU u) PMD QMD (fun _ _ h ↦ h)
    refine le_trans hmd (Finset.sum_le_sum fun gOp hgOp ↦ ?_)
    have hg_eq : ∀ u ∈ D, gOp u = gU u := (Finset.mem_filter.mp hgOp).2
    rw [missSum_def]
    dsimp only [QMD]
    have hpi_eq : (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gOp u.1)) =
        fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1) := by
      funext u; rw [hg_eq u.1 u.2]
    rw [hpi_eq]

private lemma sum_subDecoderDCondErrBound_le_grouped
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) :
    (∑ gU : AsyncCodeVec G₁ G₂ L,
        subDecoderDCondErrBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU * (prior gU).toReal) ≤
      asyncBoundGrouped W E₁ E₂ idle₁ idle₂ T₂ D P_D prior := by
  classical
  rw [asyncBoundGrouped_def]
  have hrew : (∑ gU : AsyncCodeVec G₁ G₂ L,
        subDecoderDCondErrBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU * (prior gU).toReal) =
      (∑ gU ∈ P_D.op, ∑ S ∈ D.ssubsets.attach,
        (prior gU).toReal *
          incSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1 P_D prior gU) +
      (∑ gU ∈ P_D.op, ∑ S ∈ D.ssubsets.attach,
        ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
            (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
          ((prior gU).toReal *
            collSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1 prior gU gTildeU +
            (prior gTildeU).toReal *
              (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S.1, (asyncEns E₁ E₂ u).rate (gU u)) *
              missSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                prior gU gTildeU)) +
      (∑ gU ∈ P_D.op,
        ∑ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
          ((prior gU).toReal *
            collSum W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gU gTildeU +
            (prior gTildeU).toReal *
              missSum W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gU gTildeU)) := by
    simp_rw [subDecoderDCondErrBound_def, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_mem, Finset.univ_inter]
    have hA : (∑ gU ∈ P_D.op,
        ((∑ S ∈ D.ssubsets.attach,
            incSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1 P_D prior gU +
          ∑ S ∈ D.ssubsets.attach,
            ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
                (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
              collSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                prior gU gTildeU) +
          ∑ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
            collSum W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gU gTildeU) *
          (prior gU).toReal) =
        (∑ gU ∈ P_D.op, ∑ S ∈ D.ssubsets.attach,
          (prior gU).toReal *
            incSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1 P_D prior gU) +
        (∑ gU ∈ P_D.op, ∑ S ∈ D.ssubsets.attach,
          ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
              (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
            (prior gU).toReal *
              collSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                prior gU gTildeU) +
        (∑ gU ∈ P_D.op,
          ∑ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
            (prior gU).toReal *
              collSum W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gU gTildeU) := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_comm _ (prior _).toReal]
    have hB : (∑ gTildeU ∈ P_D.margin ∪ P_D.collision,
        (∑ S ∈ D.ssubsets.attach,
          ∑ gU ∈ P_D.op.filter (fun gOp ↦ ∀ u ∈ S.1, gOp u = gTildeU u),
            (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S.1, (asyncEns E₁ E₂ u).rate (gU u)) *
              missSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                prior gU gTildeU) * (prior gTildeU).toReal) =
        ∑ gU ∈ P_D.op, ∑ S ∈ D.ssubsets.attach,
          ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
              (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
            (prior gTildeU).toReal *
              (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S.1, (asyncEns E₁ E₂ u).rate (gU u)) *
              missSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                prior gU gTildeU := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hB1 : ∀ S : ↥D.ssubsets,
          (∑ gTildeU ∈ P_D.margin ∪ P_D.collision,
            ∑ gU ∈ P_D.op.filter (fun gOp ↦ ∀ u ∈ S.1, gOp u = gTildeU u),
              (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S.1, (asyncEns E₁ E₂ u).rate (gU u)) *
                missSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                  prior gU gTildeU * (prior gTildeU).toReal) =
          ∑ gU ∈ P_D.op,
            ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
                (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
              (prior gTildeU).toReal *
                (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S.1, (asyncEns E₁ E₂ u).rate (gU u)) *
                missSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                  prior gU gTildeU := by
        intro S
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun gU _ ↦ Finset.sum_congr rfl fun gTildeU _ ↦ ?_
        split_ifs with h h' h'
        · ring
        · exact False.elim (h' fun u hu ↦ (h u hu).symm)
        · exact False.elim (h fun u hu ↦ (h' u hu).symm)
        · rfl
      rw [Finset.sum_congr rfl fun S _ ↦ hB1 S, Finset.sum_comm]
    have hC : (∑ gTildeU ∈ P_D.collision,
        (∑ gU ∈ P_D.op.filter (fun gOp ↦ ∀ u ∈ D, gOp u = gTildeU u),
          missSum W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gU gTildeU) *
          (prior gTildeU).toReal) =
        ∑ gU ∈ P_D.op,
          ∑ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
            (prior gTildeU).toReal *
              missSum W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gU gTildeU := by
      simp_rw [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun gU _ ↦ Finset.sum_congr rfl fun gTildeU _ ↦ ?_
      split_ifs with h h' h'
      · exact mul_comm _ _
      · exact False.elim (h' fun u hu ↦ (h u hu).symm)
      · exact False.elim (h fun u hu ↦ (h' u hu).symm)
      · rfl
    rw [hA, hB, hC]
    ring
  have hpairSub : ∀ gU ∈ P_D.op, ∀ (S : Finset (AsyncIdx L)) (hSD : S ⊆ D),
      ∀ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter (fun gTildeU ↦ ∀ u ∈ S, gTildeU u = gU u),
      (prior gU).toReal * collSum W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU +
        (prior gTildeU).toReal *
          (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S, (asyncEns E₁ E₂ u).rate (gU u)) *
          missSum W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU ≤
        2 * asyncMissCollBoundSub W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU := by
    intro gU _ S hSD gTildeU hgT
    have hgeq : ∀ u ∈ S, gTildeU u = gU u := (Finset.mem_filter.mp hgT).2
    let baseScale : ℝ := (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ S, (asyncEns E₁ E₂ u).rate (gU u))
    let rateScale : ℝ := (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S, (asyncEns E₁ E₂ u).rate (gU u))
    have hthr := threshold_collision_add_miss_le
      (PMF.pi fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1))
      (p := fun xD y ↦ (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal)
      (q := fun xD y ↦ (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gTildeU
        (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) y).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun xD ↦ sum_toReal_asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD)
      (fun _ _ ↦ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos zero_lt_two _)
      (w := (prior gU).toReal) (wTilde := (prior gTildeU).toReal)
      (baseScale := baseScale) (rateScale := rateScale)
    have hprodScale : baseScale * rateScale =
        (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D, (asyncEns E₁ E₂ u).rate (gU u)) := by
      dsimp only [baseScale, rateScale]
      rw [← Real.rpow_add zero_lt_two, ← mul_add, add_comm (∑ u ∈ S, _), Finset.sum_sdiff hSD]
    have hrateEq : ∑ u ∈ S, (asyncEns E₁ E₂ u).rate (gTildeU u) =
        ∑ u ∈ S, (asyncEns E₁ E₂ u).rate (gU u) :=
      Finset.sum_congr rfl fun u hu ↦ by rw [hgeq u hu]
    have hL : ∀ (xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1) (y : Fin (N * L + T₂) → Y),
        (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
          (prior gU).toReal / (baseScale * rateScale) =
        asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y := fun xD y ↦ by
      rw [hprodScale, asyncLikelihood_def, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
    have hT : ∀ (xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1) (y : Fin (N * L + T₂) → Y),
        (prior gTildeU).toReal * (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gTildeU
          (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) y).toReal / baseScale =
        asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gTildeU
          (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) y := fun xD y ↦ by
      dsimp only [baseScale]
      rw [asyncThresh_def, hrateEq, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]; ring
    simp_rw [hL, hT] at hthr
    dsimp only [rateScale] at hthr
    rw [← asyncMissCollBoundSub_def] at hthr
    rw [collSum_def, missSum_def]
    exact hthr
  have hpairFull : ∀ gU ∈ P_D.op,
      ∀ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
      (prior gU).toReal * collSum W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gU gTildeU +
        (prior gTildeU).toReal *
          missSum W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gU gTildeU ≤
        2 * asyncMissCollBoundFull W E₁ E₂ idle₁ idle₂ T₂ D prior gU gTildeU := by
    intro gU _ gTildeU hgT
    have hgeq : ∀ u ∈ D, gTildeU u = gU u := (Finset.mem_filter.mp hgT).2
    let baseScale : ℝ := (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D, (asyncEns E₁ E₂ u).rate (gU u))
    have hthr := threshold_collision_add_miss_le
      (PMF.pi fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1))
      (p := fun xD y ↦ (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal)
      (q := fun xD y ↦ (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gTildeU xD y).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun xD ↦ sum_toReal_asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD)
      (fun _ _ ↦ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      (Real.rpow_pos_of_pos zero_lt_two _) zero_lt_one
      (w := (prior gU).toReal) (wTilde := (prior gTildeU).toReal)
      (baseScale := baseScale) (rateScale := 1)
    have hrateEq : ∑ u ∈ D, (asyncEns E₁ E₂ u).rate (gTildeU u) =
        ∑ u ∈ D, (asyncEns E₁ E₂ u).rate (gU u) :=
      Finset.sum_congr rfl fun u hu ↦ by rw [hgeq u hu]
    have hL : ∀ (xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1) (y : Fin (N * L + T₂) → Y),
        (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
          (prior gU).toReal / (baseScale * 1) =
        asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y := fun xD y ↦ by
      dsimp only [baseScale]
      rw [mul_one, asyncLikelihood_def, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
    have hT : ∀ (xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1) (y : Fin (N * L + T₂) → Y),
        (prior gTildeU).toReal *
          (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gTildeU xD y).toReal / baseScale =
        asyncThresh W E₁ E₂ idle₁ idle₂ T₂ D prior gTildeU xD y := fun xD y ↦ by
      dsimp only [baseScale]
      rw [asyncThresh_def, hrateEq, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]; ring
    simp_rw [hL, hT, mul_one, ← asyncMissCollBoundFull_def] at hthr
    rw [collSum_def, missSum_def]
    exact hthr
  rw [hrew]
  calc
    (∑ gU ∈ P_D.op, ∑ S ∈ D.ssubsets.attach,
        (prior gU).toReal *
          incSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1 P_D prior gU) +
      (∑ gU ∈ P_D.op, ∑ S ∈ D.ssubsets.attach,
        ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
            (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
          ((prior gU).toReal *
            collSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1 prior gU gTildeU +
            (prior gTildeU).toReal *
              (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S.1, (asyncEns E₁ E₂ u).rate (gU u)) *
              missSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                prior gU gTildeU)) +
      (∑ gU ∈ P_D.op,
        ∑ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
          ((prior gU).toReal *
            collSum W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gU gTildeU +
            (prior gTildeU).toReal *
              missSum W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gU gTildeU))
      ≤ (∑ gU ∈ P_D.op, ∑ S ∈ D.ssubsets.attach,
          (prior gU).toReal *
            incSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1 P_D prior gU) +
        (∑ gU ∈ P_D.op, ∑ S ∈ D.ssubsets.attach,
          2 * ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
              (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
            asyncMissCollBoundSub W E₁ E₂ idle₁ idle₂ T₂ S.1
              (Finset.mem_ssubsets.mp S.2).1 prior gU gTildeU) +
        (∑ gU ∈ P_D.op,
          2 * ∑ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
            asyncMissCollBoundFull W E₁ E₂ idle₁ idle₂ T₂ D prior gU gTildeU) := by
        refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun gU hgU ↦
          Finset.sum_le_sum fun S _ ↦ ?_)) (Finset.sum_le_sum fun gU hgU ↦ ?_)
        · conv_rhs => rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun gTildeU hgT ↦
            hpairSub gU hgU S.1 (Finset.mem_ssubsets.mp S.2).1 gTildeU hgT
        · conv_rhs => rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun gTildeU hgT ↦ hpairFull gU hgU gTildeU hgT
    _ = _ := by simp_rw [← Finset.sum_add_distrib, incSum_def]

end AsyncBoundHelpers

/-! ### Theorem 4: Ensemble expectation and deterministic codebook existence for `D_D` -/

section Theorem4

variable {X₁ X₂ : Type u} {G₁ G₂ : Type v} {Y : Type w} {N L : ℕ}
  [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
  (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
  (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
  (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L)) (prior : PMF (AsyncCodeVec G₁ G₂ L))

/-- Ensemble-averaged generalized error performance `E[GEP_D]` of asynchronous sub-decoder `D_D`
is at most `asyncBoundGrouped` for every deterministic message assignment `wU`. -/
theorem pmfExpect_asyncGEP_D_le_grouped
    (wU : ∀ gU : AsyncCodeVec G₁ G₂ L,
      ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u))) :
    pmfExpect (asyncCodebookPMF E₁ E₂ L)
        (fun C ↦ asyncGEP_D W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C
          (subDecoderDRule W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C) wU) ≤
      asyncBoundGrouped W E₁ E₂ idle₁ idle₂ T₂ D P_D prior := by
  classical
  simp_rw [asyncGEP_D_def]
  rw [pmfExpect_finset_sum]
  calc
    (∑ gU : AsyncCodeVec G₁ G₂ L, pmfExpect (asyncCodebookPMF E₁ E₂ L)
        (fun C ↦ subDecoderDCondErr W E₁ E₂ idle₁ idle₂ T₂ D P_D C
          (subDecoderDRule W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C) gU (wU gU) * (prior gU).toReal))
      = ∑ gU : AsyncCodeVec G₁ G₂ L, (prior gU).toReal * pmfExpect (asyncCodebookPMF E₁ E₂ L)
          (fun C ↦ subDecoderDCondErr W E₁ E₂ idle₁ idle₂ T₂ D P_D C
            (subDecoderDRule W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C) gU (wU gU)) := by
        refine Finset.sum_congr rfl fun gU _ ↦ ?_
        simp_rw [mul_comm _ (prior gU).toReal, pmfExpect_const_mul]
    _ ≤ ∑ gU : AsyncCodeVec G₁ G₂ L,
          subDecoderDCondErrBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU * (prior gU).toReal :=
        Finset.sum_le_sum fun gU _ ↦ by
          rw [mul_comm (prior gU).toReal]
          exact mul_le_mul_of_nonneg_right
            (pmfExpect_subDecoderDCondErr_le W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU (wU gU))
            ENNReal.toReal_nonneg
    _ ≤ asyncBoundGrouped W E₁ E₂ idle₁ idle₂ T₂ D P_D prior :=
        sum_subDecoderDCondErrBound_le_grouped W E₁ E₂ idle₁ idle₂ T₂ D P_D prior

/-- Ensemble-averaged generalized error performance `E[GEP_D]` of asynchronous sub-decoder `D_D`
is at most the repaired pairwise Theorem 4 bound `asyncBound`. -/
theorem pmfExpect_asyncGEP_D_le
    (wU : ∀ gU : AsyncCodeVec G₁ G₂ L,
      ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u))) :
    pmfExpect (asyncCodebookPMF E₁ E₂ L)
        (fun C ↦ asyncGEP_D W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C
          (subDecoderDRule W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C) wU) ≤
      asyncBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior :=
  le_trans (pmfExpect_asyncGEP_D_le_grouped W E₁ E₂ idle₁ idle₂ T₂ D P_D prior wU)
    (asyncBoundGrouped_le_asyncBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior)

/-- Ensemble-averaged message-averaged generalized error performance `E[GEP_D]` of asynchronous
sub-decoder `D_D` is at most `asyncBoundGrouped`. -/
theorem pmfExpect_asyncAvgGEP_D_le_grouped :
    pmfExpect (asyncCodebookPMF E₁ E₂ L)
        (fun C ↦ asyncAvgGEP_D W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C
          (subDecoderDRule W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C)) ≤
      asyncBoundGrouped W E₁ E₂ idle₁ idle₂ T₂ D P_D prior := by
  classical
  simp_rw [asyncAvgGEP_D_def]
  rw [pmfExpect_finset_sum]
  calc
    (∑ gU : AsyncCodeVec G₁ G₂ L, pmfExpect (asyncCodebookPMF E₁ E₂ L) fun C ↦
        ((∑ wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)),
          subDecoderDCondErr W E₁ E₂ idle₁ idle₂ T₂ D P_D C
            (subDecoderDRule W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C) gU wU) /
          ∏ u : AsyncIdx L, ((asyncEns E₁ E₂ u).msgCount (gU u) : ℝ)) * (prior gU).toReal)
      = ∑ gU : AsyncCodeVec G₁ G₂ L,
          ((∑ wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)),
            pmfExpect (asyncCodebookPMF E₁ E₂ L) fun C ↦
              subDecoderDCondErr W E₁ E₂ idle₁ idle₂ T₂ D P_D C
                (subDecoderDRule W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C) gU wU) /
            ∏ u : AsyncIdx L, ((asyncEns E₁ E₂ u).msgCount (gU u) : ℝ)) * (prior gU).toReal := by
        refine Finset.sum_congr rfl fun gU _ ↦ ?_
        simp_rw [mul_comm _ (prior gU).toReal, pmfExpect_const_mul, div_eq_mul_inv, mul_comm _ _⁻¹,
          pmfExpect_const_mul, pmfExpect_finset_sum]
    _ ≤ ∑ gU : AsyncCodeVec G₁ G₂ L,
          ((∑ _wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)),
            subDecoderDCondErrBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU) /
            ∏ u : AsyncIdx L, ((asyncEns E₁ E₂ u).msgCount (gU u) : ℝ)) * (prior gU).toReal := by
        refine Finset.sum_le_sum fun gU _ ↦ mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (Finset.sum_le_sum fun wU _ ↦
            pmfExpect_subDecoderDCondErr_le W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU wU)
            (le_of_lt (prod_asyncEns_msgCount_pos E₁ E₂ gU)))
          ENNReal.toReal_nonneg
    _ = ∑ gU : AsyncCodeVec G₁ G₂ L,
          subDecoderDCondErrBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU * (prior gU).toReal := by
        refine Finset.sum_congr rfl fun gU _ ↦ ?_
        have hpos : (∏ u : AsyncIdx L, ((asyncEns E₁ E₂ u).msgCount (gU u) : ℝ)) ≠ 0 :=
          prod_asyncEns_msgCount_ne_zero E₁ E₂ gU
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
          Nat.cast_prod, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]
    _ ≤ asyncBoundGrouped W E₁ E₂ idle₁ idle₂ T₂ D P_D prior :=
        sum_subDecoderDCondErrBound_le_grouped W E₁ E₂ idle₁ idle₂ T₂ D P_D prior

/-- Ensemble-averaged message-averaged generalized error performance `E[GEP_D]` of asynchronous
sub-decoder `D_D` is at most the repaired pairwise Theorem 4 bound `asyncBound`. -/
theorem pmfExpect_asyncAvgGEP_D_le :
    pmfExpect (asyncCodebookPMF E₁ E₂ L)
        (fun C ↦ asyncAvgGEP_D W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C
          (subDecoderDRule W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C)) ≤
      asyncBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior :=
  le_trans (pmfExpect_asyncAvgGEP_D_le_grouped W E₁ E₂ idle₁ idle₂ T₂ D P_D prior)
    (asyncBoundGrouped_le_asyncBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior)

/-- Theorem 4 (message-averaged, repaired): there exists a
deterministic asynchronous multi-codebook `C : AsyncCodebook E₁ E₂ L` whose sub-decoder `D_D`
generalized error performance `asyncAvgGEP_D` is at most `asyncBound`. -/
theorem exists_asyncAvgGEP_D_le :
    ∃ C : AsyncCodebook E₁ E₂ L,
      asyncAvgGEP_D W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C
          (subDecoderDRule W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C) ≤
        asyncBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior :=
  exists_le_of_pmfExpect_le (asyncCodebookPMF E₁ E₂ L) _
    (pmfExpect_asyncAvgGEP_D_le W E₁ E₂ idle₁ idle₂ T₂ D P_D prior)

/-- Theorem 4 (per-message, repaired): for any fixed message
assignment `wU`, there exists a deterministic asynchronous multi-codebook
`C : AsyncCodebook E₁ E₂ L` whose sub-decoder `D_D` generalized error performance `asyncGEP_D` is
at most `asyncBound`. -/
theorem exists_asyncGEP_D_le
    (wU : ∀ gU : AsyncCodeVec G₁ G₂ L,
      ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u))) :
    ∃ C : AsyncCodebook E₁ E₂ L,
      asyncGEP_D W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C
          (subDecoderDRule W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C) wU ≤
        asyncBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior :=
  exists_le_of_pmfExpect_le (asyncCodebookPMF E₁ E₂ L) _
    (pmfExpect_asyncGEP_D_le W E₁ E₂ idle₁ idle₂ T₂ D P_D prior wU)

end Theorem4

end Papers.arxiv_2511_17718

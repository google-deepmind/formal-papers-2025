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

public import Papers.arxiv_2511_17718.AsyncEnsemble

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Asynchronous Miss-Detection Expectation and Operation-Region Bound for `D_D`

Establishes the change-of-measure miss-detection expectation bound (`expect_missSub_le`), the
finite-union helper `sum_bookD_exists_mem_le`, the per-vector conditional error bound
`subDecoderDCondErrBound`, and the operation-region expectation bound
`pmfExpect_subDecoderDCondErr_op_le` for Appendix C of Mirhosseini and Luo
(`arXiv:2511.17718v2`).

## Main declarations

- `Papers.arxiv_2511_17718.missCond`, `Papers.arxiv_2511_17718.missCond_iff`,
  `Papers.arxiv_2511_17718.expect_missSub_le`.
- `Papers.arxiv_2511_17718.sum_bookD_exists_mem_le`.
- `Papers.arxiv_2511_17718.subDecoderDCondErrBound`,
  `Papers.arxiv_2511_17718.subDecoderDCondErrBound_def`,
  `Papers.arxiv_2511_17718.pmfExpect_subDecoderDCondErr_op_le`.

## Source correspondence

In `ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`):
- Appendix C (`\label{AppGEPD}`, lines 730–795): miss-detection expectation over restricted
  codebooks `CD`, collision-event union bounds, and operation-region error assembly for `D_D`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

universe u v w

section AsyncCasesHelpers

variable {X₁ X₂ : Type u} {G₁ G₂ : Type v} {Y : Type w} {N L : ℕ}

private lemma sum_pi_toReal_union_split {ι : Type*} [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (p : ∀ i, PMF (Ω i)) {A B : Finset ι} (hDisj : Disjoint A B)
    (φ : (∀ i : A, Ω i.1) → (∀ j : B, Ω j.1) → ℝ) :
    (∑ ωAB : ∀ u : (A ∪ B : Finset ι), Ω u.1,
      (PMF.pi (fun u : (A ∪ B : Finset ι) ↦ p u.1) ωAB).toReal *
        φ (fun i : A ↦ ωAB ⟨i.1, Finset.mem_union_left B i.2⟩)
          (fun j : B ↦ ωAB ⟨j.1, Finset.mem_union_right A j.2⟩)) =
      ∑ ωA : ∀ i : A, Ω i.1, ∑ ωB : ∀ j : B, Ω j.1,
        (PMF.pi (fun i : A ↦ p i.1) ωA).toReal * (PMF.pi (fun j : B ↦ p j.1) ωB).toReal *
          φ ωA ωB := by
  let projA : (∀ u : (A ∪ B : Finset ι), Ω u.1) → (∀ i : A, Ω i.1) :=
    fun ωAB i ↦ ωAB ⟨i.1, Finset.mem_union_left B i.2⟩
  let projB : (∀ u : (A ∪ B : Finset ι), Ω u.1) → (∀ j : B, Ω j.1) :=
    fun ωAB j ↦ ωAB ⟨j.1, Finset.mem_union_right A j.2⟩
  let e : (∀ u : (A ∪ B : Finset ι), Ω u.1) ≃ (∀ i : A, Ω i.1) × (∀ j : B, Ω j.1) :=
    { toFun := fun ωAB ↦ (projA ωAB, projB ωAB)
      invFun := fun pair u ↦
        if hu : u.1 ∈ A then pair.1 ⟨u.1, hu⟩
        else pair.2 ⟨u.1, (Finset.mem_union.mp u.2).resolve_left hu⟩
      left_inv := fun ωAB ↦ by funext ⟨u, hu⟩; by_cases huA : u ∈ A <;> simp [projA, projB, huA]
      right_inv := fun ⟨ωA, ωB⟩ ↦ by
        ext ⟨i, hi⟩
        · simp [projA, hi]
        · simp [projB, Finset.disjoint_right.mp hDisj hi] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ωA _ ↦ Finset.sum_congr rfl fun ωB _ ↦ ?_
  have heA : projA (e.symm (ωA, ωB)) = ωA := (Prod.mk.inj (e.apply_symm_apply (ωA, ωB))).1
  have heB : projB (e.symm (ωA, ωB)) = ωB := (Prod.mk.inj (e.apply_symm_apply (ωA, ωB))).2
  change (PMF.pi (fun u : (A ∪ B : Finset ι) ↦ p u.1) (e.symm (ωA, ωB))).toReal *
      φ (projA (e.symm (ωA, ωB))) (projB (e.symm (ωA, ωB))) = _
  rw [heA, heB, toReal_pi_apply, toReal_pi_apply, toReal_pi_apply]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : ↥(A ∪ B) ↦ u.1 ∈ A)]
  congr 1
  · let eA : A ≃ {u : ↥(A ∪ B) // u ∈ Finset.univ.filter (fun u : ↥(A ∪ B) ↦ u.1 ∈ A)} :=
      { toFun := fun i ↦ ⟨⟨i.1, Finset.mem_union_left B i.2⟩, by simp [i.2]⟩
        invFun := fun u ↦ ⟨u.1.1, (Finset.mem_filter.mp u.2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← Finset.prod_coe_sort, ← Equiv.prod_comp eA]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (p i.1 (projA (e.symm (ωA, ωB)) i)).toReal = _
    rw [heA]
  · let eB : B ≃ {u : ↥(A ∪ B) // u ∈ Finset.univ.filter (fun u : ↥(A ∪ B) ↦ u.1 ∉ A)} :=
      { toFun := fun j ↦ ⟨⟨j.1, Finset.mem_union_right A j.2⟩,
          by simp [Finset.disjoint_right.mp hDisj j.2]⟩
        invFun := fun u ↦ ⟨u.1.1,
          (Finset.mem_union.mp u.1.2).resolve_left (Finset.mem_filter.mp u.2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← Finset.prod_coe_sort, ← Equiv.prod_comp eB]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change (p j.1 (projB (e.symm (ωA, ωB)) j)).toReal = _
    rw [heB]

private lemma expect_missCand_eq
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) {D : Finset (AsyncIdx L)}
    (S : Finset (AsyncIdx L)) (hSD : S ⊆ D)
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    (cand : AsyncCand E₁ E₂ D) (hc : candAgreeSet gU wU cand = S) :
    pmfExpect (PMF.pi fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF) (fun CD ↦
      ∑ y : Fin (N * L + T₂) → Y, by
        classical
        exact if asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gU
            (fun u : S ↦ CD ⟨u.1, hSD u.2⟩ ⟨gU u.1, wU u.1⟩) y <
            asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWordsD CD cand) y
        then (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
          (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
        else 0) =
      missSum W E₁ E₂ idle₁ idle₂ T₂ S hSD prior cand.1 gU := by
  classical
  let _ : DecidableEq G₁ := Classical.decEq G₁
  let _ : DecidableEq G₂ := Classical.decEq G₂
  rw [pmfExpect_eq_sum, missSum_def]
  let q : ∀ p : SlotIdx E₁ E₂ D, PMF (AsyncWord X₁ X₂ N L p.1.1) :=
    fun p ↦ (asyncEns E₁ E₂ p.1.1).wordPMF p.2.1
  let fA : S → SlotIdx E₁ E₂ D := fun u ↦ ⟨⟨u.1, hSD u.2⟩, ⟨gU u.1, wU u.1⟩⟩
  let fB : (D \ S : Finset (AsyncIdx L)) → SlotIdx E₁ E₂ D :=
    fun u ↦ ⟨⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩, ⟨gU u.1, wU u.1⟩⟩
  let fC : (D \ S : Finset (AsyncIdx L)) → SlotIdx E₁ E₂ D :=
    fun u ↦ ⟨⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩,
      ⟨cand.1 u.1, cand.2 ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩⟩⟩
  let A : Finset (SlotIdx E₁ E₂ D) := Finset.univ.image fA
  let B : Finset (SlotIdx E₁ E₂ D) := Finset.univ.image fB
  let C : Finset (SlotIdx E₁ E₂ D) := Finset.univ.image fC
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun p hpA hpB ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hpA
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hpB
    have huv : u.1 = v.1 := congrArg (fun p : SlotIdx E₁ E₂ D ↦ p.1.1) hv.symm
    exact (Finset.mem_sdiff.mp v.2).2 (huv ▸ u.2)
  have hAC : Disjoint A C := Finset.disjoint_left.mpr fun p hpA hpC ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hpA
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hpC
    have huv : u.1 = v.1 := congrArg (fun p : SlotIdx E₁ E₂ D ↦ p.1.1) hv.symm
    exact (Finset.mem_sdiff.mp v.2).2 (huv ▸ u.2)
  have hBC : Disjoint B C := Finset.disjoint_left.mpr fun p hpB hpC ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hpB
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hpC
    have huv : u = v := Subtype.ext (congrArg (fun p : SlotIdx E₁ E₂ D ↦ p.1.1) hv.symm)
    rw [huv] at hv
    have hmsg : (⟨cand.1 v.1, cand.2 ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩⟩ :
        MsgCode (asyncEns E₁ E₂ v.1)) = ⟨gU v.1, wU v.1⟩ :=
      eq_of_heq (Sigma.ext_iff.mp hv).2
    have hv_agree : v.1 ∈ candAgreeSet gU wU cand :=
      (mem_candAgreeSet_iff gU wU cand v.1).mpr ⟨(Finset.mem_sdiff.mp v.2).1, hmsg⟩
    rw [hc] at hv_agree
    exact (Finset.mem_sdiff.mp v.2).2 hv_agree
  let eA : (∀ u : S, AsyncWord X₁ X₂ N L u.1) ≃
      (∀ p : A, AsyncWord X₁ X₂ N L p.1.1.1) :=
    { toFun := fun xS p ↦ xS ⟨p.1.1.1, by
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp p.2; rw [← hu]; exact u.2⟩
      invFun := fun ωA u ↦ ωA ⟨fA u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ωA ↦ by
        funext ⟨p, hp⟩; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp; rfl }
  let eB : (∀ u : (D \ S : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1) ≃
      (∀ p : B, AsyncWord X₁ X₂ N L p.1.1.1) :=
    { toFun := fun xDS p ↦ xDS ⟨p.1.1.1, by
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp p.2; rw [← hu]; exact u.2⟩
      invFun := fun ωB u ↦ ωB ⟨fB u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ωB ↦ by
        funext ⟨p, hp⟩; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp; rfl }
  let eC : (∀ u : (D \ S : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1) ≃
      (∀ p : C, AsyncWord X₁ X₂ N L p.1.1.1) :=
    { toFun := fun xDS p ↦ xDS ⟨p.1.1.1, by
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp p.2; rw [← hu]; exact u.2⟩
      invFun := fun ωC u ↦ ωC ⟨fC u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ωC ↦ by
        funext ⟨p, hp⟩; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp; rfl }
  let φ : (∀ p : ↥(A ∪ C), AsyncWord X₁ X₂ N L p.1.1.1) →
      (∀ p : B, AsyncWord X₁ X₂ N L p.1.1.1) → ℝ := fun ωAC ωB ↦
    let xS := eA.symm (fun p : A ↦ ωAC ⟨p.1, Finset.mem_union_left C p.2⟩)
    let xDS_c := eC.symm (fun p : C ↦ ωAC ⟨p.1, Finset.mem_union_right A p.2⟩)
    let xDS_t := eB.symm ωB
    ∑ y : Fin (N * L + T₂) → Y,
      if asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gU xS y <
          asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
            (combineSubsetSplit hSD xS xDS_c) y
      then (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
        (combineSubsetSplit hSD xS xDS_t) y).toReal
      else 0
  have hrew0 : (∑ CD : AsyncBookD E₁ E₂ D,
      (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF) CD).toReal *
        ∑ y : Fin (N * L + T₂) → Y,
          if asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gU
              (fun u : S ↦ CD ⟨u.1, hSD u.2⟩ ⟨gU u.1, wU u.1⟩) y <
              asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWordsD CD cand) y
          then (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
            (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
          else 0) =
      ∑ ω : ∀ p : SlotIdx E₁ E₂ D, AsyncWord X₁ X₂ N L p.1.1,
        (PMF.pi q ω).toReal * φ (fun p : ↥(A ∪ C) ↦ ω p.1) (fun p : B ↦ ω p.1) := by
    rw [← Equiv.sum_comp (bookDEquiv E₁ E₂ D).symm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [toReal_pi_bookDEquiv]; congr 1
    dsimp only [φ]
    have hxS : (fun u : S ↦ (bookDEquiv E₁ E₂ D).symm ω ⟨u.1, hSD u.2⟩ ⟨gU u.1, wU u.1⟩) =
        eA.symm (fun p : A ↦ ω p.1) := by
      funext u; rw [bookDEquiv_symm_apply]; rfl
    have hxD : (fun u : D ↦ (bookDEquiv E₁ E₂ D).symm ω u ⟨gU u.1, wU u.1⟩) =
        combineSubsetSplit hSD (eA.symm (fun p : A ↦ ω p.1))
          (eB.symm (fun p : B ↦ ω p.1)) := by
      funext ⟨u, huD⟩
      by_cases huS : u ∈ S <;> simp [huS, eA, eB, bookDEquiv_symm_apply, fA, fB]
    have hcw : asyncCandWordsD ((bookDEquiv E₁ E₂ D).symm ω) cand =
        combineSubsetSplit hSD (eA.symm (fun p : A ↦ ω p.1))
          (eC.symm (fun p : C ↦ ω p.1)) := by
      funext ⟨u, huD⟩
      by_cases huS : u ∈ S
      · have hu_agr : u ∈ candAgreeSet gU wU cand := hc ▸ huS
        rw [candWordsD_eq_of_mem_candAgreeSet _ hu_agr]
        simp [huS, eA, bookDEquiv_symm_apply, fA]
      · simp [huS, asyncCandWordsD_apply, eC, bookDEquiv_symm_apply, fC]
    rw [hxS, hxD, hcw]
  rw [hrew0, sum_pi_toReal_disjoint_sets q (Finset.disjoint_union_left.mpr ⟨hAB, hBC.symm⟩) φ]
  have hmarg : ∀ ωAC : ∀ p : ↥(A ∪ C), AsyncWord X₁ X₂ N L p.1.1.1,
      (∑ ωB : ∀ p : B, AsyncWord X₁ X₂ N L p.1.1.1,
        (PMF.pi (fun p : ↥(A ∪ C) ↦ q p.1) ωAC).toReal *
          (PMF.pi (fun p : B ↦ q p.1) ωB).toReal * φ ωAC ωB) =
      (PMF.pi (fun p : ↥(A ∪ C) ↦ q p.1) ωAC).toReal *
        ∑ y : Fin (N * L + T₂) → Y,
          (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gU
            (eA.symm fun p : A ↦ ωAC ⟨p.1, Finset.mem_union_left C p.2⟩) y).toReal *
            if asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gU
                (eA.symm fun p : A ↦ ωAC ⟨p.1, Finset.mem_union_left C p.2⟩) y <
                asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
                  (combineSubsetSplit hSD
                    (eA.symm fun p : A ↦ ωAC ⟨p.1, Finset.mem_union_left C p.2⟩)
                    (eC.symm fun p : C ↦ ωAC ⟨p.1, Finset.mem_union_right A p.2⟩)) y
            then 1 else 0 := by
    intro ωAC
    let xS := eA.symm (fun p : A ↦ ωAC ⟨p.1, Finset.mem_union_left C p.2⟩)
    let xDS_c := eC.symm (fun p : C ↦ ωAC ⟨p.1, Finset.mem_union_right A p.2⟩)
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [← Equiv.sum_comp eB]
    have hpB : ∀ xDS : ∀ u : (D \ S : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1,
        (PMF.pi (fun p : B ↦ q p.1) (eB xDS)).toReal =
          (PMF.pi (fun u : (D \ S : Finset (AsyncIdx L)) ↦
            (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xDS).toReal := by
      intro xDS; rw [toReal_pi_apply, toReal_pi_apply]
      let eIdx : (D \ S : Finset (AsyncIdx L)) ≃ B :=
        { toFun := fun u ↦ ⟨fB u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
          invFun := fun p ↦ ⟨p.1.1.1, by
            obtain ⟨u, _, hu⟩ := Finset.mem_image.mp p.2; rw [← hu]; exact u.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨p, hp⟩ ↦ by
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp; rfl }
      rw [← Equiv.prod_comp eIdx]; rfl
    simp_rw [hpB, φ, eB.symm_apply_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hlt : asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gU xS y <
        asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
          (combineSubsetSplit hSD xS xDS_c) y
    · dsimp only [xS, xDS_c] at hlt
      simp only [hlt, ↓reduceIte, mul_one]
      exact toReal_asyncSubsetOutPMF_marginal_subset W E₁ E₂ idle₁ idle₂ T₂ hSD gU xS y
    · dsimp only [xS, xDS_c] at hlt
      simp only [hlt, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hmarg]
  rw [sum_pi_toReal_union_split (fun p : SlotIdx E₁ E₂ D ↦ q p) hAC (fun ωA ωC ↦
    ∑ y : Fin (N * L + T₂) → Y,
      (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gU (eA.symm ωA) y).toReal *
        if asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gU (eA.symm ωA) y <
            asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
              (combineSubsetSplit hSD (eA.symm ωA) (eC.symm ωC)) y
        then 1 else 0),
    ← Equiv.sum_comp eA]
  have hswapC : ∀ xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1,
      (∑ ωC : ∀ p : C, AsyncWord X₁ X₂ N L p.1.1.1,
        (PMF.pi (fun p : A ↦ q p.1) (eA xS)).toReal *
          (PMF.pi (fun p : C ↦ q p.1) ωC).toReal *
          ∑ y : Fin (N * L + T₂) → Y,
            (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gU xS y).toReal *
              if asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gU xS y <
                  asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
                    (combineSubsetSplit hSD xS (eC.symm ωC)) y
              then 1 else 0) =
      ∑ xDS : ∀ u : (D \ S : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1,
        (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (cand.1 u.1))
            (combineSubsetSplit hSD xS xDS)).toReal *
          ∑ y : Fin (N * L + T₂) → Y,
            (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gU xS y).toReal *
              if asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gU xS y <
                  asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
                    (combineSubsetSplit hSD xS xDS) y
              then 1 else 0 := by
    intro xS
    rw [← Equiv.sum_comp eC]
    refine Finset.sum_congr rfl fun xDS _ ↦ ?_
    simp_rw [eC.symm_apply_apply]
    congr 1
    have hpA : (PMF.pi (fun p : A ↦ q p.1) (eA xS)).toReal =
        (PMF.pi (fun u : S ↦ (asyncEns E₁ E₂ u.1).wordPMF (cand.1 u.1)) xS).toReal := by
      rw [toReal_pi_apply, toReal_pi_apply]
      let eIdx : S ≃ A :=
        { toFun := fun u ↦ ⟨fA u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
          invFun := fun p ↦ ⟨p.1.1.1, by
            obtain ⟨u, _, hu⟩ := Finset.mem_image.mp p.2; rw [← hu]; exact u.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨p, hp⟩ ↦ by
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp; rfl }
      rw [← Equiv.prod_comp eIdx]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      have hgu : cand.1 u.1 = gU u.1 := fst_eq_of_mem_candAgreeSet (by rw [hc]; exact u.2)
      simp [eIdx, eA, q, fA, hgu]
    have hpC : (PMF.pi (fun p : C ↦ q p.1) (eC xDS)).toReal =
        (PMF.pi (fun u : (D \ S : Finset (AsyncIdx L)) ↦
          (asyncEns E₁ E₂ u.1).wordPMF (cand.1 u.1)) xDS).toReal := by
      rw [toReal_pi_apply, toReal_pi_apply]
      let eIdx : (D \ S : Finset (AsyncIdx L)) ≃ C :=
        { toFun := fun u ↦ ⟨fC u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
          invFun := fun p ↦ ⟨p.1.1.1, by
            obtain ⟨u, _, hu⟩ := Finset.mem_image.mp p.2; rw [← hu]; exact u.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨p, hp⟩ ↦ by
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp; rfl }
      rw [← Equiv.prod_comp eIdx]; rfl
    rw [hpA, hpC, toReal_pi_apply, toReal_pi_apply, toReal_pi_apply,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : D ↦ u.1 ∈ S)]
    congr 1
    · let eS' : S ≃ {u : D // u ∈ Finset.univ.filter (fun u : D ↦ u.1 ∈ S)} :=
        { toFun := fun u ↦ ⟨⟨u.1, hSD u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
          invFun := fun u ↦ ⟨u.1.1, (Finset.mem_filter.mp u.2).2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Finset.prod_coe_sort (Finset.univ.filter (fun u : D ↦ u.1 ∈ S)),
        ← Equiv.prod_comp eS']
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      change ((asyncEns E₁ E₂ u.1).wordPMF (cand.1 u.1) (xS u)).toReal =
        ((asyncEns E₁ E₂ u.1).wordPMF (cand.1 u.1)
          (combineSubsetSplit hSD xS xDS ⟨u.1, hSD u.2⟩)).toReal
      rw [combineSubsetSplit_of_mem hSD xS xDS ⟨u.1, hSD u.2⟩ u.2]
    · let eDS' : (D \ S : Finset (AsyncIdx L)) ≃
          {u : D // u ∈ Finset.univ.filter (fun u : D ↦ u.1 ∉ S)} :=
        { toFun := fun u ↦ ⟨⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp u.2).2⟩⟩
          invFun := fun u ↦ ⟨u.1.1, Finset.mem_sdiff.mpr ⟨u.1.2, (Finset.mem_filter.mp u.2).2⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Finset.prod_coe_sort (Finset.univ.filter (fun u : D ↦ u.1 ∉ S)),
        ← Equiv.prod_comp eDS']
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      change ((asyncEns E₁ E₂ u.1).wordPMF (cand.1 u.1) (xDS u)).toReal =
        ((asyncEns E₁ E₂ u.1).wordPMF (cand.1 u.1)
          (combineSubsetSplit hSD xS xDS ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩)).toReal
      rw [combineSubsetSplit_of_notMem hSD xS xDS ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩
        (Finset.mem_sdiff.mp u.2).2]
  simp_rw [eA.symm_apply_apply, hswapC]
  let eSplit : (∀ u : D, AsyncWord X₁ X₂ N L u.1) ≃
      (∀ u : S, AsyncWord X₁ X₂ N L u.1) ×
        (∀ u : (D \ S : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1) :=
    { toFun := fun xD ↦
        (fun u ↦ xD ⟨u.1, hSD u.2⟩, fun u ↦ xD ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩)
      invFun := fun p ↦ combineSubsetSplit hSD p.1 p.2
      left_inv := fun xD ↦ by
        funext ⟨u, huD⟩; by_cases huS : u ∈ S <;> simp [huS]
      right_inv := fun ⟨xS, xDS⟩ ↦ by
        ext ⟨u, hu⟩
        · simp [hu]
        · simp [(Finset.mem_sdiff.mp hu).2] }
  conv_rhs => rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xS _ ↦ Finset.sum_congr rfl fun xDS _ ↦ ?_
  have he1 : (fun u : S ↦ eSplit.symm (xS, xDS) ⟨u.1, hSD u.2⟩) = xS :=
    (Prod.mk.inj (eSplit.apply_symm_apply (xS, xDS))).1
  have he2 : eSplit.symm (xS, xDS) = combineSubsetSplit hSD xS xDS := rfl
  simp_rw [he1, he2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Miss-detection event where an operation-region candidate matching `(g_U, w_U)` on `S ⊆ D`
surpasses the optimal subset threshold `asyncThresh` on `S`. -/
def missCond
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) {D : Finset (AsyncIdx L)}
    (S : Finset (AsyncIdx L)) (hSD : S ⊆ D)
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    (CD : AsyncBookD E₁ E₂ D) (y : Fin (N * L + T₂) → Y) : Prop :=
  ∃ cand : AsyncCand E₁ E₂ D, cand.1 ∈ P_D.op ∧ candAgreeSet gU wU cand = S ∧
    asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gU
        (fun u : S ↦ CD ⟨u.1, hSD u.2⟩ ⟨gU u.1, wU u.1⟩) y <
      asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWordsD CD cand) y

theorem missCond_iff
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) {D : Finset (AsyncIdx L)}
    (S : Finset (AsyncIdx L)) (hSD : S ⊆ D)
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    (CD : AsyncBookD E₁ E₂ D) (y : Fin (N * L + T₂) → Y) :
    missCond W E₁ E₂ idle₁ idle₂ T₂ S hSD P_D prior gU wU CD y ↔
      ∃ cand : AsyncCand E₁ E₂ D, cand.1 ∈ P_D.op ∧ candAgreeSet gU wU cand = S ∧
        asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gU
            (fun u : S ↦ CD ⟨u.1, hSD u.2⟩ ⟨gU u.1, wU u.1⟩) y <
          asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWordsD CD cand) y := by
  rw [missCond]

/-- Change-of-measure miss-detection expectation bound for subset `S ⊆ D`. -/
theorem expect_missSub_le
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [DecidableEq G₁] [DecidableEq G₂]
    [Fintype Y]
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
          exact if missCond W E₁ E₂ idle₁ idle₂ T₂ S hSD P_D prior gU wU CD y then
            (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
              (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
          else 0) ≤
      ∑ gOp ∈ P_D.op.filter (fun gOp ↦ ∀ u ∈ S, gOp u = gU u),
        (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S, (asyncEns E₁ E₂ u).rate (gOp u)) *
          missSum W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gOp gU := by
  classical
  let validCands : Finset (AsyncCand E₁ E₂ D) :=
    Finset.univ.filter fun cand ↦ cand.1 ∈ P_D.op ∧ candAgreeSet gU wU cand = S
  calc
    pmfExpect (PMF.pi fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF) (fun CD ↦
        ∑ y : Fin (N * L + T₂) → Y,
          if missCond W E₁ E₂ idle₁ idle₂ T₂ S hSD P_D prior gU wU CD y then
            (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
              (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
          else 0)
      ≤ pmfExpect (PMF.pi fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF) (fun CD ↦
          ∑ cand ∈ validCands, ∑ y : Fin (N * L + T₂) → Y,
            if asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gU
                (fun u : S ↦ CD ⟨u.1, hSD u.2⟩ ⟨gU u.1, wU u.1⟩) y <
                asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWordsD CD cand) y
            then (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
              (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
            else 0) := by
          refine pmfExpect_mono _ fun CD ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun y _ ↦ ?_
          have heqv : missCond W E₁ E₂ idle₁ idle₂ T₂ S hSD P_D prior gU wU CD y ↔
              ∃ cand ∈ validCands,
                asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gU
                    (fun u : S ↦ CD ⟨u.1, hSD u.2⟩ ⟨gU u.1, wU u.1⟩) y <
                  asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1
                    (asyncCandWordsD CD cand) y := by
            rw [missCond_iff]
            refine exists_congr fun cand ↦ ?_
            rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; tauto
          rw [if_congr heqv rfl rfl]
          exact async_ite_exists_mem_le_sum validCands _ ENNReal.toReal_nonneg
    _ = ∑ cand ∈ validCands, missSum W E₁ E₂ idle₁ idle₂ T₂ S hSD prior cand.1 gU := by
          rw [pmfExpect_finset_sum]
          refine Finset.sum_congr rfl fun cand hc ↦ ?_
          exact expect_missCand_eq W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU wU cand
            (Finset.mem_filter.mp hc).2.2
    _ ≤ ∑ gOp ∈ P_D.op.filter (fun gOp ↦ ∀ u ∈ S, gOp u = gU u),
          (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S, (asyncEns E₁ E₂ u).rate (gOp u)) *
            missSum W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gOp gU :=
          sum_agreeCand_le E₁ E₂ S hSD P_D.op gU wU
            (fun gOp ↦ missSum W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gOp gU)
            fun gOp _ _ ↦ by
              rw [missSum_def]
              exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
                split_ifs <;> positivity

/-- Generic union bound over a finite family `s` of collision or miss predicates evaluated on
restricted true codewords `xD`. -/
theorem sum_bookD_exists_mem_le {β : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) {D : Finset (AsyncIdx L)}
    (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    (s : Finset β)
    (P : (∀ u : D, AsyncWord X₁ X₂ N L u.1) → (Fin (N * L + T₂) → Y) → Prop)
    (Q : β → (∀ u : D, AsyncWord X₁ X₂ N L u.1) → (Fin (N * L + T₂) → Y) → Prop)
    [∀ xD y, Decidable (P xD y)]
    (hP : ∀ xD y, P xD y → ∃ b ∈ s, Q b xD y) :
    pmfExpect (PMF.pi fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF)
        (fun CD ↦ ∑ y : Fin (N * L + T₂) → Y,
          if P (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y then
            (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
              (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
          else 0) ≤
      ∑ b ∈ s, ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
        (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
          (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
          by classical exact if Q b xD y then 1 else 0 := by
  classical
  rw [sum_bookD_trueWords E₁ E₂ D gU wU (fun xD ↦ ∑ y : Fin (N * L + T₂) → Y,
    if P xD y then (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal else 0)]
  calc
    (∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1,
        (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
          ∑ y : Fin (N * L + T₂) → Y,
            if P xD y then (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal else 0)
      ≤ ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1,
          (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
            ∑ y : Fin (N * L + T₂) → Y, ∑ b ∈ s,
              if Q b xD y then (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal
              else 0 := by
          refine Finset.sum_le_sum fun xD _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun y _ ↦ ?_) ENNReal.toReal_nonneg
          by_cases hp : P xD y
          · simp only [hp, ↓reduceIte]
            calc
              (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal
                = if ∃ b ∈ s, Q b xD y then
                    (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal else 0 := by
                    simp [hP xD y hp]
              _ ≤ ∑ b ∈ s, if Q b xD y then
                    (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal else 0 :=
                    async_ite_exists_mem_le_sum s (fun b ↦ Q b xD y) ENNReal.toReal_nonneg
          · simp only [hp, ↓reduceIte]
            exact Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity
    _ = _ := by
          simp_rw [Finset.mul_sum]
          conv_lhs => arg 2; ext xD; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun xD _ ↦
            Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> ring

/-- Per-vector conditional error expectation upper bound for asynchronous sub-decoder `D_D`. -/
def subDecoderDCondErrBound [Fintype X₁] [Fintype X₂]
    [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L) : ℝ := by
  classical
  exact
    (if gU ∈ P_D.op then
      (∑ S ∈ D.ssubsets.attach,
        (incSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1 P_D prior gU +
          ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
              (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
            collSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
              prior gU gTildeU)) +
      ∑ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
        collSum W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gU gTildeU
    else 0) +
    (if gU ∈ P_D.margin ∪ P_D.collision then
      ∑ S ∈ D.ssubsets.attach,
        ∑ gOp ∈ P_D.op.filter (fun gOp ↦ ∀ u ∈ S.1, gOp u = gU u),
          (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S.1, (asyncEns E₁ E₂ u).rate (gOp u)) *
            missSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
              prior gOp gU
    else 0) +
    (if gU ∈ P_D.collision then
      ∑ gOp ∈ P_D.op.filter (fun gOp ↦ ∀ u ∈ D, gOp u = gU u),
        missSum W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gOp gU
    else 0)

lemma subDecoderDCondErrBound_def [Fintype X₁] [Fintype X₂]
    [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L) :
    subDecoderDCondErrBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU = by
      classical
      exact
        (if gU ∈ P_D.op then
          (∑ S ∈ D.ssubsets.attach,
            (incSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1 P_D prior gU +
              ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
                  (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
                collSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                  prior gU gTildeU)) +
          ∑ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
            collSum W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gU gTildeU
        else 0) +
        (if gU ∈ P_D.margin ∪ P_D.collision then
          ∑ S ∈ D.ssubsets.attach,
            ∑ gOp ∈ P_D.op.filter (fun gOp ↦ ∀ u ∈ S.1, gOp u = gU u),
              (2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S.1, (asyncEns E₁ E₂ u).rate (gOp u)) *
                missSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                  prior gOp gU
        else 0) +
        (if gU ∈ P_D.collision then
          ∑ gOp ∈ P_D.op.filter (fun gOp ↦ ∀ u ∈ D, gOp u = gU u),
            missSum W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gOp gU
        else 0) := by
  rw [subDecoderDCondErrBound]

private def opQCS
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L)
    (S : Finset (AsyncIdx L)) (gTildeU : AsyncCodeVec G₁ G₂ L)
    (xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1) (y : Fin (N * L + T₂) → Y) : Prop :=
  if hSD : S ⊆ D then
    asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y ≤
      asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gTildeU (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) y
  else False

private lemma opQCS_def
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L)
    (S : Finset (AsyncIdx L)) (gTildeU : AsyncCodeVec G₁ G₂ L)
    (xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1) (y : Fin (N * L + T₂) → Y) :
    opQCS W E₁ E₂ idle₁ idle₂ T₂ D prior gU S gTildeU xD y =
      if hSD : S ⊆ D then
        asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y ≤
          asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gTildeU (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) y
      else False := by
  rw [opQCS]

private def opPCS
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L)
    (S : Finset (AsyncIdx L))
    (xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1) (y : Fin (N * L + T₂) → Y) : Prop :=
  ∃ gTildeU : AsyncCodeVec G₁ G₂ L,
    (gTildeU ∈ P_D.margin ∨ gTildeU ∈ P_D.collision) ∧ (∀ u ∈ S, gTildeU u = gU u) ∧
      opQCS W E₁ E₂ idle₁ idle₂ T₂ D prior gU S gTildeU xD y

private def opQCD
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU gTildeU : AsyncCodeVec G₁ G₂ L)
    (xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1) (y : Fin (N * L + T₂) → Y) : Prop :=
  asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y ≤
    asyncThresh W E₁ E₂ idle₁ idle₂ T₂ D prior gTildeU xD y

private lemma opQCD_def
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU gTildeU : AsyncCodeVec G₁ G₂ L)
    (xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1) (y : Fin (N * L + T₂) → Y) :
    opQCD W E₁ E₂ idle₁ idle₂ T₂ D prior gU gTildeU xD y =
      (asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y ≤
        asyncThresh W E₁ E₂ idle₁ idle₂ T₂ D prior gTildeU xD y) := by
  rw [opQCD]

private def opPCD
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L)
    (xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1) (y : Fin (N * L + T₂) → Y) : Prop :=
  ∃ gTildeU ∈ P_D.collision, (∀ u ∈ D, gTildeU u = gU u) ∧
    opQCD W E₁ E₂ idle₁ idle₂ T₂ D prior gU gTildeU xD y

private lemma pmfExpect_subDecoderDCondErr_op_split
    [Finite X₁] [Finite X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    (hop : gU ∈ P_D.op) :
    pmfExpect (PMF.pi fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF) (fun CD ↦
        ∑ y : Fin (N * L + T₂) → Y, by
          classical
          exact if regionErrorEvent P_D gU (asyncRestrictPair D gU wU)
              (subDecoderDRuleD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y) then
            (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
              (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
          else 0) ≤
      pmfExpect (PMF.pi fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF) (fun CD ↦ by
        classical
        exact
          (∑ S ∈ D.ssubsets.attach,
            ((∑ y : Fin (N * L + T₂) → Y,
                if incCondSub W E₁ E₂ idle₁ idle₂ T₂ S.1 P_D prior gU wU CD y then
                  (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
                    (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
                else 0) +
              (∑ y : Fin (N * L + T₂) → Y,
                if opPCS W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU S.1
                    (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y then
                  (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
                    (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
                else 0))) +
          (∑ y : Fin (N * L + T₂) → Y,
            if opPCD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU
                (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y then
              (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
                (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
            else 0)) := by
  let _ : Fintype X₁ := Fintype.ofFinite X₁
  let _ : Fintype X₂ := Fintype.ofFinite X₂
  classical
  refine pmfExpect_mono _ fun CD ↦ ?_
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := D.ssubsets.attach), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  let wt := (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
    (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
  have hwt : 0 ≤ wt := ENNReal.toReal_nonneg
  have hsum_nonneg : ∀ S ∈ D.ssubsets.attach,
      0 ≤ (if incCondSub W E₁ E₂ idle₁ idle₂ T₂ S.1 P_D prior gU wU CD y then wt else 0) +
        (if opPCS W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU S.1
            (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y then wt else 0) :=
    fun _ _ ↦ add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  by_cases herr : regionErrorEvent P_D gU (asyncRestrictPair D gU wU)
      (subDecoderDRuleD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y)
  · simp only [herr, ↓reduceIte]
    rw [regionErrorEvent_of_mem_op P_D hop] at herr
    let S_I := asyncConstraintSetD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y
    let trueCand : AsyncCand E₁ E₂ D := ⟨gU, fun u ↦ wU u.1⟩
    by_cases hmem : trueCand ∈ S_I
    · have hS : S_I.Nonempty := ⟨trueCand, hmem⟩
      let score : AsyncCand E₁ E₂ D → ℝ := fun cand ↦
        asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior cand.1 (asyncCandWordsD CD cand) y
      let candHat := finsetArgmax S_I hS score
      have hdec : subDecoderDRuleD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y =
          .decoded (fun u : D ↦ ⟨candHat.1 u.1, candHat.2 u⟩) := by
        rw [subDecoderDRuleD_def]; dsimp only
        split_ifs with hS' <;> [rfl; exact False.elim (hS' hS)]
      rw [hdec] at herr
      have hne_pair : (fun u : D ↦
          (⟨candHat.1 u.1, candHat.2 u⟩ : MsgCode (asyncEns E₁ E₂ u.1))) ≠
          asyncRestrictPair D gU wU :=
        fun h ↦ herr (congrArg _ h)
      have hne_D : candAgreeSet gU wU candHat ≠ D :=
        fun h ↦ hne_pair ((candAgreeSet_eq_self_iff gU wU candHat).mp h)
      have hS_ssub : candAgreeSet gU wU candHat ∈ D.ssubsets :=
        Finset.mem_ssubsets.mpr (ssubset_iff_subset_ne.mpr
          ⟨candAgreeSet_subset gU wU candHat, hne_D⟩)
      have hmax := (mem_asyncConstraintSetD_iff W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y
        candHat).mp (finsetArgmax_mem S_I hS score)
      have hle_score : asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU
            (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y ≤
          asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior candHat.1
            (asyncCandWordsD CD candHat) y := by
        have hs := le_score_finsetArgmax S_I hS score hmem
        dsimp only [score, trueCand] at hs
        have hwords : asyncCandWordsD CD trueCand = fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩ := by
          funext u; rw [asyncCandWordsD_apply]
        rw [hwords] at hs
        exact hs
      have hinc : incCondSub W E₁ E₂ idle₁ idle₂ T₂
          (candAgreeSet gU wU candHat) P_D prior gU wU CD y :=
        (incCondSub_iff W E₁ E₂ idle₁ idle₂ T₂
          (candAgreeSet gU wU candHat) P_D prior gU wU CD y).mpr
          ⟨candHat, hmax.1, rfl, hle_score⟩
      have hle_S : wt ≤ ∑ S ∈ D.ssubsets.attach,
          ((if incCondSub W E₁ E₂ idle₁ idle₂ T₂ S.1 P_D prior gU wU CD y then wt else 0) +
            (if opPCS W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU S.1
                (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y then wt else 0)) := by
        calc
          wt ≤ (if incCondSub W E₁ E₂ idle₁ idle₂ T₂ (candAgreeSet gU wU candHat)
                P_D prior gU wU CD y then wt else 0) +
              (if opPCS W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU (candAgreeSet gU wU candHat)
                  (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y then wt else 0) := by
                simp only [hinc, ↓reduceIte]; split_ifs <;> linarith
          _ ≤ _ := Finset.single_le_sum hsum_nonneg (Finset.mem_attach _ ⟨_, hS_ssub⟩)
      exact le_trans hle_S (le_add_of_nonneg_right (by split_ifs <;> positivity))
    · rw [mem_asyncConstraintSetD_iff] at hmem; push Not at hmem
      have hfail := hmem hop
      by_cases hSub : ∀ (S : Finset (AsyncIdx L)) (hS : S ⊂ D),
          ∀ gTildeU, (gTildeU ∈ P_D.margin ∨ gTildeU ∈ P_D.collision) →
            (∀ u ∈ S, gTildeU u = trueCand.1 u) →
            asyncThresh W E₁ E₂ idle₁ idle₂ T₂ S prior gTildeU
                (fun u : S ↦ asyncCandWordsD CD trueCand ⟨u.1, hS.1 u.2⟩) y <
              asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior trueCand.1
                (asyncCandWordsD CD trueCand) y
      · obtain ⟨gTildeU, hgT, heq, hle⟩ := hfail hSub
        have hwords : asyncCandWordsD CD trueCand = fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩ := by
          funext u; rw [asyncCandWordsD_apply]
        have hpcd : opPCD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU
            (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y :=
          ⟨gTildeU, hgT, heq, by rw [opQCD_def, ← hwords]; exact hle⟩
        simp only [hpcd, ↓reduceIte]
        exact le_add_of_nonneg_left (Finset.sum_nonneg hsum_nonneg)
      · push Not at hSub
        obtain ⟨S, hS, gTildeU, hgT, heq, hle⟩ := hSub
        have hwordsS : (fun u : S ↦ asyncCandWordsD CD trueCand ⟨u.1, hS.1 u.2⟩) =
            fun u : S ↦ CD ⟨u.1, hS.1 u.2⟩ ⟨gU u.1, wU u.1⟩ := by
          funext u; rw [asyncCandWordsD_apply]
        have hwordsD : asyncCandWordsD CD trueCand = fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩ := by
          funext u; rw [asyncCandWordsD_apply]
        have hpcs : opPCS W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU S
            (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y :=
          ⟨gTildeU, hgT, heq, by
            rw [opQCS_def]
            simp only [hS.1, ↓reduceDIte]
            simpa [hwordsS, hwordsD] using hle⟩
        have hle_S : wt ≤ ∑ S ∈ D.ssubsets.attach,
            ((if incCondSub W E₁ E₂ idle₁ idle₂ T₂ S.1 P_D prior gU wU CD y then wt else 0) +
              (if opPCS W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU S.1
                  (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y then wt else 0)) := by
          calc
            wt ≤ (if incCondSub W E₁ E₂ idle₁ idle₂ T₂ S P_D prior gU wU CD y
                  then wt else 0) +
                (if opPCS W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU S
                    (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y then wt else 0) := by
                  simp only [hpcs, ↓reduceIte]; split_ifs <;> linarith
            _ ≤ _ := Finset.single_le_sum hsum_nonneg
                  (Finset.mem_attach _ ⟨S, Finset.mem_ssubsets.mpr hS⟩)
        exact le_trans hle_S (le_add_of_nonneg_right (by split_ifs <;> positivity))
  · simp only [herr, ↓reduceIte]
    exact add_nonneg (Finset.sum_nonneg hsum_nonneg) (by split_ifs <;> positivity)

/-- Ensemble conditional error expectation bound for `g_U ∈ P_D.op`. -/
theorem pmfExpect_subDecoderDCondErr_op_le
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    (hop : gU ∈ P_D.op) :
    pmfExpect (PMF.pi fun u : D ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF) (fun CD ↦
        ∑ y : Fin (N * L + T₂) → Y, by
          classical
          exact if regionErrorEvent P_D gU (asyncRestrictPair D gU wU)
              (subDecoderDRuleD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior CD y) then
            (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
              (fun u : D ↦ CD u ⟨gU u.1, wU u.1⟩) y).toReal
          else 0) ≤
      (by
        classical
        exact
          (∑ S ∈ D.ssubsets.attach,
            (incSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1 P_D prior gU +
              ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
                  (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
                collSum W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
                  prior gU gTildeU)) +
          ∑ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
            collSum W E₁ E₂ idle₁ idle₂ T₂ D Finset.Subset.rfl prior gU gTildeU) := by
  classical
  have h1 := pmfExpect_subDecoderDCondErr_op_split W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU wU hop
  refine le_trans h1 ?_
  rw [pmfExpect_add, pmfExpect_finset_sum]
  refine add_le_add (Finset.sum_le_sum fun S _ ↦ ?_) ?_
  · rw [pmfExpect_add]
    refine add_le_add (expect_incSub_le W E₁ E₂ idle₁ idle₂ T₂ S.1
      (Finset.mem_ssubsets.mp S.2).1 P_D prior gU wU) ?_
    have hcs := sum_bookD_exists_mem_le W E₁ E₂ idle₁ idle₂ T₂ gU wU
      ((P_D.margin ∪ P_D.collision).filter fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u)
      (opPCS W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU S.1)
      (opQCS W E₁ E₂ idle₁ idle₂ T₂ D prior gU S.1)
      (fun _ _ h ↦ by
        obtain ⟨gT, hgT, heq, hq⟩ := h
        exact ⟨gT, Finset.mem_filter.mpr ⟨Finset.mem_union.mpr hgT, heq⟩, hq⟩)
    refine le_trans hcs (Finset.sum_le_sum fun gTildeU _ ↦ ?_)
    rw [collSum_def]
    refine Finset.sum_le_sum fun xD _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    simp only [opQCS_def, (Finset.mem_ssubsets.mp S.2).1, ↓reduceDIte]
    split_ifs <;> exact le_rfl
  · have hcd := sum_bookD_exists_mem_le W E₁ E₂ idle₁ idle₂ T₂ gU wU
      (P_D.collision.filter fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u)
      (opPCD W E₁ E₂ idle₁ idle₂ T₂ D P_D prior gU)
      (opQCD W E₁ E₂ idle₁ idle₂ T₂ D prior gU)
      (fun _ _ h ↦ by
        obtain ⟨gT, hgT, heq, hq⟩ := h
        exact ⟨gT, Finset.mem_filter.mpr ⟨hgT, heq⟩, hq⟩)
    refine le_trans hcd (Finset.sum_le_sum fun gTildeU _ ↦ ?_)
    rw [collSum_def]
    refine Finset.sum_le_sum fun xD _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    simp only [opQCD_def]
    split_ifs <;> exact le_rfl

end AsyncCasesHelpers

end Papers.arxiv_2511_17718

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Ye-Chao Liu, Sebastian Pokutta,
   "Convex semidefinite tensor optimization and quantum entanglement", arXiv:2511.05258,
   https://arxiv.org/abs/2511.05258v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05258.TensorRLTRecovery

/-!
# Tensor RLT Recovery of DPS Hierarchy Constraints

Formalization of Section 4.1.4 items `(a)–(c)` (`L1188–1194`) of *Convex semidefinite tensor
optimization and quantum entanglement* (`arXiv:2511.05258v2`) under standard Lean axioms:
- `(a)` Positivity (`dpsPosAtoms_linearized_posSemidef_iff`): linearizing
  `(ρ_A) ∪ (ρ_B)_{k ∈ [ℓ]}` recovers `ρ_{AB_{[ℓ]}} ⪰ 0`.
- `(c)` PPT (`dpsPPTSubsetAtoms_linearized_posSemidef_iff` and
  `dpsPPTAtoms_linearized_posSemidef_iff`): linearizing `(ρ_A) ∪ (ρ_B^⊤)_{k ∈ S} ∪ (ρ_B)_{k ∉ S}`
  (and prefix `[s]`) recovers `Tr_{B_S}(ρ_{AB_{[ℓ]}}) ⪰ 0`.
- `(b)` Partial-trace projection (`dpsTraceAtoms_two_linearized_eq_zero_iff`,
  `verbatim_L1191_counterexample`, `extPartialTrace_of_telescopic_rlt`): exact 2-term recovery at
  `ℓ = 2`, counterexample to the single-product `2^{ℓ-1}`-term expansion at `ℓ = 3`
  (`paperv2.tex:1191`), and general-`ℓ` telescopic RLT recovery from stepwise 2-term RLT equalities.
-/

public section

namespace Papers.arxiv_2511_05258

open scoped ComplexOrder Kronecker

section DPSConstraintRecovery

/-- Level-`ℓ` DPS base monomial `(ρ_A, ρ_B, ..., ρ_B)` (`ℓ` copies of mode `1 = B`). -/
@[expose] def dpsBaseWord (ℓ : ℕ) : List (BaseFactor (Fin 2)) :=
  .var 0 :: List.replicate ℓ (.var 1)

/-- Canonical index equivalence identifying `TensorIdx (baseWordDims ![d_A, d_B] (dpsBaseWord ℓ))`
with `BipartiteExtIdx d_A d_B ℓ`. -/
@[expose] def dpsBaseIdxEquiv (d_A d_B ℓ : ℕ) :
    TensorIdx (baseWordDims ![d_A, d_B] (dpsBaseWord ℓ)) ≃ BipartiteExtIdx d_A d_B ℓ where
  toFun σ :=
    (σ ⟨0, by simp [dpsBaseWord]⟩,
      fun k ↦ Fin.cast (by rw [baseWordDims_apply]; simp [dpsBaseWord])
        (σ ⟨k.1 + 1, by simp [dpsBaseWord, k.isLt]⟩))
  invFun p i :=
    match i with
    | ⟨0, _⟩ => p.1
    | ⟨k + 1, hv⟩ =>
      Fin.cast (by rw [baseWordDims_apply]; simp [dpsBaseWord])
        (p.2 ⟨k, by simpa [dpsBaseWord] using hv⟩)
  left_inv σ := funext fun ⟨i, hi⟩ ↦ by
    rcases i with _ | k <;> exact Fin.ext (by simp)
  right_inv _ := Prod.ext rfl (funext fun _ ↦ Fin.ext (by simp))

/-- Canonical index equivalence identifying `TensorIdx (baseWordDims ![d_A, d_B] (dpsBaseWord 1))`
with `Fin d_A × Fin d_B`. -/
@[expose] def dpsBaseOneEquiv (d_A d_B : ℕ) :
    TensorIdx (baseWordDims ![d_A, d_B] (dpsBaseWord 1)) ≃ Fin d_A × Fin d_B where
  toFun σ := (σ ⟨0, by decide⟩, σ ⟨1, by decide⟩)
  invFun p i := match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  left_inv σ := funext fun ⟨i, hi⟩ ↦ by
    rcases i with _ | _ | i
    · rfl
    · rfl
    · simp [dpsBaseWord] at hi
  right_inv _ := rfl

private def castDpsIdxEquiv (d_A d_B ℓ : ℕ) {s' : List (BaseFactor (Fin 2))}
    (hs : s' = dpsBaseWord ℓ) :
    TensorIdx (baseWordDims ![d_A, d_B] s') ≃ BipartiteExtIdx d_A d_B ℓ :=
  (tensorIdxCongr (congrArg List.length hs) fun i ↦ by subst hs; rfl).trans
    (dpsBaseIdxEquiv d_A d_B ℓ)

private lemma val_castDpsIdxEquiv_symm_zero (d_A d_B ℓ : ℕ) {s' : List (BaseFactor (Fin 2))}
    (hs : s' = dpsBaseWord ℓ) (p : BipartiteExtIdx d_A d_B ℓ) (hk : 0 < s'.length) :
    ((castDpsIdxEquiv d_A d_B ℓ hs).symm p ⟨0, hk⟩).1 = p.1.1 := by
  subst hs; simp [-Fin.mk_zero, -Fin.zero_eta, castDpsIdxEquiv, dpsBaseIdxEquiv]; rfl

private lemma val_castDpsIdxEquiv_symm_succ (d_A d_B ℓ : ℕ) {s' : List (BaseFactor (Fin 2))}
    (hs : s' = dpsBaseWord ℓ) (p : BipartiteExtIdx d_A d_B ℓ) (k : ℕ)
    (hk : k + 1 < s'.length) :
    ((castDpsIdxEquiv d_A d_B ℓ hs).symm p ⟨k + 1, hk⟩).1 =
      (p.2 ⟨k, by subst hs; simpa [dpsBaseWord] using hk⟩).1 := by
  subst hs; simp [castDpsIdxEquiv, dpsBaseIdxEquiv]

private lemma hermCongr_castDpsIdxEquiv (d_A d_B ℓ : ℕ)
    (X : ∀ u : List (BaseFactor (Fin 2)), HermTensorSpace (baseWordDims ![d_A, d_B] u))
    {s' : List (BaseFactor (Fin 2))} (hs : s' = dpsBaseWord ℓ) :
    hermCongr (castDpsIdxEquiv d_A d_B ℓ hs) (X s') =
      hermCongr (dpsBaseIdxEquiv d_A d_B ℓ) (X (dpsBaseWord ℓ)) := by
  subst hs
  ext p q
  simp only [toMatrix_hermCongr_apply, castDpsIdxEquiv, Equiv.symm_trans_apply]
  apply congrArg₂ (X (dpsBaseWord ℓ)).toMatrix <;> ext i <;> simp

private lemma posSemidef_hermPartialTraceSubset_of_eq_empty {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : ι → Type*} [∀ k, Fintype (α k)] {S_A : Finset ι} (hSA : S_A = ∅)
    (M : Matrix.HermFrobenius (∀ k, α k)) :
    (hermPartialTraceSubset S_A M).toMatrix.PosSemidef ↔ M.toMatrix.PosSemidef := by
  subst hSA
  let e : (∀ k : ↥((∅ : Finset ι)ᶜ : Finset ι), α k.1) ≃ (∀ k, α k) :=
    { toFun q k := q ⟨k, Finset.mem_compl.mpr (Finset.notMem_empty k)⟩
      invFun σ k := σ k.1, left_inv _ := rfl, right_inv _ := rfl }
  let huniq : Unique (∀ k : (∅ : Finset ι), α k.1) :=
    ⟨⟨fun k ↦ False.elim (Finset.notMem_empty k.1 k.2)⟩,
      fun _ ↦ funext fun k ↦ False.elim (Finset.notMem_empty k.1 k.2)⟩
  have hmat : (hermPartialTraceSubset (∅ : Finset ι) M).toMatrix = M.toMatrix.submatrix e e := by
    ext q₁ q₂
    rw [toMatrix_hermPartialTraceSubset_apply, sum_eq_of_unique huniq,
      Matrix.submatrix_apply]
    apply congrArg₂ M.toMatrix <;> ext k <;>
      simp [subsetSplitEquiv_symm_apply_not_mem _ _ (Finset.notMem_empty k), e]
  rw [hmat, Matrix.posSemidef_submatrix_equiv]

private lemma list_ofFn_const {α : Type*} :
    ∀ (n : ℕ) (x : α), List.ofFn (fun _ : Fin n ↦ x) = List.replicate n x
  | 0, _ => rfl
  | n + 1, x => by simp [List.ofFn_succ, list_ofFn_const n x]; rfl

/-- DPS Positivity atom list `(ρ_A) ∪ (ρ_B)_{k ∈ [ℓ]}` (`L1190`, item `(a)`). -/
@[expose] def dpsPosAtoms (ℓ : ℕ) : List (FactorAtom (Fin 2)) :=
  .pos 0 :: List.replicate ℓ (.pos 1)

/-- DPS subset-PPT atom list `(ρ_A)` followed by `ρ_B^⊤` on `k ∈ S` and `ρ_B` on `k ∉ S`. -/
@[expose] def dpsPPTSubsetAtoms (ℓ : ℕ) (S : Finset (Fin ℓ)) : List (FactorAtom (Fin 2)) :=
  .pos 0 :: List.ofFn fun k : Fin ℓ ↦ if k ∈ S then .transposePos 1 else .pos 1

/-- DPS prefix-PPT atom list `(ρ_A) ∪ (ρ_B^⊤)_{k ∈ [s]} ∪ (ρ_B)_{k ∈ [s+1:ℓ]}`
(`L1193`, item `(c)`). -/
@[expose] def dpsPPTAtoms (ℓ s : ℕ) : List (FactorAtom (Fin 2)) :=
  .pos 0 :: (List.replicate s (.transposePos 1) ++ List.replicate (ℓ - s) (.pos 1))

private def pptSubsetWord (ℓ : ℕ) (S : Finset (Fin ℓ)) : List (ExtFactor (Fin 2)) :=
  .var 0 :: List.ofFn fun k : Fin ℓ ↦ if k ∈ S then .transpose 1 else .var 1

private lemma expandFactorAtoms_ofFn_ppt :
    ∀ (m : ℕ) (P : Fin m → Prop) [DecidablePred P],
      expandFactorAtoms (List.ofFn fun k : Fin m ↦
        if P k then FactorAtom.transposePos (1 : Fin 2) else .pos 1) =
      [(1, List.ofFn fun k : Fin m ↦
        if P k then ExtFactor.transpose (1 : Fin 2) else .var 1)]
  | 0, _, _ => rfl
  | m + 1, P, _ => by
    rw [List.ofFn_succ, List.ofFn_succ]
    by_cases h0 : P 0
    · simp [h0, expandFactorAtoms_cons, expandFactorAtoms_ofFn_ppt m (fun k ↦ P k.succ)]
    · simp [h0, expandFactorAtoms_cons, expandFactorAtoms_ofFn_ppt m (fun k ↦ P k.succ)]

private lemma expandFactorAtoms_dpsPPTSubsetAtoms (ℓ : ℕ) (S : Finset (Fin ℓ)) :
    expandFactorAtoms (dpsPPTSubsetAtoms ℓ S) = [(1, pptSubsetWord ℓ S)] := by
  simp [dpsPPTSubsetAtoms, pptSubsetWord, expandFactorAtoms_cons,
    expandFactorAtoms_ofFn_ppt ℓ (· ∈ S)]

private lemma pptSubsetWord_toBase (ℓ : ℕ) (S : Finset (Fin ℓ)) :
    (pptSubsetWord ℓ S).map ExtFactor.toBase = dpsBaseWord ℓ := by
  rw [pptSubsetWord, List.map_cons, List.map_ofFn]
  have hconst : (ExtFactor.toBase ∘ fun k : Fin ℓ ↦
      if k ∈ S then ExtFactor.transpose (1 : Fin 2) else .var 1) =
      fun _ : Fin ℓ ↦ BaseFactor.var (1 : Fin 2) := by
    ext k; by_cases hk : k ∈ S <;> simp [hk]
  rw [hconst, list_ofFn_const]; rfl

private lemma baseTraceSet_pptSubsetWord (ℓ : ℕ) (S : Finset (Fin ℓ)) :
    baseTraceSet (pptSubsetWord ℓ S) = ∅ := by
  ext i
  simp only [mem_baseTraceSet_iff, Finset.notMem_empty, iff_false]
  rcases i with ⟨_ | k, hi⟩
  · simp [pptSubsetWord]
  · have hk : k < ℓ := by simpa [pptSubsetWord] using hi
    simp only [pptSubsetWord, List.getElem_cons_succ, List.getElem_ofFn]
    by_cases hkS : (⟨k, hk⟩ : Fin ℓ) ∈ S <;> simp [hkS]

/-- **DPS recovery `(c)` for arbitrary subset `S ⊆ Fin ℓ`**: linearizing
`dpsPPTSubsetAtoms ℓ S` yields an SDP constraint equivalent to
`partialTransposeBipartiteExt S ρ_{AB_{[ℓ]}} ⪰ 0`. -/
theorem dpsPPTSubsetAtoms_linearized_posSemidef_iff (d_A d_B ℓ : ℕ) (S : Finset (Fin ℓ))
    (X : ∀ s : List (BaseFactor (Fin 2)), HermTensorSpace (baseWordDims ![d_A, d_B] s)) :
    (evalLinearizedRLT ![d_A, d_B] X (dpsPPTSubsetAtoms ℓ S)).toMatrix.PosSemidef ↔
      (partialTransposeBipartiteExt S
        (hermCongr (dpsBaseIdxEquiv d_A d_B ℓ) (X (dpsBaseWord ℓ)))).toMatrix.PosSemidef := by
  let w := pptSubsetWord ℓ S
  have hexp := expandFactorAtoms_dpsPPTSubsetAtoms ℓ S
  have hs := pptSubsetWord_toBase ℓ S
  rw [evalLinearizedRLT_def, attach_sum_one hexp]
  dsimp only
  simp only [one_smul, posSemidef_toMatrix_hermCongr_iff]
  erw [posSemidef_hermPartialTraceSubset_of_eq_empty (baseTraceSet_pptSubsetWord ℓ S)]
  rw [← posSemidef_toMatrix_hermCongr_iff (castDpsIdxEquiv d_A d_B ℓ hs)]
  suffices heq : hermCongr (castDpsIdxEquiv d_A d_B ℓ hs)
      (hermPartialTransposeSubset (baseTransposeSet w) (X (w.map ExtFactor.toBase))) =
      partialTransposeBipartiteExt S
        (hermCongr (dpsBaseIdxEquiv d_A d_B ℓ) (X (dpsBaseWord ℓ))) by
    rw [heq]
  rw [← hermCongr_castDpsIdxEquiv d_A d_B ℓ X hs]
  ext p q
  simp only [toMatrix_hermCongr_apply, toMatrix_hermPartialTransposeSubset_apply,
    toMatrix_partialTransposeBipartiteExt_apply]
  have hcoord (u v : BipartiteExtIdx d_A d_B ℓ) (idx : Fin (w.map ExtFactor.toBase).length) :
      (if idx ∈ baseTransposeSet w then (castDpsIdxEquiv d_A d_B ℓ hs).symm v idx
        else (castDpsIdxEquiv d_A d_B ℓ hs).symm u idx) =
      (castDpsIdxEquiv d_A d_B ℓ hs).symm
        (u.1, fun k ↦ if k ∈ S then v.2 k else u.2 k) idx := by
    rcases idx with ⟨_ | k, hi⟩
    · have h0 : (⟨0, hi⟩ : Fin (w.map ExtFactor.toBase).length) ∉ baseTransposeSet w := by
        rw [mem_baseTransposeSet_iff]; simp [w, pptSubsetWord]
      simp [h0, castDpsIdxEquiv, dpsBaseIdxEquiv]
    · have hklt : k < ℓ := by simpa [w, pptSubsetWord] using hi
      have hmem : (⟨k + 1, hi⟩ : Fin (w.map ExtFactor.toBase).length) ∈ baseTransposeSet w ↔
          (⟨k, hklt⟩ : Fin ℓ) ∈ S := by
        rw [mem_baseTransposeSet_iff]
        simp only [w, pptSubsetWord, List.getElem_cons_succ, List.getElem_ofFn]
        by_cases hkS : (⟨k, hklt⟩ : Fin ℓ) ∈ S <;> simp [hkS]
      by_cases hkS : (⟨k, hklt⟩ : Fin ℓ) ∈ S
      · simp [hmem.mpr hkS, hkS, castDpsIdxEquiv, dpsBaseIdxEquiv]
      · simp [mt hmem.mp hkS, hkS, castDpsIdxEquiv, dpsBaseIdxEquiv]
  exact congrArg₂ (X (w.map ExtFactor.toBase)).toMatrix
    (funext (hcoord p q)) (funext (hcoord q p))

/-- **DPS recovery `(a)` Positivity (`L1190`)**: linearizing
`dpsPosAtoms ℓ = (ρ_A) ∪ (ρ_B)_{k ∈ [ℓ]}` recovers `ρ_{AB_{[ℓ]}} ⪰ 0`. -/
theorem dpsPosAtoms_linearized_posSemidef_iff (d_A d_B ℓ : ℕ)
    (X : ∀ s : List (BaseFactor (Fin 2)), HermTensorSpace (baseWordDims ![d_A, d_B] s)) :
    (evalLinearizedRLT ![d_A, d_B] X (dpsPosAtoms ℓ)).toMatrix.PosSemidef ↔
      (hermCongr (dpsBaseIdxEquiv d_A d_B ℓ) (X (dpsBaseWord ℓ))).toMatrix.PosSemidef := by
  have heq : dpsPosAtoms ℓ = dpsPPTSubsetAtoms ℓ ∅ := by
    simp [dpsPosAtoms, dpsPPTSubsetAtoms]
  have hppt0 (ρ : BipartiteExtSpace d_A d_B ℓ) : partialTransposeBipartiteExt ∅ ρ = ρ := by
    ext p q; simp
  rw [heq, dpsPPTSubsetAtoms_linearized_posSemidef_iff, hppt0]

private lemma dpsPPTAtoms_eq_dpsPPTSubsetAtoms {ℓ s : ℕ} (hs : s ≤ ℓ) :
    dpsPPTAtoms ℓ s = dpsPPTSubsetAtoms ℓ (Finset.univ.filter fun k : Fin ℓ ↦ k.1 < s) := by
  simp only [dpsPPTAtoms, dpsPPTSubsetAtoms, List.cons.injEq, true_and]
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ ↦ ?_
  simp only [List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i < s
  · rw [List.getElem_append_left (by simp [hi])]; simp [hi]
  · rw [List.getElem_append_right (by simp; omega)]; simp [hi]

/-- **DPS recovery `(c)` Prefix PPT (`L1193`)**: for `s ≤ ℓ`, linearizing
`dpsPPTAtoms ℓ s = (ρ_A) ∪ (ρ_B^⊤)_{k ∈ [s]} ∪ (ρ_B)_{k ∈ [s+1:ℓ]}` recovers
`Tr_{B_{[s]}}(ρ_{AB_{[ℓ]}}) ⪰ 0`. -/
theorem dpsPPTAtoms_linearized_posSemidef_iff (d_A d_B ℓ s : ℕ) (hs : s ≤ ℓ)
    (X : ∀ u : List (BaseFactor (Fin 2)), HermTensorSpace (baseWordDims ![d_A, d_B] u)) :
    (evalLinearizedRLT ![d_A, d_B] X (dpsPPTAtoms ℓ s)).toMatrix.PosSemidef ↔
      (partialTransposeBipartiteExt (Finset.univ.filter fun k : Fin ℓ ↦ k.1 < s)
        (hermCongr (dpsBaseIdxEquiv d_A d_B ℓ) (X (dpsBaseWord ℓ)))).toMatrix.PosSemidef := by
  rw [dpsPPTAtoms_eq_dpsPPTSubsetAtoms hs, dpsPPTSubsetAtoms_linearized_posSemidef_iff]

/-- DPS Partial Trace Projection atom list `(ρ_A, ρ_B) ∪ (tr(ρ_B) - 1)_{k ∈ [2:ℓ]}`
(`L1191`, item `(b)`). -/
@[expose] def dpsTraceAtoms (ℓ : ℕ) : List (FactorAtom (Fin 2)) :=
  .pos 0 :: .pos 1 :: List.replicate (ℓ - 1) (.traceSubOne 1)

private lemma length_expand_replicate_traceSubOne :
    ∀ k : ℕ, (expandFactorAtoms (List.replicate k (FactorAtom.traceSubOne (1 : Fin 2)))).length =
      2 ^ k
  | 0 => rfl
  | k + 1 => by
    simp [List.replicate_succ, expandFactorAtoms_cons,
      length_expand_replicate_traceSubOne k, pow_succ]
    ring

/-- Expanding `dpsTraceAtoms ℓ` produces `2^{ℓ - 1}` terms (`2` at `ℓ = 2`, `4` at `ℓ = 3`). -/
theorem length_expandFactorAtoms_dpsTraceAtoms (ℓ : ℕ) :
    (expandFactorAtoms (dpsTraceAtoms ℓ)).length = 2 ^ (ℓ - 1) := by
  simp [dpsTraceAtoms, expandFactorAtoms_cons, length_expand_replicate_traceSubOne]

/-- Stepwise 2-term RLT atom list `(ρ_A) ∪ (ρ_B)_{k ∈ [m]} ∪ (tr(ρ_B) - 1)` for `m ≥ 1`. -/
@[expose] def dpsTraceStepAtoms (m : ℕ) : List (FactorAtom (Fin 2)) :=
  .pos 0 :: (List.replicate m (.pos 1) ++ [.traceSubOne 1])

private def bipartiteStepSplitEquiv (d_A d_B m : ℕ) :
    BipartiteExtIdx d_A d_B (m + 1) ≃ Fin d_B × BipartiteExtIdx d_A d_B m where
  toFun p := (p.2 (Fin.last m), (p.1, Fin.init p.2))
  invFun q := (q.2.1, Fin.snoc q.2.2 q.1)
  left_inv p := Prod.ext rfl (Fin.snoc_init_self p.2)
  right_inv q := Prod.ext (by simp) (Prod.ext rfl (by simp))

private noncomputable def traceLastCopyB (d_A d_B m : ℕ) :
    BipartiteExtSpace d_A d_B (m + 1) →L[ℝ] BipartiteExtSpace d_A d_B m :=
  partialTraceLeft.comp (hermCongr (bipartiteStepSplitEquiv d_A d_B m)).toContinuousLinearMap

private lemma toMatrix_traceLastCopyB_apply (d_A d_B m : ℕ)
    (ρ : BipartiteExtSpace d_A d_B (m + 1)) (p q : BipartiteExtIdx d_A d_B m) :
    (traceLastCopyB d_A d_B m ρ).toMatrix p q =
      ∑ b : Fin d_B, ρ.toMatrix (p.1, Fin.snoc p.2 b) (q.1, Fin.snoc q.2 b) := by
  simp [traceLastCopyB, bipartiteStepSplitEquiv]

private lemma replicate_append_singleton {α : Type*} :
    ∀ (m : ℕ) (a : α), List.replicate m a ++ [a] = List.replicate (m + 1) a
  | 0, _ => rfl
  | m + 1, a => by simp [List.replicate_succ, replicate_append_singleton m a]

private lemma expandFactorAtoms_replicate_pos_trace :
    ∀ m : ℕ,
      expandFactorAtoms (List.replicate m (FactorAtom.pos (1 : Fin 2)) ++ [.traceSubOne 1]) =
        [(1, List.replicate m (.var 1) ++ [.traceVar 1]),
         (-1, List.replicate m (.var 1))]
  | 0 => by simp [expandFactorAtoms_cons]
  | m + 1 => by
    simp [List.replicate_succ, expandFactorAtoms_cons, expandFactorAtoms_replicate_pos_trace m]

private lemma expandFactorAtoms_dpsTraceStepAtoms (m : ℕ) :
    expandFactorAtoms (dpsTraceStepAtoms m) =
      [(1, .var 0 :: (List.replicate m (.var 1) ++ [.traceVar 1])),
       (-1, .var 0 :: List.replicate m (.var 1))] := by
  simp [dpsTraceStepAtoms, expandFactorAtoms_cons, expandFactorAtoms_replicate_pos_trace m]

private def stepOutEquiv (d_A d_B m : ℕ) :
    TensorIdx (atomDims ![d_A, d_B] (dpsTraceStepAtoms m)) ≃ BipartiteExtIdx d_A d_B m where
  toFun σ :=
    (Fin.cast
        (by rw [atomDims_apply, Fin.getElem_fin]; simp [atomMatrixList_def, dpsTraceStepAtoms])
        (σ ⟨0, by simp [atomMatrixList_def, dpsTraceStepAtoms]⟩),
     fun k ↦ Fin.cast
        (by rw [atomDims_apply, Fin.getElem_fin]
            simp [atomMatrixList_def, dpsTraceStepAtoms, List.filter_append])
        (σ ⟨k.1 + 1, by
            simp [atomMatrixList_def, dpsTraceStepAtoms, List.filter_append, k.isLt]⟩))
  invFun p i :=
    match i with
    | ⟨0, _⟩ =>
      Fin.cast
        (by rw [atomDims_apply, Fin.getElem_fin]; simp [atomMatrixList_def, dpsTraceStepAtoms]) p.1
    | ⟨k + 1, hv⟩ =>
      Fin.cast
        (by rw [atomDims_apply, Fin.getElem_fin]
            simp [atomMatrixList_def, dpsTraceStepAtoms, List.filter_append])
        (p.2 ⟨k, by
          simpa [atomMatrixList_def, dpsTraceStepAtoms, List.filter_append] using hv⟩)
  left_inv σ := funext fun ⟨i, hi⟩ ↦ by
    rcases i with _ | k <;> exact Fin.ext (by simp [-Fin.mk_zero, -Fin.zero_eta])
  right_inv _ := Prod.ext (Fin.ext (by simp [-Fin.mk_zero, -Fin.zero_eta]))
    (funext fun _ ↦ Fin.ext (by simp))

private lemma dpsTraceStepAtoms_linearized_eq (d_A d_B m : ℕ)
    (X : ∀ s : List (BaseFactor (Fin 2)), HermTensorSpace (baseWordDims ![d_A, d_B] s)) :
    hermCongr (stepOutEquiv d_A d_B m)
      (evalLinearizedRLT ![d_A, d_B] X (dpsTraceStepAtoms m)) =
      traceLastCopyB d_A d_B m
        (hermCongr (dpsBaseIdxEquiv d_A d_B (m + 1)) (X (dpsBaseWord (m + 1)))) -
      hermCongr (dpsBaseIdxEquiv d_A d_B m) (X (dpsBaseWord m)) := by
  let w₁ : List (ExtFactor (Fin 2)) := .var 0 :: (List.replicate m (.var 1) ++ [.traceVar 1])
  let w₂ : List (ExtFactor (Fin 2)) := .var 0 :: List.replicate m (.var 1)
  have hexp := expandFactorAtoms_dpsTraceStepAtoms m
  have hs₁ : w₁.map ExtFactor.toBase = dpsBaseWord (m + 1) := by
    simp [w₁, dpsBaseWord, replicate_append_singleton]
  have hs₂ : w₂.map ExtFactor.toBase = dpsBaseWord m := by
    simp [w₂, dpsBaseWord]
  have hlen_at : (atomMatrixList (dpsTraceStepAtoms m)).length = m + 1 := by
    simp [atomMatrixList_def, dpsTraceStepAtoms, List.filter_append]
  rw [evalLinearizedRLT_def, attach_sum_two hexp]
  dsimp only
  simp only [one_smul, neg_smul, map_add, map_neg, sub_eq_add_neg]
  congr 1
  · have hmem₁ : (extUntraced w₁).map ExtFactor.mode =
        (atomMatrixList (dpsTraceStepAtoms m)).map FactorAtom.mode :=
      extUntraced_mode_eq_of_mem_expandFactorAtoms (c := 1) (by rw [hexp]; simp [w₁])
    let iLast : Fin (w₁.map ExtFactor.toBase).length :=
      ⟨m + 1, by rw [List.length_map]; simp [w₁]⟩
    have hS₁ : baseTraceSet w₁ = {iLast} := by
      ext i
      rw [mem_baseTraceSet_iff, Finset.mem_singleton]
      constructor
      · intro hi
        rcases i with ⟨_ | k, hk⟩
        · simp [w₁] at hi
        · simp only [w₁, List.getElem_cons_succ] at hi
          by_cases hkm : k < m
          · rw [List.getElem_append_left (by simp [hkm])] at hi
            simp at hi
          · have hkeq : k = m := by simp [w₁] at hk; omega
            exact Fin.ext (by simp [iLast, hkeq])
      · rintro rfl
        simp [iLast, w₁, List.getElem_append_right]
    have hT₁ : baseTransposeSet w₁ = ∅ := by
      ext i
      rw [mem_baseTransposeSet_iff]
      simp only [Finset.notMem_empty, iff_false]
      rcases i with ⟨_ | k, hk⟩
      · simp [w₁]
      · simp only [w₁, List.getElem_cons_succ]
        by_cases hkm : k < m
        · rw [List.getElem_append_left (by simp [hkm])]; simp
        · have hkeq : k = m := by simp [w₁] at hk; omega
          subst hkeq; simp
    erw [← hermCongr_trans]
    rw [← hermCongr_castDpsIdxEquiv d_A d_B (m + 1) X hs₁]
    ext p q
    erw [toMatrix_hermCongr_apply]
    rw [toMatrix_traceLastCopyB_apply]
    erw [toMatrix_hermPartialTraceSubset_apply]
    have hdim_iLast : baseWordDims ![d_A, d_B] (w₁.map ExtFactor.toBase) iLast = d_B := by
      rw [baseWordDims_apply]; simp [iLast, w₁, List.getElem_append_right]
    let eb : (∀ k : baseTraceSet w₁,
        Fin (baseWordDims ![d_A, d_B] (w₁.map ExtFactor.toBase) k.1)) ≃ Fin d_B :=
      { toFun g := Fin.cast hdim_iLast
          (g ⟨iLast, by rw [hS₁]; exact Finset.mem_singleton_self _⟩)
        invFun b k := Fin.cast (by
            have hk : k.1 = iLast := Finset.mem_singleton.mp (by rw [← hS₁]; exact k.2)
            rw [hk, hdim_iLast]) b
        left_inv g := funext fun k ↦ Fin.ext <| by
          have hk : k = ⟨iLast, by rw [hS₁]; exact Finset.mem_singleton_self _⟩ :=
            Subtype.ext (Finset.mem_singleton.mp (by rw [← hS₁]; exact k.2))
          subst hk; simp
        right_inv b := Fin.ext (by simp) }
    rw [← Equiv.sum_comp eb.symm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    erw [toMatrix_hermPartialTransposeSubset_apply, toMatrix_hermCongr_apply]
    have hprefix₁ (i : Fin (w₁.map ExtFactor.toBase).length) (hi : i ≠ iLast) :
        ∀ (j : ℕ) (_hj : j < i.1),
          (w₁[j]'(by have := i.isLt; simp [w₁] at this ⊢; omega)).isTrace = false := by
      intro j hj
      have hij : i.1 < m + 1 := by
        have := i.isLt; have hne : i.1 ≠ m + 1 := fun h ↦ hi (Fin.ext h)
        simp [w₁] at this; omega
      rcases j with _ | k
      · rfl
      · simp only [w₁, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp; omega)]
        simp
    have hc₁ (u v : BipartiteExtIdx d_A d_B m) (i : Fin (w₁.map ExtFactor.toBase).length) :
        (if i ∈ baseTransposeSet w₁ then
          (subsetSplitEquiv
            (fun j ↦ Fin (baseWordDims ![d_A, d_B] (w₁.map ExtFactor.toBase) j))
            (baseTraceSet w₁)).symm
            (eb.symm b, (((baseUntracedEquiv ![d_A, d_B] w₁).trans
              (expandTermIdxEquiv ![d_A, d_B] (dpsTraceStepAtoms m) w₁ hmem₁)).trans
                (stepOutEquiv d_A d_B m)).symm v) i
        else
          (subsetSplitEquiv
            (fun j ↦ Fin (baseWordDims ![d_A, d_B] (w₁.map ExtFactor.toBase) j))
            (baseTraceSet w₁)).symm
            (eb.symm b, (((baseUntracedEquiv ![d_A, d_B] w₁).trans
              (expandTermIdxEquiv ![d_A, d_B] (dpsTraceStepAtoms m) w₁ hmem₁)).trans
                (stepOutEquiv d_A d_B m)).symm u) i) =
        (castDpsIdxEquiv d_A d_B (m + 1) hs₁).symm (u.1, Fin.snoc u.2 b) i := by
      have hnotT : i ∉ baseTransposeSet w₁ := by rw [hT₁]; exact Finset.notMem_empty _
      rw [ite_eq_right hnotT]
      by_cases hiL : i = iLast
      · have hiS : i ∈ baseTraceSet w₁ := by rw [hS₁, Finset.mem_singleton]; exact hiL
        subst hiL
        simp [subsetSplitEquiv_symm_apply_mem _ _ hiS, eb, castDpsIdxEquiv, dpsBaseIdxEquiv,
          iLast, Fin.snoc]
      · have hiS : i ∉ baseTraceSet w₁ := by rw [hS₁, Finset.mem_singleton]; exact hiL
        have hlt_i : i.1 < (atomMatrixList (dpsTraceStepAtoms m)).length := by
          have := i.isLt; have hne : i.1 ≠ m + 1 := fun h ↦ hiL (Fin.ext h)
          rw [hlen_at]; simp [w₁] at this; omega
        rw [subsetSplitEquiv_symm_apply_not_mem _ _ hiS]
        refine Fin.ext ((baseExpandEquiv_symm_apply_val ![d_A, d_B] (dpsTraceStepAtoms m) w₁ hmem₁
          ((stepOutEquiv d_A d_B m).symm u) ⟨i, Finset.mem_compl.mpr hiS⟩ hlt_i
          (hprefix₁ i hiL)).trans ?_)
        rcases i with ⟨_ | k, hk⟩
        · exact (val_castDpsIdxEquiv_symm_zero d_A d_B (m + 1) hs₁ (u.1, Fin.snoc u.2 b) hk).symm
        · have hkm : k < m := by
            have hne : k + 1 ≠ m + 1 := fun h ↦ hiL (Fin.ext h)
            simp [w₁] at hk; omega
          rw [val_castDpsIdxEquiv_symm_succ d_A d_B (m + 1) hs₁ (u.1, Fin.snoc u.2 b) k hk]
          simp [stepOutEquiv, Fin.snoc, hkm]
    exact congrArg₂ (X (w₁.map ExtFactor.toBase)).toMatrix (funext (hc₁ p q)) (funext (hc₁ q p))
  · congr 1
    have hmem₂ : (extUntraced w₂).map ExtFactor.mode =
        (atomMatrixList (dpsTraceStepAtoms m)).map FactorAtom.mode :=
      extUntraced_mode_eq_of_mem_expandFactorAtoms (c := -1) (by rw [hexp]; simp [w₂])
    have hS₂ : baseTraceSet w₂ = ∅ := by
      ext i; rw [mem_baseTraceSet_iff]
      rcases i with ⟨_ | k, hi⟩ <;> simp [w₂]
    have hT₂ : baseTransposeSet w₂ = ∅ := by
      ext i; rw [mem_baseTransposeSet_iff]
      rcases i with ⟨_ | k, hi⟩ <;> simp [w₂]
    let huniq : Unique (∀ k : baseTraceSet w₂,
        Fin (baseWordDims ![d_A, d_B] (w₂.map ExtFactor.toBase) k.1)) :=
      ⟨⟨fun k ↦ False.elim (by rw [hS₂] at k; exact Finset.notMem_empty k.1 k.2)⟩,
        fun _ ↦ funext fun k ↦ False.elim (by rw [hS₂] at k; exact Finset.notMem_empty k.1 k.2)⟩
    erw [← hermCongr_trans]
    rw [← hermCongr_castDpsIdxEquiv d_A d_B m X hs₂]
    ext p q
    erw [toMatrix_hermCongr_apply, toMatrix_hermCongr_apply]
    erw [toMatrix_hermPartialTraceSubset_apply]
    rw [sum_eq_of_unique huniq]
    erw [toMatrix_hermPartialTransposeSubset_apply]
    have hprefix₂ (i : Fin (w₂.map ExtFactor.toBase).length) :
        ∀ (j : ℕ) (_hj : j < i.1),
          (w₂[j]'(by have := i.isLt; simp [w₂] at this ⊢; omega)).isTrace = false := by
      intro j _
      rcases j with _ | k <;> simp [w₂]
    have hc₂ (u v : BipartiteExtIdx d_A d_B m) (i : Fin (w₂.map ExtFactor.toBase).length) :
        (if i ∈ baseTransposeSet w₂ then
          (subsetSplitEquiv
            (fun j ↦ Fin (baseWordDims ![d_A, d_B] (w₂.map ExtFactor.toBase) j))
            (baseTraceSet w₂)).symm
            (huniq.default, (((baseUntracedEquiv ![d_A, d_B] w₂).trans
              (expandTermIdxEquiv ![d_A, d_B] (dpsTraceStepAtoms m) w₂ hmem₂)).trans
                (stepOutEquiv d_A d_B m)).symm v) i
        else
          (subsetSplitEquiv
            (fun j ↦ Fin (baseWordDims ![d_A, d_B] (w₂.map ExtFactor.toBase) j))
            (baseTraceSet w₂)).symm
            (huniq.default, (((baseUntracedEquiv ![d_A, d_B] w₂).trans
              (expandTermIdxEquiv ![d_A, d_B] (dpsTraceStepAtoms m) w₂ hmem₂)).trans
                (stepOutEquiv d_A d_B m)).symm u) i) =
        (castDpsIdxEquiv d_A d_B m hs₂).symm u i := by
      have hiS : i ∉ baseTraceSet w₂ := by rw [hS₂]; exact Finset.notMem_empty _
      have hiT : i ∉ baseTransposeSet w₂ := by rw [hT₂]; exact Finset.notMem_empty _
      rw [ite_eq_right hiT, subsetSplitEquiv_symm_apply_not_mem _ _ hiS]
      have hlt_i : i.1 < (atomMatrixList (dpsTraceStepAtoms m)).length := by
        have := i.isLt; rw [hlen_at]; simp [w₂] at this; omega
      refine Fin.ext ((baseExpandEquiv_symm_apply_val ![d_A, d_B] (dpsTraceStepAtoms m) w₂ hmem₂
        ((stepOutEquiv d_A d_B m).symm u) ⟨i, Finset.mem_compl.mpr hiS⟩ hlt_i
        (hprefix₂ i)).trans ?_)
      rcases i with ⟨_ | k, hk⟩
      · exact (val_castDpsIdxEquiv_symm_zero d_A d_B m hs₂ u hk).symm
      · exact (val_castDpsIdxEquiv_symm_succ d_A d_B m hs₂ u k hk).symm
    exact congrArg₂ (X (w₂.map ExtFactor.toBase)).toMatrix (funext (hc₂ p q)) (funext (hc₂ q p))

private def oneExtEquiv (d_A d_B : ℕ) : BipartiteExtIdx d_A d_B 1 ≃ Fin d_A × Fin d_B where
  toFun p := (p.1, p.2 0)
  invFun q := (q.1, fun _ ↦ q.2)
  left_inv p := Prod.ext rfl (funext fun k ↦ by obtain rfl := Fin.eq_zero k; rfl)
  right_inv _ := rfl

private lemma extPartialTrace_one_eq_hermCongr (d_A d_B : ℕ) (ρ : BipartiteExtSpace d_A d_B 1) :
    extPartialTrace (by decide : 0 < 1) ρ = hermCongr (oneExtEquiv d_A d_B) ρ := by
  let huniq : Unique ({k : Fin 1 // k ≠ ⟨0, by decide⟩} → Fin d_B) :=
    ⟨⟨fun k ↦ False.elim (k.2 (Fin.eq_zero k.1))⟩,
      fun _ ↦ funext fun k ↦ False.elim (k.2 (Fin.eq_zero k.1))⟩
  ext p q
  rw [toMatrix_extPartialTrace_apply, sum_eq_of_unique huniq, toMatrix_hermCongr_apply]
  apply congrArg₂ ρ.toMatrix <;> refine Prod.ext rfl (funext fun k ↦ ?_) <;>
    · obtain rfl := Fin.eq_zero k; rfl

private lemma hermCongr_oneExtEquiv_dpsBaseIdxEquiv (d_A d_B : ℕ)
    (Y : HermTensorSpace (baseWordDims ![d_A, d_B] (dpsBaseWord 1))) :
    hermCongr (oneExtEquiv d_A d_B) (hermCongr (dpsBaseIdxEquiv d_A d_B 1) Y) =
      hermCongr (dpsBaseOneEquiv d_A d_B) Y := by
  ext p q
  simp only [toMatrix_hermCongr_apply]
  apply congrArg₂ Y.toMatrix <;> ext ⟨i, hi⟩ <;> rcases i with _ | _ | i
  · simp [dpsBaseIdxEquiv, oneExtEquiv, dpsBaseOneEquiv]
  · simp [dpsBaseIdxEquiv, oneExtEquiv, dpsBaseOneEquiv]
  · simp [dpsBaseWord] at hi
  · simp [dpsBaseIdxEquiv, oneExtEquiv, dpsBaseOneEquiv]
  · simp [dpsBaseIdxEquiv, oneExtEquiv, dpsBaseOneEquiv]
  · simp [dpsBaseWord] at hi

private lemma extPartialTrace_traceLastCopyB {d_A d_B m : ℕ} (hm : 0 < m)
    (ρ : BipartiteExtSpace d_A d_B (m + 1)) :
    extPartialTrace hm (traceLastCopyB d_A d_B m ρ) =
      extPartialTrace (Nat.succ_pos m) ρ := by
  ext p q
  rw [toMatrix_extPartialTrace_apply, toMatrix_extPartialTrace_apply]
  simp_rw [toMatrix_traceLastCopyB_apply]
  let esplit : (({k : Fin m // k ≠ ⟨0, hm⟩} → Fin d_B) × Fin d_B) ≃
      ({k : Fin (m + 1) // k ≠ ⟨0, Nat.succ_pos m⟩} → Fin d_B) :=
    { toFun gb k := if hlt : k.1.1 < m then
          gb.1 ⟨⟨k.1.1, hlt⟩, fun h0 ↦ k.2 (Fin.ext (by simpa using congrArg Fin.val h0))⟩
        else gb.2
      invFun f :=
        (fun k ↦ f ⟨Fin.castSucc k.1,
            fun h0 ↦ k.2 (Fin.ext (by simpa using congrArg Fin.val h0))⟩,
         f ⟨Fin.last m, fun h0 ↦ by have := congrArg Fin.val h0; simp [Fin.last] at this; omega⟩)
      left_inv gb := Prod.ext
        (funext fun k ↦ by simp [k.1.isLt])
        (by simp)
      right_inv f := funext fun k ↦ by
        by_cases hlt : k.1.1 < m
        · simp only [hlt, ↓reduceDIte]
          exact congrArg f (Subtype.ext (Fin.ext rfl))
        · have heq : k.1 = Fin.last m :=
            Fin.ext (by have := k.1.isLt; simp [Fin.last]; omega)
          simp only [hlt, ↓reduceDIte]
          exact congrArg f (Subtype.ext heq.symm) }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp esplit]
  refine Finset.sum_congr rfl fun gb _ ↦ ?_
  have hsnoc (x : Fin d_B) (k : Fin (m + 1)) :
      Fin.snoc (α := fun _ ↦ Fin d_B)
        (fun i : Fin m ↦ if hi : i = ⟨0, hm⟩ then x else gb.1 ⟨i, hi⟩) gb.2 k =
        if hk : k = ⟨0, Nat.succ_pos m⟩ then x else esplit gb ⟨k, hk⟩ := by
    by_cases hk0 : k = ⟨0, Nat.succ_pos m⟩
    · subst hk0
      simp only [↓reduceDIte]
      have hc0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = Fin.castSucc ⟨0, hm⟩ := rfl
      rw [hc0, Fin.snoc_castSucc]
      simp
    · simp only [hk0, ↓reduceDIte]
      by_cases hlt : k.1 < m
      · have hck : k = Fin.castSucc ⟨k.1, hlt⟩ := Fin.ext rfl
        have hk0' : (⟨k.1, hlt⟩ : Fin m) ≠ ⟨0, hm⟩ :=
          fun h ↦ hk0 (Fin.ext (by simpa using congrArg Fin.val h))
        calc Fin.snoc (α := fun _ ↦ Fin d_B)
              (fun i : Fin m ↦ if hi : i = ⟨0, hm⟩ then x else gb.1 ⟨i, hi⟩) gb.2 k
            = Fin.snoc (α := fun _ ↦ Fin d_B)
                (fun i : Fin m ↦ if hi : i = ⟨0, hm⟩ then x else gb.1 ⟨i, hi⟩) gb.2
                (Fin.castSucc ⟨k.1, hlt⟩) := by rw [← hck]
          _ = gb.1 ⟨⟨k.1, hlt⟩, hk0'⟩ := by rw [Fin.snoc_castSucc, dite_eq_right hk0']
          _ = esplit gb ⟨k, hk0⟩ := by
            change gb.1 ⟨⟨k.1, hlt⟩, hk0'⟩ =
              if h : k.1 < m then gb.1 ⟨⟨k.1, h⟩, _⟩ else gb.2
            simp only [hlt, ↓reduceDIte]
      · have hlast : k = Fin.last m := Fin.ext (by have := k.isLt; simp [Fin.last]; omega)
        calc Fin.snoc (α := fun _ ↦ Fin d_B)
              (fun i : Fin m ↦ if hi : i = ⟨0, hm⟩ then x else gb.1 ⟨i, hi⟩) gb.2 k
            = Fin.snoc (α := fun _ ↦ Fin d_B)
                (fun i : Fin m ↦ if hi : i = ⟨0, hm⟩ then x else gb.1 ⟨i, hi⟩) gb.2
                (Fin.last m) := by rw [← hlast]
          _ = gb.2 := Fin.snoc_last _ _
          _ = esplit gb ⟨k, hk0⟩ := by
            change gb.2 = if h : k.1 < m then gb.1 ⟨⟨k.1, h⟩, _⟩ else gb.2
            simp only [hlt, ↓reduceDIte]
  exact congrArg₂ ρ.toMatrix
    (Prod.ext rfl (funext (hsnoc p.2))) (Prod.ext rfl (funext (hsnoc q.2)))

/-- **DPS recovery `(b)` at `ℓ = 2` (`L1191`)**: linearizing `dpsTraceAtoms 2` yields an RLT
equality equivalent to `extPartialTrace (by decide : 0 < 2) ρ_{AB_{[2]}} = ρ_{AB}`. -/
theorem dpsTraceAtoms_two_linearized_eq_zero_iff (d_A d_B : ℕ)
    (X : ∀ s : List (BaseFactor (Fin 2)), HermTensorSpace (baseWordDims ![d_A, d_B] s)) :
    evalLinearizedRLT ![d_A, d_B] X (dpsTraceAtoms 2) = 0 ↔
      extPartialTrace (by decide : 0 < 2)
        (hermCongr (dpsBaseIdxEquiv d_A d_B 2) (X (dpsBaseWord 2))) =
      hermCongr (dpsBaseOneEquiv d_A d_B) (X (dpsBaseWord 1)) := by
  have h21 : dpsTraceAtoms 2 = dpsTraceStepAtoms 1 := rfl
  rw [h21, ← (hermCongr (stepOutEquiv d_A d_B 1)).map_eq_zero_iff,
    dpsTraceStepAtoms_linearized_eq, sub_eq_zero,
    ← (hermCongr (oneExtEquiv d_A d_B)).injective.eq_iff,
    ← extPartialTrace_one_eq_hermCongr, extPartialTrace_traceLastCopyB (by decide : 0 < 1),
    hermCongr_oneExtEquiv_dpsBaseIdxEquiv]

/-- **Telescopic RLT recovery of DPS partial-trace projection (`L1191` repaired for all `ℓ ≥ 1`)**:
if the stepwise 2-term RLT equalities `evalLinearizedRLT ![d_A, d_B] X (dpsTraceStepAtoms j) = 0`
hold for every `1 ≤ j < ℓ`, then `extPartialTrace hℓ ρ_{AB_{[ℓ]}} = ρ_{AB}`. -/
theorem extPartialTrace_of_telescopic_rlt {d_A d_B ℓ : ℕ} (hℓ : 0 < ℓ)
    (X : ∀ s : List (BaseFactor (Fin 2)), HermTensorSpace (baseWordDims ![d_A, d_B] s))
    (hstep : ∀ j, 1 ≤ j → j < ℓ → evalLinearizedRLT ![d_A, d_B] X (dpsTraceStepAtoms j) = 0) :
    extPartialTrace hℓ (hermCongr (dpsBaseIdxEquiv d_A d_B ℓ) (X (dpsBaseWord ℓ))) =
      hermCongr (dpsBaseOneEquiv d_A d_B) (X (dpsBaseWord 1)) := by
  induction ℓ with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [extPartialTrace_one_eq_hermCongr, hermCongr_oneExtEquiv_dpsBaseIdxEquiv]
    · have hlast : traceLastCopyB d_A d_B m
          (hermCongr (dpsBaseIdxEquiv d_A d_B (m + 1)) (X (dpsBaseWord (m + 1)))) =
          hermCongr (dpsBaseIdxEquiv d_A d_B m) (X (dpsBaseWord m)) := by
        have hz := congrArg (hermCongr (stepOutEquiv d_A d_B m))
          (hstep m hm (Nat.lt_succ_self m))
        rw [map_zero, dpsTraceStepAtoms_linearized_eq] at hz
        exact sub_eq_zero.mp hz
      rw [← extPartialTrace_traceLastCopyB hm, hlast]
      exact ih hm fun j hj1 hjm ↦ hstep j hj1 (Nat.lt_succ_of_lt hjm)

private def twoQubitAssign (A B : Matrix.HermFrobenius (Fin 2)) :
    ∀ k : Fin 2, Matrix.HermFrobenius (Fin (![2, 2] k))
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B

private lemma baseEval_congr {d : Fin 2 → ℕ}
    (Z : ∀ k : Fin 2, Matrix.HermFrobenius (Fin (d k)))
    {x y : BaseFactor (Fin 2)} (hxy : x = y)
    {a : Fin (d x.mode)} {b : Fin (d x.mode)}
    {a' : Fin (d y.mode)} {b' : Fin (d y.mode)}
    (ha : a.1 = a'.1) (hb : b.1 = b'.1) :
    (x.eval d Z).toMatrix a b = (y.eval d Z).toMatrix a' b' := by
  subst hxy; rw [Fin.ext ha, Fin.ext hb]

private def traceThreeOutEquiv :
    TensorIdx (baseWordDims ![2, 2] [.var 0, .var 1]) ≃
      TensorIdx (atomDims ![2, 2] (dpsTraceAtoms 3)) :=
  tensorIdxCongr
    (by simp [atomMatrixList_def, dpsTraceAtoms])
    fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | i
      · rfl
      · rfl
      · simp at hi

private lemma twoQubit_rlt_term_eval (A P0 : Matrix.HermFrobenius (Fin 2))
    (hP0_tr : P0.toMatrix.trace = 1) (w : List (ExtFactor (Fin 2)))
    (hw_u : extUntraced w = [.var 0, .var 1])
    (hw_sc : ∀ f ∈ w, f.isTrace = true → f.mode = 1)
    (hmem : (extUntraced w).map ExtFactor.mode =
      (atomMatrixList (dpsTraceAtoms 3)).map FactorAtom.mode) :
    hermCongr ((baseUntracedEquiv ![2, 2] w).trans
        (expandTermIdxEquiv ![2, 2] (dpsTraceAtoms 3) w hmem))
      (hermPartialTraceSubset (baseTraceSet w)
        (hermPartialTransposeSubset (baseTransposeSet w)
          (evalBaseWord ![2, 2] (twoQubitAssign A P0) (w.map ExtFactor.toBase)))) =
    hermCongr traceThreeOutEquiv
      (evalBaseWord ![2, 2] (twoQubitAssign A P0) [.var 0, .var 1]) := by
  erw [hermCongr_trans, ← evalExtWord_eq_basePartialTrace_partialTranspose]
  have hsc : extWordScalar ![2, 2] (twoQubitAssign A P0) w = 1 := by
    have hp0_re : P0.toMatrix.trace.re = 1 := by rw [hP0_tr]; rfl
    rw [extWordScalar_def]
    refine List.prod_eq_one fun r hr ↦ ?_
    rcases List.mem_map.mp hr with ⟨f, hf, rfl⟩
    have hm1 := hw_sc f (List.mem_filter.mp hf).1 (List.mem_filter.mp hf).2
    rw [hm1]; exact hp0_re
  ext σ τ
  simp only [toMatrix_hermCongr_apply, evalExtWord_def, hsc, one_smul, Matrix.piKronecker_apply,
    toMatrix_evalBaseWord_apply]
  have hlen_u : (extUntraced w).length = 2 := by rw [hw_u]; rfl
  let e2 : Fin (extUntraced w).length ≃ Fin 2 := finCongr hlen_u
  let eb2 : Fin ([BaseFactor.var (0 : Fin 2), .var 1]).length ≃ Fin 2 := finCongr rfl
  rw [← Equiv.prod_comp e2.symm, Fin.prod_univ_two, ← Equiv.prod_comp eb2.symm, Fin.prod_univ_two]
  have hf0 : (extUntraced w)[e2.symm 0] = .var 0 := by
    change (extUntraced w)[(0 : Nat)]'(by omega) = .var 0; simp [hw_u]
  have hf1 : (extUntraced w)[e2.symm 1] = .var 1 := by
    change (extUntraced w)[(1 : Nat)]'(by omega) = .var 1; simp [hw_u]
  have hextFactor_congr {x y : ExtFactor (Fin 2)} (hxy : x = y)
      {a b : Fin (![2, 2] x.mode)} {a' b' : Fin (![2, 2] y.mode)}
      (ha : a.1 = a'.1) (hb : b.1 = b'.1) :
      (x.matrixEval ![2, 2] (twoQubitAssign A P0)).toMatrix a b =
        (y.matrixEval ![2, 2] (twoQubitAssign A P0)).toMatrix a' b' := by
    subst hxy; rw [Fin.ext ha, Fin.ext hb]
  congr 1
  · refine hextFactor_congr hf0 ?_ ?_
    · simp [e2, traceThreeOutEquiv]; rfl
    · simp [e2, traceThreeOutEquiv]; rfl
  · refine hextFactor_congr hf1 ?_ ?_
    · simp [e2, traceThreeOutEquiv]; rfl
    · simp [e2, traceThreeOutEquiv]; rfl

private lemma dpsBaseIdxEquiv_evalBaseWord_eq_kronecker (A B : Matrix.HermFrobenius (Fin 2))
    (ℓ : ℕ) :
    (hermCongr (dpsBaseIdxEquiv 2 2 ℓ)
      (evalBaseWord ![2, 2] (twoQubitAssign A B) (dpsBaseWord ℓ))).toMatrix =
      A.toMatrix ⊗ₖ B.toMatrix.kroneckerPower (Fin ℓ) := by
  ext ⟨a₁, u₁⟩ ⟨a₂, u₂⟩
  rw [toMatrix_hermCongr_apply, toMatrix_evalBaseWord_apply, Matrix.kronecker_apply,
    Matrix.kroneckerPower_apply]
  have hlen : (dpsBaseWord ℓ).length = ℓ + 1 := by simp [dpsBaseWord]
  rw [← Equiv.prod_comp (finCongr hlen).symm, Fin.prod_univ_succ]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hfk : (dpsBaseWord ℓ)[(finCongr hlen).symm k.succ] = .var 1 := by
    change (dpsBaseWord ℓ)[k.1 + 1]'(by simp [dpsBaseWord, k.isLt]) = .var 1
    simp [dpsBaseWord]
  refine baseEval_congr (twoQubitAssign A B) hfk ?_ ?_
  · rfl
  · rfl

/-- **Counterexample to verbatim `L1191` at `ℓ = 3`** (`paperv2.tex:1191`):
1. Expanding `dpsTraceAtoms 3` yields `4` monomials (`≠ 2`).
2. There exists a PSD/density-matrix assignment `X₁` (`X₁ (dpsBaseWord j) ∈ densitySet` for
   `j = 1, 2, 3`) satisfying the 4-term linearized RLT equality
   `evalLinearizedRLT ![2, 2] X₁ (dpsTraceAtoms 3) = 0`, yet whose partial-trace projection fails:
   `extPartialTrace (by decide : 0 < 3) ρ_{AB_{[3]}} ≠ ρ_{AB}`.
3. Conversely, there exists a PSD/density-matrix assignment `X₂` satisfying the DPS partial-trace
   projection `extPartialTrace (by decide : 0 < 3) ρ_{AB_{[3]}} = ρ_{AB}`, yet violating the
   4-term RLT equality (`evalLinearizedRLT ![2, 2] X₂ (dpsTraceAtoms 3) ≠ 0`). -/
theorem verbatim_L1191_counterexample :
    (expandFactorAtoms (dpsTraceAtoms 3)).length = 4 ∧
    (∃ X₁ : ∀ s : List (BaseFactor (Fin 2)), HermTensorSpace (baseWordDims ![2, 2] s),
      (∀ s, (X₁ s).toMatrix.PosSemidef) ∧
      (∀ j, X₁ (dpsBaseWord j) ∈ densitySet (TensorIdx (baseWordDims ![2, 2] (dpsBaseWord j)))) ∧
      evalLinearizedRLT ![2, 2] X₁ (dpsTraceAtoms 3) = 0 ∧
      extPartialTrace (by decide : 0 < 3)
        (hermCongr (dpsBaseIdxEquiv 2 2 3) (X₁ (dpsBaseWord 3))) ≠
        hermCongr (dpsBaseOneEquiv 2 2) (X₁ (dpsBaseWord 1))) ∧
    (∃ X₂ : ∀ s : List (BaseFactor (Fin 2)), HermTensorSpace (baseWordDims ![2, 2] s),
      (∀ s, (X₂ s).toMatrix.PosSemidef) ∧
      (∀ j, X₂ (dpsBaseWord j) ∈ densitySet (TensorIdx (baseWordDims ![2, 2] (dpsBaseWord j)))) ∧
      extPartialTrace (by decide : 0 < 3)
        (hermCongr (dpsBaseIdxEquiv 2 2 3) (X₂ (dpsBaseWord 3))) =
        hermCongr (dpsBaseOneEquiv 2 2) (X₂ (dpsBaseWord 1)) ∧
      evalLinearizedRLT ![2, 2] X₂ (dpsTraceAtoms 3) ≠ 0) := by
  let v0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let P0 : Matrix.HermFrobenius (Fin 2) := Matrix.HermFrobenius.outerSelf v0
  let P1 : Matrix.HermFrobenius (Fin 2) := Matrix.HermFrobenius.outerSelf v1
  let PM : Matrix.HermFrobenius (Fin 2) := (1 / 2 : ℝ) • hermIdMat 2
  have hP0_den : P0 ∈ densitySet (Fin 2) := by
    refine ⟨Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf v0, ?_⟩
    rw [trace_toMatrix_outerSelf, EuclideanSpace.norm_sq_eq]
    simp [v0, Fin.sum_univ_two]
  have hP1_den : P1 ∈ densitySet (Fin 2) := by
    refine ⟨Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf v1, ?_⟩
    rw [trace_toMatrix_outerSelf, EuclideanSpace.norm_sq_eq]
    simp [v1, Fin.sum_univ_two]
  have hPM_den : PM ∈ densitySet (Fin 2) := by
    refine ⟨?_, ?_⟩
    · rw [map_smul, toMatrix_hermIdMat]
      exact (Matrix.PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef).smul (by norm_num)
    · rw [map_smul, toMatrix_hermIdMat, Matrix.trace_smul, Matrix.trace_one, Complex.real_smul]
      norm_num
  have hZ_den {A : Matrix.HermFrobenius (Fin 2)} (hA : A ∈ densitySet (Fin 2)) :
      ∀ k : Fin 2, twoQubitAssign A P0 k ∈ densitySet (Fin (![2, 2] k)) := fun ⟨k, hk⟩ ↦ by
    rcases k with _ | _ | k
    · exact hA
    · exact hP0_den
    · omega
  have hdps_no_id (j : ℕ) (k : Fin 2) : BaseFactor.id k ∉ dpsBaseWord j := by
    simp [dpsBaseWord]
  have hexp3 : expandFactorAtoms (dpsTraceAtoms 3) =
      [(1, [.var 0, .var 1, .traceVar 1, .traceVar 1]),
       (-1, [.var 0, .var 1, .traceVar 1]),
       (-1, [.var 0, .var 1, .traceVar 1]),
       (1, [.var 0, .var 1])] := by
    simp [dpsTraceAtoms, expandFactorAtoms_cons]
  have hw3_sc : ∀ f ∈ ([.var 0, .var 1, .traceVar 1, .traceVar 1] : List (ExtFactor (Fin 2))),
      f.isTrace = true → f.mode = 1 := by
    intro f hf htr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp at htr ⊢
  have hw2_sc : ∀ f ∈ ([.var 0, .var 1, .traceVar 1] : List (ExtFactor (Fin 2))),
      f.isTrace = true → f.mode = 1 := by
    intro f hf htr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> simp at htr ⊢
  have hw1_sc : ∀ f ∈ ([.var 0, .var 1] : List (ExtFactor (Fin 2))),
      f.isTrace = true → f.mode = 1 := by
    intro f hf htr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> simp at htr
  have hOne_kr (A : Matrix.HermFrobenius (Fin 2)) :
      (hermCongr (dpsBaseOneEquiv 2 2)
        (evalBaseWord ![2, 2] (twoQubitAssign A P0) (dpsBaseWord 1))).toMatrix =
        A.toMatrix ⊗ₖ P0.toMatrix := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [toMatrix_hermCongr_apply, toMatrix_evalBaseWord_apply, Matrix.kronecker_apply,
      ← Equiv.prod_comp (finCongr (rfl : (dpsBaseWord 1).length = 2)).symm]
    erw [Fin.prod_univ_two]
    rfl
  refine ⟨by rw [length_expandFactorAtoms_dpsTraceAtoms]; norm_num, ?_, ?_⟩
  · let X₁ : ∀ s : List (BaseFactor (Fin 2)), HermTensorSpace (baseWordDims ![2, 2] s) := fun s ↦
      if s.length = 2 then evalBaseWord ![2, 2] (twoQubitAssign P0 P0) s
      else if s.length = 3 then evalBaseWord ![2, 2] (twoQubitAssign PM P0) s
      else evalBaseWord ![2, 2] (twoQubitAssign P1 P0) s
    refine ⟨X₁, fun s ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
    · dsimp only [X₁]
      split_ifs
      · exact (evalLinearizedRLT_sound_of_mem_densitySet ![2, 2] (hZ_den hP0_den) []).1 s
      · exact (evalLinearizedRLT_sound_of_mem_densitySet ![2, 2] (hZ_den hPM_den) []).1 s
      · exact (evalLinearizedRLT_sound_of_mem_densitySet ![2, 2] (hZ_den hP1_den) []).1 s
    · dsimp only [X₁]
      split_ifs
      · exact (evalLinearizedRLT_sound_of_mem_densitySet ![2, 2] (hZ_den hP0_den) []).2.1
          (dpsBaseWord j) (hdps_no_id j)
      · exact (evalLinearizedRLT_sound_of_mem_densitySet ![2, 2] (hZ_den hPM_den) []).2.1
          (dpsBaseWord j) (hdps_no_id j)
      · exact (evalLinearizedRLT_sound_of_mem_densitySet ![2, 2] (hZ_den hP1_den) []).2.1
          (dpsBaseWord j) (hdps_no_id j)
    · rw [evalLinearizedRLT_def, attach_sum_four hexp3]
      dsimp only
      simp only [one_smul, neg_smul]
      have ht1 := twoQubit_rlt_term_eval P1 P0 hP0_den.2
        [.var 0, .var 1, .traceVar 1, .traceVar 1] rfl hw3_sc
        (extUntraced_mode_eq_of_mem_expandFactorAtoms (c := 1) (by rw [hexp3]; simp))
      have ht2 := twoQubit_rlt_term_eval PM P0 hP0_den.2 [.var 0, .var 1, .traceVar 1] rfl hw2_sc
        (extUntraced_mode_eq_of_mem_expandFactorAtoms (c := -1) (by rw [hexp3]; simp))
      have ht4 := twoQubit_rlt_term_eval P0 P0 hP0_den.2 [.var 0, .var 1] rfl hw1_sc
        (extUntraced_mode_eq_of_mem_expandFactorAtoms (c := 1) (by rw [hexp3]; simp))
      change _ + -_ + -_ + _ = 0
      dsimp only [X₁]
      simp only [List.length_map, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceEqDiff, eq_self, ↓reduceIte]
      rw [ht1, ht2, ht4]
      ext σ τ
      simp only [map_zero, Matrix.zero_apply, map_add, map_neg,
        Matrix.add_apply, Matrix.neg_apply, toMatrix_hermCongr_apply, toMatrix_evalBaseWord_apply]
      erw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
      let a : Fin 2 := traceThreeOutEquiv.symm σ 0
      let b : Fin 2 := traceThreeOutEquiv.symm τ 0
      let c : Fin 2 := traceThreeOutEquiv.symm σ 1
      let d : Fin 2 := traceThreeOutEquiv.symm τ 1
      have ha (x y : Fin 2) :
          P1.toMatrix x y - PM.toMatrix x y - PM.toMatrix x y + P0.toMatrix x y = 0 := by
        fin_cases x <;> fin_cases y <;>
          simp [P0, P1, PM, v0, v1, map_smul, Matrix.HermFrobenius.toMatrix_outerSelf,
            Matrix.vecMulVec_apply, toMatrix_hermIdMat, Complex.real_smul] <;>
          norm_num
      change P1.toMatrix a b * P0.toMatrix c d +
        -(PM.toMatrix a b * P0.toMatrix c d) +
        -(PM.toMatrix a b * P0.toMatrix c d) +
        P0.toMatrix a b * P0.toMatrix c d = 0
      linear_combination ha a b * P0.toMatrix c d
    · intro hEq
      have hmat := congrFun (congrFun (congrArg Matrix.HermFrobenius.toMatrix hEq) (0, 0)) (0, 0)
      have hρ3 : hermCongr (dpsBaseIdxEquiv 2 2 3) (X₁ (dpsBaseWord 3)) =
          Matrix.HermFrobenius.ofIsHermitian
            (P1.toMatrix ⊗ₖ P0.toMatrix.kroneckerPower (Fin 3))
            (Matrix.IsHermitian.kronecker P1.isHermitian_toMatrix
              (isHermitian_kroneckerPower P0.isHermitian_toMatrix)) := by
        apply Matrix.HermFrobenius.toMatrix_injective
        simpa [X₁, dpsBaseWord] using dpsBaseIdxEquiv_evalBaseWord_eq_kronecker P1 P0 3
      have hρ1 : (hermCongr (dpsBaseOneEquiv 2 2) (X₁ (dpsBaseWord 1))).toMatrix =
          P0.toMatrix ⊗ₖ P0.toMatrix := hOne_kr P0
      rw [hρ3, toMatrix_extPartialTrace_kronecker_kroneckerPower (by decide : 0 < 3)
        P1.isHermitian_toMatrix P0.isHermitian_toMatrix hP0_den.2, hρ1] at hmat
      simp only [Matrix.kronecker_apply, P0, P1,
        Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply] at hmat
      norm_num [v0, v1] at hmat
  · let X₂ : ∀ s : List (BaseFactor (Fin 2)), HermTensorSpace (baseWordDims ![2, 2] s) := fun s ↦
      if s.length = 3 then evalBaseWord ![2, 2] (twoQubitAssign P1 P0) s
      else evalBaseWord ![2, 2] (twoQubitAssign P0 P0) s
    refine ⟨X₂, fun s ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
    · dsimp only [X₂]
      split_ifs
      · exact (evalLinearizedRLT_sound_of_mem_densitySet ![2, 2] (hZ_den hP1_den) []).1 s
      · exact (evalLinearizedRLT_sound_of_mem_densitySet ![2, 2] (hZ_den hP0_den) []).1 s
    · dsimp only [X₂]
      split_ifs
      · exact (evalLinearizedRLT_sound_of_mem_densitySet ![2, 2] (hZ_den hP1_den) []).2.1
          (dpsBaseWord j) (hdps_no_id j)
      · exact (evalLinearizedRLT_sound_of_mem_densitySet ![2, 2] (hZ_den hP0_den) []).2.1
          (dpsBaseWord j) (hdps_no_id j)
    · apply Matrix.HermFrobenius.toMatrix_injective
      have hρ3 : hermCongr (dpsBaseIdxEquiv 2 2 3) (X₂ (dpsBaseWord 3)) =
          Matrix.HermFrobenius.ofIsHermitian
            (P0.toMatrix ⊗ₖ P0.toMatrix.kroneckerPower (Fin 3))
            (Matrix.IsHermitian.kronecker P0.isHermitian_toMatrix
              (isHermitian_kroneckerPower P0.isHermitian_toMatrix)) := by
        apply Matrix.HermFrobenius.toMatrix_injective
        simpa [X₂, dpsBaseWord] using dpsBaseIdxEquiv_evalBaseWord_eq_kronecker P0 P0 3
      rw [hρ3, toMatrix_extPartialTrace_kronecker_kroneckerPower (by decide : 0 < 3)
        P0.isHermitian_toMatrix P0.isHermitian_toMatrix hP0_den.2]
      exact (hOne_kr P0).symm
    · intro hZero
      let zIdx : TensorIdx (baseWordDims ![2, 2] [.var 0, .var 1]) :=
        fun i ↦ ⟨0, by rw [baseWordDims_apply]; rcases i with ⟨_ | _ | i, hi⟩ <;> simp at hi ⊢⟩
      have ht1 := twoQubit_rlt_term_eval P0 P0 hP0_den.2
        [.var 0, .var 1, .traceVar 1, .traceVar 1] rfl hw3_sc
        (extUntraced_mode_eq_of_mem_expandFactorAtoms (c := 1) (by rw [hexp3]; simp))
      have ht2 := twoQubit_rlt_term_eval P1 P0 hP0_den.2 [.var 0, .var 1, .traceVar 1] rfl hw2_sc
        (extUntraced_mode_eq_of_mem_expandFactorAtoms (c := -1) (by rw [hexp3]; simp))
      have ht4 := twoQubit_rlt_term_eval P0 P0 hP0_den.2 [.var 0, .var 1] rfl hw1_sc
        (extUntraced_mode_eq_of_mem_expandFactorAtoms (c := 1) (by rw [hexp3]; simp))
      have hEval : evalLinearizedRLT ![2, 2] X₂ (dpsTraceAtoms 3) =
          hermCongr traceThreeOutEquiv
            (evalBaseWord ![2, 2] (twoQubitAssign P0 P0) [.var 0, .var 1]) +
          -(hermCongr traceThreeOutEquiv
            (evalBaseWord ![2, 2] (twoQubitAssign P1 P0) [.var 0, .var 1])) +
          -(hermCongr traceThreeOutEquiv
            (evalBaseWord ![2, 2] (twoQubitAssign P1 P0) [.var 0, .var 1])) +
          hermCongr traceThreeOutEquiv
            (evalBaseWord ![2, 2] (twoQubitAssign P0 P0) [.var 0, .var 1]) := by
        rw [evalLinearizedRLT_def, attach_sum_four hexp3]
        dsimp only
        simp only [one_smul, neg_smul]
        change _ + -_ + -_ + _ = _
        dsimp only [X₂]
        simp only [List.length_map, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.reduceEqDiff, eq_self, ↓reduceIte]
        exact congrArg₂ (· + ·)
          (congrArg₂ (· + ·)
            (congrArg₂ (· + ·) ht1 (congrArg Neg.neg ht2))
            (congrArg Neg.neg ht2))
          ht4
      rw [hZero] at hEval
      have h0 := congrFun (congrFun (congrArg Matrix.HermFrobenius.toMatrix hEval.symm)
        (traceThreeOutEquiv zIdx)) (traceThreeOutEquiv zIdx)
      simp only [map_zero, Matrix.zero_apply, map_add, map_neg,
        Matrix.add_apply, Matrix.neg_apply, toMatrix_hermCongr_apply, Equiv.symm_apply_apply,
        toMatrix_evalBaseWord_apply] at h0
      erw [Fin.prod_univ_two, Fin.prod_univ_two] at h0
      dsimp only [twoQubitAssign, zIdx] at h0
      change (P0.toMatrix 0 0 * P0.toMatrix 0 0 +
        -(P1.toMatrix 0 0 * P0.toMatrix 0 0) +
        -(P1.toMatrix 0 0 * P0.toMatrix 0 0) +
        P0.toMatrix 0 0 * P0.toMatrix 0 0) = 0 at h0
      simp only [P0, P1, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply] at h0
      norm_num [v0, v1] at h0

end DPSConstraintRecovery

attribute [nolint defsWithUnderscore]
  dpsBaseWord dpsBaseIdxEquiv dpsBaseOneEquiv dpsPosAtoms
  dpsPPTSubsetAtoms dpsPPTAtoms dpsTraceAtoms dpsTraceStepAtoms

end Papers.arxiv_2511_05258

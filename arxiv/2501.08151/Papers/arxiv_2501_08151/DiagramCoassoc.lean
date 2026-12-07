module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08151.NestedContraction

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel

/-!
# Extraction-Contraction Coassociativity of Feynman Diagrams

Establishes the nested admissible subforest bijection, coaction coassociativity of
`\Delta_\mathbf{F}^-`, and Hopf coassociativity of `\hat{\Delta}_\mathbf{F}^-` on
`DiagramForestAlg` under standard Lean axioms, following Bruned and Hou (`arXiv:2501.08151v3`,
Section 4.2, `multi_indices_QFT.tex` L2707–2708, L2780–2788, L2949–2981).

## Main declarations

- `deltaFMinusAlg_coassoc`, `deltaFMinusAlg_coassoc_apply`: coaction coassociativity
  `(\mathrm{id} \otimes \Delta_\mathbf{F}^-) \circ \Delta_\mathbf{F}^- =
  \mathrm{assoc} \circ (\hat{\Delta}_\mathbf{F}^- \otimes \mathrm{id}) \circ \Delta_\mathbf{F}^-`.
- `deltaFHat_coassoc`, `deltaFHat_coassoc_apply`: Hopf coassociativity of
  `\hat{\Delta}_\mathbf{F}^-`.

## Source correspondence

- Coaction equation and projected coproduct `\hat{\Delta}_\mathbf{F}^-` (`multi_indices_QFT.tex`,
  L2950–2956, L2978–2981)

## Formalization Notes

Projecting the primitive term `\pi_\mathbf{F}^-(\Gamma) \otimes \emptyset_\mathbf{F}` in
`deltaFMinus` ensures that `\Delta_\mathbf{F}^-` lands in
`\langle \mathcal{F}_- \rangle \otimes \langle \mathcal{F} \rangle` and satisfies exact coaction
coassociativity on all diagrams (see `DiagramHopf.lean` for the concrete 2-edge dipole
counterexample on `deltaFMinusUnproj`).
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct

/-! ### Section 1: Block Choices and Nested Admissible Subforest Bijection -/

private inductive VertexBlockChoice (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram)
    (V : Finset (Fin G.nv)) (hV : IsConnectedVertexBlock G V)
  | keepRight : VertexBlockChoice d ℓ G V hV
  | keepLeft : VertexBlockChoice d ℓ G V hV
  | split (T : AdmissibleSubforest (inducedSubdiagram G V hV))
      (hT : IsNegDegForest d ℓ T.extractedForest)
      (hC : IsNegDegDiagram d ℓ (contract (inducedSubdiagram G V hV) T).toFeynmanDiagram) :
      VertexBlockChoice d ℓ G V hV

private noncomputable def vertexBlockChoiceEquivSum (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram)
    (V : Finset (Fin G.nv)) (hV : IsConnectedVertexBlock G V) :
    VertexBlockChoice d ℓ G V hV ≃
      Bool ⊕ {T : AdmissibleSubforest (inducedSubdiagram G V hV) //
        IsNegDegForest d ℓ T.extractedForest ∧
          IsNegDegDiagram d ℓ (contract (inducedSubdiagram G V hV) T).toFeynmanDiagram} where
  toFun
    | .keepRight => Sum.inl true
    | .keepLeft => Sum.inl false
    | .split T hT hC => Sum.inr ⟨T, hT, hC⟩
  invFun
    | Sum.inl true => .keepRight
    | Sum.inl false => .keepLeft
    | Sum.inr ⟨T, hT, hC⟩ => .split T hT hC
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with ((_ | _) | ⟨T, hT, hC⟩) <;> rfl

private noncomputable instance instFintypeVertexBlockChoice (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram)
    (V : Finset (Fin G.nv)) (hV : IsConnectedVertexBlock G V) :
    Fintype (VertexBlockChoice d ℓ G V hV) := by
  classical
  exact Fintype.ofEquiv _ (vertexBlockChoiceEquivSum d ℓ G V hV).symm

private noncomputable instance instDecidableEqVertexBlockChoice (d : ℕ) (ℓ : ℝ)
    (G : ConcreteDiagram) (V : Finset (Fin G.nv)) (hV : IsConnectedVertexBlock G V) :
    DecidableEq (VertexBlockChoice d ℓ G V hV) := by
  classical
  infer_instance

noncomputable local instance instDecidableIsNegDegForest (d : ℕ) (ℓ : ℝ) (F : DiagramForest) :
    Decidable (IsNegDegForest d ℓ F) := by
  classical
  infer_instance

private noncomputable def choiceLeftTerm {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    {V : Finset (Fin G.nv)} {hV : IsConnectedVertexBlock G V}
    (c : VertexBlockChoice d ℓ G V hV) : DiagramForestAlg :=
  match c with
  | .keepRight => 1
  | .keepLeft => MvPolynomial.X (inducedSubdiagram G V hV).toFeynmanDiagram
  | .split T _ _ => forestMonomialF T.extractedForest

private noncomputable def choiceRightTerm {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    {V : Finset (Fin G.nv)} {hV : IsConnectedVertexBlock G V}
    (c : VertexBlockChoice d ℓ G V hV) : DiagramForestAlg :=
  match c with
  | .keepRight => MvPolynomial.X (inducedSubdiagram G V hV).toFeynmanDiagram
  | .keepLeft => 1
  | .split T _ _ => MvPolynomial.X (contract (inducedSubdiagram G V hV) T).toFeynmanDiagram

private theorem deltaFHat_inducedSubdiagram_eq_sum {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    {V : Finset (Fin G.nv)} {hV : IsConnectedVertexBlock G V}
    (hneg : IsNegDegDiagram d ℓ (inducedSubdiagram G V hV).toFeynmanDiagram) :
    deltaFHat d ℓ (MvPolynomial.X (inducedSubdiagram G V hV).toFeynmanDiagram) =
      ∑ c : VertexBlockChoice d ℓ G V hV,
        choiceLeftTerm c ⊗ₜ[ℝ] choiceRightTerm c := by
  classical
  rw [Fintype.sum_equiv (vertexBlockChoiceEquivSum d ℓ G V hV) _
    (fun x ↦ choiceLeftTerm ((vertexBlockChoiceEquivSum d ℓ G V hV).symm x) ⊗ₜ[ℝ]
      choiceRightTerm ((vertexBlockChoiceEquivSum d ℓ G V hV).symm x))
    fun c ↦ by simp]
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [vertexBlockChoiceEquivSum, Equiv.coe_fn_symm_mk, choiceLeftTerm, choiceRightTerm]
  rw [deltaFHat_apply, deltaFMinusAlg_X, deltaFMinus_def, projNegF_X_of_negDeg hneg,
    map_add, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, AlgHom.id_apply, map_one, projNegF_X_of_negDeg hneg,
    deltaF_mk, concreteDeltaF_def, map_sum]
  congr 1
  symm
  rw [← Finset.sum_toFinset_eq_subtype
      (fun T : AdmissibleSubforest (inducedSubdiagram G V hV) ↦
        IsNegDegForest d ℓ T.extractedForest ∧
          IsNegDegDiagram d ℓ (contract (inducedSubdiagram G V hV) T).toFeynmanDiagram)
      (fun T ↦ forestMonomialF T.extractedForest ⊗ₜ[ℝ]
        MvPolynomial.X (contract (inducedSubdiagram G V hV) T).toFeynmanDiagram),
    Set.toFinset_ofPred, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  split_ifs with hTC hT hT
  · rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, projNegF_X_of_negDeg hTC.2]
  · exact absurd hTC.1 hT
  · have hnotC : ¬ IsNegDegDiagram d ℓ (contract (inducedSubdiagram G V hV) T).toFeynmanDiagram :=
      fun hC ↦ hTC ⟨hT, hC⟩
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, projNegF_X_of_not_negDeg hnotC,
      TensorProduct.tmul_zero]
  · rw [map_zero]

private abbrev BlockChoiceFamily (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram)
    (S : AdmissibleSubforest G) :=
  (V : S.blocks) → VertexBlockChoice d ℓ G V.1 (S.blocks_valid V.1 V.2)

private abbrev MixedBlockChoice (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram) :=
  Σ S : NegDegAdmissibleSubforest d ℓ G,
    {c : BlockChoiceFamily d ℓ G S.1 //
      (¬ ∀ V, c V = .keepRight) ∧ (¬ ∀ V, c V = .keepLeft)}

private abbrev NestedSubforest (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram) :=
  Σ S₁ : NegDegAdmissibleSubforest d ℓ G,
    NegDegAdmissibleSubforest d ℓ (contract G S₁.1)

private noncomputable def choiceS1Blocks {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    {V : Finset (Fin G.nv)} {hV : IsConnectedVertexBlock G V}
    (c : VertexBlockChoice d ℓ G V hV) : Finset (Finset (Fin G.nv)) := by
  classical
  exact match c with
  | .keepRight => ∅
  | .keepLeft => {V}
  | .split T _ _ => T.blocks.image (liftBlockSubset G V hV)

private theorem choiceS1Blocks_subset {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    {V : Finset (Fin G.nv)} {hV : IsConnectedVertexBlock G V}
    (c : VertexBlockChoice d ℓ G V hV) {B : Finset (Fin G.nv)}
    (hB : B ∈ choiceS1Blocks c) : B ⊆ V := by
  classical
  cases c with
  | keepRight => simp [choiceS1Blocks] at hB
  | keepLeft =>
    have hEq : B = V := by simpa [choiceS1Blocks] using hB
    exact hEq ▸ Finset.Subset.refl V
  | split T _ _ =>
    simp only [choiceS1Blocks, Finset.mem_image] at hB
    obtain ⟨U, _, rfl⟩ := hB
    exact liftBlockSubset_subset G V hV U

private theorem choiceS1Blocks_valid_and_negDeg {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    {V : Finset (Fin G.nv)} {hV : IsConnectedVertexBlock G V}
    (hV_neg : IsNegDegDiagram d ℓ (inducedSubdiagram G V hV).toFeynmanDiagram)
    (c : VertexBlockChoice d ℓ G V hV) {B : Finset (Fin G.nv)}
    (hB : B ∈ choiceS1Blocks c) :
    ∃ hBc : IsConnectedVertexBlock G B,
      IsNegDegDiagram d ℓ (inducedSubdiagram G B hBc).toFeynmanDiagram := by
  classical
  cases c with
  | keepRight => simp [choiceS1Blocks] at hB
  | keepLeft =>
    have hEq : B = V := by simpa [choiceS1Blocks] using hB
    subst hEq
    exact ⟨hV, hV_neg⟩
  | split T hT _ =>
    simp only [choiceS1Blocks, Finset.mem_image] at hB
    obtain ⟨U, hU, rfl⟩ := hB
    have hUc := T.blocks_valid U hU
    have hBc := (isConnectedVertexBlock_liftBlockSubset_iff G V hV U).mpr hUc
    refine ⟨hBc, ?_⟩
    rw [← inducedSubdiagram_liftBlockSubset_eq G V hV U hUc]
    exact (AdmissibleSubforest.isNegDegForest_extractedForest_iff d ℓ T).mp hT U hU

private theorem choiceS1Blocks_pairwiseDisjoint {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    {V : Finset (Fin G.nv)} {hV : IsConnectedVertexBlock G V}
    (c : VertexBlockChoice d ℓ G V hV) :
    (choiceS1Blocks c : Set (Finset (Fin G.nv))).PairwiseDisjoint id := by
  classical
  intro B₁ hB₁ B₂ hB₂ hne
  cases c with
  | keepRight => simp [choiceS1Blocks] at hB₁
  | keepLeft =>
    have h1 : B₁ = V := by simpa [choiceS1Blocks] using hB₁
    have h2 : B₂ = V := by simpa [choiceS1Blocks] using hB₂
    exact absurd (h1.trans h2.symm) hne
  | split T _ _ =>
    simp only [choiceS1Blocks, Finset.mem_coe, Finset.mem_image] at hB₁ hB₂
    obtain ⟨U₁, hU₁, rfl⟩ := hB₁
    obtain ⟨U₂, hU₂, rfl⟩ := hB₂
    have hUne : U₁ ≠ U₂ := fun h ↦ hne (congrArg _ h)
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨x₁, hx₁, rfl⟩ := (mem_liftBlockSubset G V hV U₁ z).mp hz₁
    obtain ⟨x₂, hx₂, hxEq⟩ := (mem_liftBlockSubset G V hV U₂ _).mp hz₂
    have hx12 := liftBlockSubset_inj G V hV hxEq
    exact Finset.disjoint_left.mp (T.blocks_disjoint hU₁ hU₂ hUne) hx₁ (hx12 ▸ hx₂)

private noncomputable def toNestedS1 {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (x : MixedBlockChoice d ℓ G) : NegDegAdmissibleSubforest d ℓ G :=
  let S := x.1.1
  let hS_neg := (AdmissibleSubforest.isNegDegForest_extractedForest_iff d ℓ S).mp x.1.2
  let c := x.2.1
  let blocks₁ : Finset (Finset (Fin G.nv)) :=
    Finset.univ.biUnion fun V : S.blocks ↦ choiceS1Blocks (c V)
  have hmem₁ : ∀ B, B ∈ blocks₁ ↔ ∃ V : S.blocks, B ∈ choiceS1Blocks (c V) := by
    intro B; simp [blocks₁]
  ⟨{
    blocks := blocks₁
    blocks_nonempty := by
      have hnotR := x.2.2.1; push Not at hnotR; obtain ⟨V, hV⟩ := hnotR
      rcases hEq : c V with _ | _ | ⟨T, hT, hC⟩
      · exact absurd hEq hV
      · exact ⟨V.1, (hmem₁ V.1).mpr ⟨V, by simp [hEq, choiceS1Blocks]⟩⟩
      · obtain ⟨U, hU⟩ := T.blocks_nonempty
        refine ⟨liftBlockSubset G V.1 (S.blocks_valid V.1 V.2) U, (hmem₁ _).mpr ⟨V, ?_⟩⟩
        simp only [hEq, choiceS1Blocks, Finset.mem_image]
        exact ⟨U, hU, rfl⟩
    blocks_valid := fun B hB ↦ by
      obtain ⟨V, hBV⟩ := (hmem₁ B).mp hB
      exact (choiceS1Blocks_valid_and_negDeg (hS_neg V.1 V.2) (c V) hBV).1
    blocks_disjoint := fun B₁ hB₁ B₂ hB₂ hne ↦ by
      obtain ⟨V₁, hBV₁⟩ := (hmem₁ B₁).mp hB₁
      obtain ⟨V₂, hBV₂⟩ := (hmem₁ B₂).mp hB₂
      by_cases hV12 : V₁ = V₂
      · subst hV12; exact choiceS1Blocks_pairwiseDisjoint (c V₁) hBV₁ hBV₂ hne
      · exact (S.blocks_disjoint V₁.2 V₂.2 (Subtype.coe_ne_coe.mpr hV12)).mono
          (choiceS1Blocks_subset (c V₁) hBV₁) (choiceS1Blocks_subset (c V₂) hBV₂)
    not_full := fun hfull ↦ by
      have huniv : (Finset.univ : Finset (Fin G.nv)) ∈ blocks₁ := by simp [hfull]
      obtain ⟨V, hBV⟩ := (hmem₁ Finset.univ).mp huniv
      have hlt := S.block_card_lt V.2
      have hle := Finset.card_le_card (choiceS1Blocks_subset (c V) hBV)
      rw [Finset.card_univ, Fintype.card_fin] at hle; omega
  }, (AdmissibleSubforest.isNegDegForest_extractedForest_iff d ℓ _).mpr fun B hB ↦ by
      obtain ⟨V, hBV⟩ := (hmem₁ B).mp hB
      exact (choiceS1Blocks_valid_and_negDeg (hS_neg V.1 V.2) (c V) hBV).2⟩

private theorem mem_toNestedS1_blocks_iff {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (x : MixedBlockChoice d ℓ G) (B : Finset (Fin G.nv)) :
    B ∈ (toNestedS1 x).1.blocks ↔ ∃ V : x.1.1.blocks, B ∈ choiceS1Blocks (x.2.1 V) := by
  simp [toNestedS1]

private theorem toNestedS1_saturated {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (x : MixedBlockChoice d ℓ G) (V : x.1.1.blocks) :
    IsSaturatedSubset (toNestedS1 x).1 V.1 := by
  rw [isSaturatedSubset_iff]
  intro B hB ⟨z, hzB, hzV⟩
  obtain ⟨V', hBV'⟩ := (mem_toNestedS1_blocks_iff x B).mp hB
  have hsub := choiceS1Blocks_subset (x.2.1 V') hBV'
  exact (x.1.1.eq_of_mem_of_mem V'.2 V.2 (hsub hzB) hzV) ▸ hsub

private theorem mem_toNestedS1_subset_iff {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (x : MixedBlockChoice d ℓ G) (V : x.1.1.blocks) (B : Finset (Fin G.nv)) (hBV : B ⊆ V.1) :
    B ∈ (toNestedS1 x).1.blocks ↔ B ∈ choiceS1Blocks (x.2.1 V) := by
  refine ⟨fun hB ↦ ?_, fun hB ↦ (mem_toNestedS1_blocks_iff x B).mpr ⟨V, hB⟩⟩
  have hB2 := (isConnectedVertexBlock_iff.mp ((toNestedS1 x).1.blocks_valid B hB)).1
  obtain ⟨z, hzB⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) hB2)
  obtain ⟨V', hBV'⟩ := (mem_toNestedS1_blocks_iff x B).mp hB
  have hEq : V' = V := Subtype.ext <|
    x.1.1.eq_of_mem_of_mem V'.2 V.2 (choiceS1Blocks_subset (x.2.1 V') hBV' hzB) (hBV hzB)
  exact hEq ▸ hBV'

private theorem disjoint_image_toNestedS1 {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (x : MixedBlockChoice d ℓ G) {V₁ V₂ : x.1.1.blocks} (hne : V₁ ≠ V₂) :
    Disjoint (V₁.1.image (contractProj G (toNestedS1 x).1))
      (V₂.1.image (contractProj G (toNestedS1 x).1)) := by
  refine Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_
  obtain ⟨z, hz₁, rfl⟩ := Finset.mem_image.mp ha₁
  have hz₂ := (mem_image_contractProj_iff_of_saturated (toNestedS1_saturated x V₂) z).mp ha₂
  exact hne (Subtype.ext (x.1.1.eq_of_mem_of_mem V₁.2 V₂.2 hz₁ hz₂))

private theorem image_toNestedS1_valid_and_negDeg {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (x : MixedBlockChoice d ℓ G) (V : x.1.1.blocks) (hnotL : x.2.1 V ≠ .keepLeft) :
    ∃ hW : IsConnectedVertexBlock (contract G (toNestedS1 x).1)
        (V.1.image (contractProj G (toNestedS1 x).1)),
      (inducedSubdiagram (contract G (toNestedS1 x).1)
          (V.1.image (contractProj G (toNestedS1 x).1)) hW).toFeynmanDiagram =
        (match x.2.1 V with
          | .keepRight =>
              (inducedSubdiagram G V.1 (x.1.1.blocks_valid V.1 V.2)).toFeynmanDiagram
          | .keepLeft =>
              (inducedSubdiagram G V.1 (x.1.1.blocks_valid V.1 V.2)).toFeynmanDiagram
          | .split T _ _ =>
              (contract (inducedSubdiagram G V.1 (x.1.1.blocks_valid V.1 V.2))
                T).toFeynmanDiagram) ∧
      IsNegDegDiagram d ℓ
        (inducedSubdiagram (contract G (toNestedS1 x).1)
          (V.1.image (contractProj G (toNestedS1 x).1)) hW).toFeynmanDiagram := by
  have hV_neg := (AdmissibleSubforest.isNegDegForest_extractedForest_iff d ℓ x.1.1).mp
    x.1.2 V.1 V.2
  have hsat := toNestedS1_saturated x V
  rcases hEq : x.2.1 V with _ | _ | ⟨T, hT, hC⟩
  · have hdisj : ∀ B ∈ (toNestedS1 x).1.blocks, Disjoint B V.1 := fun B hB ↦
      Finset.disjoint_left.mpr fun z hzB hzV ↦ by
        have hmem := (mem_toNestedS1_subset_iff x V B (hsat.subset hB ⟨z, hzB, hzV⟩)).mp hB
        simp [hEq, choiceS1Blocks] at hmem
    have hIso := inducedSubdiagram_image_eq_of_disjoint (toNestedS1 x).1
      (x.1.1.blocks_valid V.1 V.2) hdisj
    exact ⟨isConnectedVertexBlock_image_of_disjoint (toNestedS1 x).1
      (x.1.1.blocks_valid V.1 V.2) hdisj, hIso, hIso.symm ▸ hV_neg⟩
  · exact absurd hEq hnotL
  · have hT_blocks : ∀ B : Finset (Fin G.nv), B ⊆ V.1 →
        (B ∈ (toNestedS1 x).1.blocks ↔ ∃ U ∈ T.blocks,
          liftBlockSubset G V.1 (x.1.1.blocks_valid V.1 V.2) U = B) := fun B hBV ↦ by
      rw [mem_toNestedS1_subset_iff x V B hBV, hEq]; simp [choiceS1Blocks]
    have hIso := inducedSubdiagram_image_eq_of_split (toNestedS1 x).1
      (x.1.1.blocks_valid V.1 V.2) hsat T hT_blocks
    exact ⟨isConnectedVertexBlock_image_of_split (toNestedS1 x).1
      (x.1.1.blocks_valid V.1 V.2) hsat T hT_blocks, hIso, hIso.symm ▸ hC⟩

private noncomputable def toNestedS2 {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (x : MixedBlockChoice d ℓ G) :
    NegDegAdmissibleSubforest d ℓ (contract G (toNestedS1 x).1) :=
  let rightIdx := Finset.univ.filter fun V : x.1.1.blocks ↦ x.2.1 V ≠ .keepLeft
  let blocks₂ := rightIdx.image fun V ↦ V.1.image (contractProj G (toNestedS1 x).1)
  have hmem₂ : ∀ W, W ∈ blocks₂ ↔
      ∃ V : x.1.1.blocks, x.2.1 V ≠ .keepLeft ∧
        V.1.image (contractProj G (toNestedS1 x).1) = W := fun W ↦ by
    simp only [blocks₂, rightIdx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  ⟨{
    blocks := blocks₂
    blocks_nonempty := by
      have hnotL := x.2.2.2; push Not at hnotL; obtain ⟨V, hV⟩ := hnotL
      exact ⟨V.1.image (contractProj G (toNestedS1 x).1), (hmem₂ _).mpr ⟨V, hV, rfl⟩⟩
    blocks_valid := fun W hW ↦ by
      obtain ⟨V, hnotL, rfl⟩ := (hmem₂ W).mp hW
      exact (image_toNestedS1_valid_and_negDeg x V hnotL).1
    blocks_disjoint := fun W₁ hW₁ W₂ hW₂ hne ↦ by
      obtain ⟨V₁, _, rfl⟩ := (hmem₂ W₁).mp hW₁
      obtain ⟨V₂, _, rfl⟩ := (hmem₂ W₂).mp hW₂
      exact disjoint_image_toNestedS1 x fun h ↦
        hne (congrArg (fun V : x.1.1.blocks ↦ V.1.image (contractProj G (toNestedS1 x).1)) h)
    not_full := fun hfull ↦ by
      have huniv : Finset.univ ∈ blocks₂ := by simp [hfull]
      obtain ⟨V, _, hV_eq⟩ := (hmem₂ Finset.univ).mp huniv
      have hVu : V.1 = Finset.univ := Finset.eq_univ_iff_forall.mpr fun z ↦
        (mem_image_contractProj_iff_of_saturated (toNestedS1_saturated x V) z).mp
          (hV_eq ▸ Finset.mem_univ _)
      have hlt := x.1.1.block_card_lt V.2
      rw [hVu, Finset.card_univ, Fintype.card_fin] at hlt
      exact lt_irrefl _ hlt
  }, (AdmissibleSubforest.isNegDegForest_extractedForest_iff d ℓ _).mpr fun W hW ↦ by
      obtain ⟨V, hnotL, rfl⟩ := (hmem₂ W).mp hW
      exact (image_toNestedS1_valid_and_negDeg x V hnotL).2.2⟩

private theorem mem_toNestedS2_blocks_iff {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (x : MixedBlockChoice d ℓ G) (W : Finset (Fin (contract G (toNestedS1 x).1).nv)) :
    W ∈ (toNestedS2 x).1.blocks ↔
      ∃ V : x.1.1.blocks, x.2.1 V ≠ .keepLeft ∧
        V.1.image (contractProj G (toNestedS1 x).1) = W := by
  simp only [toNestedS2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable abbrev toNested {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (x : MixedBlockChoice d ℓ G) : NestedSubforest d ℓ G :=
  ⟨toNestedS1 x, toNestedS2 x⟩

private noncomputable def blockMonomial (G : ConcreteDiagram) (B : Finset (Fin G.nv)) :
    DiagramForestAlg := by
  classical
  exact if hB : IsConnectedVertexBlock G B then
    MvPolynomial.X (inducedSubdiagram G B hB).toFeynmanDiagram else 1

private theorem blockMonomial_of_valid {G : ConcreteDiagram} {B : Finset (Fin G.nv)}
    (hB : IsConnectedVertexBlock G B) :
    blockMonomial G B = MvPolynomial.X (inducedSubdiagram G B hB).toFeynmanDiagram := by
  simp only [blockMonomial, hB, ↓reduceDIte]

private theorem forestMonomialF_extractedForest_eq_prod {G : ConcreteDiagram}
    (S : AdmissibleSubforest G) :
    forestMonomialF S.extractedForest = ∏ B ∈ S.blocks, blockMonomial G B := by
  rw [forestMonomialF_extractedForest]
  have hcongr : (∏ V : S.blocks,
      MvPolynomial.X (inducedSubdiagram G V.1 (S.blocks_valid V.1 V.2)).toFeynmanDiagram) =
      ∏ V : S.blocks, blockMonomial G V.1 :=
    Finset.prod_congr rfl fun V _ ↦ (blockMonomial_of_valid (S.blocks_valid V.1 V.2)).symm
  rw [hcongr, Finset.prod_coe_sort S.blocks (blockMonomial G)]

private theorem toNested_left_extractedForest {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (x : MixedBlockChoice d ℓ G) :
    forestMonomialF (toNestedS1 x).1.extractedForest =
      ∏ V : x.1.1.blocks, choiceLeftTerm (x.2.1 V) := by
  rw [forestMonomialF_extractedForest_eq_prod]
  have hbiU : (toNestedS1 x).1.blocks =
      Finset.univ.biUnion (fun V : x.1.1.blocks ↦ choiceS1Blocks (x.2.1 V)) := rfl
  have hdisj : ((Finset.univ : Finset x.1.1.blocks) : Set x.1.1.blocks).PairwiseDisjoint
      (fun V ↦ choiceS1Blocks (x.2.1 V)) := fun V₁ _ V₂ _ hne ↦
    Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ hne <| by
      have hBm := (mem_toNestedS1_blocks_iff x B).mpr ⟨V₁, hB₁⟩
      have hB2 := (isConnectedVertexBlock_iff.mp ((toNestedS1 x).1.blocks_valid B hBm)).1
      obtain ⟨z, hzB⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) hB2)
      exact Subtype.ext <| x.1.1.eq_of_mem_of_mem V₁.2 V₂.2
        (choiceS1Blocks_subset (x.2.1 V₁) hB₁ hzB) (choiceS1Blocks_subset (x.2.1 V₂) hB₂ hzB)
  rw [hbiU, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun V _ ↦ ?_
  rcases hEq : x.2.1 V with _ | _ | ⟨T, hT, hC⟩
  · simp [choiceS1Blocks, choiceLeftTerm]
  · simp [choiceS1Blocks, choiceLeftTerm, blockMonomial_of_valid (x.1.1.blocks_valid V.1 V.2)]
  · simp only [choiceS1Blocks, choiceLeftTerm]
    rw [Finset.prod_image fun U₁ _ U₂ _ h ↦
      liftBlockSubset_injective G V.1 (x.1.1.blocks_valid V.1 V.2) h,
      forestMonomialF_extractedForest_eq_prod]
    refine Finset.prod_congr rfl fun U hU ↦ ?_
    have hUc := T.blocks_valid U hU
    have hBc := (isConnectedVertexBlock_liftBlockSubset_iff G V.1
      (x.1.1.blocks_valid V.1 V.2) U).mpr hUc
    rw [blockMonomial_of_valid hBc, blockMonomial_of_valid hUc,
      inducedSubdiagram_liftBlockSubset_eq G V.1 (x.1.1.blocks_valid V.1 V.2) U hUc]

private theorem toNested_right_extractedForest {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (x : MixedBlockChoice d ℓ G) :
    forestMonomialF (toNestedS2 x).1.extractedForest =
      ∏ V : x.1.1.blocks, choiceRightTerm (x.2.1 V) := by
  rw [forestMonomialF_extractedForest_eq_prod]
  let rightIdx := Finset.univ.filter fun V : x.1.1.blocks ↦ x.2.1 V ≠ .keepLeft
  have hb₂ : (toNestedS2 x).1.blocks =
      rightIdx.image (fun V ↦ V.1.image (contractProj G (toNestedS1 x).1)) := rfl
  have hinj : Set.InjOn (fun V : x.1.1.blocks ↦ V.1.image (contractProj G (toNestedS1 x).1))
      (rightIdx : Set x.1.1.blocks) := fun V₁ _ V₂ _ hEq ↦ by
    dsimp only at hEq; by_contra hne
    have hV2 := (isConnectedVertexBlock_iff.mp (x.1.1.blocks_valid V₁.1 V₁.2)).1
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) hV2)
    have ha := Finset.mem_image_of_mem (contractProj G (toNestedS1 x).1) hz
    exact Finset.disjoint_left.mp (disjoint_image_toNestedS1 x hne) ha (hEq ▸ ha)
  rw [hb₂, Finset.prod_image hinj]
  have hterm : ∀ V ∈ rightIdx,
      blockMonomial (contract G (toNestedS1 x).1)
        (V.1.image (contractProj G (toNestedS1 x).1)) = choiceRightTerm (x.2.1 V) := by
    intro V hV
    have hnotL : x.2.1 V ≠ .keepLeft := (Finset.mem_filter.mp hV).2
    obtain ⟨hW, hIso, _⟩ := image_toNestedS1_valid_and_negDeg x V hnotL
    rw [blockMonomial_of_valid hW, hIso]
    rcases hEq : x.2.1 V with _ | _ | ⟨T, hT, hC⟩
    · rfl
    · exact absurd hEq hnotL
    · rfl
  rw [Finset.prod_congr rfl hterm]
  refine Finset.prod_subset (Finset.subset_univ rightIdx) fun V _ hnot ↦ ?_
  have hL : x.2.1 V = .keepLeft := by
    by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ V, hne⟩)
  simp [hL, choiceRightTerm]

private theorem toNested_contract {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (x : MixedBlockChoice d ℓ G) :
    (contract (contract G (toNestedS1 x).1) (toNestedS2 x).1).toFeynmanDiagram =
      (contract G x.1.1).toFeynmanDiagram := by
  let S₁ := (toNestedS1 x).1
  let S₂ := (toNestedS2 x).1
  let q : Fin G.nv → Fin (contract (contract G S₁) S₂).nv :=
    fun v ↦ contractProj (contract G S₁) S₂ (contractProj G S₁ v)
  have hq_surj : Function.Surjective q :=
    (contractProj_surjective (contract G S₁) S₂).comp (contractProj_surjective G S₁)
  have hq_ker : ∀ u v : Fin G.nv, q u = q v ↔ contractProj G x.1.1 u = contractProj G x.1.1 v := by
    intro u v; dsimp only [q]
    rw [contractProj_eq_iff, contractProj_eq_iff, contractProj_eq_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with (rfl | ⟨B, hB, huB, hvB⟩) | ⟨W, hW, huW, hvW⟩
      · exact Or.inl rfl
      · obtain ⟨V, hBV⟩ := (mem_toNestedS1_blocks_iff x B).mp hB
        exact Or.inr ⟨V.1, V.2, choiceS1Blocks_subset (x.2.1 V) hBV huB,
          choiceS1Blocks_subset (x.2.1 V) hBV hvB⟩
      · obtain ⟨V, _, rfl⟩ := (mem_toNestedS2_blocks_iff x W).mp hW
        exact Or.inr ⟨V.1, V.2,
          (mem_image_contractProj_iff_of_saturated (toNestedS1_saturated x V) u).mp huW,
          (mem_image_contractProj_iff_of_saturated (toNestedS1_saturated x V) v).mp hvW⟩
    · rcases h with rfl | ⟨V, hV, huV, hvV⟩
      · exact Or.inl (Or.inl rfl)
      · by_cases hL : x.2.1 ⟨V, hV⟩ = .keepLeft
        · refine Or.inl (Or.inr ⟨V, (mem_toNestedS1_blocks_iff x V).mpr ⟨⟨V, hV⟩, ?_⟩, huV, hvV⟩)
          simp [hL, choiceS1Blocks]
        · exact Or.inr ⟨V.image (contractProj G S₁),
            (mem_toNestedS2_blocks_iff x _).mpr ⟨⟨V, hV⟩, hL, rfl⟩,
            Finset.mem_image_of_mem _ huV, Finset.mem_image_of_mem _ hvV⟩
  have he_ce₁ : ∀ e : contractEdges G x.1.1, e.1 ∈ contractEdges G S₁ := fun e ↦ by
    obtain ⟨u, v, _, huv⟩ := G.exists_isLink e.1
    refine (mem_contractEdges_of_isLink huv).mpr fun B hB hm ↦ ?_
    have hq_eq : q u = q v := by
      dsimp only [q]; rw [(contractProj_eq_iff G S₁).mpr (Or.inr ⟨B, hB, hm⟩)]
    obtain ⟨V, hV, hmV⟩ := ((contractProj_eq_iff G x.1.1).mp ((hq_ker u v).mp hq_eq)).resolve_left
      (G.ne_of_isLink huv)
    exact (mem_contractEdges_of_isLink huv).mp e.2 V hV hmV
  have he₂_iff : ∀ e₁ : Fin (contract G S₁).ne,
      e₁ ∈ contractEdges (contract G S₁) S₂ ↔
        (contract_edgeEquiv G S₁ e₁).1 ∈ contractEdges G x.1.1 := fun e₁ ↦ by
    obtain ⟨u, v, _, huv⟩ := G.exists_isLink (contract_edgeEquiv G S₁ e₁).1
    have hl₁ : (contract G S₁).graph.IsLink e₁ (contractProj G S₁ u) (contractProj G S₁ v) := by
      rw [contract_isLink_iff]; exact ⟨u, v, huv, rfl, rfl⟩
    have h1 : e₁ ∈ contractEdges (contract G S₁) S₂ ↔ q u ≠ q v := by
      rw [mem_contractEdges_of_isLink hl₁, ne_eq]; dsimp only [q]
      rw [contractProj_eq_iff]; simp [(contract G S₁).ne_of_isLink hl₁]
    have h2 : (contract_edgeEquiv G S₁ e₁).1 ∈ contractEdges G x.1.1 ↔
        contractProj G x.1.1 u ≠ contractProj G x.1.1 v := by
      rw [mem_contractEdges_of_isLink huv, ne_eq, contractProj_eq_iff]; simp [G.ne_of_isLink huv]
    rw [h1, h2, not_iff_not, hq_ker]
  let bE : contractEdges G x.1.1 ≃ contractEdges (contract G S₁) S₂ :=
    { toFun := fun e ↦ ⟨(contract_edgeEquiv G S₁).symm ⟨e.1, he_ce₁ e⟩,
        (he₂_iff _).mpr (by simp [e.2])⟩
      invFun := fun e₂ ↦ ⟨(contract_edgeEquiv G S₁ e₂.1).1, (he₂_iff e₂.1).mp e₂.2⟩
      left_inv := fun e ↦ Subtype.ext (by simp)
      right_inv := fun e₂ ↦ Subtype.ext (by simp) }
  symm
  refine contract_toFeynmanDiagram_eq_of_quotient q hq_surj hq_ker
    (bE.trans (contract_edgeEquiv (contract G S₁) S₂).symm) fun e a b ↦ ?_
  dsimp only [bE, q, S₁, S₂]
  rw [Equiv.trans_apply, contract_isLink_iff]
  simp only [Equiv.apply_symm_apply, Equiv.coe_fn_mk, contract_isLink_iff]
  exact ⟨fun ⟨a₁, b₁, ⟨u, v, huv, hu, hv⟩, ha₁, hb₁⟩ ↦ ⟨u, v, huv, hu ▸ ha₁, hv ▸ hb₁⟩,
    fun ⟨u, v, huv, hu, hv⟩ ↦
      ⟨contractProj G S₁ u, contractProj G S₁ v, ⟨u, v, huv, rfl, rfl⟩, hu, hv⟩⟩

private noncomputable def preimageContract {G : ConcreteDiagram} (S₁ : AdmissibleSubforest G)
    (W : Finset (Fin (contract G S₁).nv)) : Finset (Fin G.nv) :=
  Finset.univ.filter fun x ↦ contractProj G S₁ x ∈ W

private theorem mem_preimageContract_iff {G : ConcreteDiagram} (S₁ : AdmissibleSubforest G)
    (W : Finset (Fin (contract G S₁).nv)) (x : Fin G.nv) :
    x ∈ preimageContract S₁ W ↔ contractProj G S₁ x ∈ W := by
  simp [preimageContract]

private theorem image_preimageContract {G : ConcreteDiagram} (S₁ : AdmissibleSubforest G)
    (W : Finset (Fin (contract G S₁).nv)) :
    (preimageContract S₁ W).image (contractProj G S₁) = W := by
  ext a; simp only [Finset.mem_image, mem_preimageContract_iff]
  exact ⟨fun ⟨x, hx, hxa⟩ ↦ hxa ▸ hx,
    fun ha ↦ let ⟨x, hx⟩ := contractProj_surjective G S₁ a; ⟨x, hx.symm ▸ ha, hx⟩⟩

private theorem preimageContract_injective {G : ConcreteDiagram} (S₁ : AdmissibleSubforest G) :
    Function.Injective (preimageContract S₁) := fun W₁ W₂ h ↦ by
  rw [← image_preimageContract S₁ W₁, ← image_preimageContract S₁ W₂, h]

private theorem preimageContract_saturated {G : ConcreteDiagram} (S₁ : AdmissibleSubforest G)
    (W : Finset (Fin (contract G S₁).nv)) :
    IsSaturatedSubset S₁ (preimageContract S₁ W) := by
  rw [isSaturatedSubset_iff]
  intro B hB ⟨x, hxB, hxW⟩ z hzB
  rw [mem_preimageContract_iff] at hxW ⊢
  rwa [← (contractProj_eq_iff G S₁).mpr (Or.inr ⟨B, hB, hxB, hzB⟩)]

private theorem isConnectedVertexBlock_preimageContract {G : ConcreteDiagram}
    (S₁ : AdmissibleSubforest G) {W : Finset (Fin (contract G S₁).nv)}
    (hW : IsConnectedVertexBlock (contract G S₁) W) :
    IsConnectedVertexBlock G (preimageContract S₁ W) := by
  rw [isConnectedVertexBlock_iff]
  have hW_pair := isConnectedVertexBlock_iff.mp hW
  refine ⟨?_, ?_⟩
  · have hle := Finset.card_image_le (s := preimageContract S₁ W) (f := contractProj G S₁)
    rw [image_preimageContract] at hle; exact le_trans hW_pair.1 hle
  · let V := preimageContract S₁ W
    have hsat := preimageContract_saturated S₁ W
    have hfiber : ∀ {x y : Fin G.nv}, x ∈ V → y ∈ V →
        contractProj G S₁ x = contractProj G S₁ y →
        (G.graph.induce (V : Set (Fin G.nv))).Reachable x y := by
      intro x y hxV _ hxy
      rcases (contractProj_eq_iff G S₁).mp hxy with rfl | ⟨B, hB, hxB, hyB⟩
      · exact Graph.Reachable.refl hxV
      · have hBV : B ⊆ V := hsat.subset hB ⟨x, hxB, hxV⟩
        have hwalkB : ∀ {u w}, u ∈ B → (G.graph.induce (B : Set (Fin G.nv))).Walk u w →
            (G.graph.induce (V : Set (Fin G.nv))).Reachable u w := by
          intro _ _ hu q; induction q with
          | nil => exact Graph.Reachable.refl (hBV hu)
          | @cons u v _ e hl _ ih =>
            have hl' : (G.graph.induce (V : Set (Fin G.nv))).IsLink e u v :=
              ⟨hl.1, hBV hl.2.1, hBV hl.2.2⟩
            exact hl'.reachable.trans (ih hl.2.2)
        have hr := (isConnectedVertexBlock_iff.mp (S₁.blocks_valid B hB)).2.reachable hxB hyB
        rw [Graph.reachable_def] at hr; obtain ⟨_, ⟨p⟩⟩ := hr
        exact hwalkB hxB p
    have hwalk : ∀ {a b : Fin (contract G S₁).nv},
        (contract G S₁).graph.induce (W : Set _) |>.Walk a b →
        ∀ {x y : Fin G.nv}, x ∈ V → y ∈ V →
          contractProj G S₁ x = a → contractProj G S₁ y = b →
          (G.graph.induce (V : Set (Fin G.nv))).Reachable x y := by
      intro a b p; induction p with
      | nil => intro x y hxV hyV hxa hyb; exact hfiber hxV hyV (hxa.trans hyb.symm)
      | @cons u v _ e₁ hl _ ih =>
        intro x y hxV hyV hxu hyv
        obtain ⟨x', y', hlink, hx'u, hy'v⟩ := (contract_isLink_iff G S₁ e₁ u v).mp hl.1
        have hx'V : x' ∈ V := (mem_preimageContract_iff S₁ W x').mpr (hx'u.symm ▸ hl.2.1)
        have hy'V : y' ∈ V := (mem_preimageContract_iff S₁ W y').mpr (hy'v.symm ▸ hl.2.2)
        have hlV : (G.graph.induce (V : Set (Fin G.nv))).IsLink
            (contract_edgeEquiv G S₁ e₁).1 x' y' := ⟨hlink, hx'V, hy'V⟩
        exact (hfiber hxV hx'V (hxu.trans hx'u.symm)).trans
          (hlV.reachable.trans (ih hy'V hyV hy'v hyv))
    rw [Graph.connected_iff_forall_reachable]
    obtain ⟨a₀, ha₀⟩ := hW_pair.2.nonempty
    obtain ⟨x₀, rfl⟩ := contractProj_surjective G S₁ a₀
    refine ⟨⟨x₀, (mem_preimageContract_iff S₁ W x₀).mpr ha₀⟩, fun x y hxV hyV ↦ ?_⟩
    have hr := hW_pair.2.reachable ((mem_preimageContract_iff S₁ W x).mp hxV)
      ((mem_preimageContract_iff S₁ W y).mp hyV)
    rw [Graph.reachable_def] at hr; obtain ⟨_, ⟨p⟩⟩ := hr
    exact hwalk p hxV hyV rfl rfl

private noncomputable def restrictBlockToInduced (G : ConcreteDiagram) (V : Finset (Fin G.nv))
    (hV : IsConnectedVertexBlock G V) (B : Finset (Fin G.nv)) :
    Finset (Fin (inducedSubdiagram G V hV).nv) :=
  Finset.univ.filter fun x ↦ (inducedSubdiagram_vertexEquiv G V hV x).1 ∈ B

private theorem liftBlockSubset_restrictBlockToInduced {G : ConcreteDiagram}
    (V : Finset (Fin G.nv)) (hV : IsConnectedVertexBlock G V)
    {B : Finset (Fin G.nv)} (hBV : B ⊆ V) :
    liftBlockSubset G V hV (restrictBlockToInduced G V hV B) = B := by
  ext z
  rw [mem_liftBlockSubset]
  simp only [restrictBlockToInduced, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨x, hxB, hxz⟩ ↦ hxz ▸ hxB,
    fun hzB ↦ ⟨(inducedSubdiagram_vertexEquiv G V hV).symm ⟨z, hBV hzB⟩, by simp [hzB], by simp⟩⟩

private theorem not_mem_blocks_of_image_mem {G : ConcreteDiagram}
    (S₁ : AdmissibleSubforest G) (S₂ : AdmissibleSubforest (contract G S₁))
    {V : Finset (Fin G.nv)} (hW : V.image (contractProj G S₁) ∈ S₂.blocks) :
    V ∉ S₁.blocks := fun hV_mem ↦ by
  have hV2 := (isConnectedVertexBlock_iff.mp (S₁.blocks_valid V hV_mem)).1
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) hV2)
  have hsub : V.image (contractProj G S₁) ⊆ {contractProj G S₁ v₀} := fun a ha ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_singleton.mpr ((contractProj_eq_iff G S₁).mpr (Or.inr ⟨V, hV_mem, hz, hv₀⟩))
  have hW2 := (isConnectedVertexBlock_iff.mp (S₂.blocks_valid _ hW)).1
  have hle : (V.image (contractProj G S₁)).card ≤ 1 :=
    le_trans (Finset.card_le_card hsub) (by simp)
  omega

private noncomputable def subforestOnBlock {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (S₁ : NegDegAdmissibleSubforest d ℓ G) {V : Finset (Fin G.nv)}
    (hV : IsConnectedVertexBlock G V) (hne : (S₁.1.blocks.filter (· ⊆ V)).Nonempty)
    (hnotV : V ∉ S₁.1.blocks) :
    AdmissibleSubforest (inducedSubdiagram G V hV) :=
  let filt := S₁.1.blocks.filter (· ⊆ V)
  { blocks := filt.image (restrictBlockToInduced G V hV)
    blocks_nonempty := hne.image _
    blocks_valid := fun U hU ↦ by
      obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨hB, hBV⟩ := Finset.mem_filter.mp hBf
      rw [← isConnectedVertexBlock_liftBlockSubset_iff G V hV,
        liftBlockSubset_restrictBlockToInduced V hV hBV]
      exact S₁.1.blocks_valid B hB
    blocks_disjoint := fun U₁ hU₁ U₂ hU₂ hneU ↦ by
      obtain ⟨B₁, hB₁f, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU₁)
      obtain ⟨B₂, hB₂f, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU₂)
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      simp only [id_eq, restrictBlockToInduced, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx₁ hx₂
      exact Finset.disjoint_left.mp (S₁.1.blocks_disjoint (Finset.mem_filter.mp hB₁f).1
        (Finset.mem_filter.mp hB₂f).1 fun h ↦ hneU (congrArg _ h)) hx₁ hx₂
    not_full := fun hfull ↦ hnotV <| by
      have huniv : Finset.univ ∈ filt.image (restrictBlockToInduced G V hV) := by simp [hfull]
      obtain ⟨B, hBf, hBU⟩ := Finset.mem_image.mp huniv
      obtain ⟨hB, hBV⟩ := Finset.mem_filter.mp hBf
      have hBV_eq : B = V := by
        rw [← liftBlockSubset_restrictBlockToInduced V hV hBV, hBU]
        ext z; rw [mem_liftBlockSubset]; simp only [Finset.mem_univ, true_and]
        exact ⟨fun ⟨x, hxz⟩ ↦ hxz ▸ (inducedSubdiagram_vertexEquiv G V hV x).2,
          fun hzV ↦ ⟨(inducedSubdiagram_vertexEquiv G V hV).symm ⟨z, hzV⟩, by simp⟩⟩
      exact hBV_eq ▸ hB }

private theorem subforestOnBlock_image_lift {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (S₁ : NegDegAdmissibleSubforest d ℓ G) {V : Finset (Fin G.nv)}
    (hV : IsConnectedVertexBlock G V) (hne : (S₁.1.blocks.filter (· ⊆ V)).Nonempty)
    (hnotV : V ∉ S₁.1.blocks) :
    (subforestOnBlock S₁ hV hne hnotV).blocks.image (liftBlockSubset G V hV) =
      S₁.1.blocks.filter (· ⊆ V) := by
  ext B; simp only [subforestOnBlock, Finset.mem_image, Finset.mem_filter]
  refine ⟨fun ⟨_, ⟨B', ⟨hB', hB'V⟩, rfl⟩, hEq⟩ ↦ ?_, fun ⟨hB, hBV⟩ ↦
    ⟨restrictBlockToInduced G V hV B, ⟨B, ⟨hB, hBV⟩, rfl⟩,
      liftBlockSubset_restrictBlockToInduced V hV hBV⟩⟩
  rw [liftBlockSubset_restrictBlockToInduced V hV hB'V] at hEq
  exact hEq ▸ ⟨hB', hB'V⟩

private theorem subforestOnBlock_blocks_iff {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (S₁ : NegDegAdmissibleSubforest d ℓ G) {V : Finset (Fin G.nv)}
    (hV : IsConnectedVertexBlock G V) (hne : (S₁.1.blocks.filter (· ⊆ V)).Nonempty)
    (hnotV : V ∉ S₁.1.blocks) (B : Finset (Fin G.nv)) (hBV : B ⊆ V) :
    B ∈ S₁.1.blocks ↔
      ∃ U ∈ (subforestOnBlock S₁ hV hne hnotV).blocks, liftBlockSubset G V hV U = B := by
  rw [← Finset.mem_image, subforestOnBlock_image_lift, Finset.mem_filter]
  exact ⟨fun hB ↦ ⟨hB, hBV⟩, And.left⟩

private theorem subforestOnBlock_negDeg {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (S₁ : NegDegAdmissibleSubforest d ℓ G)
    (S₂ : NegDegAdmissibleSubforest d ℓ (contract G S₁.1)) {V : Finset (Fin G.nv)}
    (hV : IsConnectedVertexBlock G V) (hsat : IsSaturatedSubset S₁.1 V)
    (hW_mem : V.image (contractProj G S₁.1) ∈ S₂.1.blocks)
    (hne : (S₁.1.blocks.filter (· ⊆ V)).Nonempty) :
    let hnotV := not_mem_blocks_of_image_mem S₁.1 S₂.1 hW_mem
    IsNegDegForest d ℓ (subforestOnBlock S₁ hV hne hnotV).extractedForest ∧
      IsNegDegDiagram d ℓ
        (contract (inducedSubdiagram G V hV)
          (subforestOnBlock S₁ hV hne hnotV)).toFeynmanDiagram := by
  intro hnotV
  let T := subforestOnBlock S₁ hV hne hnotV
  have hT_neg : IsNegDegForest d ℓ T.extractedForest := by
    rw [AdmissibleSubforest.isNegDegForest_extractedForest_iff]; intro U hU
    have hBm : liftBlockSubset G V hV U ∈ S₁.1.blocks.filter (· ⊆ V) := by
      rw [← subforestOnBlock_image_lift S₁ hV hne hnotV]
      exact Finset.mem_image_of_mem _ hU
    rw [inducedSubdiagram_liftBlockSubset_eq G V hV U (T.blocks_valid U hU)]
    exact (AdmissibleSubforest.isNegDegForest_extractedForest_iff d ℓ S₁.1).mp
      S₁.2 _ (Finset.mem_filter.mp hBm).1
  have hIso := inducedSubdiagram_image_eq_of_split S₁.1 hV hsat T
    (subforestOnBlock_blocks_iff S₁ hV hne hnotV)
  exact ⟨hT_neg, hIso ▸ (AdmissibleSubforest.isNegDegForest_extractedForest_iff d ℓ S₂.1).mp
    S₂.2 _ hW_mem⟩

private noncomputable def ofNestedUnabs {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (p : NestedSubforest d ℓ G) : Finset (Finset (Fin G.nv)) :=
  p.1.1.blocks.filter fun B ↦ ∀ W ∈ p.2.1.blocks, Disjoint B (preimageContract p.1.1 W)

private theorem mem_ofNestedUnabs_iff {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (p : NestedSubforest d ℓ G) (B : Finset (Fin G.nv)) :
    B ∈ ofNestedUnabs p ↔
      B ∈ p.1.1.blocks ∧ ∀ W ∈ p.2.1.blocks, Disjoint B (preimageContract p.1.1 W) :=
  Finset.mem_filter

private theorem preimageContract_notMem_ofNestedUnabs {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (p : NestedSubforest d ℓ G) {W : Finset (Fin (contract G p.1.1).nv)} (hW : W ∈ p.2.1.blocks) :
    preimageContract p.1.1 W ∉ ofNestedUnabs p := fun hu ↦
  not_mem_blocks_of_image_mem p.1.1 p.2.1
    ((image_preimageContract p.1.1 W).symm ▸ hW) ((mem_ofNestedUnabs_iff p _).mp hu).1

private noncomputable def ofNestedS {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (p : NestedSubforest d ℓ G) : NegDegAdmissibleSubforest d ℓ G :=
  let preims := p.2.1.blocks.image (preimageContract p.1.1)
  have hpreim_props : ∀ {V : Finset (Fin G.nv)}, V ∈ preims →
      IsSaturatedSubset p.1.1 V ∧ V.image (contractProj G p.1.1) ∈ p.2.1.blocks := by
    rintro V hv; obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨preimageContract_saturated p.1.1 W, (image_preimageContract p.1.1 W).symm ▸ hW⟩
  have hvalid_S : ∀ V ∈ preims ∪ ofNestedUnabs p, IsConnectedVertexBlock G V := fun V hV ↦ by
    rcases Finset.mem_union.mp hV with hVp | hVu
    · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hVp
      exact isConnectedVertexBlock_preimageContract p.1.1 (p.2.1.blocks_valid W hW)
    · exact p.1.1.blocks_valid V ((mem_ofNestedUnabs_iff p V).mp hVu).1
  ⟨{
    blocks := preims ∪ ofNestedUnabs p
    blocks_nonempty :=
      let ⟨W, hW⟩ := p.2.1.blocks_nonempty
      ⟨preimageContract p.1.1 W, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hW)⟩
    blocks_valid := hvalid_S
    blocks_disjoint := fun V₁ hV₁ V₂ hV₂ hne ↦ by
      rcases Finset.mem_union.mp hV₁ with h1p | h1u <;>
        rcases Finset.mem_union.mp hV₂ with h2p | h2u
      · obtain ⟨W₁, hW₁, rfl⟩ := Finset.mem_image.mp h1p
        obtain ⟨W₂, hW₂, rfl⟩ := Finset.mem_image.mp h2p
        refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
        simp only [id_eq, mem_preimageContract_iff] at hz₁ hz₂
        exact Finset.disjoint_left.mp
          (p.2.1.blocks_disjoint hW₁ hW₂ fun h ↦ hne (congrArg _ h)) hz₁ hz₂
      · obtain ⟨W₁, hW₁, rfl⟩ := Finset.mem_image.mp h1p
        exact (((mem_ofNestedUnabs_iff p V₂).mp h2u).2 W₁ hW₁).symm
      · obtain ⟨W₂, hW₂, rfl⟩ := Finset.mem_image.mp h2p
        exact ((mem_ofNestedUnabs_iff p V₁).mp h1u).2 W₂ hW₂
      · exact p.1.1.blocks_disjoint ((mem_ofNestedUnabs_iff p V₁).mp h1u).1
          ((mem_ofNestedUnabs_iff p V₂).mp h2u).1 hne
    not_full := fun hfull ↦ p.2.1.not_full <| by
      have hw_univ : ∀ W ∈ p.2.1.blocks, W = Finset.univ := fun W hW ↦ by
        have hm : preimageContract p.1.1 W ∈ preims ∪ ofNestedUnabs p :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hW)
        rw [hfull, Finset.mem_singleton] at hm
        rw [← image_preimageContract p.1.1 W, hm]
        ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun _ ↦ trivial, fun _ ↦ contractProj_surjective G p.1.1 a⟩
      obtain ⟨W₀, hW₀⟩ := p.2.1.blocks_nonempty
      ext W; simp only [Finset.mem_singleton]
      exact ⟨fun hW ↦ hw_univ W hW, fun hEq ↦ hEq ▸ hw_univ W₀ hW₀ ▸ hW₀⟩
  }, (AdmissibleSubforest.isNegDegForest_extractedForest_iff d ℓ _).mpr fun V hVm ↦ by
      rcases Finset.mem_union.mp hVm with hVp | hVu
      · obtain ⟨hsat, hW_mem⟩ := hpreim_props hVp
        by_cases hne : (p.1.1.blocks.filter (· ⊆ V)).Nonempty
        · obtain ⟨hT_neg, hC_neg⟩ := subforestOnBlock_negDeg p.1 p.2 (hvalid_S V hVm)
            hsat hW_mem hne
          exact isNegDegDiagram_of_contract hT_neg hC_neg
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hdisjB : ∀ B ∈ p.1.1.blocks, Disjoint B V := fun B hB ↦
            Finset.disjoint_left.mpr fun z hzB hzV ↦ by
              have hm : B ∈ p.1.1.blocks.filter (· ⊆ V) :=
                Finset.mem_filter.mpr ⟨hB, hsat.subset hB ⟨z, hzB, hzV⟩⟩
              rw [hne] at hm; exact Finset.notMem_empty B hm
          have hIso := inducedSubdiagram_image_eq_of_disjoint p.1.1 (hvalid_S V hVm) hdisjB
          exact hIso ▸ (AdmissibleSubforest.isNegDegForest_extractedForest_iff d ℓ p.2.1).mp
            p.2.2 _ hW_mem
      · exact (AdmissibleSubforest.isNegDegForest_extractedForest_iff d ℓ p.1.1).mp
          p.1.2 V ((mem_ofNestedUnabs_iff p V).mp hVu).1⟩

private noncomputable def ofNestedChoice {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (p : NestedSubforest d ℓ G) : BlockChoiceFamily d ℓ G (ofNestedS p).1 := fun V ↦
  if hVu : V.1 ∈ ofNestedUnabs p then .keepLeft
  else if hne : (p.1.1.blocks.filter (· ⊆ V.1)).Nonempty then
    have hpr : IsSaturatedSubset p.1.1 V.1 ∧ V.1.image (contractProj G p.1.1) ∈ p.2.1.blocks := by
      obtain ⟨W, hW, hEqV⟩ := Finset.mem_image.mp ((Finset.mem_union.mp V.2).resolve_right hVu)
      rw [← hEqV]
      exact ⟨preimageContract_saturated p.1.1 W, (image_preimageContract p.1.1 W).symm ▸ hW⟩
    let hp := subforestOnBlock_negDeg p.1 p.2 ((ofNestedS p).1.blocks_valid V.1 V.2) hpr.1 hpr.2 hne
    VertexBlockChoice.split
      (subforestOnBlock p.1 ((ofNestedS p).1.blocks_valid V.1 V.2) hne
        (not_mem_blocks_of_image_mem p.1.1 p.2.1 hpr.2)) hp.1 hp.2
  else .keepRight

private theorem ofNestedChoice_of_mem_unabs {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (p : NestedSubforest d ℓ G) (V : (ofNestedS p).1.blocks) (hVu : V.1 ∈ ofNestedUnabs p) :
    ofNestedChoice p V = .keepLeft := by
  simp only [ofNestedChoice, hVu, ↓reduceDIte]

private theorem ofNestedChoice_of_nonempty {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (p : NestedSubforest d ℓ G) (V : (ofNestedS p).1.blocks) (hVu : V.1 ∉ ofNestedUnabs p)
    (hne : (p.1.1.blocks.filter (· ⊆ V.1)).Nonempty)
    (hnotV : V.1 ∉ p.1.1.blocks)
    (hT : IsNegDegForest d ℓ
      (subforestOnBlock p.1 ((ofNestedS p).1.blocks_valid V.1 V.2) hne hnotV).extractedForest)
    (hC : IsNegDegDiagram d ℓ
      (contract (inducedSubdiagram G V.1 ((ofNestedS p).1.blocks_valid V.1 V.2))
        (subforestOnBlock p.1 ((ofNestedS p).1.blocks_valid V.1 V.2) hne hnotV)).toFeynmanDiagram) :
    ofNestedChoice p V = VertexBlockChoice.split
      (subforestOnBlock p.1 ((ofNestedS p).1.blocks_valid V.1 V.2) hne hnotV) hT hC := by
  simp only [ofNestedChoice, hVu, hne, ↓reduceDIte]

private theorem ofNestedChoice_of_not_nonempty {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (p : NestedSubforest d ℓ G) (V : (ofNestedS p).1.blocks) (hVu : V.1 ∉ ofNestedUnabs p)
    (hne : ¬ (p.1.1.blocks.filter (· ⊆ V.1)).Nonempty) :
    ofNestedChoice p V = .keepRight := by
  simp only [ofNestedChoice, hVu, hne, ↓reduceDIte]

private noncomputable def ofNested {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (p : NestedSubforest d ℓ G) : MixedBlockChoice d ℓ G := by
  refine ⟨ofNestedS p, ⟨ofNestedChoice p, ?_, ?_⟩⟩
  · intro hallR
    obtain ⟨B, hB⟩ := p.1.1.blocks_nonempty
    by_cases hBu : B ∈ ofNestedUnabs p
    · have hcB := hallR ⟨B, Finset.mem_union_right _ hBu⟩
      rw [ofNestedChoice_of_mem_unabs _ _ hBu] at hcB; nomatch hcB
    · have hnot : ¬ ∀ W ∈ p.2.1.blocks, Disjoint B (preimageContract p.1.1 W) := fun h ↦
        hBu ((mem_ofNestedUnabs_iff p B).mpr ⟨hB, h⟩)
      push Not at hnot; obtain ⟨W, hW, hndisj⟩ := hnot
      obtain ⟨z, hzB, hzW⟩ := Finset.not_disjoint_iff.mp hndisj
      have hsub := (preimageContract_saturated p.1.1 W).subset hB ⟨z, hzB, hzW⟩
      have hVm : preimageContract p.1.1 W ∈ (ofNestedS p).1.blocks :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hW)
      have hVu_not := preimageContract_notMem_ofNestedUnabs p hW
      have hne : (p.1.1.blocks.filter (· ⊆ preimageContract p.1.1 W)).Nonempty :=
        ⟨B, Finset.mem_filter.mpr ⟨hB, hsub⟩⟩
      have hcV := hallR ⟨preimageContract p.1.1 W, hVm⟩
      simp only [ofNestedChoice, hVu_not, hne, ↓reduceDIte] at hcV
      nomatch hcV
  · intro hallL
    obtain ⟨W, hW⟩ := p.2.1.blocks_nonempty
    have hVm : preimageContract p.1.1 W ∈ (ofNestedS p).1.blocks :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hW)
    have hVu_not := preimageContract_notMem_ofNestedUnabs p hW
    have hcV := hallL ⟨preimageContract p.1.1 W, hVm⟩
    simp only [ofNestedChoice, hVu_not, ↓reduceDIte] at hcV
    split_ifs at hcV

private theorem mixedBlockChoice_ext {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    {x y : MixedBlockChoice d ℓ G} (hblocks : x.1.1.blocks = y.1.1.blocks)
    (hc : ∀ (V : Finset (Fin G.nv)) (hx : V ∈ x.1.1.blocks) (hy : V ∈ y.1.1.blocks),
      x.2.1 ⟨V, hx⟩ = y.2.1 ⟨V, hy⟩) : x = y := by
  rcases x with ⟨⟨S, hS⟩, ⟨cx, hmx⟩⟩; rcases y with ⟨⟨S', hS'⟩, ⟨cy, hmy⟩⟩
  have hS_eq : S = S' := AdmissibleSubforest.ext hblocks; subst hS_eq
  have hSub : (⟨S, hS⟩ : NegDegAdmissibleSubforest d ℓ G) = ⟨S, hS'⟩ := Subtype.ext rfl
  cases hSub; congr 1; ext V; exact hc V.1 V.2 V.2

private theorem nestedSubforest_ext {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    {p q : NestedSubforest d ℓ G} (h₁ : p.1.1.blocks = q.1.1.blocks)
    (h₂ : ∀ V : Finset (Fin G.nv),
      (∃ W ∈ p.2.1.blocks, preimageContract p.1.1 W = V) ↔
        (∃ W ∈ q.2.1.blocks, preimageContract q.1.1 W = V)) : p = q := by
  rcases p with ⟨⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩⟩; rcases q with ⟨⟨S₁', hS₁'⟩, ⟨S₂', hS₂'⟩⟩
  have hS₁_eq : S₁ = S₁' := AdmissibleSubforest.ext h₁; subst hS₁_eq
  have hSub₁ : (⟨S₁, hS₁⟩ : NegDegAdmissibleSubforest d ℓ G) = ⟨S₁, hS₁'⟩ := Subtype.ext rfl
  cases hSub₁; congr 1; apply Subtype.ext; apply AdmissibleSubforest.ext; ext W
  simpa only [(preimageContract_injective S₁).eq_iff, exists_eq_right] using
    h₂ (preimageContract S₁ W)

private theorem ofNested_toNested {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (x : MixedBlockChoice d ℓ G) : ofNested (toNested x) = x := by
  let p := toNested x
  have hpreim_img : ∀ V : x.1.1.blocks,
      preimageContract (toNestedS1 x).1 (V.1.image (contractProj G (toNestedS1 x).1)) = V.1 :=
    fun V ↦ by
      ext z; rw [mem_preimageContract_iff]
      exact mem_image_contractProj_iff_of_saturated (toNestedS1_saturated x V) z
  have hunabs_iff : ∀ B : Finset (Fin G.nv),
      B ∈ ofNestedUnabs p ↔ ∃ V : x.1.1.blocks, x.2.1 V = .keepLeft ∧ V.1 = B := by
    intro B; rw [mem_ofNestedUnabs_iff]
    refine ⟨fun ⟨hB, hdisj⟩ ↦ ?_, ?_⟩
    · obtain ⟨V, hBV⟩ := (mem_toNestedS1_blocks_iff x B).mp hB
      by_cases hL : x.2.1 V = .keepLeft
      · have hEq : B = V.1 := by simpa [hL, choiceS1Blocks] using hBV
        exact ⟨V, hL, hEq.symm⟩
      · have hd := hdisj _ ((mem_toNestedS2_blocks_iff x _).mpr ⟨V, hL, rfl⟩)
        rw [hpreim_img V] at hd
        have hB2 := (isConnectedVertexBlock_iff.mp ((toNestedS1 x).1.blocks_valid B hB)).1
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) hB2)
        exact absurd (choiceS1Blocks_subset (x.2.1 V) hBV hz) (Finset.disjoint_left.mp hd hz)
    · rintro ⟨V, hL, rfl⟩
      refine ⟨(mem_toNestedS1_blocks_iff x V.1).mpr ⟨V, by simp [hL, choiceS1Blocks]⟩,
        fun W hW ↦ ?_⟩
      obtain ⟨V', hnotL', rfl⟩ := (mem_toNestedS2_blocks_iff x W).mp hW
      rw [hpreim_img V']
      exact x.1.1.blocks_disjoint V.2 V'.2 fun hEq ↦ hnotL' (Subtype.ext hEq ▸ hL)
  have hblocks : (ofNested p).1.1.blocks = x.1.1.blocks := by
    ext V₀
    change V₀ ∈ (toNestedS2 x).1.blocks.image (preimageContract (toNestedS1 x).1) ∪
      ofNestedUnabs p ↔ V₀ ∈ x.1.1.blocks
    rw [Finset.mem_union, Finset.mem_image, hunabs_iff V₀]
    refine ⟨fun h ↦ ?_, fun hV₀ ↦ ?_⟩
    · rcases h with ⟨W, hW, rfl⟩ | ⟨V, _, hVB⟩
      · obtain ⟨V, _, rfl⟩ := (mem_toNestedS2_blocks_iff x W).mp hW
        rw [hpreim_img V]; exact V.2
      · exact hVB ▸ V.2
    · by_cases hL : x.2.1 ⟨V₀, hV₀⟩ = .keepLeft
      · exact Or.inr ⟨⟨V₀, hV₀⟩, hL, rfl⟩
      · exact Or.inl ⟨V₀.image (contractProj G (toNestedS1 x).1),
          (mem_toNestedS2_blocks_iff x _).mpr ⟨⟨V₀, hV₀⟩, hL, rfl⟩, hpreim_img ⟨V₀, hV₀⟩⟩
  refine mixedBlockChoice_ext hblocks fun V₀ hx hy ↦ ?_
  let V : x.1.1.blocks := ⟨V₀, hy⟩
  change ofNestedChoice p ⟨V.1, hx⟩ = x.2.1 V
  by_cases hL : x.2.1 V = .keepLeft
  · rw [ofNestedChoice_of_mem_unabs p ⟨V.1, hx⟩ ((hunabs_iff V.1).mpr ⟨V, hL, rfl⟩), hL]
  · have hVu_not : V.1 ∉ ofNestedUnabs p := fun hu ↦ by
      obtain ⟨V', hL', hEq⟩ := (hunabs_iff V.1).mp hu
      exact hL ((Subtype.ext hEq.symm : V = V') ▸ hL')
    have hfilt_eq : (toNestedS1 x).1.blocks.filter (· ⊆ V.1) = choiceS1Blocks (x.2.1 V) := by
      ext B; rw [Finset.mem_filter]
      exact ⟨fun ⟨hB, hBV⟩ ↦ (mem_toNestedS1_subset_iff x V B hBV).mp hB,
        fun hB ↦ ⟨(mem_toNestedS1_blocks_iff x B).mpr ⟨V, hB⟩,
          choiceS1Blocks_subset (x.2.1 V) hB⟩⟩
    rcases hEq : x.2.1 V with _ | _ | ⟨T, hT, hC⟩
    · have hempty : ¬ ((toNestedS1 x).1.blocks.filter (· ⊆ V.1)).Nonempty := by
        rw [hfilt_eq, hEq]; simp [choiceS1Blocks]
      exact ofNestedChoice_of_not_nonempty p ⟨V.1, hx⟩ hVu_not hempty
    · exact absurd hEq hL
    · have hne : ((toNestedS1 x).1.blocks.filter (· ⊆ V.1)).Nonempty := by
        rw [hfilt_eq, hEq]; exact T.blocks_nonempty.image _
      have hW_mem := (mem_toNestedS2_blocks_iff x _).mpr ⟨V, hL, rfl⟩
      have hnotV := not_mem_blocks_of_image_mem (toNestedS1 x).1 (toNestedS2 x).1 hW_mem
      have hT_eq : subforestOnBlock p.1 ((ofNestedS p).1.blocks_valid V.1 hx) hne hnotV = T := by
        apply AdmissibleSubforest.ext; ext U
        rw [← (liftBlockSubset_injective G V.1 (x.1.1.blocks_valid V.1 V.2)).mem_finset_image,
          ← (liftBlockSubset_injective G V.1 (x.1.1.blocks_valid V.1 V.2)).mem_finset_image,
          subforestOnBlock_image_lift, hfilt_eq, hEq]
        rfl
      have hp := subforestOnBlock_negDeg p.1 p.2 ((ofNestedS p).1.blocks_valid V.1 hx)
        (toNestedS1_saturated x V) hW_mem hne
      rw [ofNestedChoice_of_nonempty p ⟨V.1, hx⟩ hVu_not hne hnotV hp.1 hp.2]
      cases hT_eq; rfl

private theorem toNested_ofNested {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (p : NestedSubforest d ℓ G) : toNested (ofNested p) = p := by
  let x := ofNested p
  have hchoice_blocks : ∀ V : x.1.1.blocks,
      choiceS1Blocks (x.2.1 V) =
        if V.1 ∈ ofNestedUnabs p then {V.1} else p.1.1.blocks.filter (· ⊆ V.1) := by
    intro V
    by_cases hVu : V.1 ∈ ofNestedUnabs p
    · simp only [hVu, ↓reduceIte]; change choiceS1Blocks (ofNestedChoice p V) = _
      rw [ofNestedChoice_of_mem_unabs p V hVu]; rfl
    · simp only [hVu, ↓reduceIte]; change choiceS1Blocks (ofNestedChoice p V) = _
      by_cases hne : (p.1.1.blocks.filter (· ⊆ V.1)).Nonempty
      · have hpr : IsSaturatedSubset p.1.1 V.1 ∧
            V.1.image (contractProj G p.1.1) ∈ p.2.1.blocks := by
          obtain ⟨W, hW, hEqV⟩ := Finset.mem_image.mp ((Finset.mem_union.mp V.2).resolve_right hVu)
          rw [← hEqV]
          exact ⟨preimageContract_saturated p.1.1 W, (image_preimageContract p.1.1 W).symm ▸ hW⟩
        have hnotV := not_mem_blocks_of_image_mem p.1.1 p.2.1 hpr.2
        have hp := subforestOnBlock_negDeg p.1 p.2 ((ofNestedS p).1.blocks_valid V.1 V.2)
          hpr.1 hpr.2 hne
        rw [ofNestedChoice_of_nonempty p V hVu hne hnotV hp.1 hp.2]
        exact subforestOnBlock_image_lift p.1 _ hne hnotV
      · rw [ofNestedChoice_of_not_nonempty p V hVu hne]
        exact (Finset.not_nonempty_iff_eq_empty.mp hne).symm
  have h₁ : (toNested x).1.1.blocks = p.1.1.blocks := by
    ext B; rw [mem_toNestedS1_blocks_iff]
    refine ⟨fun ⟨V, hBV⟩ ↦ ?_, fun hB ↦ ?_⟩
    · rw [hchoice_blocks V] at hBV
      split_ifs at hBV with hVu
      · exact (Finset.mem_singleton.mp hBV) ▸ ((mem_ofNestedUnabs_iff p V.1).mp hVu).1
      · exact (Finset.mem_filter.mp hBV).1
    · by_cases hBu : B ∈ ofNestedUnabs p
      · refine ⟨⟨B, Finset.mem_union_right _ hBu⟩, ?_⟩
        rw [hchoice_blocks]; simp [hBu]
      · have hnot : ¬ ∀ W ∈ p.2.1.blocks, Disjoint B (preimageContract p.1.1 W) := fun h ↦
          hBu ((mem_ofNestedUnabs_iff p B).mpr ⟨hB, h⟩)
        push Not at hnot; obtain ⟨W, hW, hndisj⟩ := hnot
        obtain ⟨z, hzB, hzW⟩ := Finset.not_disjoint_iff.mp hndisj
        have hsub := (preimageContract_saturated p.1.1 W).subset hB ⟨z, hzB, hzW⟩
        have hVm : preimageContract p.1.1 W ∈ x.1.1.blocks :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hW)
        have hVu_not := preimageContract_notMem_ofNestedUnabs p hW
        refine ⟨⟨preimageContract p.1.1 W, hVm⟩, ?_⟩
        rw [hchoice_blocks]; simp [hVu_not, hB, hsub]
  have hS₁_eq : (toNestedS1 x).1 = p.1.1 := AdmissibleSubforest.ext h₁
  refine nestedSubforest_ext h₁ fun V₀ ↦ ?_
  have hnotL_iff : ∀ V : x.1.1.blocks, x.2.1 V ≠ .keepLeft ↔ V.1 ∉ ofNestedUnabs p := by
    intro V; change ofNestedChoice p V ≠ .keepLeft ↔ _
    by_cases hVu : V.1 ∈ ofNestedUnabs p
    · rw [ofNestedChoice_of_mem_unabs p V hVu]; simp [hVu]
    · simp only [hVu, not_false_eq_true, iff_true]
      simp only [ofNestedChoice, hVu, ↓reduceDIte]; split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨V, hnotL, rfl⟩ := (mem_toNestedS2_blocks_iff x W).mp hW
    obtain ⟨W', hW', hEqV⟩ := Finset.mem_image.mp
      ((Finset.mem_union.mp V.2).resolve_right ((hnotL_iff V).mp hnotL))
    refine ⟨W', hW', ?_⟩
    change preimageContract p.1.1 W' =
      preimageContract (toNestedS1 x).1 (V.1.image (contractProj G (toNestedS1 x).1))
    rw [hS₁_eq, ← hEqV, image_preimageContract]
  · rintro ⟨W, hW, rfl⟩
    have hVm : preimageContract p.1.1 W ∈ x.1.1.blocks :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hW)
    let V : x.1.1.blocks := ⟨preimageContract p.1.1 W, hVm⟩
    refine ⟨V.1.image (contractProj G (toNestedS1 x).1),
      (mem_toNestedS2_blocks_iff x _).mpr ⟨V,
        (hnotL_iff V).mpr (preimageContract_notMem_ofNestedUnabs p hW), rfl⟩, ?_⟩
    change preimageContract (toNestedS1 x).1 (V.1.image (contractProj G (toNestedS1 x).1)) =
      preimageContract p.1.1 W
    rw [hS₁_eq]; dsimp only [V]; rw [image_preimageContract]

private noncomputable def mixedEquivNested (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram) :
    MixedBlockChoice d ℓ G ≃ NestedSubforest d ℓ G where
  toFun := toNested
  invFun := ofNested
  left_inv := ofNested_toNested
  right_inv := toNested_ofNested

/-! ### Section 2: Coaction Coassociativity of `deltaFMinusAlg` and Hopf Coassociativity -/

private theorem deltaF_mk_eq_sum (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram) :
    deltaF d ℓ G.toFeynmanDiagram =
      ∑ S : NegDegAdmissibleSubforest d ℓ G,
        forestMonomialF S.1.extractedForest ⊗ₜ[ℝ]
          MvPolynomial.X (contract G S.1).toFeynmanDiagram := by
  rw [deltaF_mk, concreteDeltaF_def]; symm
  rw [← Finset.sum_toFinset_eq_subtype (fun S : AdmissibleSubforest G ↦
      IsNegDegForest d ℓ S.extractedForest)
    (fun S ↦ forestMonomialF S.extractedForest ⊗ₜ[ℝ]
      MvPolynomial.X (contract G S).toFeynmanDiagram),
    Set.toFinset_ofPred, Finset.sum_filter]

private theorem prod_tmul {ι : Type*} (s : Finset ι) (f g : ι → DiagramForestAlg) :
    ∏ i ∈ s, (f i ⊗ₜ[ℝ] g i) = (∏ i ∈ s, f i) ⊗ₜ[ℝ] (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Algebra.TensorProduct.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih,
      Algebra.TensorProduct.tmul_mul_tmul]

private theorem deltaFHat_forestMonomialF_eq_sum {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (S : NegDegAdmissibleSubforest d ℓ G) :
    deltaFHat d ℓ (forestMonomialF S.1.extractedForest) =
      ∑ c : BlockChoiceFamily d ℓ G S.1,
        (∏ V : S.1.blocks, choiceLeftTerm (c V)) ⊗ₜ[ℝ]
          (∏ V : S.1.blocks, choiceRightTerm (c V)) := by
  have hneg := (AdmissibleSubforest.isNegDegForest_extractedForest_iff d ℓ S.1).mp S.2
  rw [forestMonomialF_extractedForest, map_prod]
  have hcongr : (∏ V : S.1.blocks,
      deltaFHat d ℓ (MvPolynomial.X
        (inducedSubdiagram G V.1 (S.1.blocks_valid V.1 V.2)).toFeynmanDiagram)) =
      ∏ V : S.1.blocks, ∑ cv : VertexBlockChoice d ℓ G V.1 (S.1.blocks_valid V.1 V.2),
        choiceLeftTerm cv ⊗ₜ[ℝ] choiceRightTerm cv :=
    Finset.prod_congr rfl fun V _ ↦ deltaFHat_inducedSubdiagram_eq_sum (hneg V.1 V.2)
  rw [hcongr, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun c _ ↦ prod_tmul Finset.univ _ _

private theorem assoc_deltaFHat_tmul_one (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram) :
    Algebra.TensorProduct.assoc ℝ ℝ ℝ DiagramForestAlg DiagramForestAlg DiagramForestAlg
        (deltaFHat d ℓ (projNegF d ℓ (MvPolynomial.X G.toFeynmanDiagram)) ⊗ₜ[ℝ] 1) =
      1 ⊗ₜ[ℝ] (projNegF d ℓ (MvPolynomial.X G.toFeynmanDiagram) ⊗ₜ[ℝ] 1) +
        projNegF d ℓ (MvPolynomial.X G.toFeynmanDiagram) ⊗ₜ[ℝ] (1 ⊗ₜ[ℝ] 1) +
        ∑ S₁ : NegDegAdmissibleSubforest d ℓ G,
          forestMonomialF S₁.1.extractedForest ⊗ₜ[ℝ]
            (projNegF d ℓ (MvPolynomial.X (contract G S₁.1).toFeynmanDiagram) ⊗ₜ[ℝ] 1) := by
  have hcomp : deltaFHat d ℓ (projNegF d ℓ (MvPolynomial.X G.toFeynmanDiagram)) =
      deltaFHat d ℓ (MvPolynomial.X G.toFeynmanDiagram) :=
    AlgHom.congr_fun (deltaFHat_comp_projNegF d ℓ) _
  rw [hcomp]
  by_cases hG : IsNegDegDiagram d ℓ G.toFeynmanDiagram
  · rw [projNegF_X_of_negDeg hG, deltaFHat_apply, deltaFMinusAlg_X, deltaFMinus_def,
      projNegF_X_of_negDeg hG, deltaF_mk_eq_sum, map_add, map_add, map_sum,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgHom.id_apply, projNegF_X_of_negDeg hG, map_one, TensorProduct.add_tmul,
      TensorProduct.add_tmul, TensorProduct.sum_tmul, map_add, map_add, map_sum,
      Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.assoc_tmul]
    congr 1
  · rw [deltaFHat_X_of_not_negDeg hG, projNegF_X_of_not_negDeg hG]
    simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, zero_add]
    symm; refine Finset.sum_eq_zero fun S₁ _ ↦ ?_
    rw [projNegF_X_of_not_negDeg fun hC ↦ hG (isNegDegDiagram_of_contract S₁.2 hC),
      TensorProduct.zero_tmul, TensorProduct.tmul_zero]

private theorem fintype_sum_eq_add_add_subtype {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (f : α → M) (a b : α) (hab : a ≠ b) :
    ∑ x : α, f x = f a + f b + ∑ x : {x : α // x ≠ a ∧ x ≠ b}, f x.1 := by
  let rest := (Finset.univ.erase a).erase b
  have huniv : (Finset.univ : Finset α) = insert a (insert b rest) := by
    ext x
    simp only [rest, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, and_true, true_iff]
    by_cases h1 : x = a
    · exact Or.inl h1
    · by_cases h2 : x = b
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
  have hnota : a ∉ insert b rest := fun hm ↦ by
    rcases Finset.mem_insert.mp hm with h | h
    · exact hab h
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hnotb : b ∉ rest := Finset.notMem_erase b _
  change ∑ x ∈ Finset.univ, f x = _
  rw [huniv, Finset.sum_insert hnota, Finset.sum_insert hnotb, ← add_assoc]
  congr 1
  rw [← Finset.sum_coe_sort rest]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ ?_) _ _ fun _ ↦ rfl
  simp [rest, and_comm]

private theorem sum_blockChoiceFamily_split (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram)
    (S : NegDegAdmissibleSubforest d ℓ G) :
    (∑ c : BlockChoiceFamily d ℓ G S.1,
        Algebra.TensorProduct.assoc ℝ ℝ ℝ DiagramForestAlg DiagramForestAlg DiagramForestAlg
          (((∏ V : S.1.blocks, choiceLeftTerm (c V)) ⊗ₜ[ℝ]
            (∏ V : S.1.blocks, choiceRightTerm (c V))) ⊗ₜ[ℝ]
            MvPolynomial.X (contract G S.1).toFeynmanDiagram)) =
      1 ⊗ₜ[ℝ] (forestMonomialF S.1.extractedForest ⊗ₜ[ℝ]
          MvPolynomial.X (contract G S.1).toFeynmanDiagram) +
        forestMonomialF S.1.extractedForest ⊗ₜ[ℝ]
          (1 ⊗ₜ[ℝ] MvPolynomial.X (contract G S.1).toFeynmanDiagram) +
        ∑ c : {c : BlockChoiceFamily d ℓ G S.1 //
            (¬ ∀ V, c V = .keepRight) ∧ (¬ ∀ V, c V = .keepLeft)},
          (∏ V : S.1.blocks, choiceLeftTerm (c.1 V)) ⊗ₜ[ℝ]
            ((∏ V : S.1.blocks, choiceRightTerm (c.1 V)) ⊗ₜ[ℝ]
              MvPolynomial.X (contract G S.1).toFeynmanDiagram) := by
  let term : BlockChoiceFamily d ℓ G S.1 →
      DiagramForestAlg ⊗[ℝ] (DiagramForestAlg ⊗[ℝ] DiagramForestAlg) := fun c ↦
    (∏ V : S.1.blocks, choiceLeftTerm (c V)) ⊗ₜ[ℝ]
      ((∏ V : S.1.blocks, choiceRightTerm (c V)) ⊗ₜ[ℝ]
        MvPolynomial.X (contract G S.1).toFeynmanDiagram)
  refine (Finset.sum_congr rfl fun c _ ↦
    Algebra.TensorProduct.assoc_tmul ℝ ℝ DiagramForestAlg _ _ _).trans ?_
  let cR : BlockChoiceFamily d ℓ G S.1 := fun _ ↦ .keepRight
  let cL : BlockChoiceFamily d ℓ G S.1 := fun _ ↦ .keepLeft
  obtain ⟨V₀, hV₀⟩ := S.1.blocks_nonempty
  have hcRL : cR ≠ cL := fun h ↦ by
    have h0 := congrFun h ⟨V₀, hV₀⟩; dsimp only [cR, cL] at h0; nomatch h0
  rw [fintype_sum_eq_add_add_subtype term cR cL hcRL]
  have htermR : term cR = 1 ⊗ₜ[ℝ] (forestMonomialF S.1.extractedForest ⊗ₜ[ℝ]
      MvPolynomial.X (contract G S.1).toFeynmanDiagram) := by
    dsimp only [term, cR, choiceLeftTerm, choiceRightTerm]
    rw [Finset.prod_const_one, forestMonomialF_extractedForest]
  have htermL : term cL = forestMonomialF S.1.extractedForest ⊗ₜ[ℝ]
      (1 ⊗ₜ[ℝ] MvPolynomial.X (contract G S.1).toFeynmanDiagram) := by
    dsimp only [term, cL, choiceLeftTerm, choiceRightTerm]
    rw [Finset.prod_const_one, forestMonomialF_extractedForest]
  rw [htermR, htermL]
  congr 1
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun c ↦ ?_) _ _ fun _ ↦ rfl
  simp only [ne_eq, funext_iff, cR, cL]

public section

/-- Coaction coassociativity of `\Delta_\mathbf{F}^-` on `DiagramForestAlg`:
`(\mathrm{id} \otimes \Delta_\mathbf{F}^-) \circ \Delta_\mathbf{F}^- =
\mathrm{assoc} \circ (\hat{\Delta}_\mathbf{F}^- \otimes \mathrm{id}) \circ \Delta_\mathbf{F}^-`. -/
theorem deltaFMinusAlg_coassoc (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (deltaFMinusAlg d ℓ)).comp
        (deltaFMinusAlg d ℓ) =
      (Algebra.TensorProduct.assoc ℝ ℝ ℝ DiagramForestAlg DiagramForestAlg
          DiagramForestAlg).toAlgHom.comp
        ((Algebra.TensorProduct.map (deltaFHat d ℓ) (AlgHom.id ℝ DiagramForestAlg)).comp
          (deltaFMinusAlg d ℓ)) := by
  refine MvPolynomial.algHom_ext fun Γ ↦ ?_
  induction Γ using FeynmanDiagram.ind with
  | _ G =>
    simp only [AlgHom.comp_apply, deltaFMinusAlg_X, AlgEquiv.coe_toAlgHom]
    rw [deltaFMinus_def, deltaF_mk_eq_sum]
    simp only [map_add, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
      deltaFMinusAlg_X]
    have h1_assoc : Algebra.TensorProduct.assoc ℝ ℝ ℝ
        DiagramForestAlg DiagramForestAlg DiagramForestAlg
        (1 ⊗ₜ[ℝ] MvPolynomial.X G.toFeynmanDiagram) =
        1 ⊗ₜ[ℝ] (1 ⊗ₜ[ℝ] MvPolynomial.X G.toFeynmanDiagram) := by
      rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul]
    rw [h1_assoc, assoc_deltaFHat_tmul_one d ℓ G,
      deltaFMinus_def d ℓ G.toFeynmanDiagram, deltaF_mk_eq_sum d ℓ G, TensorProduct.tmul_add,
      TensorProduct.tmul_add, TensorProduct.tmul_sum]
    have hRHS : ∀ S : NegDegAdmissibleSubforest d ℓ G,
        Algebra.TensorProduct.assoc ℝ ℝ ℝ DiagramForestAlg DiagramForestAlg DiagramForestAlg
          (deltaFHat d ℓ (forestMonomialF S.1.extractedForest) ⊗ₜ[ℝ]
            MvPolynomial.X (contract G S.1).toFeynmanDiagram) = _ := fun S ↦ by
      rw [deltaFHat_forestMonomialF_eq_sum S, TensorProduct.sum_tmul, map_sum,
        sum_blockChoiceFamily_split d ℓ G S]
    have hLHS : ∀ S₁ : NegDegAdmissibleSubforest d ℓ G,
        forestMonomialF S₁.1.extractedForest ⊗ₜ[ℝ]
          deltaFMinus d ℓ (contract G S₁.1).toFeynmanDiagram = _ := fun S₁ ↦ by
      rw [deltaFMinus_def, deltaF_mk_eq_sum, TensorProduct.tmul_add, TensorProduct.tmul_add,
        TensorProduct.tmul_sum]
    simp_rw [hRHS, hLHS, Finset.sum_add_distrib]
    have hbij :
        (∑ S : NegDegAdmissibleSubforest d ℓ G,
            ∑ c : {c : BlockChoiceFamily d ℓ G S.1 //
                (¬ ∀ V, c V = .keepRight) ∧ (¬ ∀ V, c V = .keepLeft)},
              (∏ V : S.1.blocks, choiceLeftTerm (c.1 V)) ⊗ₜ[ℝ]
                ((∏ V : S.1.blocks, choiceRightTerm (c.1 V)) ⊗ₜ[ℝ]
                  (MvPolynomial.X (contract G S.1).toFeynmanDiagram : DiagramForestAlg))) =
          ∑ S₁ : NegDegAdmissibleSubforest d ℓ G,
            ∑ S₂ : NegDegAdmissibleSubforest d ℓ (contract G S₁.1),
              forestMonomialF S₁.1.extractedForest ⊗ₜ[ℝ]
                (forestMonomialF S₂.1.extractedForest ⊗ₜ[ℝ]
                  MvPolynomial.X (contract (contract G S₁.1) S₂.1).toFeynmanDiagram) := by
      rw [← Fintype.sum_sigma (fun x : MixedBlockChoice d ℓ G ↦
          (∏ V : x.1.1.blocks, choiceLeftTerm (x.2.1 V)) ⊗ₜ[ℝ]
            ((∏ V : x.1.1.blocks, choiceRightTerm (x.2.1 V)) ⊗ₜ[ℝ]
              (MvPolynomial.X (contract G x.1.1).toFeynmanDiagram : DiagramForestAlg))),
        ← Fintype.sum_sigma (fun p : NestedSubforest d ℓ G ↦
          forestMonomialF p.1.1.extractedForest ⊗ₜ[ℝ]
            (forestMonomialF p.2.1.extractedForest ⊗ₜ[ℝ]
              (MvPolynomial.X (contract (contract G p.1.1) p.2.1).toFeynmanDiagram :
                DiagramForestAlg)))]
      exact Fintype.sum_equiv (mixedEquivNested d ℓ G) _ _ fun x ↦ by
        rw [← toNested_left_extractedForest x, ← toNested_right_extractedForest x,
          ← toNested_contract x]
        rfl
    rw [hbij, Algebra.TensorProduct.one_def]
    abel

/-- Pointwise coaction coassociativity of `\Delta_\mathbf{F}^-` on `DiagramForestAlg`. -/
theorem deltaFMinusAlg_coassoc_apply (d : ℕ) (ℓ : ℝ) (x : DiagramForestAlg) :
    Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (deltaFMinusAlg d ℓ)
        (deltaFMinusAlg d ℓ x) =
      Algebra.TensorProduct.assoc ℝ ℝ ℝ DiagramForestAlg DiagramForestAlg DiagramForestAlg
        (Algebra.TensorProduct.map (deltaFHat d ℓ) (AlgHom.id ℝ DiagramForestAlg)
          (deltaFMinusAlg d ℓ x)) :=
  AlgHom.congr_fun (deltaFMinusAlg_coassoc d ℓ) x

/-- Hopf coassociativity of `\hat{\Delta}_\mathbf{F}^-` on `DiagramForestAlg`. -/
theorem deltaFHat_coassoc (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.assoc ℝ ℝ ℝ DiagramForestAlg DiagramForestAlg
        DiagramForestAlg).toAlgHom.comp
      ((Algebra.TensorProduct.map (deltaFHat d ℓ) (AlgHom.id ℝ DiagramForestAlg)).comp
        (deltaFHat d ℓ)) =
      (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (deltaFHat d ℓ)).comp
        (deltaFHat d ℓ) := by
  let idA := AlgHom.id ℝ DiagramForestAlg
  let π := projNegF d ℓ
  let assocA := (Algebra.TensorProduct.assoc ℝ ℝ ℝ
    DiagramForestAlg DiagramForestAlg DiagramForestAlg).toAlgHom
  have hHat : deltaFHat d ℓ = (Algebra.TensorProduct.map idA π).comp (deltaFMinusAlg d ℓ) :=
    AlgHom.ext (deltaFHat_apply d ℓ)
  have hL : (Algebra.TensorProduct.map idA (Algebra.TensorProduct.map idA π)).comp
      (Algebra.TensorProduct.map idA (deltaFMinusAlg d ℓ)) =
      (Algebra.TensorProduct.map idA (deltaFHat d ℓ)).comp (Algebra.TensorProduct.map idA π) := by
    apply Algebra.TensorProduct.ext
    · refine MvPolynomial.algHom_ext fun a ↦ ?_
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.map_tmul, idA, AlgHom.id_apply, map_one]
    · refine MvPolynomial.algHom_ext fun b ↦ ?_
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, map_one]
      change 1 ⊗ₜ[ℝ] ((Algebra.TensorProduct.map idA π).comp (deltaFMinusAlg d ℓ))
          (MvPolynomial.X b) = 1 ⊗ₜ[ℝ] ((deltaFHat d ℓ).comp (projNegF d ℓ)) (MvPolynomial.X b)
      rw [← hHat, deltaFHat_comp_projNegF]
  have hmn : ∀ z : DiagramForestAlg ⊗[ℝ] DiagramForestAlg,
      Algebra.TensorProduct.map idA (Algebra.TensorProduct.map idA π)
        (assocA (z ⊗ₜ[ℝ] 1)) = assocA (z ⊗ₜ[ℝ] 1) := fun z ↦
    TensorProduct.inductionOn z
      (fun u v ↦ by
        simp only [assocA, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul,
          Algebra.TensorProduct.map_tmul, idA, AlgHom.id_apply, map_one])
      (fun x y ihx ihy ↦ by simp only [TensorProduct.add_tmul, map_add, ihx, ihy])
  have hR : (Algebra.TensorProduct.map idA (Algebra.TensorProduct.map idA π)).comp
      (assocA.comp (Algebra.TensorProduct.map (deltaFHat d ℓ) idA)) =
      assocA.comp ((Algebra.TensorProduct.map (deltaFHat d ℓ) idA).comp
        (Algebra.TensorProduct.map idA π)) := by
    apply Algebra.TensorProduct.ext
    · refine MvPolynomial.algHom_ext fun a ↦ ?_
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.map_tmul, idA, AlgHom.id_apply, map_one]
      exact hmn (deltaFHat d ℓ (MvPolynomial.X a))
    · refine MvPolynomial.algHom_ext fun b ↦ ?_
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, idA,
        AlgHom.id_apply, map_one, Algebra.TensorProduct.one_def, assocA, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.assoc_tmul]
  have hcoassoc :
      (Algebra.TensorProduct.map idA (deltaFMinusAlg d ℓ)).comp (deltaFMinusAlg d ℓ) =
        (assocA.comp (Algebra.TensorProduct.map (deltaFHat d ℓ) idA)).comp
          (deltaFMinusAlg d ℓ) := by
    rw [AlgHom.comp_assoc]
    exact deltaFMinusAlg_coassoc d ℓ
  have hmain := congrArg
    ((Algebra.TensorProduct.map idA (Algebra.TensorProduct.map idA π)).comp ·) hcoassoc
  rw [← AlgHom.comp_assoc, hL, AlgHom.comp_assoc, ← hHat] at hmain
  rw [← AlgHom.comp_assoc, hR, AlgHom.comp_assoc, AlgHom.comp_assoc, ← hHat] at hmain
  exact hmain.symm

/-- Pointwise Hopf coassociativity of `\hat{\Delta}_\mathbf{F}^-` on `DiagramForestAlg`. -/
theorem deltaFHat_coassoc_apply (d : ℕ) (ℓ : ℝ) (x : DiagramForestAlg) :
    Algebra.TensorProduct.assoc ℝ ℝ ℝ DiagramForestAlg DiagramForestAlg DiagramForestAlg
        (Algebra.TensorProduct.map (deltaFHat d ℓ) (AlgHom.id ℝ DiagramForestAlg)
          (deltaFHat d ℓ x)) =
      Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (deltaFHat d ℓ)
        (deltaFHat d ℓ x) :=
  AlgHom.congr_fun (deltaFHat_coassoc d ℓ) x

end

end Papers.arxiv_2501_08151

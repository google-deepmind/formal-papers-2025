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

public import Papers.arxiv_2501_08151.DiagramCoproduct

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree Additivity and Nested Contraction Isomorphisms for Feynman Diagrams

Establishes vertex, edge, and degree conservation under admissible subforest
extraction-contraction, vanishing of `\hat{\Delta}_\mathbf{F}^-` outside `\mathbf{F}_-`, and
canonical diagram isomorphisms for nested induced subdiagrams and iterated quotients under
standard Lean axioms, following Bruned and Hou (`arXiv:2501.08151v3`, Section 4.2,
`multi_indices_QFT.tex` L2707–2708, L2780–2788, L2949–2981).

## Main declarations

- `contract_nv_add_sum_card`, `contract_ne_add_sum_card`: vertex and edge conservation identities
  under contraction of an admissible subforest.
- `diagramDeg_eq_contract_add_sum`, `diagramDeg_eq_contract_add_extractedForest`: exact degree
  additivity `\deg \Gamma = \deg(\Gamma / S) + \sum_{V \in S} \deg(\Gamma|_V)`.
- `isNegDegDiagram_of_contract`: closure of `\mathbf{F}_-` under inserting a divergent forest into
  a divergent quotient diagram.
- `deltaFHat_X_of_not_negDeg`, `deltaFHat_comp_projNegF`: vanishing of `\hat{\Delta}_\mathbf{F}^-`
  outside `\langle \mathcal{F}_- \rangle`.
- `liftBlockSubset`, `inducedSubdiagram_liftBlockSubset_eq`: lifting vertex blocks out of an
  induced subdiagram and transitivity of induced subdiagrams.
- `contract_toFeynmanDiagram_eq_of_quotient`: quotient universal-property criterion for equality
  of contracted Feynman diagrams.
- `IsSaturatedSubset`, `inducedSubdiagram_image_eq_of_disjoint`,
  `inducedSubdiagram_image_eq_of_split`: commutation of induced subdiagrams with contraction of
  disjoint or internal subforests.

## Source correspondence

- Degree restriction on `\Delta_\mathbf{F}` and `\Delta_\mathbf{F}^-` (`multi_indices_QFT.tex`,
  L2707–2708, `main_diagram` L2785)
- Nested extraction-contraction structure of `\Delta_\mathbf{F}^-` and `\hat{\Delta}_\mathbf{F}^-`
  (`multi_indices_QFT.tex`, L2950–2956, L2978–2981)
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct

/-! ### Section 1: Vertex, Edge, and Degree Additivity Under Extraction-Contraction -/

public section

/-- Vertex conservation under contraction of an admissible subforest `S` in `G`: contracting each
block `V ∈ S.blocks` to a single vertex replaces `∑ V ∈ S.blocks, V.card` vertices by
`S.blocks.card` vertices. -/
theorem contract_nv_add_sum_card (G : ConcreteDiagram) (S : AdmissibleSubforest G) :
    (contract G S).nv + ∑ V ∈ S.blocks, V.card = G.nv + S.blocks.card := by
  have hnv : (contract G S).nv = Fintype.card (ContractVertex G S) := by
    simpa using Fintype.card_congr (contract_vertexEquiv G S)
  let U : Finset (Fin G.nv) := S.blocks.biUnion id
  have hpart : (Finset.univ \ U).card + U.card = G.nv := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  have hUc : U.card = ∑ V ∈ S.blocks, V.card :=
    Finset.card_biUnion fun _ hV _ hW hne ↦ S.blocks_disjoint hV hW hne
  have hout : Fintype.card {v : Fin G.nv // ∀ V ∈ S.blocks, v ∉ V} = (Finset.univ \ U).card := by
    rw [Fintype.card_subtype]; congr 1; ext v; simp [U]
  rw [hnv, Fintype.card_sum, Fintype.card_coe, hout]; omega

/-- Edge conservation under contraction of an admissible subforest `S` in `G`: every edge of `G`
either survives in `contract G S` or lies in a unique induced block `inducedEdges G V`. -/
theorem contract_ne_add_sum_card (G : ConcreteDiagram) (S : AdmissibleSubforest G) :
    (contract G S).ne + ∑ V ∈ S.blocks, (inducedEdges G V).card = G.ne := by
  have hne : (contract G S).ne = (contractEdges G S).card := by
    simpa using Fintype.card_congr (contract_edgeEquiv G S)
  let E : Finset (Fin G.ne) := S.blocks.biUnion (inducedEdges G)
  have hdisj : (S.blocks : Set (Finset (Fin G.nv))).PairwiseDisjoint (inducedEdges G) := by
    intro V hV W hW hVW; refine Finset.disjoint_left.mpr fun e heV heW ↦ hVW ?_
    obtain ⟨x, y, _, hxy⟩ := G.exists_isLink e
    exact S.eq_of_mem_of_mem hV hW ((mem_inducedEdges_of_isLink hxy).mp heV).1
      ((mem_inducedEdges_of_isLink hxy).mp heW).1
  have hce : contractEdges G S = Finset.univ \ E := by ext e; simp [mem_contractEdges, E]
  have hpart : (Finset.univ \ E).card + E.card = G.ne := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
  rw [hne, hce, ← Finset.card_biUnion hdisj, hpart]

/-- Exact additivity of Feynman diagram degree across an admissible subforest extraction and
contraction, summed over the blocks of `S`. -/
theorem diagramDeg_eq_contract_add_sum (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram)
    (S : AdmissibleSubforest G) :
    diagramDeg d ℓ G.toFeynmanDiagram =
      diagramDeg d ℓ (contract G S).toFeynmanDiagram +
        ∑ V : S.blocks,
          diagramDeg d ℓ (inducedSubdiagram G V.1 (S.blocks_valid V.1 V.2)).toFeynmanDiagram := by
  have hnv := contract_nv_add_sum_card G S
  have hne := contract_ne_add_sum_card G S
  have hG2 := G.two_le_nv; have hC2 := (contract G S).two_le_nv
  have hsub_sum : (∑ V ∈ S.blocks, (V.card - 1 : ℕ)) + S.blocks.card =
      ∑ V ∈ S.blocks, V.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V hV ↦ ?_
    have hV2 := (isConnectedVertexBlock_iff.mp (S.blocks_valid V hV)).1; omega
  have hnv_sub : ((contract G S).nv - 1 : ℕ) + ∑ V ∈ S.blocks, (V.card - 1 : ℕ) = G.nv - 1 := by
    omega
  have hsum_deg :
      (∑ V : S.blocks,
          diagramDeg d ℓ (inducedSubdiagram G V.1 (S.blocks_valid V.1 V.2)).toFeynmanDiagram) =
        ℓ * ((∑ V ∈ S.blocks, (inducedEdges G V).card : ℕ) : ℝ) +
          (d : ℝ) * ((∑ V ∈ S.blocks, (V.card - 1 : ℕ) : ℕ) : ℝ) := by
    simp only [diagramDeg_def, FeynmanDiagram.numEdges_mk, FeynmanDiagram.numVertices_mk,
      inducedSubdiagram_ne, inducedSubdiagram_nv]
    rw [Finset.sum_coe_sort S.blocks (fun V ↦
      ℓ * ((inducedEdges G V).card : ℝ) + (d : ℝ) * ((V.card - 1 : ℕ) : ℝ)),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Nat.cast_sum, Nat.cast_sum]
  rw [hsum_deg, diagramDeg_def, diagramDeg_def]
  simp only [FeynmanDiagram.numEdges_mk, FeynmanDiagram.numVertices_mk]
  have hne_cast : (G.ne : ℝ) =
      ((contract G S).ne : ℝ) + ((∑ V ∈ S.blocks, (inducedEdges G V).card : ℕ) : ℝ) := by
    exact_mod_cast hne.symm
  have hnv_cast : ((G.nv - 1 : ℕ) : ℝ) =
      (((contract G S).nv - 1 : ℕ) : ℝ) + ((∑ V ∈ S.blocks, (V.card - 1 : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast hnv_sub.symm
  rw [hne_cast, hnv_cast]; ring

private noncomputable def forestDegAddHom (d : ℕ) (ℓ : ℝ) : DiagramForest →+ ℝ where
  toFun F := F.sum fun Γ c ↦ (c : ℝ) * diagramDeg d ℓ Γ
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

private theorem forestDegAddHom_single_one (d : ℕ) (ℓ : ℝ) (Γ : FeynmanDiagram) :
    forestDegAddHom d ℓ (Finsupp.single Γ 1) = diagramDeg d ℓ Γ := by
  classical
  dsimp [forestDegAddHom]; simp

/-- Exact additivity of Feynman diagram degree expressed in terms of `S.extractedForest`. -/
theorem diagramDeg_eq_contract_add_extractedForest (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram)
    (S : AdmissibleSubforest G) :
    diagramDeg d ℓ G.toFeynmanDiagram =
      diagramDeg d ℓ (contract G S).toFeynmanDiagram +
        S.extractedForest.sum fun Γ c ↦ (c : ℝ) * diagramDeg d ℓ Γ := by
  rw [diagramDeg_eq_contract_add_sum d ℓ G S]
  congr 1
  change _ = forestDegAddHom d ℓ S.extractedForest
  rw [AdmissibleSubforest.extractedForest_def, map_sum]
  exact Finset.sum_congr rfl fun V _ ↦ (forestDegAddHom_single_one d ℓ _).symm

/-- If an admissible subforest `S` extracts a divergent forest and its contraction `contract G S`
is also divergent, then `G` itself is divergent (`IsNegDegDiagram`). -/
theorem isNegDegDiagram_of_contract {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    {S : AdmissibleSubforest G} (hS : IsNegDegForest d ℓ S.extractedForest)
    (hC : IsNegDegDiagram d ℓ (contract G S).toFeynmanDiagram) :
    IsNegDegDiagram d ℓ G.toFeynmanDiagram := by
  rw [isNegDegDiagram_iff] at hC ⊢
  rw [diagramDeg_eq_contract_add_sum d ℓ G S]
  have hsum : (∑ V : S.blocks,
      diagramDeg d ℓ (inducedSubdiagram G V.1 (S.blocks_valid V.1 V.2)).toFeynmanDiagram) ≤ 0 :=
    Finset.sum_nonpos fun V _ ↦
      (isNegDegDiagram_iff d ℓ _).mp
        ((AdmissibleSubforest.isNegDegForest_extractedForest_iff d ℓ S).mp hS V.1 V.2)
  linarith

/-- The projected Hopf coproduct `\hat{\Delta}_\mathbf{F}^-` vanishes on every connected generator
outside `\mathbf{F}_-`. -/
theorem deltaFHat_X_of_not_negDeg {d : ℕ} {ℓ : ℝ} {Γ : FeynmanDiagram}
    (h : ¬ IsNegDegDiagram d ℓ Γ) :
    deltaFHat d ℓ (MvPolynomial.X Γ) = 0 := by
  classical
  induction Γ using FeynmanDiagram.ind with
  | _ G =>
    rw [deltaFHat_apply, deltaFMinusAlg_X, deltaFMinus_def, map_add, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgHom.id_apply, projNegF_X_of_not_negDeg h, map_one, TensorProduct.tmul_zero,
      TensorProduct.zero_tmul, add_zero, zero_add, deltaF_mk, concreteDeltaF_def, map_sum]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    split_ifs with hS
    · rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        projNegF_X_of_not_negDeg fun hC ↦ h (isNegDegDiagram_of_contract hS hC),
        TensorProduct.tmul_zero]
    · rw [map_zero]

/-- Right-composing `\hat{\Delta}_\mathbf{F}^-` with `\pi_\mathbf{F}^-` leaves
`\hat{\Delta}_\mathbf{F}^-` unchanged on all of `DiagramForestAlg`. -/
theorem deltaFHat_comp_projNegF (d : ℕ) (ℓ : ℝ) :
    (deltaFHat d ℓ).comp (projNegF d ℓ) = deltaFHat d ℓ :=
  MvPolynomial.algHom_ext fun Γ ↦ by
    by_cases h : IsNegDegDiagram d ℓ Γ
    · rw [AlgHom.comp_apply, projNegF_X_of_negDeg h]
    · rw [AlgHom.comp_apply, projNegF_X_of_not_negDeg h, map_zero, deltaFHat_X_of_not_negDeg h]

/-! ### Section 2: Nested Subdiagram and Contraction Isomorphisms -/

private theorem connected_of_walk_map {α β α' β' : Type*} {H : Graph α β} {H' : Graph α' β'}
    (hH : H.Connected) (f : α → α') (hmem : ∀ x ∈ H.vertexSet, f x ∈ H'.vertexSet)
    (hsurj : ∀ y ∈ H'.vertexSet, ∃ x ∈ H.vertexSet, f x = y)
    (hstep : ∀ e x y, H.IsLink e x y → f x = f y ∨ ∃ e', H'.IsLink e' (f x) (f y)) :
    H'.Connected := by
  have hwalk : ∀ {x y}, x ∈ H.vertexSet → H.Walk x y → H'.Reachable (f x) (f y) := by
    intro _ _ hx p; induction p with
    | nil => exact Graph.Reachable.refl (hmem _ hx)
    | @cons u v _ e hl _ ih =>
      exact (hstep e u v hl).elim (· ▸ ih hl.right_mem) fun ⟨_, h'⟩ ↦
        h'.reachable.trans (ih hl.right_mem)
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨let ⟨x, hx⟩ := hH.nonempty; ⟨f x, hmem x hx⟩, fun a b ha hb ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := hsurj a ha; obtain ⟨y, hy, rfl⟩ := hsurj b hb
  have hr := hH.reachable hx hy; rw [Graph.reachable_def] at hr
  exact let ⟨_, ⟨p⟩⟩ := hr; hwalk hx p

private theorem forestMonomialF_sum_single {ι : Type*} (s : Finset ι) (f : ι → FeynmanDiagram) :
    forestMonomialF (∑ i ∈ s, Finsupp.single (f i) 1) = ∏ i ∈ s, MvPolynomial.X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, forestMonomialF_add, forestMonomialF_single_one,
      Finset.prod_insert ha, ih]

/-- Product expansion of `forestMonomialF S.extractedForest` over the blocks of an admissible
subforest `S`. -/
theorem forestMonomialF_extractedForest {G : ConcreteDiagram} (S : AdmissibleSubforest G) :
    forestMonomialF S.extractedForest =
      ∏ V : S.blocks,
        MvPolynomial.X (inducedSubdiagram G V.1 (S.blocks_valid V.1 V.2)).toFeynmanDiagram := by
  rw [AdmissibleSubforest.extractedForest_def]
  exact forestMonomialF_sum_single Finset.univ _

/-- Lifts a vertex subset `U` of `inducedSubdiagram G V hV` back to a vertex subset of `G`
contained in `V`. -/
noncomputable def liftBlockSubset (G : ConcreteDiagram) (V : Finset (Fin G.nv))
    (hV : IsConnectedVertexBlock G V) (U : Finset (Fin (inducedSubdiagram G V hV).nv)) :
    Finset (Fin G.nv) :=
  U.image fun x ↦ (inducedSubdiagram_vertexEquiv G V hV x).1

/-- Unapplied definition of `liftBlockSubset` as an image under `inducedSubdiagram_vertexEquiv`. -/
theorem liftBlockSubset_def (G : ConcreteDiagram) (V : Finset (Fin G.nv))
    (hV : IsConnectedVertexBlock G V) :
    liftBlockSubset G V hV = fun U ↦
      U.image fun x ↦ (inducedSubdiagram_vertexEquiv G V hV x).1 := by
  rfl

/-- Membership characterization for `liftBlockSubset` in `Fin G.nv`. -/
theorem mem_liftBlockSubset (G : ConcreteDiagram) (V : Finset (Fin G.nv))
    (hV : IsConnectedVertexBlock G V) (U : Finset (Fin (inducedSubdiagram G V hV).nv))
    (z : Fin G.nv) :
    z ∈ liftBlockSubset G V hV U ↔
      ∃ x ∈ U, (inducedSubdiagram_vertexEquiv G V hV x).1 = z := by
  exact Finset.mem_image

/-- The canonical vertex inclusion from `inducedSubdiagram G V hV` into `G` is injective. -/
theorem liftBlockSubset_inj (G : ConcreteDiagram) (V : Finset (Fin G.nv))
    (hV : IsConnectedVertexBlock G V) :
    Function.Injective (fun x : Fin (inducedSubdiagram G V hV).nv ↦
      (inducedSubdiagram_vertexEquiv G V hV x).1) :=
  Subtype.val_injective.comp (inducedSubdiagram_vertexEquiv G V hV).injective

/-- Membership of a lifted induced-subdiagram vertex in `liftBlockSubset G V hV U`. -/
@[simp]
theorem mem_liftBlockSubset_iff (G : ConcreteDiagram) (V : Finset (Fin G.nv))
    (hV : IsConnectedVertexBlock G V) (U : Finset (Fin (inducedSubdiagram G V hV).nv))
    (x : Fin (inducedSubdiagram G V hV).nv) :
    (inducedSubdiagram_vertexEquiv G V hV x).1 ∈ liftBlockSubset G V hV U ↔ x ∈ U := by
  simp [liftBlockSubset, (liftBlockSubset_inj G V hV).eq_iff]

/-- Every lifted vertex subset `liftBlockSubset G V hV U` is contained in `V`. -/
theorem liftBlockSubset_subset (G : ConcreteDiagram) (V : Finset (Fin G.nv))
    (hV : IsConnectedVertexBlock G V) (U : Finset (Fin (inducedSubdiagram G V hV).nv)) :
    liftBlockSubset G V hV U ⊆ V := by
  intro z hz
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
  exact (inducedSubdiagram_vertexEquiv G V hV x).2

/-- Lifting vertex subsets out of `inducedSubdiagram G V hV` is injective. -/
theorem liftBlockSubset_injective (G : ConcreteDiagram) (V : Finset (Fin G.nv))
    (hV : IsConnectedVertexBlock G V) :
    Function.Injective (liftBlockSubset G V hV) := by
  intro U₁ U₂ h
  ext x
  rw [← mem_liftBlockSubset_iff G V hV U₁ x, ← mem_liftBlockSubset_iff G V hV U₂ x, h]

/-- A subset `U` of `inducedSubdiagram G V hV` is a connected vertex block if and only if its lift
`liftBlockSubset G V hV U` is a connected vertex block in `G`. -/
theorem isConnectedVertexBlock_liftBlockSubset_iff (G : ConcreteDiagram)
    (V : Finset (Fin G.nv)) (hV : IsConnectedVertexBlock G V)
    (U : Finset (Fin (inducedSubdiagram G V hV).nv)) :
    IsConnectedVertexBlock G (liftBlockSubset G V hV U) ↔
      IsConnectedVertexBlock (inducedSubdiagram G V hV) U := by
  classical
  have hcard : (liftBlockSubset G V hV U).card = U.card :=
    Finset.card_image_of_injective U (liftBlockSubset_inj G V hV)
  rw [isConnectedVertexBlock_iff, isConnectedVertexBlock_iff, hcard]
  refine and_congr_right fun _ ↦ ⟨fun hconn ↦ ?_, fun hconn ↦ ?_⟩
  · have h0 : 0 < (inducedSubdiagram G V hV).nv :=
      Nat.lt_of_lt_of_le (by omega) (inducedSubdiagram G V hV).two_le_nv
    refine connected_of_walk_map hconn
      (fun z ↦ if hz : z ∈ V then (inducedSubdiagram_vertexEquiv G V hV).symm ⟨z, hz⟩ else ⟨0, h0⟩)
      (fun z hz ↦ by
        have hzU' : z ∈ liftBlockSubset G V hV U := hz
        have hzV : z ∈ V := liftBlockSubset_subset G V hV U hzU'
        simp only [hzV, ↓reduceDIte]
        exact Finset.mem_coe.mpr ((mem_liftBlockSubset_iff G V hV U _).mp (by simpa using hzU')))
      (fun x hx ↦ ⟨(inducedSubdiagram_vertexEquiv G V hV x).1, Finset.mem_image_of_mem _ hx,
        by simp [(inducedSubdiagram_vertexEquiv G V hV x).2]⟩)
      fun e a b hl ↦ ?_
    have haU' : a ∈ liftBlockSubset G V hV U := hl.2.1
    have hbU' : b ∈ liftBlockSubset G V hV U := hl.2.2
    have haV : a ∈ V := liftBlockSubset_subset G V hV U haU'
    have hbV : b ∈ V := liftBlockSubset_subset G V hV U hbU'
    have heV_mem : e ∈ inducedEdges G V := (mem_inducedEdges_of_isLink hl.1).mpr ⟨haV, hbV⟩
    refine Or.inr ⟨(inducedSubdiagram_edgeEquiv G V hV).symm ⟨e, heV_mem⟩, ?_, ?_, ?_⟩
    · simp only [haV, hbV, ↓reduceDIte]
      rw [inducedSubdiagram_isLink_iff]; simpa using hl.1
    · simp only [haV, ↓reduceDIte, Finset.mem_coe]
      exact (mem_liftBlockSubset_iff G V hV U _).mp (by simpa using haU')
    · simp only [hbV, ↓reduceDIte, Finset.mem_coe]
      exact (mem_liftBlockSubset_iff G V hV U _).mp (by simpa using hbU')
  · refine connected_of_walk_map hconn (fun x ↦ (inducedSubdiagram_vertexEquiv G V hV x).1)
      (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      (fun z hz ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
        exact ⟨x, hx, rfl⟩)
      fun e x y hl ↦ Or.inr ⟨(inducedSubdiagram_edgeEquiv G V hV e).1,
        (inducedSubdiagram_isLink_iff G V hV e x y).mp hl.1,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hl.2.1),
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hl.2.2)⟩

/-- Transitivity of induced subdiagrams: restricting `inducedSubdiagram G V hV` further to `U`
yields the same Feynman diagram as restricting `G` directly to `liftBlockSubset G V hV U`. -/
theorem inducedSubdiagram_liftBlockSubset_eq (G : ConcreteDiagram)
    (V : Finset (Fin G.nv)) (hV : IsConnectedVertexBlock G V)
    (U : Finset (Fin (inducedSubdiagram G V hV).nv))
    (hU : IsConnectedVertexBlock (inducedSubdiagram G V hV) U) :
    (inducedSubdiagram (inducedSubdiagram G V hV) U hU).toFeynmanDiagram =
      (inducedSubdiagram G (liftBlockSubset G V hV U)
        ((isConnectedVertexBlock_liftBlockSubset_iff G V hV U).mpr hU)).toFeynmanDiagram := by
  have hU' := (isConnectedVertexBlock_liftBlockSubset_iff G V hV U).mpr hU
  let bV : U ≃ liftBlockSubset G V hV U :=
    { toFun := fun x ↦ ⟨(inducedSubdiagram_vertexEquiv G V hV x.1).1, Finset.mem_image_of_mem _ x.2⟩
      invFun := fun z ↦
        ⟨(inducedSubdiagram_vertexEquiv G V hV).symm ⟨z.1, liftBlockSubset_subset G V hV U z.2⟩,
          (mem_liftBlockSubset_iff G V hV U _).mp (by simp [z.2])⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun z ↦ Subtype.ext (by simp) }
  let bE : inducedEdges (inducedSubdiagram G V hV) U ≃ inducedEdges G (liftBlockSubset G V hV U) :=
    { toFun := fun e ↦ ⟨(inducedSubdiagram_edgeEquiv G V hV e.1).1, by
        obtain ⟨x, hx, y, hy, hxy⟩ := mem_inducedEdges.mp e.2
        exact mem_inducedEdges.mpr ⟨(inducedSubdiagram_vertexEquiv G V hV x).1,
          Finset.mem_image_of_mem _ hx, (inducedSubdiagram_vertexEquiv G V hV y).1,
          Finset.mem_image_of_mem _ hy,
          (inducedSubdiagram_isLink_iff G V hV e.1 x y).mp hxy⟩⟩
      invFun := fun e ↦
        have heV : e.1 ∈ inducedEdges G V := by
          obtain ⟨a, ha, b, hb, hab⟩ := mem_inducedEdges.mp e.2
          exact mem_inducedEdges.mpr ⟨a, liftBlockSubset_subset G V hV U ha,
            b, liftBlockSubset_subset G V hV U hb, hab⟩
        ⟨(inducedSubdiagram_edgeEquiv G V hV).symm ⟨e.1, heV⟩, by
          obtain ⟨a, ha, b, hb, hab⟩ := mem_inducedEdges.mp e.2
          have haV := liftBlockSubset_subset G V hV U ha
          have hbV := liftBlockSubset_subset G V hV U hb
          refine mem_inducedEdges.mpr ⟨(inducedSubdiagram_vertexEquiv G V hV).symm ⟨a, haV⟩,
            (mem_liftBlockSubset_iff G V hV U _).mp (by simp [ha]),
            (inducedSubdiagram_vertexEquiv G V hV).symm ⟨b, hbV⟩,
            (mem_liftBlockSubset_iff G V hV U _).mp (by simp [hb]), ?_⟩
          rw [inducedSubdiagram_isLink_iff]; simpa using hab⟩
      left_inv := fun e ↦ Subtype.ext (by simp)
      right_inv := fun e ↦ Subtype.ext (by simp) }
  let vEquiv := (inducedSubdiagram_vertexEquiv (inducedSubdiagram G V hV) U hU).trans
    (bV.trans (inducedSubdiagram_vertexEquiv G (liftBlockSubset G V hV U) hU').symm)
  let eEquiv := (inducedSubdiagram_edgeEquiv (inducedSubdiagram G V hV) U hU).trans
    (bE.trans (inducedSubdiagram_edgeEquiv G (liftBlockSubset G V hV U) hU').symm)
  refine ConcreteDiagram.toFeynmanDiagram_eq_iff.mpr ⟨DiagramIso.mkFin vEquiv eEquiv fun e x y ↦ ?_⟩
  rw [inducedSubdiagram_isLink_iff, inducedSubdiagram_isLink_iff, inducedSubdiagram_isLink_iff]
  dsimp only [vEquiv, eEquiv, bV, bE]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- Quotient universal-property criterion identifying `(contract H T).toFeynmanDiagram` with
`K.toFeynmanDiagram` from a surjective vertex map with the same kernel as `contractProj H T` and a
compatible bijection on surviving edges. -/
theorem contract_toFeynmanDiagram_eq_of_quotient {H K : ConcreteDiagram}
    {T : AdmissibleSubforest H} (q : Fin H.nv → Fin K.nv) (hq_surj : Function.Surjective q)
    (hq_ker : ∀ x y : Fin H.nv, q x = q y ↔ contractProj H T x = contractProj H T y)
    (eK : contractEdges H T ≃ Fin K.ne)
    (hK_link : ∀ (e : contractEdges H T) (a b : Fin K.nv),
      K.graph.IsLink (eK e) a b ↔ ∃ x y : Fin H.nv, H.graph.IsLink e.1 x y ∧ q x = a ∧ q y = b) :
    (contract H T).toFeynmanDiagram = K.toFeynmanDiagram := by
  have hπ_surj : Function.Surjective (contractProj H T) := contractProj_surjective H T
  let vEquiv : Fin (contract H T).nv ≃ Fin K.nv :=
    { toFun := fun a ↦ q (hπ_surj a).choose
      invFun := fun b ↦ contractProj H T (hq_surj b).choose
      left_inv := fun a ↦ by
        have h1 := (hq_surj (q (hπ_surj a).choose)).choose_spec
        exact ((hq_ker _ _).mp h1).trans (hπ_surj a).choose_spec
      right_inv := fun b ↦ by
        have h1 := (hπ_surj (contractProj H T (hq_surj b).choose)).choose_spec
        exact ((hq_ker _ _).mpr h1).trans (hq_surj b).choose_spec }
  have hv_comm : ∀ x : Fin H.nv, vEquiv (contractProj H T x) = q x := fun x ↦
    (hq_ker _ _).mpr (hπ_surj (contractProj H T x)).choose_spec
  let eEquiv : Fin (contract H T).ne ≃ Fin K.ne := (contract_edgeEquiv H T).trans eK
  refine ConcreteDiagram.toFeynmanDiagram_eq_iff.mpr ⟨DiagramIso.mkFin vEquiv eEquiv fun e a b ↦ ?_⟩
  rw [contract_isLink_iff, Equiv.trans_apply, hK_link]
  exact ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦ ⟨x, y, hxy, hx ▸ (hv_comm x).symm, hy ▸ (hv_comm y).symm⟩,
    fun ⟨x, y, hxy, hx, hy⟩ ↦ ⟨x, y, hxy,
      vEquiv.injective ((hv_comm x).trans hx), vEquiv.injective ((hv_comm y).trans hy)⟩⟩

/-- A vertex subset `V` of `G` is saturated with respect to an admissible subforest `S₁` if every
block of `S₁` meeting `V` is wholly contained in `V`. -/
def IsSaturatedSubset {G : ConcreteDiagram} (S₁ : AdmissibleSubforest G)
    (V : Finset (Fin G.nv)) : Prop :=
  ∀ B ∈ S₁.blocks, (∃ x ∈ B, x ∈ V) → B ⊆ V

/-- Unapplied definition of `IsSaturatedSubset`. -/
theorem isSaturatedSubset_def {G : ConcreteDiagram} (S₁ : AdmissibleSubforest G) :
    IsSaturatedSubset S₁ = fun V ↦ ∀ B ∈ S₁.blocks, (∃ x ∈ B, x ∈ V) → B ⊆ V := by
  rfl

/-- Characterization of `IsSaturatedSubset` by block containment. -/
@[simp]
theorem isSaturatedSubset_iff {G : ConcreteDiagram} (S₁ : AdmissibleSubforest G)
    (V : Finset (Fin G.nv)) :
    IsSaturatedSubset S₁ V ↔ ∀ B ∈ S₁.blocks, (∃ x ∈ B, x ∈ V) → B ⊆ V := by
  rfl

/-- Any block of `S₁` meeting an `S₁`-saturated vertex set `V` is contained in `V`. -/
theorem IsSaturatedSubset.subset {G : ConcreteDiagram} {S₁ : AdmissibleSubforest G}
    {V B : Finset (Fin G.nv)} (hsat : IsSaturatedSubset S₁ V) (hB : B ∈ S₁.blocks)
    (h : ∃ x ∈ B, x ∈ V) : B ⊆ V := by
  exact hsat B hB h

/-- For an `S₁`-saturated subset `V`, membership in `V` is preserved and reflected by
`contractProj G S₁`. -/
theorem mem_image_contractProj_iff_of_saturated {G : ConcreteDiagram}
    {S₁ : AdmissibleSubforest G} {V : Finset (Fin G.nv)} (hsat : IsSaturatedSubset S₁ V)
    (x : Fin G.nv) :
    contractProj G S₁ x ∈ V.image (contractProj G S₁) ↔ x ∈ V := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ Finset.mem_image_of_mem _ hx⟩
  obtain ⟨y, hyV, hyx⟩ := Finset.mem_image.mp hx
  rcases (contractProj_eq_iff G S₁).mp hyx with rfl | ⟨B, hB, hyB, hxB⟩
  · exact hyV
  · exact hsat B hB ⟨y, hyB, hyV⟩ hxB

private theorem connected_image_contractProj {G : ConcreteDiagram} (S₁ : AdmissibleSubforest G)
    {V : Finset (Fin G.nv)} (hV : IsConnectedVertexBlock G V) :
    ((contract G S₁).graph.induce
      ((V.image (contractProj G S₁) : Finset _) : Set _)).Connected := by
  have hconn := (isConnectedVertexBlock_iff.mp hV).2
  refine connected_of_walk_map hconn (contractProj G S₁)
    (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    (fun a ha ↦ Finset.mem_image.mp (Finset.mem_coe.mp ha))
    fun e x y hl ↦ ?_
  by_cases hxy : contractProj G S₁ x = contractProj G S₁ y
  · exact Or.inl hxy
  · have he : e ∈ contractEdges G S₁ := (mem_contractEdges_of_isLink hl.1).mpr fun B hB hm ↦
      hxy ((contractProj_eq_iff G S₁).mpr (Or.inr ⟨B, hB, hm⟩))
    refine Or.inr ⟨(contract_edgeEquiv G S₁).symm ⟨e, he⟩, ?_,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hl.2.1),
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hl.2.2)⟩
    rw [contract_isLink_iff]
    exact ⟨x, y, by simpa using hl.1, rfl, rfl⟩

/-- The projection of a connected vertex block `V` disjoint from every block of `S₁` remains a
connected vertex block in `contract G S₁`. -/
theorem isConnectedVertexBlock_image_of_disjoint {G : ConcreteDiagram}
    (S₁ : AdmissibleSubforest G) {V : Finset (Fin G.nv)} (hV : IsConnectedVertexBlock G V)
    (hdisj : ∀ B ∈ S₁.blocks, Disjoint B V) :
    IsConnectedVertexBlock (contract G S₁) (V.image (contractProj G S₁)) := by
  rw [isConnectedVertexBlock_iff]
  refine ⟨?_, connected_image_contractProj S₁ hV⟩
  have hinj : Set.InjOn (contractProj G S₁) (V : Set (Fin G.nv)) := by
    intro x hx y _ hxy
    rcases (contractProj_eq_iff G S₁).mp hxy with rfl | ⟨B, hB, hxB, _⟩
    · rfl
    · exact absurd hx (Finset.disjoint_left.mp (hdisj B hB) hxB)
  rw [Finset.card_image_of_injOn hinj]
  exact (isConnectedVertexBlock_iff.mp hV).1

/-- If `V` is disjoint from every block of `S₁`, the subdiagram induced by its image in
`contract G S₁` is isomorphic to `inducedSubdiagram G V hV`. -/
theorem inducedSubdiagram_image_eq_of_disjoint {G : ConcreteDiagram}
    (S₁ : AdmissibleSubforest G) {V : Finset (Fin G.nv)} (hV : IsConnectedVertexBlock G V)
    (hdisj : ∀ B ∈ S₁.blocks, Disjoint B V) :
    (inducedSubdiagram (contract G S₁) (V.image (contractProj G S₁))
        (isConnectedVertexBlock_image_of_disjoint S₁ hV hdisj)).toFeynmanDiagram =
      (inducedSubdiagram G V hV).toFeynmanDiagram := by
  have hW := isConnectedVertexBlock_image_of_disjoint S₁ hV hdisj
  have hsat : IsSaturatedSubset S₁ V := fun B hB ⟨x, hxB, hxV⟩ ↦
    absurd hxV (Finset.disjoint_left.mp (hdisj B hB) hxB)
  have hinj : ∀ {x y : Fin G.nv},
      x ∈ V → y ∈ V → contractProj G S₁ x = contractProj G S₁ y → x = y := by
    intro x y hx _ hxy
    rcases (contractProj_eq_iff G S₁).mp hxy with rfl | ⟨B, hB, hxB, _⟩
    · rfl
    · exact absurd hx (Finset.disjoint_left.mp (hdisj B hB) hxB)
  let bV : V ≃ V.image (contractProj G S₁) :=
    { toFun := fun x ↦ ⟨contractProj G S₁ x.1, Finset.mem_image_of_mem _ x.2⟩
      invFun := fun a ↦ ⟨(Finset.mem_image.mp a.2).choose, (Finset.mem_image.mp a.2).choose_spec.1⟩
      left_inv := fun x ↦ Subtype.ext <| hinj (Finset.mem_image.mp
        (Finset.mem_image_of_mem (contractProj G S₁) x.2)).choose_spec.1 x.2
        (Finset.mem_image.mp (Finset.mem_image_of_mem (contractProj G S₁) x.2)).choose_spec.2
      right_inv := fun a ↦ Subtype.ext (Finset.mem_image.mp a.2).choose_spec.2 }
  have he_ce : ∀ {e : Fin G.ne}, e ∈ inducedEdges G V → e ∈ contractEdges G S₁ := by
    intro e he
    obtain ⟨x, hx, y, _, hxy⟩ := mem_inducedEdges.mp he
    exact (mem_contractEdges_of_isLink hxy).mpr fun B hB hm ↦
      absurd hx (Finset.disjoint_left.mp (hdisj B hB) hm.1)
  have heW_iff : ∀ e : contractEdges G S₁,
      (contract_edgeEquiv G S₁).symm e ∈
        inducedEdges (contract G S₁) (V.image (contractProj G S₁)) ↔ e.1 ∈ inducedEdges G V := by
    intro e
    obtain ⟨x, y, _, hxy⟩ := G.exists_isLink e.1
    have hl₁ : (contract G S₁).graph.IsLink ((contract_edgeEquiv G S₁).symm e)
        (contractProj G S₁ x) (contractProj G S₁ y) := by
      rw [contract_isLink_iff]; exact ⟨x, y, by simpa using hxy, rfl, rfl⟩
    rw [mem_inducedEdges_of_isLink hl₁, mem_inducedEdges_of_isLink hxy,
      mem_image_contractProj_iff_of_saturated hsat, mem_image_contractProj_iff_of_saturated hsat]
  let bE : inducedEdges G V ≃ inducedEdges (contract G S₁) (V.image (contractProj G S₁)) :=
    { toFun := fun e ↦ ⟨(contract_edgeEquiv G S₁).symm ⟨e.1, he_ce e.2⟩,
        (heW_iff ⟨e.1, he_ce e.2⟩).mpr e.2⟩
      invFun := fun e₁ ↦
        let e := contract_edgeEquiv G S₁ e₁.1
        ⟨e.1, (heW_iff e).mp (by simp [e, e₁.2])⟩
      left_inv := fun e ↦ Subtype.ext (by simp)
      right_inv := fun e₁ ↦ Subtype.ext (by simp) }
  let vEquiv := (inducedSubdiagram_vertexEquiv G V hV).trans
    (bV.trans (inducedSubdiagram_vertexEquiv (contract G S₁) (V.image (contractProj G S₁)) hW).symm)
  let eEquiv := (inducedSubdiagram_edgeEquiv G V hV).trans
    (bE.trans (inducedSubdiagram_edgeEquiv (contract G S₁) (V.image (contractProj G S₁)) hW).symm)
  symm
  refine ConcreteDiagram.toFeynmanDiagram_eq_iff.mpr ⟨DiagramIso.mkFin vEquiv eEquiv fun e x y ↦ ?_⟩
  rw [inducedSubdiagram_isLink_iff, inducedSubdiagram_isLink_iff]
  dsimp only [vEquiv, eEquiv, bV, bE]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk]
  rw [contract_isLink_iff]
  simp only [Equiv.apply_symm_apply]
  refine ⟨fun h ↦ ⟨_, _, h, rfl, rfl⟩, fun ⟨u, v, huv, hu, hv⟩ ↦ ?_⟩
  have h1 := (inducedSubdiagram_vertexEquiv G V hV x).2
  have h2 := (inducedSubdiagram_vertexEquiv G V hV y).2
  have huV : u ∈ V := (mem_image_contractProj_iff_of_saturated hsat u).mp
    (hu.symm ▸ Finset.mem_image_of_mem (contractProj G S₁) h1)
  have hvV : v ∈ V := (mem_image_contractProj_iff_of_saturated hsat v).mp
    (hv.symm ▸ Finset.mem_image_of_mem (contractProj G S₁) h2)
  rwa [hinj huV h1 hu, hinj hvV h2 hv] at huv

private theorem contractProj_lift_iff_of_split {G : ConcreteDiagram}
    (S₁ : AdmissibleSubforest G) {V : Finset (Fin G.nv)} (hV : IsConnectedVertexBlock G V)
    (hsat : IsSaturatedSubset S₁ V) (T : AdmissibleSubforest (inducedSubdiagram G V hV))
    (hT_blocks : ∀ B : Finset (Fin G.nv), B ⊆ V →
      (B ∈ S₁.blocks ↔ ∃ U ∈ T.blocks, liftBlockSubset G V hV U = B))
    (x y : Fin (inducedSubdiagram G V hV).nv) :
    contractProj G S₁ (inducedSubdiagram_vertexEquiv G V hV x).1 =
        contractProj G S₁ (inducedSubdiagram_vertexEquiv G V hV y).1 ↔
      contractProj (inducedSubdiagram G V hV) T x =
        contractProj (inducedSubdiagram G V hV) T y := by
  rw [contractProj_eq_iff, contractProj_eq_iff, (liftBlockSubset_inj G V hV).eq_iff]
  refine or_congr_right ⟨fun ⟨B, hB, hxB, hyB⟩ ↦ ?_, fun ⟨U, hU, hxU, hyU⟩ ↦ ?_⟩
  · have hBV : B ⊆ V := hsat B hB ⟨(inducedSubdiagram_vertexEquiv G V hV x).1, hxB,
      (inducedSubdiagram_vertexEquiv G V hV x).2⟩
    obtain ⟨U, hU, rfl⟩ := (hT_blocks B hBV).mp hB
    exact ⟨U, hU, (mem_liftBlockSubset_iff G V hV U x).mp hxB,
      (mem_liftBlockSubset_iff G V hV U y).mp hyB⟩
  · have hUV : liftBlockSubset G V hV U ⊆ V := liftBlockSubset_subset G V hV U
    exact ⟨liftBlockSubset G V hV U, (hT_blocks _ hUV).mpr ⟨U, hU, rfl⟩,
      (mem_liftBlockSubset_iff G V hV U x).mpr hxU,
      (mem_liftBlockSubset_iff G V hV U y).mpr hyU⟩

/-- If `V` is `S₁`-saturated and the blocks of `S₁` inside `V` are the lifts of an admissible
subforest `T` of `inducedSubdiagram G V hV`, then `V.image (contractProj G S₁)` is a connected
vertex block in `contract G S₁`. -/
theorem isConnectedVertexBlock_image_of_split {G : ConcreteDiagram}
    (S₁ : AdmissibleSubforest G) {V : Finset (Fin G.nv)} (hV : IsConnectedVertexBlock G V)
    (hsat : IsSaturatedSubset S₁ V) (T : AdmissibleSubforest (inducedSubdiagram G V hV))
    (hT_blocks : ∀ B : Finset (Fin G.nv), B ⊆ V →
      (B ∈ S₁.blocks ↔ ∃ U ∈ T.blocks, liftBlockSubset G V hV U = B)) :
    IsConnectedVertexBlock (contract G S₁) (V.image (contractProj G S₁)) := by
  rw [isConnectedVertexBlock_iff]
  refine ⟨?_, connected_image_contractProj S₁ hV⟩
  have hker := contractProj_lift_iff_of_split S₁ hV hsat T hT_blocks
  have hsurj_W : ∀ a : V.image (contractProj G S₁),
      ∃ x : Fin (inducedSubdiagram G V hV).nv,
        contractProj G S₁ (inducedSubdiagram_vertexEquiv G V hV x).1 = a.1 := by
    intro a
    obtain ⟨v, hvV, hva⟩ := Finset.mem_image.mp a.2
    exact ⟨(inducedSubdiagram_vertexEquiv G V hV).symm ⟨v, hvV⟩, by simpa using hva⟩
  let f : V.image (contractProj G S₁) → Fin (contract (inducedSubdiagram G V hV) T).nv :=
    fun a ↦ contractProj (inducedSubdiagram G V hV) T (hsurj_W a).choose
  have hf_surj : Function.Surjective f := by
    intro c
    obtain ⟨x, rfl⟩ := contractProj_surjective (inducedSubdiagram G V hV) T c
    let a : V.image (contractProj G S₁) :=
      ⟨contractProj G S₁ (inducedSubdiagram_vertexEquiv G V hV x).1,
        Finset.mem_image_of_mem (contractProj G S₁) (inducedSubdiagram_vertexEquiv G V hV x).2⟩
    exact ⟨a, (hker _ _).mp (hsurj_W a).choose_spec⟩
  have hcard := Fintype.card_le_of_surjective f hf_surj
  rw [Fintype.card_fin, Fintype.card_coe] at hcard
  exact le_trans (contract (inducedSubdiagram G V hV) T).two_le_nv hcard

/-- If `V` is `S₁`-saturated and the blocks of `S₁` inside `V` are the lifts of an admissible
subforest `T` of `inducedSubdiagram G V hV`, then the subdiagram induced by
`V.image (contractProj G S₁)` in `contract G S₁` is isomorphic to
`contract (inducedSubdiagram G V hV) T`. -/
theorem inducedSubdiagram_image_eq_of_split {G : ConcreteDiagram}
    (S₁ : AdmissibleSubforest G) {V : Finset (Fin G.nv)} (hV : IsConnectedVertexBlock G V)
    (hsat : IsSaturatedSubset S₁ V) (T : AdmissibleSubforest (inducedSubdiagram G V hV))
    (hT_blocks : ∀ B : Finset (Fin G.nv), B ⊆ V →
      (B ∈ S₁.blocks ↔ ∃ U ∈ T.blocks, liftBlockSubset G V hV U = B)) :
    (inducedSubdiagram (contract G S₁) (V.image (contractProj G S₁))
        (isConnectedVertexBlock_image_of_split S₁ hV hsat T hT_blocks)).toFeynmanDiagram =
      (contract (inducedSubdiagram G V hV) T).toFeynmanDiagram := by
  have hW := isConnectedVertexBlock_image_of_split S₁ hV hsat T hT_blocks
  have hker := contractProj_lift_iff_of_split S₁ hV hsat T hT_blocks
  let q : Fin (inducedSubdiagram G V hV).nv →
      Fin (inducedSubdiagram (contract G S₁) (V.image (contractProj G S₁)) hW).nv :=
    fun x ↦ (inducedSubdiagram_vertexEquiv (contract G S₁) (V.image (contractProj G S₁)) hW).symm
      ⟨contractProj G S₁ (inducedSubdiagram_vertexEquiv G V hV x).1,
        Finset.mem_image_of_mem (contractProj G S₁) (inducedSubdiagram_vertexEquiv G V hV x).2⟩
  have hq_surj : Function.Surjective q := by
    intro a
    obtain ⟨v, hvV, hv_eq⟩ := Finset.mem_image.mp
      (inducedSubdiagram_vertexEquiv (contract G S₁) (V.image (contractProj G S₁)) hW a).2
    refine ⟨(inducedSubdiagram_vertexEquiv G V hV).symm ⟨v, hvV⟩, ?_⟩
    apply (inducedSubdiagram_vertexEquiv (contract G S₁)
      (V.image (contractProj G S₁)) hW).injective
    apply Subtype.ext
    simpa [q] using hv_eq
  have hq_ker : ∀ x y : Fin (inducedSubdiagram G V hV).nv,
      q x = q y ↔
        contractProj (inducedSubdiagram G V hV) T x =
          contractProj (inducedSubdiagram G V hV) T y := by
    intro x y
    rw [← hker x y]
    exact ⟨fun h ↦ congrArg Subtype.val
      ((inducedSubdiagram_vertexEquiv (contract G S₁)
        (V.image (contractProj G S₁)) hW).symm.injective h),
      fun h ↦ congrArg
        (inducedSubdiagram_vertexEquiv (contract G S₁) (V.image (contractProj G S₁)) hW).symm
        (Subtype.ext h)⟩
  have he_iff : ∀ e : Fin (inducedSubdiagram G V hV).ne,
      e ∈ contractEdges (inducedSubdiagram G V hV) T ↔
        (inducedSubdiagram_edgeEquiv G V hV e).1 ∈ contractEdges G S₁ := by
    intro e
    obtain ⟨x, y, hne, hxy⟩ := (inducedSubdiagram G V hV).exists_isLink e
    have hxyG : G.graph.IsLink (inducedSubdiagram_edgeEquiv G V hV e).1
        (inducedSubdiagram_vertexEquiv G V hV x).1
        (inducedSubdiagram_vertexEquiv G V hV y).1 :=
      (inducedSubdiagram_isLink_iff G V hV e x y).mp hxy
    have h1 : e ∈ contractEdges (inducedSubdiagram G V hV) T ↔
        contractProj (inducedSubdiagram G V hV) T x ≠
          contractProj (inducedSubdiagram G V hV) T y := by
      rw [mem_contractEdges_of_isLink hxy, ne_eq, contractProj_eq_iff]; simp [hne]
    have h2 : (inducedSubdiagram_edgeEquiv G V hV e).1 ∈ contractEdges G S₁ ↔
        contractProj G S₁ (inducedSubdiagram_vertexEquiv G V hV x).1 ≠
          contractProj G S₁ (inducedSubdiagram_vertexEquiv G V hV y).1 := by
      rw [mem_contractEdges_of_isLink hxyG, ne_eq, contractProj_eq_iff]
      simp [G.ne_of_isLink hxyG]
    rw [h1, h2, not_iff_not, hker]
  have heW_iff : ∀ e₁ : Fin (contract G S₁).ne,
      e₁ ∈ inducedEdges (contract G S₁) (V.image (contractProj G S₁)) ↔
        (contract_edgeEquiv G S₁ e₁).1 ∈ inducedEdges G V := by
    intro e₁
    obtain ⟨u, v, _, huv⟩ := G.exists_isLink (contract_edgeEquiv G S₁ e₁).1
    have hl₁ : (contract G S₁).graph.IsLink e₁
        (contractProj G S₁ u) (contractProj G S₁ v) := by
      rw [contract_isLink_iff]; exact ⟨u, v, huv, rfl, rfl⟩
    rw [mem_inducedEdges_of_isLink hl₁, mem_inducedEdges_of_isLink huv,
      mem_image_contractProj_iff_of_saturated hsat, mem_image_contractProj_iff_of_saturated hsat]
  let bE : contractEdges (inducedSubdiagram G V hV) T ≃
      inducedEdges (contract G S₁) (V.image (contractProj G S₁)) :=
    { toFun := fun e ↦
        let eG : contractEdges G S₁ := ⟨(inducedSubdiagram_edgeEquiv G V hV e.1).1,
          (he_iff e.1).mp e.2⟩
        ⟨(contract_edgeEquiv G S₁).symm eG,
          (heW_iff _).mpr (by simp [eG, (inducedSubdiagram_edgeEquiv G V hV e.1).2])⟩
      invFun := fun e₁ ↦
        let eG := contract_edgeEquiv G S₁ e₁.1
        let eH := (inducedSubdiagram_edgeEquiv G V hV).symm ⟨eG.1, (heW_iff e₁.1).mp e₁.2⟩
        ⟨eH, (he_iff eH).mpr (by simp [eH, eG.2])⟩
      left_inv := fun e ↦ Subtype.ext (by simp)
      right_inv := fun e₁ ↦ Subtype.ext (by simp) }
  symm
  refine contract_toFeynmanDiagram_eq_of_quotient q hq_surj hq_ker
    (bE.trans (inducedSubdiagram_edgeEquiv (contract G S₁)
      (V.image (contractProj G S₁)) hW).symm) ?_
  intro e a b
  rw [Equiv.trans_apply, inducedSubdiagram_isLink_iff]
  dsimp only [bE]
  simp only [Equiv.apply_symm_apply, Equiv.coe_fn_mk]
  rw [contract_isLink_iff]
  simp only [Equiv.apply_symm_apply]
  refine ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ ?_, fun ⟨x, y, hxy, hx, hy⟩ ↦ ?_⟩
  · have huV : u ∈ V := (mem_image_contractProj_iff_of_saturated hsat u).mp
      (hu.symm ▸ (inducedSubdiagram_vertexEquiv (contract G S₁)
        (V.image (contractProj G S₁)) hW a).2)
    have hvV : v ∈ V := (mem_image_contractProj_iff_of_saturated hsat v).mp
      (hv.symm ▸ (inducedSubdiagram_vertexEquiv (contract G S₁)
        (V.image (contractProj G S₁)) hW b).2)
    refine ⟨(inducedSubdiagram_vertexEquiv G V hV).symm ⟨u, huV⟩,
      (inducedSubdiagram_vertexEquiv G V hV).symm ⟨v, hvV⟩, ?_, ?_, ?_⟩
    · rw [inducedSubdiagram_isLink_iff]; simpa using huv
    · apply (inducedSubdiagram_vertexEquiv (contract G S₁)
        (V.image (contractProj G S₁)) hW).injective
      apply Subtype.ext; simpa [q] using hu
    · apply (inducedSubdiagram_vertexEquiv (contract G S₁)
        (V.image (contractProj G S₁)) hW).injective
      apply Subtype.ext; simpa [q] using hv
  · refine ⟨(inducedSubdiagram_vertexEquiv G V hV x).1,
      (inducedSubdiagram_vertexEquiv G V hV y).1,
      (inducedSubdiagram_isLink_iff G V hV e.1 x y).mp hxy, ?_, ?_⟩
    · have hx' := congrArg Subtype.val (congrArg
        (inducedSubdiagram_vertexEquiv (contract G S₁) (V.image (contractProj G S₁)) hW) hx)
      simpa [q] using hx'
    · have hy' := congrArg Subtype.val (congrArg
        (inducedSubdiagram_vertexEquiv (contract G S₁) (V.image (contractProj G S₁)) hW) hy)
      simpa [q] using hy'

end

end Papers.arxiv_2501_08151

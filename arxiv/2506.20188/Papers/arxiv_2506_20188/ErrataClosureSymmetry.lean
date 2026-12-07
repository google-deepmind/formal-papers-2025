module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20188.ErrataClosureSetup

/-!
# Standing Section 2 Symmetry Assumptions for the Closure-Equivalence Counterexample

This module proves under standard Lean axioms that both quadratic Ciarlet elements
`closureEquivElemA` and `closureEquivElemB` satisfy all standing Section 2 symmetry assumptions
under `FiniteElement.idPushforward`: geometric entity-type equivalence
(`SatisfiesGeometricEntityEquivalence`), algebraic entity-type equivalence
(`SatisfiesEntityEquivalence`), and orientation invariance (`SatisfiesOrientationInvariance`).

## Main declarations

* `Papers.arxiv_2506_20188.satisfiesGeometricEntityEquivalence_closureEquivElemA`,
  `Papers.arxiv_2506_20188.satisfiesEntityEquivalence_closureEquivElemA`,
  `Papers.arxiv_2506_20188.satisfiesGeometricEntityEquivalence_closureEquivElemB`,
  `Papers.arxiv_2506_20188.satisfiesEntityEquivalence_closureEquivElemB`.
* `Papers.arxiv_2506_20188.satisfiesOrientationInvariance_closureEquivElemA`,
  `Papers.arxiv_2506_20188.satisfiesOrientationInvariance_closureEquivElemB`.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`):
  * , , : verification that
    both `closureEquivElemA` and `closureEquivElemB` satisfy the paper's standing assumptions.

## Formalization Notes

See `ErrataClosureCounterexample.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement
open scoped Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### Standing Section 2 Symmetry Assumptions for `closureEquivElemA` and `closureEquivElemB` -/

section ClosureEquivalenceSymmetry

private lemma image_symm_of_image_eq {A B : Set (Fin 2 → ℝ)} {g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)}
    (h : g '' A = B) : g.symm '' B = A := by rw [← h, ← Set.image_comp]; simp

private lemma image_triangleRot_entities :
    triangleRot '' triangleCell.entitySet .v0 = triangleCell.entitySet .v1 ∧
    triangleRot '' triangleCell.entitySet .v1 = triangleCell.entitySet .v2 ∧
    triangleRot '' triangleCell.entitySet .v2 = triangleCell.entitySet .v0 ∧
    triangleRot '' triangleCell.entitySet .e0 = triangleCell.entitySet .e1 ∧
    triangleRot '' triangleCell.entitySet .e1 = triangleCell.entitySet .e2 ∧
    triangleRot '' triangleCell.entitySet .e2 = triangleCell.entitySet .e0 := by
  have hv (e₁ e₂ : TriangleEntity) (p q : Fin 2 → ℝ) (hp : triangleCell.entitySet e₁ = {p})
      (hq : triangleCell.entitySet e₂ = {q}) (hpq : triangleRot p = q) :
      triangleRot '' triangleCell.entitySet e₁ = triangleCell.entitySet e₂ := by
    rw [hp, hq, Set.image_singleton, hpq]
  have hs0 : triangleCell.entitySet .v0 = {![0, 0]} := by
    ext x; rw [mem_tri_v0, Set.mem_singleton_iff]
    exact ⟨fun ⟨h0, h1⟩ ↦ by rw [eq_fin2_pair x, h0, h1], fun h ↦ by rw [h]; simp⟩
  have hs1 : triangleCell.entitySet .v1 = {![1, 0]} := by
    ext x; rw [mem_tri_v1, Set.mem_singleton_iff]
    exact ⟨fun ⟨h0, h1⟩ ↦ by rw [eq_fin2_pair x, h0, h1], fun h ↦ by rw [h]; simp⟩
  have hs2 : triangleCell.entitySet .v2 = {![0, 1]} := by
    ext x; rw [mem_tri_v2, Set.mem_singleton_iff]
    exact ⟨fun ⟨h0, h1⟩ ↦ by rw [eq_fin2_pair x, h0, h1], fun h ↦ by rw [h]; simp⟩
  refine ⟨hv .v0 .v1 _ _ hs0 hs1 (by ext k; fin_cases k <;> norm_num),
    hv .v1 .v2 _ _ hs1 hs2 (by ext k; fin_cases k <;> norm_num),
    hv .v2 .v0 _ _ hs2 hs0 (by ext k; fin_cases k <;> norm_num), ?_, ?_, ?_⟩
  · ext y; simp only [Set.mem_image, mem_tri_e0, mem_tri_e1]
    refine ⟨fun ⟨x, ⟨hx0, _, _⟩, hxy⟩ ↦ ?_, fun ⟨hy0, hy1, _⟩ ↦
      ⟨![y 1, 1 - y 1], ⟨by simp [hy1], by simp; linarith, by simp⟩,
        by rw [eq_fin2_pair y]; ext k; fin_cases k <;> simp [hy0]⟩⟩
    rw [← hxy]; simp only [triangleRot_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linarith, hx0, by linarith⟩
  · ext y; simp only [Set.mem_image, mem_tri_e1, mem_tri_e2]
    refine ⟨fun ⟨x, ⟨hx0, _, _⟩, hxy⟩ ↦ ?_, fun ⟨hy0, _, hy1⟩ ↦
      ⟨![0, 1 - y 0], ⟨rfl, by simp; linarith, by simp; linarith⟩,
        by rw [eq_fin2_pair y]; ext k; fin_cases k <;> simp [hy1]⟩⟩
    rw [← hxy]; simp only [triangleRot_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linarith, by linarith, hx0⟩
  · ext y; simp only [Set.mem_image, mem_tri_e2, mem_tri_e0]
    refine ⟨fun ⟨x, ⟨hx0, _, _⟩, hxy⟩ ↦ ?_, fun ⟨_, hy1, _⟩ ↦
      ⟨![y 1, 0], ⟨by simp [hy1], by simp; linarith, rfl⟩, by
        rw [eq_fin2_pair y]; ext k; fin_cases k
        · simp; linarith
        · simp⟩⟩
    rw [← hxy]; simp only [triangleRot_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linarith, hx0, by linarith⟩

private lemma satisfiesGeometricEntityEquivalence_of_rot
    {σ : Fin 6 → (((Fin 2 → ℝ) → ℝ) →ₗ[ℝ] ℝ)}
    (huni : (trianglePolySpace 2).IsUnisolvent σ)
    (hloc : ∀ i (p q : trianglePolySpace 2),
      Set.EqOn p.1 q.1 (triangleCell.entitySet (closureEquivEntityOf i)) → σ i p.1 = σ i q.1)
    {φ : Fin 6 → (Fin 2 → ℝ) → ℝ} (hmem : ∀ j, φ j ∈ trianglePolySpace 2)
    (hpair : IsNodalDualPair φ σ)
    (hrot01 : idPushforward (R := ℝ) triangleRot.toEquiv (φ 0) = φ 1)
    (hrot12 : idPushforward (R := ℝ) triangleRot.toEquiv (φ 1) = φ 2)
    (hrot20 : idPushforward (R := ℝ) triangleRot.toEquiv (φ 2) = φ 0) :
    SatisfiesGeometricEntityEquivalence
      ⟨triangleCell, trianglePolySpace 2,
        CiarletDualBasis.ofIsUnisolvent (cell := triangleCell) huni closureEquivEntityOf hloc⟩
      (fun g ↦ FiniteElement.idPushforward (R := ℝ) g.toEquiv) triangleSameEntityType := by
  let L : CiarletDualBasis triangleCell (trianglePolySpace 2) :=
    CiarletDualBasis.ofIsUnisolvent (cell := triangleCell) huni closureEquivEntityOf hloc
  have hdim : L.dim = 6 := rfl
  let k0 : Fin L.dim := Fin.cast hdim.symm 0
  let k1 : Fin L.dim := Fin.cast hdim.symm 1
  let k2 : Fin L.dim := Fin.cast hdim.symm 2
  have hbas (j : Fin 6) : (L.basisFun (Fin.cast hdim.symm j)).1 = φ j :=
    congrArg Subtype.val (basisFun_of_pair huni hloc hmem hpair j)
  rcases entityDofs_of_six L hdim (fun _ ↦ rfl) with
    ⟨⟨hdv0, hdv1, hdv2⟩, ⟨hde0, hde1, hde2⟩, _⟩
  rcases image_triangleRot_entities with ⟨hv01, hv12, hv20, he01, he12, he20⟩
  have hpush01 :
      idPushforward (R := ℝ) triangleRot.toEquiv (L.basisFun k0).1 = (L.basisFun k1).1 := by
    rw [hbas 0, hbas 1, hrot01]
  have hpush12 :
      idPushforward (R := ℝ) triangleRot.toEquiv (L.basisFun k1).1 = (L.basisFun k2).1 := by
    rw [hbas 1, hbas 2, hrot12]
  have hpush20 :
      idPushforward (R := ℝ) triangleRot.toEquiv (L.basisFun k2).1 = (L.basisFun k0).1 := by
    rw [hbas 2, hbas 0, hrot20]
  have hsym01 : idPushforward (R := ℝ) triangleRot.symm.toEquiv (L.basisFun k1).1 =
      (L.basisFun k0).1 := by
    rw [← hpush01]
    exact LinearMap.congr_fun (idPushforward_symm_comp (R := ℝ) triangleRot.toEquiv) _
  have hsym12 : idPushforward (R := ℝ) triangleRot.symm.toEquiv (L.basisFun k2).1 =
      (L.basisFun k1).1 := by
    rw [← hpush12]
    exact LinearMap.congr_fun (idPushforward_symm_comp (R := ℝ) triangleRot.toEquiv) _
  have hsym20 : idPushforward (R := ℝ) triangleRot.symm.toEquiv (L.basisFun k0).1 =
      (L.basisFun k2).1 := by
    rw [← hpush20]
    exact LinearMap.congr_fun (idPushforward_symm_comp (R := ℝ) triangleRot.toEquiv) _
  change SatisfiesGeometricEntityEquivalence ⟨triangleCell, trianglePolySpace 2, L⟩
    (fun g ↦ FiniteElement.idPushforward (R := ℝ) g.toEquiv) triangleSameEntityType
  have hrefl (e : TriangleEntity) :
      ∃ (eqv : L.entityDofIndices e ≃ L.entityDofIndices e)
        (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
        (M : Matrix (L.entityDofIndices e) (L.entityDofIndices e) ℝ)
        (hmem' : ∀ j : L.entityDofIndices e,
          idPushforward (R := ℝ) g.toEquiv
            (∑ m : L.entityDofIndices e, M j m • (L.basisFun m.1).1) ∈ trianglePolySpace 2),
        g '' triangleCell.entitySet e = triangleCell.entitySet e ∧
          (∀ j : L.entityDofIndices e,
            Set.EqOn
              (idPushforward (R := ℝ) g.toEquiv
                (∑ m : L.entityDofIndices e, M j m • (L.basisFun m.1).1))
              (L.basisFun (eqv j).1).1 (triangleCell.entitySet e)) ∧
          ∀ i j : L.entityDofIndices e, L.dofs (eqv i).1
            ⟨idPushforward (R := ℝ) g.toEquiv
              (∑ m : L.entityDofIndices e, M j m • (L.basisFun m.1).1), hmem' j⟩ =
              if i = j then 1 else 0 := by
    have hsum (j : L.entityDofIndices e) :
        idPushforward (R := ℝ) (AffineEquiv.refl ℝ (Fin 2 → ℝ)).toEquiv
          (∑ m : L.entityDofIndices e, (1 : Matrix _ _ ℝ) j m • (L.basisFun m.1).1) =
          (L.basisFun j.1).1 := by simp [Matrix.one_apply]
    refine ⟨Equiv.refl _, AffineEquiv.refl ℝ (Fin 2 → ℝ), 1,
      fun j ↦ by rw [hsum j]; exact (L.basisFun j.1).2, by simp,
      fun j x _ ↦ by rw [hsum j]; rfl, fun i j ↦ ?_⟩
    have hval : (⟨idPushforward (R := ℝ) (AffineEquiv.refl ℝ (Fin 2 → ℝ)).toEquiv
        (∑ m : L.entityDofIndices e, (1 : Matrix _ _ ℝ) j m • (L.basisFun m.1).1),
        by rw [hsum j]; exact (L.basisFun j.1).2⟩ : trianglePolySpace 2) =
        L.basisFun j.1 := Subtype.ext (hsum j)
    rw [hval, Equiv.refl_apply, L.dofs_basisFun]
    by_cases hij : i = j <;> simp [hij]
  have hvert {e₁ e₂ : TriangleEntity} (he₁ : L.entityDofIndices e₁ = ∅)
      (he₂ : L.entityDofIndices e₂ = ∅) (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
      (hg : g '' triangleCell.entitySet e₁ = triangleCell.entitySet e₂) :
      ∃ (eqv : L.entityDofIndices e₁ ≃ L.entityDofIndices e₂)
        (g' : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
        (M : Matrix (L.entityDofIndices e₁) (L.entityDofIndices e₁) ℝ)
        (hmem' : ∀ j : L.entityDofIndices e₁,
          idPushforward (R := ℝ) g'.toEquiv
            (∑ m : L.entityDofIndices e₁, M j m • (L.basisFun m.1).1) ∈ trianglePolySpace 2),
        g' '' triangleCell.entitySet e₁ = triangleCell.entitySet e₂ ∧
          (∀ j : L.entityDofIndices e₁,
            Set.EqOn
              (idPushforward (R := ℝ) g'.toEquiv
                (∑ m : L.entityDofIndices e₁, M j m • (L.basisFun m.1).1))
              (L.basisFun (eqv j).1).1 (triangleCell.entitySet e₂)) ∧
          ∀ i j : L.entityDofIndices e₁, L.dofs (eqv i).1
            ⟨idPushforward (R := ℝ) g'.toEquiv
              (∑ m : L.entityDofIndices e₁, M j m • (L.basisFun m.1).1), hmem' j⟩ =
              if i = j then 1 else 0 :=
    ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_coe, he₁, he₂, Finset.card_empty]), g, 1,
      fun j ↦ False.elim (Finset.notMem_empty j.1 (by rw [← he₁]; exact j.2)), hg,
      fun j ↦ False.elim (Finset.notMem_empty j.1 (by rw [← he₁]; exact j.2)),
      fun i ↦ False.elim (Finset.notMem_empty i.1 (by rw [← he₁]; exact i.2))⟩
  have hedge {e₁ e₂ : TriangleEntity} {m₁ m₂ : Fin L.dim}
      (he₁ : L.entityDofIndices e₁ = {m₁}) (he₂ : L.entityDofIndices e₂ = {m₂})
      (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
      (hg : g '' triangleCell.entitySet e₁ = triangleCell.entitySet e₂)
      (hpush : idPushforward (R := ℝ) g.toEquiv (L.basisFun m₁).1 = (L.basisFun m₂).1) :
      ∃ (eqv : L.entityDofIndices e₁ ≃ L.entityDofIndices e₂)
        (g' : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
        (M : Matrix (L.entityDofIndices e₁) (L.entityDofIndices e₁) ℝ)
        (hmem' : ∀ j : L.entityDofIndices e₁,
          idPushforward (R := ℝ) g'.toEquiv
            (∑ m : L.entityDofIndices e₁, M j m • (L.basisFun m.1).1) ∈ trianglePolySpace 2),
        g' '' triangleCell.entitySet e₁ = triangleCell.entitySet e₂ ∧
          (∀ j : L.entityDofIndices e₁,
            Set.EqOn
              (idPushforward (R := ℝ) g'.toEquiv
                (∑ m : L.entityDofIndices e₁, M j m • (L.basisFun m.1).1))
              (L.basisFun (eqv j).1).1 (triangleCell.entitySet e₂)) ∧
          ∀ i j : L.entityDofIndices e₁, L.dofs (eqv i).1
            ⟨idPushforward (R := ℝ) g'.toEquiv
              (∑ m : L.entityDofIndices e₁, M j m • (L.basisFun m.1).1), hmem' j⟩ =
              if i = j then 1 else 0 := by
    have hsum_eq (j : L.entityDofIndices e₁) :
        idPushforward (R := ℝ) g.toEquiv (∑ m : L.entityDofIndices e₁,
          (1 : Matrix _ _ ℝ) j m • (L.basisFun m.1).1) = (L.basisFun m₂).1 := by
      have hj : j.1 = m₁ := Finset.mem_singleton.mp (by rw [← he₁]; exact j.2)
      rw [show ∑ m : L.entityDofIndices e₁, (1 : Matrix _ _ ℝ) j m • (L.basisFun m.1).1 =
        (L.basisFun m₁).1 by simp [Matrix.one_apply, hj], hpush]
    let eqv : L.entityDofIndices e₁ ≃ L.entityDofIndices e₂ :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe, he₁, he₂, Finset.card_singleton])
    have heqv_eq (x : L.entityDofIndices e₁) : (eqv x).1 = m₂ :=
      Finset.mem_singleton.mp (by rw [← he₂]; exact (eqv x).2)
    refine ⟨eqv, g, 1, fun j ↦ by rw [hsum_eq j]; exact (L.basisFun m₂).2, hg,
      fun j x _ ↦ by rw [hsum_eq j, heqv_eq j], fun i j ↦ ?_⟩
    have hij : i = j := Subtype.ext <|
      (Finset.mem_singleton.mp (by rw [← he₁]; exact i.2)).trans
        (Finset.mem_singleton.mp (by rw [← he₁]; exact j.2)).symm
    have hval : (⟨idPushforward (R := ℝ) g.toEquiv (∑ m : L.entityDofIndices e₁,
        (1 : Matrix _ _ ℝ) j m • (L.basisFun m.1).1),
        by rw [hsum_eq j]; exact (L.basisFun m₂).2⟩ : trianglePolySpace 2) =
        L.basisFun m₂ := Subtype.ext (hsum_eq j)
    rw [hval, heqv_eq i]; simp [hij]
  intro e₁ e₂ hsame
  by_cases heq : e₁ = e₂
  · subst heq; exact hrefl e₁
  · cases e₁ <;> cases e₂ <;> first
    | exact False.elim (heq rfl)
    | exact False.elim (by revert hsame; decide)
    | exact hvert hdv0 hdv1 triangleRot hv01
    | exact hvert hdv0 hdv2 triangleRot.symm (image_symm_of_image_eq hv20)
    | exact hvert hdv1 hdv0 triangleRot.symm (image_symm_of_image_eq hv01)
    | exact hvert hdv1 hdv2 triangleRot hv12
    | exact hvert hdv2 hdv0 triangleRot hv20
    | exact hvert hdv2 hdv1 triangleRot.symm (image_symm_of_image_eq hv12)
    | exact hedge hde0 hde1 triangleRot he01 hpush01
    | exact hedge hde0 hde2 triangleRot.symm (image_symm_of_image_eq he20) hsym20
    | exact hedge hde1 hde0 triangleRot.symm (image_symm_of_image_eq he01) hsym01
    | exact hedge hde1 hde2 triangleRot he12 hpush12
    | exact hedge hde2 hde0 triangleRot he20 hpush20
    | exact hedge hde2 hde1 triangleRot.symm (image_symm_of_image_eq he12) hsym12

/-- `closureEquivElemA` satisfies geometric entity-type equivalence under `idPushforward`. -/
theorem satisfiesGeometricEntityEquivalence_closureEquivElemA :
    SatisfiesGeometricEntityEquivalence closureEquivElemA
      (fun g ↦ FiniteElement.idPushforward (R := ℝ) g.toEquiv) triangleSameEntityType := by
  refine satisfiesGeometricEntityEquivalence_of_rot isUnisolvent_closureEquivDofA _
    closureEquivShapeA_mem isNodalDualPair_closureEquivA ?_ ?_ ?_
  · ext x; simp [idPushforward_apply, triangleRot_symm_apply, closureEquivShapeA_def]; ring
  · ext x; simp [idPushforward_apply, triangleRot_symm_apply, closureEquivShapeA_def]; ring
  · ext x; simp [idPushforward_apply, triangleRot_symm_apply, closureEquivShapeA_def]

/-- `closureEquivElemA` satisfies entity-type equivalence across same-dimension sub-entities. -/
theorem satisfiesEntityEquivalence_closureEquivElemA :
    SatisfiesEntityEquivalence closureEquivElemA
      (fun g ↦ FiniteElement.idPushforward (R := ℝ) g.toEquiv) triangleSameEntityType :=
  satisfiesGeometricEntityEquivalence_closureEquivElemA.to_satisfiesEntityEquivalence

/-- `closureEquivElemB` satisfies geometric entity-type equivalence under `idPushforward`. -/
theorem satisfiesGeometricEntityEquivalence_closureEquivElemB :
    SatisfiesGeometricEntityEquivalence closureEquivElemB
      (fun g ↦ FiniteElement.idPushforward (R := ℝ) g.toEquiv) triangleSameEntityType := by
  refine satisfiesGeometricEntityEquivalence_of_rot isUnisolvent_closureEquivDofB _
    closureEquivShapeB_mem isNodalDualPair_closureEquivB ?_ ?_ ?_
  · ext x
    simp [idPushforward_apply, triangleRot_symm_apply, closureEquivShapeB_def,
      closureEquivShapeA_def]; ring
  · ext x
    simp [idPushforward_apply, triangleRot_symm_apply, closureEquivShapeB_def,
      closureEquivShapeA_def]; ring
  · ext x
    simp [idPushforward_apply, triangleRot_symm_apply, closureEquivShapeB_def,
      closureEquivShapeA_def]; ring

/-- `closureEquivElemB` satisfies entity-type equivalence across same-dimension sub-entities. -/
theorem satisfiesEntityEquivalence_closureEquivElemB :
    SatisfiesEntityEquivalence closureEquivElemB
      (fun g ↦ FiniteElement.idPushforward (R := ℝ) g.toEquiv) triangleSameEntityType :=
  satisfiesGeometricEntityEquivalence_closureEquivElemB.to_satisfiesEntityEquivalence

private lemma satisfiesOrientationInvariance_of_sym
    {σ : Fin 6 → (((Fin 2 → ℝ) → ℝ) →ₗ[ℝ] ℝ)}
    (huni : (trianglePolySpace 2).IsUnisolvent σ)
    (hloc : ∀ i (p q : trianglePolySpace 2),
      Set.EqOn p.1 q.1 (triangleCell.entitySet (closureEquivEntityOf i)) → σ i p.1 = σ i q.1)
    {φ : Fin 6 → (Fin 2 → ℝ) → ℝ} (hmem : ∀ j, φ j ∈ trianglePolySpace 2)
    (hpair : IsNodalDualPair φ σ)
    (he0 : ∀ t : ℝ, φ 0 ((1 - t) • ![1, 0] + t • ![0, 1]) = φ 0 ((1 - t) • ![0, 1] + t • ![1, 0]))
    (he1 : ∀ t : ℝ, φ 1 ((1 - t) • ![0, 0] + t • ![0, 1]) = φ 1 ((1 - t) • ![0, 1] + t • ![0, 0]))
    (he2 : ∀ t : ℝ, φ 2 ((1 - t) • ![0, 0] + t • ![1, 0]) = φ 2 ((1 - t) • ![1, 0] + t • ![0, 0]))
    (hf0 : ∀ (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)), g '' refTriangle = refTriangle →
      ∀ k ∈ ({3, 4, 5} : Finset (Fin 6)), ∃ m ∈ ({3, 4, 5} : Finset (Fin 6)),
        idPushforward (R := ℝ) g.toEquiv (φ k) = φ m) :
    SatisfiesOrientationInvariance
      ⟨triangleCell, trianglePolySpace 2,
        CiarletDualBasis.ofIsUnisolvent (cell := triangleCell) huni closureEquivEntityOf hloc⟩
      (fun g ↦ FiniteElement.idPushforward (R := ℝ) g.toEquiv) := by
  let L : CiarletDualBasis triangleCell (trianglePolySpace 2) :=
    CiarletDualBasis.ofIsUnisolvent (cell := triangleCell) huni closureEquivEntityOf hloc
  have hdim : L.dim = 6 := rfl
  have hbas (j : Fin L.dim) : (L.basisFun j).1 = φ (Fin.cast hdim j) :=
    congrArg Subtype.val (basisFun_of_pair huni hloc hmem hpair (Fin.cast hdim j))
  rcases entityDofs_of_six L hdim (fun _ ↦ rfl) with
    ⟨⟨hdv0, hdv1, hdv2⟩, ⟨hde0, hde1, hde2⟩, hdf0⟩
  change SatisfiesOrientationInvariance ⟨triangleCell, trianglePolySpace 2, L⟩
    (fun g ↦ FiniteElement.idPushforward (R := ℝ) g.toEquiv)
  have hempty {e : TriangleEntity} (h0 : L.entityDofIndices e = ∅)
      (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) :
      Submodule.span ℝ (Set.range fun j : L.entityDofIndices e ↦
        (triangleCell.entitySet e).domRestrict (idPushforward (R := ℝ) g.toEquiv
          (L.basisFun j.1).1)) =
      Submodule.span ℝ (Set.range fun j : L.entityDofIndices e ↦
        (triangleCell.entitySet e).domRestrict (L.basisFun j.1).1) := by
    congr 1; ext f; constructor <;> rintro ⟨j, _⟩ <;>
      exact False.elim (Finset.notMem_empty j.1 (by rw [← h0]; exact j.2))
  have hedge {e : TriangleEntity} {k : Fin 6} {u w : Fin 2 → ℝ}
      (hI : L.entityDofIndices e = {Fin.cast hdim.symm k})
      (hseg : triangleCell.entitySet e = closedSeg u w)
      (huw : u ≠ w) (hsym : ∀ t : ℝ, φ k ((1 - t) • u + t • w) = φ k ((1 - t) • w + t • u))
      (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
      (hg : g '' triangleCell.entitySet e = triangleCell.entitySet e) :
      Submodule.span ℝ (Set.range fun j : L.entityDofIndices e ↦
        (triangleCell.entitySet e).domRestrict (idPushforward (R := ℝ) g.toEquiv
          (L.basisFun j.1).1)) =
      Submodule.span ℝ (Set.range fun j : L.entityDofIndices e ↦
        (triangleCell.entitySet e).domRestrict (L.basisFun j.1).1) := by
    have hdom := domRestrict_idPushforward_closedSeg_eq huw hsym (hseg ▸ hg)
    congr 1; ext f; constructor <;> rintro ⟨j, rfl⟩ <;> refine ⟨j, ?_⟩ <;>
      (have hj : j.1 = Fin.cast hdim.symm k := Finset.mem_singleton.mp (by rw [← hI]; exact j.2);
       ext ⟨x, hx⟩)
    · simpa [hj, hbas, Fin.cast_cast] using (congrFun hdom ⟨x, hseg ▸ hx⟩).symm
    · simpa [hj, hbas, Fin.cast_cast] using congrFun hdom ⟨x, hseg ▸ hx⟩
  intro e g hg
  cases e
  · exact hempty hdv0 g
  · exact hempty hdv1 g
  · exact hempty hdv2 g
  · exact hedge hde0 triangleEntitySet_e0_eq_closedSeg
      (fun h ↦ by have := congrFun h 0; norm_num at this) he0 g hg
  · exact hedge hde1 triangleEntitySet_e1_eq_closedSeg
      (fun h ↦ by have := congrFun h 1; norm_num at this) he1 g hg
  · exact hedge hde2 triangleEntitySet_e2_eq_closedSeg
      (fun h ↦ by have := congrFun h 0; norm_num at this) he2 g hg
  · have href' : g '' refTriangle = refTriangle := hg
    have hsub (g' : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) (hg' : g' '' refTriangle = refTriangle) :
        Set.range (fun j : L.entityDofIndices (.f0 : TriangleEntity) ↦
          refTriangle.domRestrict (idPushforward (R := ℝ) g'.toEquiv (L.basisFun j.1).1)) ⊆
        Set.range (fun j : L.entityDofIndices (.f0 : TriangleEntity) ↦
          refTriangle.domRestrict (L.basisFun j.1).1) := by
      rintro _ ⟨j, rfl⟩
      have hj' : j.1 ∈ ({Fin.cast hdim.symm 3, Fin.cast hdim.symm 4,
          Fin.cast hdim.symm 5} : Finset (Fin L.dim)) := by rw [← hdf0]; exact j.2
      have hj6 : Fin.cast hdim j.1 ∈ ({3, 4, 5} : Finset (Fin 6)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast] at hj' ⊢
        exact hj'
      obtain ⟨m, hm, hpush⟩ := hf0 g' hg' (Fin.cast hdim j.1) hj6
      have hm' : Fin.cast hdim.symm m ∈ L.entityDofIndices (.f0 : TriangleEntity) := by
        rw [hdf0]
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast] at hm ⊢
        exact hm
      refine ⟨⟨Fin.cast hdim.symm m, hm'⟩, ?_⟩
      dsimp only
      rw [hbas, hbas, show Fin.cast hdim (Fin.cast hdim.symm m) = m from Fin.cast_cast .., hpush]
    refine le_antisymm (Submodule.span_mono (hsub g href')) (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    obtain ⟨k, heq⟩ := hsub g.symm (image_symm_of_image_eq href') ⟨j, rfl⟩
    have hgk : refTriangle.domRestrict (L.basisFun j.1).1 =
        refTriangle.domRestrict (idPushforward (R := ℝ) g.toEquiv (L.basisFun k.1).1) := by
      ext ⟨x, hx⟩
      have hx' : g.symm x ∈ refTriangle := image_symm_of_image_eq href' ▸ ⟨x, hx, rfl⟩
      simpa [idPushforward_apply] using (congrFun heq ⟨g.symm x, hx'⟩).symm
    dsimp only; rw [tri_entitySet_f0]; erw [hgk]; exact Submodule.subset_span ⟨k, rfl⟩

/-- `closureEquivElemA` satisfies orientation invariance under every affine automorphism of every
sub-entity of `triangleCell`. -/
theorem satisfiesOrientationInvariance_closureEquivElemA :
    SatisfiesOrientationInvariance closureEquivElemA
      (fun g ↦ FiniteElement.idPushforward (R := ℝ) g.toEquiv) :=
  satisfiesOrientationInvariance_of_sym isUnisolvent_closureEquivDofA _
    closureEquivShapeA_mem isNodalDualPair_closureEquivA
    (fun t ↦ by simp [closureEquivShapeA_def]; ring)
    (fun t ↦ by simp [closureEquivShapeA_def]; ring)
    (fun t ↦ by simp [closureEquivShapeA_def]; ring)
    (fun _ hg _ hk ↦ by obtain ⟨m, hm, hA, _⟩ := f0_pushforward_perm hg hk; exact ⟨m, hm, hA⟩)

/-- `closureEquivElemB` satisfies orientation invariance under every affine automorphism of every
sub-entity of `triangleCell`. -/
theorem satisfiesOrientationInvariance_closureEquivElemB :
    SatisfiesOrientationInvariance closureEquivElemB
      (fun g ↦ FiniteElement.idPushforward (R := ℝ) g.toEquiv) :=
  satisfiesOrientationInvariance_of_sym isUnisolvent_closureEquivDofB _
    closureEquivShapeB_mem isNodalDualPair_closureEquivB
    (fun t ↦ by simp [closureEquivShapeB_def, closureEquivShapeA_def]; ring)
    (fun t ↦ by simp [closureEquivShapeB_def, closureEquivShapeA_def]; ring)
    (fun t ↦ by simp [closureEquivShapeB_def, closureEquivShapeA_def]; ring)
    (fun _ hg _ hk ↦ by obtain ⟨m, hm, _, hB⟩ := f0_pushforward_perm hg hk; exact ⟨m, hm, hB⟩)

end ClosureEquivalenceSymmetry

end Papers.arxiv_2506_20188

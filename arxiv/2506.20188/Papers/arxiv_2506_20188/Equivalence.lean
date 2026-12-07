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

public import Papers.arxiv_2506_20188.DualAndPiola

import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Equivalent Sets of Functionals, Compatible Elements, and Element Variants

This module formalizes equivalent sets of finite element functionals, entity-type equivalence and
its geometric-pushforward refinement, orientation invariance, compatible finite elements, Ciarlet
element variants, and the closure-DOF-span characterization of element variants from
`arXiv:2506.20188` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_20188.AreEquivalentFunctionalSets`,
  `Papers.arxiv_2506_20188.AreEquivalentFunctionalSets.card_eq`,
  `Papers.arxiv_2506_20188.AreEquivalentFunctionalSets.refl`,
  `Papers.arxiv_2506_20188.AreEquivalentFunctionalSets.exists_kronecker`,
  `Papers.arxiv_2506_20188.AreEquivalentSameEntity`,
  `Papers.arxiv_2506_20188.AreEquivalentSameEntity.card_eq`,
  `Papers.arxiv_2506_20188.AreEquivalentSameEntity.refl`,
  `Papers.arxiv_2506_20188.areEquivalentSameEntity_iff_exists_matrix`,
  `Papers.arxiv_2506_20188.areEquivalentFunctionalSets_of_areEquivalentSameEntity`:
  geometric functional-set equivalence across sub-entities and matrix characterization of
  same-sub-entity equivalence.
* `Papers.arxiv_2506_20188.areEquivalentSameEntity_of_span_eq`: two sets of functionals on the
  same sub-entity with equal dual spans are equivalent via `A⁻ᵀ`.
* `Papers.arxiv_2506_20188.SatisfiesEntityEquivalence`,
  `Papers.arxiv_2506_20188.SatisfiesGeometricEntityEquivalence`,
  `Papers.arxiv_2506_20188.SatisfiesGeometricEntityEquivalence.to_satisfiesEntityEquivalence`,
  `Papers.arxiv_2506_20188.SatisfiesOrientationInvariance`,
  `Papers.arxiv_2506_20188.SatisfiesCellOrientationInvariance`,
  `Papers.arxiv_2506_20188.AreCompatibleElements`,
  `Papers.arxiv_2506_20188.satisfiesEntityEquivalence_iff_compatible_self`: entity-type
  equivalence, geometric pushforward entity equivalence, orientation invariance (and its
  cell-preserving specialization), and geometric compatibility of Ciarlet finite elements.
* `Papers.arxiv_2506_20188.IsVariantDual`, `Papers.arxiv_2506_20188.IsVariant`,
  `Papers.arxiv_2506_20188.IsVariantDual.refl`, `Papers.arxiv_2506_20188.IsVariant.refl`,
  `Papers.arxiv_2506_20188.strictLowerDofSpan_eq_of_closureDofSpan_eq`,
  `Papers.arxiv_2506_20188.card_entityDofIndices_eq_of_closureDofSpan_eq`,
  `Papers.arxiv_2506_20188.isVariantDual_of_closureDofSpan_eq`: Ciarlet element variants and the
  theorem that equal closure DOF spans on every sub-entity imply equal entity DOF counts and
  variant duality.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`):
  * Definition 5 (equivalent sets of functionals, lines 433–442): `AreEquivalentFunctionalSets`,
    `AreEquivalentSameEntity`, `AreEquivalentSameEntity.card_eq`,
    `AreEquivalentSameEntity.refl`, `areEquivalentSameEntity_iff_exists_matrix`
  * Lemma 1 (equal dual spans imply equivalence, lines 446–504):
    `areEquivalentSameEntity_of_span_eq`
  * Assumption 1 (entity-type equivalence, lines 510–512): `SatisfiesEntityEquivalence`,
    `SatisfiesGeometricEntityEquivalence`,
    `SatisfiesGeometricEntityEquivalence.to_satisfiesEntityEquivalence`
  * Assumption 2 (orientation invariance, lines 523–532): `SatisfiesOrientationInvariance`
  * Definition 7 (compatible elements, lines 898–907):
    `AreCompatibleElements`, `satisfiesEntityEquivalence_iff_compatible_self`
  * Definition 15 (variant of an element, lines 1461–1474): `IsVariantDual`, `IsVariant`,
    `IsVariantDual.refl`, `IsVariant.refl`
  * Lemma 9 (repaired via closure DOF spans, lines 1820–1866):
    `strictLowerDofSpan_eq_of_closureDofSpan_eq`,
    `card_entityDofIndices_eq_of_closureDofSpan_eq`, `isVariantDual_of_closureDofSpan_eq`

## Formalization Notes

* In Lemma 9 (lines 1820–1866) of `arXiv:2506.20188`, the hypothesis is
  stated using equivalence of closure functional sets `L|_{cl(E)}` and `L̃|_{cl(E)}`, whereas the
  proof uses equality of their dual spans `span(L|_{cl(E)}) = span(L̃|_{cl(E)})` and deduces
  `span(L|_E) = span(L̃|_E)` from the direct-sum decomposition over `cl(E)`. Here
  `isVariantDual_of_closureDofSpan_eq` proves the repaired statement directly from equality of
  closure DOF spans (which also yields equality of entity DOF counts in
  `card_entityDofIndices_eq_of_closureDofSpan_eq` without assuming it separately).
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement
open scoped Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. Equivalent Sets of Functionals -/

section EquivalentFunctionals

/-- Two sub-entity functional sets on `e₁` (of `E₁`) and `e₂` (of `E₂`) in dimension `d` are
**equivalent** relative to `pushforward` if there exist a DOF index bijection
`eqv : E₁.dual.entityDofIndices e₁ ≃ E₂.dual.entityDofIndices e₂`, an affine automorphism
`g : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)` mapping `E₁.cell.entitySet e₁` onto `E₂.cell.entitySet e₂`,
a change-of-basis matrix
`M : Matrix (E₁.dual.entityDofIndices e₁) (E₁.dual.entityDofIndices e₁) ℝ`, and representatives
`ψ : E₁.dual.entityDofIndices e₁ → E₂.space` coinciding on `E₂.cell.entitySet e₂` with the
pushed-forward combinations `pushforward g (∑ m, M j m • (E₁.dual.basisFun m.1).1)` such that
`E₂.dual.dofs (eqv i).1 (ψ j) = δ_{ij}`. (By `E₂.dual.dof_local`, the DOF pairing is
independent of the representative `ψ j` agreeing on `E₂.cell.entitySet e₂`.) -/
@[expose] def AreEquivalentFunctionalSets {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (E₁ E₂ : CiarletElement d W)
    (pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W))
    (e₁ : E₁.cell.Entity) (e₂ : E₂.cell.Entity) : Prop :=
  ∃ (eqv : E₁.dual.entityDofIndices e₁ ≃ E₂.dual.entityDofIndices e₂)
    (g : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    (M : Matrix (E₁.dual.entityDofIndices e₁) (E₁.dual.entityDofIndices e₁) ℝ)
    (ψ : E₁.dual.entityDofIndices e₁ → E₂.space),
    g '' E₁.cell.entitySet e₁ = E₂.cell.entitySet e₂ ∧
      (∀ j : E₁.dual.entityDofIndices e₁,
        Set.EqOn
          (pushforward g (∑ m : E₁.dual.entityDofIndices e₁,
            M j m • (E₁.dual.basisFun m.1).1))
          (ψ j).1
          (E₂.cell.entitySet e₂)) ∧
      ∀ i j : E₁.dual.entityDofIndices e₁,
        E₂.dual.dofs (eqv i).1 (ψ j) = if i = j then 1 else 0

theorem areEquivalentFunctionalSets_def {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (E₁ E₂ : CiarletElement d W)
    (pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W))
    (e₁ : E₁.cell.Entity) (e₂ : E₂.cell.Entity) :
    AreEquivalentFunctionalSets E₁ E₂ pushforward e₁ e₂ =
      ∃ (eqv : E₁.dual.entityDofIndices e₁ ≃ E₂.dual.entityDofIndices e₂)
        (g : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
        (M : Matrix (E₁.dual.entityDofIndices e₁) (E₁.dual.entityDofIndices e₁) ℝ)
        (ψ : E₁.dual.entityDofIndices e₁ → E₂.space),
        g '' E₁.cell.entitySet e₁ = E₂.cell.entitySet e₂ ∧
          (∀ j : E₁.dual.entityDofIndices e₁,
            Set.EqOn
              (pushforward g (∑ m : E₁.dual.entityDofIndices e₁,
                M j m • (E₁.dual.basisFun m.1).1))
              (ψ j).1
              (E₂.cell.entitySet e₂)) ∧
          ∀ i j : E₁.dual.entityDofIndices e₁,
            E₂.dual.dofs (eqv i).1 (ψ j) = if i = j then 1 else 0 := rfl

/-- Equivalent sub-entity functional sets have the same DOF cardinality. -/
theorem AreEquivalentFunctionalSets.card_eq {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    {E₁ E₂ : CiarletElement d W}
    {pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W)}
    {e₁ : E₁.cell.Entity} {e₂ : E₂.cell.Entity}
    (h : AreEquivalentFunctionalSets E₁ E₂ pushforward e₁ e₂) :
    (E₁.dual.entityDofIndices e₁).card = (E₂.dual.entityDofIndices e₂).card := by
  rcases h with ⟨eqv, _, _, _, _, _, _⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr eqv

/-- Reflexivity of `AreEquivalentFunctionalSets` whenever `pushforward` fixes the identity affine
map. -/
theorem AreEquivalentFunctionalSets.refl {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (E : CiarletElement d W)
    (pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W))
    (hrefl : pushforward (AffineEquiv.refl ℝ (Fin d → ℝ)) = LinearMap.id)
    (e : E.cell.Entity) : AreEquivalentFunctionalSets E E pushforward e e := by
  refine ⟨Equiv.refl _, AffineEquiv.refl ℝ (Fin d → ℝ), 1,
    fun j ↦ E.dual.basisFun j.1, by simp, ?_, ?_⟩
  · intro j x _
    simp only [hrefl, LinearMap.id_apply]
    have hsum : (∑ m : E.dual.entityDofIndices e,
        (1 : Matrix _ _ ℝ) j m • (E.dual.basisFun m.1).1) = (E.dual.basisFun j.1).1 := by
      simp [Matrix.one_apply]
    rw [hsum]
  · intro i j
    simp only [Equiv.refl_apply, E.dual.dofs_basisFun]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [hij, hne]

/-- Equivalence of functional sets directly yields the Kronecker duality witness. -/
theorem AreEquivalentFunctionalSets.exists_kronecker {d : ℕ} {W : Type*}
    [AddCommGroup W] [Module ℝ W] {E₁ E₂ : CiarletElement d W}
    {pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W)}
    {e₁ : E₁.cell.Entity} {e₂ : E₂.cell.Entity}
    (h : AreEquivalentFunctionalSets E₁ E₂ pushforward e₁ e₂) :
    ∃ (eqv : E₁.dual.entityDofIndices e₁ ≃ E₂.dual.entityDofIndices e₂)
      (g : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
      (M : Matrix (E₁.dual.entityDofIndices e₁) (E₁.dual.entityDofIndices e₁) ℝ)
      (ψ : E₁.dual.entityDofIndices e₁ → E₂.space),
      g '' E₁.cell.entitySet e₁ = E₂.cell.entitySet e₂ ∧
        (∀ j, Set.EqOn
          (pushforward g (∑ m : E₁.dual.entityDofIndices e₁,
            M j m • (E₁.dual.basisFun m.1).1))
          (ψ j).1 (E₂.cell.entitySet e₂)) ∧
        (∀ i j, E₂.dual.dofs (eqv i).1 (ψ j) = if i = j then 1 else 0) :=
  h

/-- Two sets of functionals `I₁` of `L₁` and `I₂` of `L₂` on the same Ciarlet space are equivalent
on the same sub-entity if there exist an index bijection `e : I₁ ≃ I₂` and a linear endomorphism
`F` of the span of the `L₁`-basis functions indexed by `I₁` such that
`L₂.dofs (e i) (F φ_j) = δ_{ij}`. -/
@[expose] def AreEquivalentSameEntity {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}
    (L₁ L₂ : CiarletDualBasis cell space)
    (I₁ : Finset (Fin L₁.dim)) (I₂ : Finset (Fin L₂.dim)) : Prop :=
  ∃ (e : I₁ ≃ I₂)
    (F : Submodule.span ℝ (Set.range (fun j : I₁ ↦ L₁.basisFun j.1)) →ₗ[ℝ]
         Submodule.span ℝ (Set.range (fun j : I₁ ↦ L₁.basisFun j.1))),
    ∀ i j : I₁,
      L₂.dofs (e i).1 (F ⟨L₁.basisFun j.1, Submodule.subset_span ⟨j, rfl⟩⟩).1 =
        if i = j then 1 else 0

theorem areEquivalentSameEntity_def {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}
    (L₁ L₂ : CiarletDualBasis cell space)
    (I₁ : Finset (Fin L₁.dim)) (I₂ : Finset (Fin L₂.dim)) :
    AreEquivalentSameEntity L₁ L₂ I₁ I₂ =
      ∃ (e : I₁ ≃ I₂)
        (F : Submodule.span ℝ (Set.range (fun j : I₁ ↦ L₁.basisFun j.1)) →ₗ[ℝ]
             Submodule.span ℝ (Set.range (fun j : I₁ ↦ L₁.basisFun j.1))),
        ∀ i j : I₁,
          L₂.dofs (e i).1 (F ⟨L₁.basisFun j.1, Submodule.subset_span ⟨j, rfl⟩⟩).1 =
            if i = j then 1 else 0 := rfl

section SameEntityProps

variable {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
  {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}

/-- Equivalent same-entity functional sets have the same cardinality. -/
theorem AreEquivalentSameEntity.card_eq {L₁ L₂ : CiarletDualBasis cell space}
    {I₁ : Finset (Fin L₁.dim)} {I₂ : Finset (Fin L₂.dim)}
    (h : AreEquivalentSameEntity L₁ L₂ I₁ I₂) : I₁.card = I₂.card := by
  rcases h with ⟨e, _, _⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr e

/-- Reflexivity of `AreEquivalentSameEntity`. -/
theorem AreEquivalentSameEntity.refl (L : CiarletDualBasis cell space)
    (I : Finset (Fin L.dim)) : AreEquivalentSameEntity L L I I := by
  refine ⟨Equiv.refl I, LinearMap.id, fun i j ↦ ?_⟩
  simp only [Equiv.refl_apply, LinearMap.id_apply, L.dofs_basisFun]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    simp [hij, hne]

/-- Matrix characterization of `AreEquivalentSameEntity`: equivalence holds iff there exist a
bijection `e : I₁ ≃ I₂` and a matrix `M : Matrix I₁ I₁ ℝ` such that
`L₂.dofs (e i) (∑ k, M j k • φ_k) = δ_{ij}`. -/
theorem areEquivalentSameEntity_iff_exists_matrix
    (L₁ L₂ : CiarletDualBasis cell space)
    (I₁ : Finset (Fin L₁.dim)) (I₂ : Finset (Fin L₂.dim)) :
    AreEquivalentSameEntity L₁ L₂ I₁ I₂ ↔
      ∃ (e : I₁ ≃ I₂) (M : Matrix I₁ I₁ ℝ), ∀ i j : I₁,
        L₂.dofs (e i).1 (∑ k : I₁, M j k • L₁.basisFun k.1) = if i = j then 1 else 0 := by
  have hli : LinearIndependent ℝ (fun j : I₁ ↦ L₁.basisFun j.1) :=
    L₁.isNodalDualPair_basisFun.linearIndependent.comp Subtype.val Subtype.val_injective
  let b : Module.Basis I₁ ℝ (Submodule.span ℝ (Set.range (fun j : I₁ ↦ L₁.basisFun j.1))) :=
    Module.Basis.span hli
  have hb : ∀ j : I₁, (b j : space) = L₁.basisFun j.1 :=
    Module.Basis.coe_span_apply hli
  have hbj : ∀ j : I₁, b j = ⟨L₁.basisFun j.1, Submodule.subset_span ⟨j, rfl⟩⟩ :=
    fun j ↦ Subtype.ext (hb j)
  constructor
  · rintro ⟨e, F, hF⟩
    refine ⟨e, Matrix.of fun j k ↦ b.repr (F (b j)) k, fun i j ↦ ?_⟩
    have hFj : (F (b j) : space) = ∑ k : I₁, (b.repr (F (b j)) k) • L₁.basisFun k.1 := by
      have hsum := congrArg Subtype.val (b.sum_repr (F (b j))).symm
      rw [hsum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [SetLike.val_smul, hb k]
    have hEq : ∑ k : I₁, (Matrix.of fun j k ↦ b.repr (F (b j)) k) j k • L₁.basisFun k.1 =
        (F ⟨L₁.basisFun j.1, Submodule.subset_span ⟨j, rfl⟩⟩).1 := by
      rw [← hbj j, hFj]
      rfl
    rw [hEq]
    exact hF i j
  · rintro ⟨e, M, hM⟩
    let F := b.constr ℝ (fun j ↦ ∑ k : I₁, M j k • b k)
    refine ⟨e, F, fun i j ↦ ?_⟩
    rw [← hbj j, show F (b j) = ∑ k : I₁, M j k • b k from b.constr_basis ℝ _ j]
    have hcoe : ((∑ k : I₁, M j k • b k :
        Submodule.span ℝ (Set.range (fun j : I₁ ↦ L₁.basisFun j.1))) : space) =
        ∑ k : I₁, M j k • L₁.basisFun k.1 := by
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [SetLike.val_smul, hb k]
    rw [hcoe]
    exact hM i j

/-! ### 2. Span Equality Implies Equivalence on the Same Sub-Entity -/

/-- Given two finite linearly independent families `f₁ : ι₁ → M` and `f₂ : ι₂ → M` spanning the
same submodule, construct a bijection `e : ι₁ ≃ ι₂` and inverse matrices `A, B` with `A * B = 1`
and `f₂ (e i) = ∑ m, A i m • f₁ m`. -/
private lemma exists_equiv_and_inv_matrices_of_span_eq
    {M ι₁ ι₂ : Type*} [AddCommGroup M] [Module ℝ M] [Fintype ι₁] [DecidableEq ι₁] [Finite ι₂]
    {f₁ : ι₁ → M} {f₂ : ι₂ → M}
    (hli₁ : LinearIndependent ℝ f₁) (hli₂ : LinearIndependent ℝ f₂)
    (hspan : Submodule.span ℝ (Set.range f₁) = Submodule.span ℝ (Set.range f₂)) :
    ∃ (e : ι₁ ≃ ι₂) (A B : Matrix ι₁ ι₁ ℝ),
      A * B = 1 ∧ ∀ i : ι₁, f₂ (e i) = ∑ m : ι₁, A i m • f₁ m := by
  classical
  let _ := Fintype.ofFinite ι₂
  let b₁ : Module.Basis ι₁ ℝ (Submodule.span ℝ (Set.range f₁)) := Module.Basis.span hli₁
  let b₂' : Module.Basis ι₂ ℝ (Submodule.span ℝ (Set.range f₂)) := Module.Basis.span hli₂
  let b₂ : Module.Basis ι₂ ℝ (Submodule.span ℝ (Set.range f₁)) :=
    b₂'.map (LinearEquiv.ofEq _ _ hspan.symm)
  have hb₁ : ∀ m : ι₁, (b₁ m : M) = f₁ m := Module.Basis.coe_span_apply hli₁
  have hb₂ : ∀ k : ι₂, (b₂ k : M) = f₂ k := fun k ↦ by
    simp [b₂, b₂']
  have hcard : Fintype.card ι₁ = Fintype.card ι₂ := by
    rw [← Module.finrank_eq_card_basis b₁, Module.finrank_eq_card_basis b₂]
  let e : ι₁ ≃ ι₂ := Fintype.equivOfCardEq hcard
  let A : Matrix ι₁ ι₁ ℝ := Matrix.of fun i k ↦ b₁.repr (b₂ (e i)) k
  let B : Matrix ι₁ ι₁ ℝ := Matrix.of fun i k ↦ b₂.repr (b₁ i) (e k)
  have hAB : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hexp : b₂ (e i) = ∑ k : ι₁, A i k • b₁ k := by
      simp [A]
    have hcoord := congrArg (b₂.coord (e j)) hexp
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      map_sum, map_smul, smul_eq_mul] at hcoord
    have heq : (if e i = e j then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
      simp [e.injective.eq_iff]
    rw [heq] at hcoord
    rw [hcoord]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [B]
  refine ⟨e, A, B, hAB, fun i ↦ ?_⟩
  have hexp := congrArg Subtype.val (b₁.sum_repr (b₂ (e i))).symm
  rw [hb₂ (e i)] at hexp
  rw [hexp, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [SetLike.val_smul, hb₁ m]
  rfl

/-- If two sets of functionals `I₁` of `L₁` and `I₂` of `L₂` have equal spans in
`Module.Dual ℝ space`, then they are equivalent sets of functionals (constructed via the inverse
transpose `A⁻ᵀ` of the change-of-basis matrix `A`). -/
theorem areEquivalentSameEntity_of_span_eq
    (L₁ L₂ : CiarletDualBasis cell space)
    (I₁ : Finset (Fin L₁.dim)) (I₂ : Finset (Fin L₂.dim))
    (hspan : Submodule.span ℝ (L₁.dofs '' (I₁ : Set (Fin L₁.dim))) =
             Submodule.span ℝ (L₂.dofs '' (I₂ : Set (Fin L₂.dim)))) :
    AreEquivalentSameEntity L₁ L₂ I₁ I₂ := by
  have hli₁ : LinearIndependent ℝ (fun i : I₁ ↦ L₁.dofs i.1) :=
    L₁.dofs_linearIndependent.comp Subtype.val Subtype.val_injective
  have hli₂ : LinearIndependent ℝ (fun i : I₂ ↦ L₂.dofs i.1) :=
    L₂.dofs_linearIndependent.comp Subtype.val Subtype.val_injective
  have hr₁ : Set.range (fun i : I₁ ↦ L₁.dofs i.1) = L₁.dofs '' (I₁ : Set (Fin L₁.dim)) := by
    ext f; simp
  have hr₂ : Set.range (fun i : I₂ ↦ L₂.dofs i.1) = L₂.dofs '' (I₂ : Set (Fin L₂.dim)) := by
    ext f; simp
  have hspan_range :
      Submodule.span ℝ (Set.range (fun i : I₁ ↦ L₁.dofs i.1)) =
      Submodule.span ℝ (Set.range (fun i : I₂ ↦ L₂.dofs i.1)) := by
    rw [hr₁, hr₂, hspan]
  rcases exists_equiv_and_inv_matrices_of_span_eq hli₁ hli₂ hspan_range with
    ⟨e, A, B, hAB, hl₂⟩
  rw [areEquivalentSameEntity_iff_exists_matrix]
  refine ⟨e, Bᵀ, fun i j ↦ ?_⟩
  rw [hl₂ i, map_sum]
  calc
    ∑ k : I₁, (∑ m : I₁, A i m • L₁.dofs m.1) (Bᵀ j k • L₁.basisFun k.1)
      = ∑ k : I₁, Bᵀ j k * A i k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, smul_eq_mul, LinearMap.sum_apply]
          congr 1
          rw [Finset.sum_eq_single k]
          · simp [L₁.dofs_basisFun]
          · intro m _ hmk
            have hne : m.1 ≠ k.1 := fun h ↦ hmk (Subtype.ext h)
            simp [L₁.dofs_basisFun, hne]
          · intro hk; exact absurd (Finset.mem_univ k) hk
    _ = ∑ k : I₁, A i k * B k j := by
          refine Finset.sum_congr rfl fun k _ ↦ by
            rw [Matrix.transpose_apply, mul_comm]
    _ = (A * B) i j := by rw [Matrix.mul_apply]
    _ = if i = j then 1 else 0 := by rw [hAB, Matrix.one_apply]

/-- Same-entity functional equivalence implies geometric `AreEquivalentFunctionalSets` on the same
cell and space whenever `pushforward` fixes the identity affine map. -/
theorem areEquivalentFunctionalSets_of_areEquivalentSameEntity
    {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}
    (L₁ L₂ : CiarletDualBasis cell space)
    (pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W))
    (hrefl : pushforward (AffineEquiv.refl ℝ (Fin d → ℝ)) = LinearMap.id)
    (e : cell.Entity)
    (h : AreEquivalentSameEntity L₁ L₂ (L₁.entityDofIndices e) (L₂.entityDofIndices e)) :
    AreEquivalentFunctionalSets
      ({ cell := cell, space := space, dual := L₁ } : CiarletElement d W)
      ({ cell := cell, space := space, dual := L₂ } : CiarletElement d W)
      pushforward e e := by
  rw [areEquivalentSameEntity_iff_exists_matrix] at h
  rcases h with ⟨eqv, M, hM⟩
  refine ⟨eqv, AffineEquiv.refl ℝ (Fin d → ℝ), M,
    fun j ↦ ∑ m : L₁.entityDofIndices e, M j m • L₁.basisFun m.1, by simp, ?_, ?_⟩
  · intro j x _
    simp only [hrefl, LinearMap.id_apply, Submodule.coe_sum, SetLike.val_smul]
  · intro i j
    exact hM i j

end SameEntityProps

end EquivalentFunctionals

/-! ### 3. Entity Equivalence, Geometric Pushforwards, Orientation Invariance, and Compatibility -/

section AssumptionsAndCompatibility

variable {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Entity-type equivalence assumption: for a pushforward family `pushforward` and a relation
`sameType` classifying sub-entities of the same geometric type (e.g., triangles, edges), any two
sub-entities of the same type carry geometrically equivalent sets of functionals. -/
@[expose] def SatisfiesEntityEquivalence (E : CiarletElement d W)
    (pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W))
    (sameType : E.cell.Entity → E.cell.Entity → Prop) : Prop :=
  ∀ e₁ e₂ : E.cell.Entity, sameType e₁ e₂ →
    AreEquivalentFunctionalSets E E pushforward e₁ e₂

theorem satisfiesEntityEquivalence_def (E : CiarletElement d W)
    (pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W))
    (sameType : E.cell.Entity → E.cell.Entity → Prop) :
    SatisfiesEntityEquivalence E pushforward sameType =
      ∀ e₁ e₂ : E.cell.Entity, sameType e₁ e₂ →
        AreEquivalentFunctionalSets E E pushforward e₁ e₂ := rfl

/-- Strong geometric entity-type equivalence: for any two sub-entities `e₁` and `e₂` with
`sameType e₁ e₂`, there exist a DOF index bijection `eqv`, an affine automorphism `g` of `ℝ^d`
mapping `entitySet e₁` onto `entitySet e₂`, and a change-of-basis matrix `M` such that pushing
forward each transformed `e₁`-basis function along `g` lands globally in `E.space`, coincides on
`entitySet e₂` with `(E.dual.basisFun (eqv j).1).1`, and pairs via Kronecker delta with the
`e₂`-DOFs. -/
@[expose] def SatisfiesGeometricEntityEquivalence (E : CiarletElement d W)
    (pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W))
    (sameType : E.cell.Entity → E.cell.Entity → Prop) : Prop :=
  ∀ e₁ e₂ : E.cell.Entity, sameType e₁ e₂ →
    ∃ (eqv : E.dual.entityDofIndices e₁ ≃ E.dual.entityDofIndices e₂)
      (g : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
      (M : Matrix (E.dual.entityDofIndices e₁) (E.dual.entityDofIndices e₁) ℝ)
      (hmem : ∀ j : E.dual.entityDofIndices e₁,
        pushforward g (∑ m : E.dual.entityDofIndices e₁,
          M j m • (E.dual.basisFun m.1).1) ∈ E.space),
      g '' E.cell.entitySet e₁ = E.cell.entitySet e₂ ∧
        (∀ j : E.dual.entityDofIndices e₁,
          Set.EqOn
            (pushforward g (∑ m : E.dual.entityDofIndices e₁,
              M j m • (E.dual.basisFun m.1).1))
            (E.dual.basisFun (eqv j).1).1
            (E.cell.entitySet e₂)) ∧
        ∀ i j : E.dual.entityDofIndices e₁,
          E.dual.dofs (eqv i).1
            ⟨pushforward g (∑ m : E.dual.entityDofIndices e₁,
              M j m • (E.dual.basisFun m.1).1), hmem j⟩ =
            if i = j then 1 else 0

theorem satisfiesGeometricEntityEquivalence_def (E : CiarletElement d W)
    (pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W))
    (sameType : E.cell.Entity → E.cell.Entity → Prop) :
    SatisfiesGeometricEntityEquivalence E pushforward sameType =
      ∀ e₁ e₂ : E.cell.Entity, sameType e₁ e₂ →
        ∃ (eqv : E.dual.entityDofIndices e₁ ≃ E.dual.entityDofIndices e₂)
          (g : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
          (M : Matrix (E.dual.entityDofIndices e₁) (E.dual.entityDofIndices e₁) ℝ)
          (hmem : ∀ j : E.dual.entityDofIndices e₁,
            pushforward g (∑ m : E.dual.entityDofIndices e₁,
              M j m • (E.dual.basisFun m.1).1) ∈ E.space),
          g '' E.cell.entitySet e₁ = E.cell.entitySet e₂ ∧
            (∀ j : E.dual.entityDofIndices e₁,
              Set.EqOn
                (pushforward g (∑ m : E.dual.entityDofIndices e₁,
                  M j m • (E.dual.basisFun m.1).1))
                (E.dual.basisFun (eqv j).1).1
                (E.cell.entitySet e₂)) ∧
            ∀ i j : E.dual.entityDofIndices e₁,
              E.dual.dofs (eqv i).1
                ⟨pushforward g (∑ m : E.dual.entityDofIndices e₁,
                  M j m • (E.dual.basisFun m.1).1), hmem j⟩ =
                if i = j then 1 else 0 := rfl

/-- Strong geometric entity-type equivalence implies `SatisfiesEntityEquivalence`. -/
theorem SatisfiesGeometricEntityEquivalence.to_satisfiesEntityEquivalence
    {E : CiarletElement d W}
    {pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W)}
    {sameType : E.cell.Entity → E.cell.Entity → Prop}
    (h : SatisfiesGeometricEntityEquivalence E pushforward sameType) :
    SatisfiesEntityEquivalence E pushforward sameType := by
  intro e₁ e₂ hst
  rcases h e₁ e₂ hst with ⟨eqv, g, M, hmem, hg, _, hkron⟩
  exact ⟨eqv, g, M, fun j ↦ ⟨_, hmem j⟩, hg, fun _ _ _ ↦ rfl, hkron⟩

/-- Orientation-invariance assumption: for every sub-entity `e` and every affine automorphism
`g` of `ℝ^d` preserving `E.cell.entitySet e` (`g '' E.cell.entitySet e = E.cell.entitySet e`),
the associated pushforward `pushforward g` preserves the span of the restrictions to `e` of the
basis functions associated with `e`. -/
@[expose] def SatisfiesOrientationInvariance (E : CiarletElement d W)
    (pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W)) : Prop :=
  ∀ (e : E.cell.Entity) (g : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)),
    g '' E.cell.entitySet e = E.cell.entitySet e →
    Submodule.span ℝ
      (Set.range (fun j : E.dual.entityDofIndices e ↦
        (E.cell.entitySet e).domRestrict (pushforward g (E.dual.basisFun j.1).1))) =
    Submodule.span ℝ
      (Set.range (fun j : E.dual.entityDofIndices e ↦
        (E.cell.entitySet e).domRestrict (E.dual.basisFun j.1).1))

theorem satisfiesOrientationInvariance_def (E : CiarletElement d W)
    (pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W)) :
    SatisfiesOrientationInvariance E pushforward =
      ∀ (e : E.cell.Entity) (g : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)),
        g '' E.cell.entitySet e = E.cell.entitySet e →
        Submodule.span ℝ
          (Set.range (fun j : E.dual.entityDofIndices e ↦
            (E.cell.entitySet e).domRestrict (pushforward g (E.dual.basisFun j.1).1))) =
        Submodule.span ℝ
          (Set.range (fun j : E.dual.entityDofIndices e ↦
            (E.cell.entitySet e).domRestrict (E.dual.basisFun j.1).1)) := rfl

/-- Cell-preserving orientation invariance: specialization of `SatisfiesOrientationInvariance` to
ambient affine automorphisms `g` that preserve both `E.cell.refCell` and `E.cell.entitySet e`
(appropriate for ambient Piola pushforwards whose action on a sub-entity depends on the full cell
Jacobian). -/
@[expose] def SatisfiesCellOrientationInvariance (E : CiarletElement d W)
    (pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W)) : Prop :=
  ∀ (e : E.cell.Entity) (g : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)),
    g '' E.cell.refCell = E.cell.refCell →
    g '' E.cell.entitySet e = E.cell.entitySet e →
    Submodule.span ℝ
      (Set.range (fun j : E.dual.entityDofIndices e ↦
        (E.cell.entitySet e).domRestrict (pushforward g (E.dual.basisFun j.1).1))) =
    Submodule.span ℝ
      (Set.range (fun j : E.dual.entityDofIndices e ↦
        (E.cell.entitySet e).domRestrict (E.dual.basisFun j.1).1))

theorem satisfiesCellOrientationInvariance_def (E : CiarletElement d W)
    (pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W)) :
    SatisfiesCellOrientationInvariance E pushforward =
      ∀ (e : E.cell.Entity) (g : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)),
        g '' E.cell.refCell = E.cell.refCell →
        g '' E.cell.entitySet e = E.cell.entitySet e →
        Submodule.span ℝ
          (Set.range (fun j : E.dual.entityDofIndices e ↦
            (E.cell.entitySet e).domRestrict (pushforward g (E.dual.basisFun j.1).1))) =
        Submodule.span ℝ
          (Set.range (fun j : E.dual.entityDofIndices e ↦
            (E.cell.entitySet e).domRestrict (E.dual.basisFun j.1).1)) := rfl

/-- Full orientation invariance implies cell-preserving orientation invariance. -/
theorem SatisfiesOrientationInvariance.to_cellOrientationInvariance
    {E : CiarletElement d W}
    {pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W)}
    (h : SatisfiesOrientationInvariance E pushforward) :
    SatisfiesCellOrientationInvariance E pushforward :=
  fun e g _ hg ↦ h e g hg

/-- Two Ciarlet finite elements `E₁` and `E₂` of topological dimensions `d₁` and `d₂` are
**compatible** (with respect to a geometric pushforward `pushforward` and sub-entity type-matching
relation `sameType`) if `d₁ = d₂` and all proper sub-entities (not of codimension `0`) of the same
type carry geometrically equivalent sets of functionals under `pushforward`. -/
@[expose]
def AreCompatibleElements {d₁ d₂ : ℕ} (E₁ : CiarletElement d₁ W) (E₂ : CiarletElement d₂ W)
    (pushforward : ((Fin d₁ → ℝ) ≃ᵃ[ℝ] (Fin d₁ → ℝ)) →
      ((Fin d₁ → ℝ) → W) →ₗ[ℝ] ((Fin d₁ → ℝ) → W))
    (sameType : E₁.cell.Entity → E₂.cell.Entity → Prop) : Prop :=
  d₁ = d₂ ∧
    ∀ (hc : d₁ = d₂) (e₁ : E₁.cell.Entity) (e₂ : E₂.cell.Entity),
      ¬ E₁.cell.IsCell e₁ → ¬ E₂.cell.IsCell e₂ → sameType e₁ e₂ →
      AreEquivalentFunctionalSets E₁ (hc ▸ E₂) pushforward e₁ (hc ▸ e₂)

theorem areCompatibleElements_def {d₁ d₂ : ℕ} (E₁ : CiarletElement d₁ W)
    (E₂ : CiarletElement d₂ W)
    (pushforward : ((Fin d₁ → ℝ) ≃ᵃ[ℝ] (Fin d₁ → ℝ)) →
      ((Fin d₁ → ℝ) → W) →ₗ[ℝ] ((Fin d₁ → ℝ) → W))
    (sameType : E₁.cell.Entity → E₂.cell.Entity → Prop) :
    AreCompatibleElements E₁ E₂ pushforward sameType =
      (d₁ = d₂ ∧
        ∀ (hc : d₁ = d₂) (e₁ : E₁.cell.Entity) (e₂ : E₂.cell.Entity),
          ¬ E₁.cell.IsCell e₁ → ¬ E₂.cell.IsCell e₂ → sameType e₁ e₂ →
          AreEquivalentFunctionalSets E₁ (hc ▸ E₂) pushforward e₁ (hc ▸ e₂)) := rfl

/-- When `E.cell` has a unique top-dimensional cell entity, `sameType` respects codimension, and
`pushforward` fixes the identity affine map, `SatisfiesEntityEquivalence E pushforward sameType` is
equivalent to `AreCompatibleElements E E pushforward sameType` (an element satisfies entity-type
equivalence iff it is compatible with itself). -/
theorem satisfiesEntityEquivalence_iff_compatible_self (E : CiarletElement d W)
    (pushforward : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) →
      ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W))
    (hrefl : pushforward (AffineEquiv.refl ℝ (Fin d → ℝ)) = LinearMap.id)
    (sameType : E.cell.Entity → E.cell.Entity → Prop)
    (hunique : ∀ e₁ e₂ : E.cell.Entity, E.cell.IsCell e₁ → E.cell.IsCell e₂ → e₁ = e₂)
    (hcodim : ∀ e₁ e₂ : E.cell.Entity, sameType e₁ e₂ → (E.cell.IsCell e₁ ↔ E.cell.IsCell e₂)) :
    SatisfiesEntityEquivalence E pushforward sameType ↔
      AreCompatibleElements E E pushforward sameType := by
  constructor
  · intro h
    exact ⟨rfl, fun hc e₁ e₂ _ _ hst ↦ by
      rw [Subsingleton.elim hc rfl]
      exact h e₁ e₂ hst⟩
  · rintro ⟨_, hcomp⟩ e₁ e₂ hst
    by_cases h1 : E.cell.IsCell e₁
    · have h2 : E.cell.IsCell e₂ := (hcodim e₁ e₂ hst).mp h1
      have heq : e₁ = e₂ := hunique e₁ e₂ h1 h2
      subst heq
      exact AreEquivalentFunctionalSets.refl E pushforward hrefl e₁
    · have h2 : ¬ E.cell.IsCell e₂ := fun hc ↦ h1 ((hcodim e₁ e₂ hst).mpr hc)
      exact hcomp rfl e₁ e₂ h1 h2 hst

end AssumptionsAndCompatibility

/-! ### 4. Element Variants and the Closure-Span Characterization -/

section ElementVariants

variable {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Two Ciarlet dual bases `L₁` and `L₂` of the same function space on the same reference cell are
**variants** if for every sub-entity `e`, their functional sets associated with `e` are
equivalent. -/
@[expose] def IsVariantDual {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}
    (L₁ L₂ : CiarletDualBasis cell space) : Prop :=
  ∀ e : cell.Entity, AreEquivalentSameEntity L₁ L₂ (L₁.entityDofIndices e) (L₂.entityDofIndices e)

theorem isVariantDual_def {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}
    (L₁ L₂ : CiarletDualBasis cell space) :
    IsVariantDual L₁ L₂ =
      ∀ e : cell.Entity,
        AreEquivalentSameEntity L₁ L₂ (L₁.entityDofIndices e) (L₂.entityDofIndices e) := rfl

/-- Reflexivity of `IsVariantDual`. -/
theorem IsVariantDual.refl {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}
    (L : CiarletDualBasis cell space) : IsVariantDual L L :=
  fun e ↦ AreEquivalentSameEntity.refl L (L.entityDofIndices e)

/-- Two Ciarlet finite elements `E₁` and `E₂` are **variants** of each other if they have the same
reference cell, the same local function space, and variant dual bases on every sub-entity. -/
@[expose] def IsVariant (E₁ E₂ : CiarletElement d W) : Prop :=
  ∃ (hc : E₁.cell = E₂.cell) (hs : E₁.space = E₂.space),
    IsVariantDual (hc ▸ hs ▸ E₁.dual) E₂.dual

theorem isVariant_def (E₁ E₂ : CiarletElement d W) :
    IsVariant E₁ E₂ =
      ∃ (hc : E₁.cell = E₂.cell) (hs : E₁.space = E₂.space),
        IsVariantDual (hc ▸ hs ▸ E₁.dual) E₂.dual := rfl

/-- Reflexivity of `IsVariant`. -/
theorem IsVariant.refl (E : CiarletElement d W) : IsVariant E E :=
  ⟨rfl, rfl, IsVariantDual.refl E.dual⟩

/-- Equal closure DOF spans on every sub-entity imply equal strict-lower DOF spans on every
sub-entity. -/
theorem strictLowerDofSpan_eq_of_closureDofSpan_eq
    {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}
    (L₁ L₂ : CiarletDualBasis cell space)
    (hclosure : ∀ e : cell.Entity, L₁.closureDofSpan e = L₂.closureDofSpan e)
    (e : cell.Entity) :
    L₁.strictLowerDofSpan e = L₂.strictLowerDofSpan e := by
  rw [L₁.strictLowerDofSpan_eq_iSup_closureDofSpan e,
    L₂.strictLowerDofSpan_eq_iSup_closureDofSpan e]
  refine iSup_congr fun e' ↦ iSup_congr fun _ ↦ hclosure e'

/-- Equal closure DOF spans on every sub-entity imply equal numbers of DOFs associated with every
sub-entity (proved by strong induction on sub-entity dimension). -/
theorem card_entityDofIndices_eq_of_closureDofSpan_eq
    {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}
    (L₁ L₂ : CiarletDualBasis cell space)
    (hclosure : ∀ e : cell.Entity, L₁.closureDofSpan e = L₂.closureDofSpan e) :
    ∀ e : cell.Entity, (L₁.entityDofIndices e).card = (L₂.entityDofIndices e).card := by
  have hstrong : ∀ k : ℕ, ∀ e : cell.Entity, cell.entityDim e = k →
      (L₁.entityDofIndices e).card = (L₂.entityDofIndices e).card := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro e hdim
      have hcard_cl : (L₁.closureDofIndices e).card = (L₂.closureDofIndices e).card := by
        rw [← L₁.finrank_closureDofSpan e, ← L₂.finrank_closureDofSpan e, hclosure e]
      have hcard_strict : (L₁.strictLowerDofIndices e).card =
          (L₂.strictLowerDofIndices e).card := by
        have hpart : ∀ (L : CiarletDualBasis cell space),
            (L.strictLowerDofIndices e).card =
              ∑ e' ∈ cell.strictClosureSet e, (L.entityDofIndices e').card := by
          intro L
          have hbi : L.strictLowerDofIndices e =
              (cell.strictClosureSet e).biUnion (fun e' ↦ L.entityDofIndices e') := by
            ext i
            simp only [CiarletDualBasis.mem_strictLowerDofIndices_iff, Finset.mem_biUnion,
              CiarletDualBasis.mem_entityDofIndices_iff]
            exact ⟨fun h ↦ ⟨L.entityOf i, h, rfl⟩, fun ⟨e', he', hEq⟩ ↦ hEq ▸ he'⟩
          rw [hbi, Finset.card_biUnion]
          intro e₁ _ e₂ _ hne
          exact Finset.disjoint_left.mpr fun i h1 h2 ↦
            hne ((L.mem_entityDofIndices_iff.mp h1).symm.trans
              (L.mem_entityDofIndices_iff.mp h2))
        rw [hpart L₁, hpart L₂]
        refine Finset.sum_congr rfl fun e' he' ↦ ?_
        have hlt : cell.entityDim e' < k := hdim ▸ cell.entityDim_lt_of_mem_strictClosureSet he'
        exact ih (cell.entityDim e') hlt e' rfl
      rw [L₁.card_closureDofIndices e, L₂.card_closureDofIndices e, hcard_strict] at hcard_cl
      omega
  intro e
  exact hstrong (cell.entityDim e) e rfl

/-- If two Ciarlet dual bases `L₁` and `L₂` of the same function space on the same reference cell
have equal closure DOF spans on every sub-entity `e`, then `L₁` and `L₂` are variants of each
other (`IsVariantDual L₁ L₂`). -/
theorem isVariantDual_of_closureDofSpan_eq
    {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}
    (L₁ L₂ : CiarletDualBasis cell space)
    (hclosure : ∀ e : cell.Entity, L₁.closureDofSpan e = L₂.closureDofSpan e) :
    IsVariantDual L₁ L₂ := by
  intro e
  have hstrict : L₁.strictLowerDofSpan e = L₂.strictLowerDofSpan e :=
    strictLowerDofSpan_eq_of_closureDofSpan_eq L₁ L₂ hclosure e
  have hcard : (L₁.entityDofIndices e).card = (L₂.entityDofIndices e).card :=
    card_entityDofIndices_eq_of_closureDofSpan_eq L₁ L₂ hclosure e
  set I₁ := L₁.entityDofIndices e
  set I₂ := L₂.entityDofIndices e
  set S : Submodule ℝ space := Submodule.span ℝ (Set.range (fun j : I₁ ↦ L₁.basisFun j.1))
  let res : Module.Dual ℝ space →ₗ[ℝ] Module.Dual ℝ S :=
    { toFun := fun f ↦ f.comp S.subtype
      map_add' := fun f g ↦ by ext x; rfl
      map_smul' := fun c f ↦ by ext x; rfl }
  have hres_ker : ∀ f ∈ L₁.strictLowerDofSpan e, res f = 0 := by
    intro f hf
    ext ⟨v, hv⟩
    change f v = 0
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hv
    · rintro _ ⟨k, rfl⟩
      exact L₁.apply_basisFun_eq_zero_of_mem_strictLowerDofSpan e hf k.2
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro c x _ hx; simp [hx]
  have hmap_eq : ∀ (L : CiarletDualBasis cell space),
      L.strictLowerDofSpan e = L₁.strictLowerDofSpan e →
      (L.closureDofSpan e).map res =
        Submodule.span ℝ (Set.range (fun i : L.entityDofIndices e ↦ res (L.dofs i.1))) := by
    intro L hst
    rw [L.closureDofSpan_eq_sup e, Submodule.map_sup]
    have hkill : (L.strictLowerDofSpan e).map res = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨f, hf, rfl⟩
      rw [Submodule.mem_bot]
      exact hres_ker f (hst ▸ hf)
    have hrange :
        (fun i : Fin L.dim ↦ res (L.dofs i)) '' (L.entityDofIndices e : Set (Fin L.dim)) =
          Set.range (fun i : L.entityDofIndices e ↦ res (L.dofs i.1)) := by
      ext g; simp
    rw [hkill, sup_bot_eq, L.entityDofSpan_def, Submodule.map_span, Set.image_image, hrange]
  let f₁ : I₁ → Module.Dual ℝ S := fun i ↦ res (L₁.dofs i.1)
  let f₂ : I₂ → Module.Dual ℝ S := fun i ↦ res (L₂.dofs i.1)
  have hspan_res : Submodule.span ℝ (Set.range f₁) = Submodule.span ℝ (Set.range f₂) := by
    change Submodule.span ℝ (Set.range (fun i : L₁.entityDofIndices e ↦ res (L₁.dofs i.1))) =
      Submodule.span ℝ (Set.range (fun i : L₂.entityDofIndices e ↦ res (L₂.dofs i.1)))
    rw [← hmap_eq L₁ rfl, ← hmap_eq L₂ hstrict.symm, hclosure e]
  have hli₁ : LinearIndependent ℝ f₁ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hval := congrArg (fun g : Module.Dual ℝ S ↦
      g ⟨L₁.basisFun j.1, Submodule.subset_span ⟨j, rfl⟩⟩) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at hval
    have hsum : ∑ i : I₁, c i * f₁ i ⟨L₁.basisFun j.1, Submodule.subset_span ⟨j, rfl⟩⟩ = c j := by
      rw [Finset.sum_eq_single j]
      · simp [f₁, res, L₁.dofs_basisFun]
      · intro b _ hbj
        have hne : b.1 ≠ j.1 := fun h ↦ hbj (Subtype.ext h)
        simp [f₁, res, L₁.dofs_basisFun, hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact hsum.symm.trans hval
  have hli₂ : LinearIndependent ℝ f₂ := by
    set U := Submodule.span ℝ (Set.range f₂)
    have hfinU : Module.Finite ℝ U := by
      rw [show U = Submodule.span ℝ (Set.range f₁) from hspan_res.symm]
      exact Module.Finite.of_basis (Module.Basis.span hli₁)
    let f₂U : I₂ → U := fun i ↦ ⟨f₂ i, Submodule.subset_span ⟨i, rfl⟩⟩
    have htop : ⊤ ≤ Submodule.span ℝ (Set.range f₂U) := by
      rintro ⟨g, hg⟩ _
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, rfl⟩
      · exact Submodule.zero_mem _
      · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; exact Submodule.smul_mem _ c hx
    have hcardU : Fintype.card I₂ = Module.finrank ℝ U := by
      have hfr : Module.finrank ℝ U = Fintype.card I₁ := by
        rw [show U = Submodule.span ℝ (Set.range f₁) from hspan_res.symm,
          finrank_span_eq_card hli₁]
      rw [hfr, Fintype.card_coe, Fintype.card_coe, hcard]
    have hliU : LinearIndependent ℝ f₂U :=
      linearIndependent_of_top_le_span_of_card_eq_finrank htop hcardU
    rw [Fintype.linearIndependent_iff] at hliU ⊢
    intro c hc
    refine hliU c (Subtype.ext ?_)
    simpa [f₂U, Submodule.coe_sum] using hc
  rcases exists_equiv_and_inv_matrices_of_span_eq hli₁ hli₂ hspan_res with
    ⟨eqv, A, B, hAB, hres_eq⟩
  rw [areEquivalentSameEntity_iff_exists_matrix]
  refine ⟨eqv, Bᵀ, fun i j ↦ ?_⟩
  calc
    L₂.dofs (eqv i).1 (∑ k : I₁, Bᵀ j k • L₁.basisFun k.1)
      = ∑ k : I₁, Bᵀ j k * L₂.dofs (eqv i).1 (L₁.basisFun k.1) := by
          simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ k : I₁, Bᵀ j k * f₂ (eqv i) ⟨L₁.basisFun k.1, Submodule.subset_span ⟨k, rfl⟩⟩ := rfl
    _ = ∑ k : I₁, Bᵀ j k * A i k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          rw [hres_eq i, LinearMap.sum_apply]
          rw [Finset.sum_eq_single k]
          · simp [f₁, res, L₁.dofs_basisFun]
          · intro m _ hmk
            have hne : m.1 ≠ k.1 := fun h ↦ hmk (Subtype.ext h)
            simp [f₁, res, L₁.dofs_basisFun, hne]
          · intro hk; exact absurd (Finset.mem_univ k) hk
    _ = ∑ k : I₁, A i k * B k j := by
          refine Finset.sum_congr rfl fun k _ ↦ by
            rw [Matrix.transpose_apply, mul_comm]
    _ = (A * B) i j := by rw [Matrix.mul_apply]
    _ = if i = j then 1 else 0 := by rw [hAB, Matrix.one_apply]

end ElementVariants

end Papers.arxiv_2506_20188

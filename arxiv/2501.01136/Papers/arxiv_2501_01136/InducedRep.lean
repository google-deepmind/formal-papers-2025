module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Bousias, Stefanos Pertigkiozoglou,
   Kostas Daniilidis, George Pappas, "Symmetries-enhanced Multi-Agent Reinforcement Learning",
   arXiv:2501.01136 (v2), https://arxiv.org/abs/2501.01136. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.Induction.Restriction

/-!
# Restriction and Induced Representations

This module formalizes subgroup restriction and induced representations from Appendix IV
(`files/Appendix.tex:253`) of Nikolaos Bousias, Stefanos Pertigkiozoglou, Kostas Daniilidis, and
George Pappas, *Symmetries-enhanced Multi-Agent Reinforcement Learning*, `arXiv:2501.01136v2`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): restriction `Res_H^G`
of algebraic and finite-dimensional representations, the canonical `H`-equivariant embedding
`W ⟶ Res_H^G(Ind_H^G(W))`, the universal-property predicate `IsInducedFDRep`, existence and
linear-intertwiner forms (`isInducedFDRep_indFDRep`, `indFDRep_universal_intertwining`), and
uniqueness up to unique `G`-isomorphism (`isInducedFDRep_unique_iso`).

## Main declarations

* `Papers.arxiv_2501_01136.restrictRepresentation`,
  `Papers.arxiv_2501_01136.restrictRepresentation_def`,
  `Papers.arxiv_2501_01136.restrictRepresentation_apply`.
* `Papers.arxiv_2501_01136.inducedFDRepEmbedding`,
  `Papers.arxiv_2501_01136.inducedFDRepEmbedding_def`,
  `Papers.arxiv_2501_01136.inducedFDRepEmbedding_comp_res_map`.
* `Papers.arxiv_2501_01136.IsInducedFDRep`,
  `Papers.arxiv_2501_01136.isInducedFDRep_iff`,
  `Papers.arxiv_2501_01136.isInducedFDRep_indFDRep`,
  `Papers.arxiv_2501_01136.indFDRep_universal_intertwining`,
  `Papers.arxiv_2501_01136.isInducedFDRep_unique_iso`.

## Source correspondence

Corresponds to `arXiv:2501.01136v2`, `files/Appendix.tex:253`:
* `files/Appendix.tex:253` (Restriction `Res_H^G` and induced representation `Ind_H^G`):
  `restrictRepresentation`, `inducedFDRepEmbedding`, `IsInducedFDRep`,
  `isInducedFDRep_indFDRep`, `indFDRep_universal_intertwining`, `isInducedFDRep_unique_iso`.

## Formalization notes

* In `files/Appendix.tex:253`, the prose writes "$H$-invariant map" for the canonical morphism
  $p : W \to \mathrm{Ind}_H^G(W)$ and test maps $\phi : W \to V$; standard $H$-equivariant linear
  intertwiners $W \to \mathrm{Res}_H^G(V)$ are used (`IsInducedFDRep`, `isInducedFDRep_indFDRep`).
-/

public section

open CategoryTheory

namespace Papers.arxiv_2501_01136

/-! ## Restriction and Induced Representations -/

section RestrictionAndInduction

universe u v

/-- Restriction `Res_H^G(V)` of an algebraic `G`-representation `(V, ρ)` to a subgroup `H`. -/
def restrictRepresentation {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]
    (H : Subgroup G) (ρ : Representation k G V) : Representation k H V := ρ.comp H.subtype

theorem restrictRepresentation_def {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V]
    [Module k V] (H : Subgroup G) (ρ : Representation k G V) :
    restrictRepresentation H ρ = ρ.comp H.subtype := by rfl

@[simp]
theorem restrictRepresentation_apply {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V]
    [Module k V] (H : Subgroup G) (ρ : Representation k G V) (h : H) (v : V) :
    restrictRepresentation H ρ h v = ρ (h : G) v := by rfl

variable {k : Type u} {G : Type v} [Field k] [Group G] {H : Subgroup G}

/-- Canonical `H`-equivariant unit morphism `p : W ⟶ Res_H^G(Ind_H^G(W))` for `H.FiniteIndex`. -/
noncomputable def inducedFDRepEmbedding [H.FiniteIndex] (W : FDRep k H) :
    W ⟶ Subgroup.resFDRep H (TauCeti.indFDRep W) :=
  FDRep.indResFDRepHomEquiv W (TauCeti.indFDRep W) (𝟙 (TauCeti.indFDRep W))

theorem inducedFDRepEmbedding_def [H.FiniteIndex] (W : FDRep k H) :
    inducedFDRepEmbedding W =
      FDRep.indResFDRepHomEquiv W (TauCeti.indFDRep W) (𝟙 (TauCeti.indFDRep W)) := by rfl

/-- Precomposing `Res_H^G(ψ)` with the canonical embedding yields the adjunction image of `ψ`. -/
@[simp]
theorem inducedFDRepEmbedding_comp_res_map [H.FiniteIndex] (W : FDRep k H) {V : FDRep k G}
    (ψ : TauCeti.indFDRep W ⟶ V) :
    inducedFDRepEmbedding W ≫ (Action.res (FGModuleCat k) H.subtype).map ψ =
      FDRep.indResFDRepHomEquiv W V ψ := by
  rw [inducedFDRepEmbedding_def, FDRep.indResFDRepHomEquiv_apply, Category.comp_id,
    FDRep.indResFDRepHomEquiv_apply, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Category.assoc, ← CategoryTheory.Functor.map_comp]

/-- Universal-property predicate characterizing an induced representation `(I, p)` in `FDRep`. -/
def IsInducedFDRep (W : FDRep k H) (I : FDRep k G) (p : W ⟶ Subgroup.resFDRep H I) : Prop :=
  ∀ (V : FDRep k G) (φ : W ⟶ Subgroup.resFDRep H V),
    ∃! ψ : I ⟶ V, p ≫ (Action.res (FGModuleCat k) H.subtype).map ψ = φ

theorem isInducedFDRep_iff (W : FDRep k H) (I : FDRep k G) (p : W ⟶ Subgroup.resFDRep H I) :
    IsInducedFDRep W I p ↔ ∀ (V : FDRep k G) (φ : W ⟶ Subgroup.resFDRep H V),
      ∃! ψ : I ⟶ V, p ≫ (Action.res (FGModuleCat k) H.subtype).map ψ = φ := by rfl

/-- **Existence and universal property of `(Ind_H^G(W), inducedFDRepEmbedding W)`**. -/
theorem isInducedFDRep_indFDRep [H.FiniteIndex] (W : FDRep k H) :
    IsInducedFDRep W (TauCeti.indFDRep W) (inducedFDRepEmbedding W) := fun V φ ↦ by
  simpa only [inducedFDRepEmbedding_comp_res_map] using
    (FDRep.indResFDRepHomEquiv W V).bijective.existsUnique φ

/-- Explicit linear-intertwiner form of the universal property of `Ind_H^G(W)`. -/
theorem indFDRep_universal_intertwining [H.FiniteIndex] (W : FDRep k H) (V : FDRep k G)
    (φ : Representation.IntertwiningMap W.ρ (V.ρ.comp H.subtype)) :
    ∃! ψ : Representation.IntertwiningMap (TauCeti.indFDRep W).ρ V.ρ,
      ∀ w : W, ψ ((inducedFDRepEmbedding W).hom.hom.hom w) = φ w := by
  let eW := (Rep.homLinearEquiv ((forget₂ (FDRep k H) (Rep k H)).obj W)
      ((forget₂ (FDRep k H) (Rep k H)).obj (Subgroup.resFDRep H V))).symm.trans
    (FDRep.forget₂HomLinearEquiv W (Subgroup.resFDRep H V))
  let eG := (Rep.homLinearEquiv ((forget₂ (FDRep k G) (Rep k G)).obj (TauCeti.indFDRep W))
      ((forget₂ (FDRep k G) (Rep k G)).obj V)).symm.trans
    (FDRep.forget₂HomLinearEquiv (TauCeti.indFDRep W) V)
  obtain ⟨ψ_hom, hψ, huniq⟩ := isInducedFDRep_indFDRep W V (eW φ)
  refine ⟨eG.symm ψ_hom,
    fun w ↦ LinearMap.congr_fun (congrArg (fun f : W ⟶ _ ↦ f.hom.hom.hom) hψ) w,
    fun ψ' hψ' ↦ eG.injective (huniq (eG ψ')
      (Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext hψ')))))⟩

/-- **Uniqueness of induced representations up to unique `G`-isomorphism**. -/
theorem isInducedFDRep_unique_iso {W : FDRep k H} {I₁ I₂ : FDRep k G}
    {p₁ : W ⟶ Subgroup.resFDRep H I₁} {p₂ : W ⟶ Subgroup.resFDRep H I₂}
    (h₁ : IsInducedFDRep W I₁ p₁) (h₂ : IsInducedFDRep W I₂ p₂) :
    ∃! e : I₁ ≅ I₂, p₁ ≫ (Action.res (FGModuleCat k) H.subtype).map e.hom = p₂ := by
  obtain ⟨f, hf, hf_uniq⟩ := h₁ I₂ p₂
  obtain ⟨g, hg, _⟩ := h₂ I₁ p₁
  have hfg : f ≫ g = 𝟙 I₁ := (h₁ I₁ p₁).unique
    (by rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hf, hg])
    (by rw [CategoryTheory.Functor.map_id, Category.comp_id])
  have hgf : g ≫ f = 𝟙 I₂ := (h₂ I₂ p₂).unique
    (by rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hg, hf])
    (by rw [CategoryTheory.Functor.map_id, Category.comp_id])
  exact ⟨{ hom := f, inv := g, hom_inv_id := hfg, inv_hom_id := hgf }, hf,
    fun e he ↦ CategoryTheory.Iso.ext (hf_uniq e.hom he)⟩

end RestrictionAndInduction

end Papers.arxiv_2501_01136

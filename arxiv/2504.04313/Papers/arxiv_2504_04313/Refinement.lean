module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Z. Feng, "The Math Teaching Atlas:
   Trails, Anchors, and Compass in Action", arXiv:2504.04313 (v3),
   https://arxiv.org/abs/2504.04313v3, DOI: https://doi.org/10.5642/jhummath.ZXTF5739. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04313.RouteGraph

/-!
# Routeway Refinement, Presentation-Equivalence, and Irreducible Refinements

This module formalizes Section 4.2 of Ivan Z. Feng,
*The Math Teaching Atlas: Trails, Anchors, and Compass in Action* (`arXiv:2504.04313v3`):

1. **Routeway refinement (`Refines`)**:
   replacing zero or more route units `x \xRightarrow{p} y` in a routeway `γ` by nonempty finite
   routeways from `x` to `y`.
2. **Length monotonicity and preorder structure**:
   refinement never decreases routeway length (`Refines.length_le`), is reflexive (`Refines.refl`)
   and transitive (`Refines.trans`), respects concatenation (`Refines.comp`), and equips
   `Routeway W T a b` with a `Preorder` instance (`Refines.instPreorder`), while failing to be
   symmetric (`not_symmetric_refines_example`).
3. **Presentation-equivalence (`PresentationEquiv`)**:
   mutual refinement `γ ⪯ η ∧ η ⪯ γ` forms an equivalence relation (`PresentationEquiv.equivalence`)
   and `Setoid` on `Routeway W T a b`.
4. **Existence of `B`-irreducible refinements**:
   concatenation preserves `B`-irreducibility (`IsIrreducibleRouteway.comp_iff`), and every finite
   routeway `γ` whose individual route units each admit a `B`-irreducible refinement admits a
   global `B`-irreducible refinement (`exists_irreducible_refinement`).

## Main declarations

- `Refines`, `Refines.length_le`, `Refines.refl`, `Refines.comp`, `Refines.trans`,
  `Refines.instPreorder`
- `PresentationEquiv`, `PresentationEquiv.equivalence`, `PresentationEquiv.instSetoid`
- `IsIrreducibleRouteway.comp_iff`, `exists_irreducible_refinement`
- `not_symmetric_refines_example`

## Source correspondence

- `main.tex` (`arXiv:2504.04313v3`):
  - `\label{def:refinement}`: `Refines`.
  - Section 4.2 Remark (`\ell(\gamma) \le \ell(\eta)`): `Refines.length_le`.
  - `\label{lem:refinement-preorder}`: `Refines.refl`, `Refines.trans`, `Refines.instPreorder`.
  - Section 4.2 Example ("Refinement is not symmetric"): `not_symmetric_refines_example`.
  - `\label{def:presentation-equivalence}`: `PresentationEquiv`, `PresentationEquiv.equivalence`,
    `PresentationEquiv.instSetoid`.
  - `\label{lem:concat-irreducible}`: `IsIrreducibleRouteway.comp_iff`.
  - `\label{thm:irreducible-refinement}`: `exists_irreducible_refinement`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_04313

universe u v

section Refinement

variable {W : Type u} {T : Type v}

/-- **Routeway refinement**: `Refines γ η` (`γ ⪯ η`) holds when `η`
is obtained from `γ` by replacing each route unit `x \xRightarrow{p} y` of `γ` with a nonempty
finite routeway from `x` to `y`. -/
inductive Refines : ∀ {a b : UniversalRouteQuiver W T},
    Routeway W T a b → Routeway W T a b → Prop
  | nil {a : UniversalRouteQuiver W T} :
      Refines (.nil : Routeway W T a a) (.nil : Routeway W T a a)
  | cons {a x y : UniversalRouteQuiver W T} {γ η : Routeway W T a x}
      {e : x ⟶ y} {σ : Routeway W T x y} :
      Refines γ η → 0 < σ.length → Refines (γ.cons e) (η.comp σ)

namespace Refines

@[simp]
theorem nil_iff {a : UniversalRouteQuiver W T} (η : Routeway W T a a) :
    Refines (.nil : Routeway W T a a) η ↔ η = .nil := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .nil

/-- **Refinement never shortens a routeway** (Section 4.2 Remark): if `γ ⪯ η`, then
`γ.length ≤ η.length`. -/
theorem length_le {a b : UniversalRouteQuiver W T} {γ η : Routeway W T a b} (h : Refines γ η) :
    γ.length ≤ η.length := by
  induction h with
  | nil => exact le_rfl
  | cons _ hσ ih =>
    simp only [Quiver.Path.length_cons, Quiver.Path.length_comp]
    omega

/-- Refinement is reflexive. -/
theorem refl {a b : UniversalRouteQuiver W T} (γ : Routeway W T a b) : Refines γ γ := by
  induction γ with
  | nil => exact .nil
  | cons γ' e ih =>
    rw [← Quiver.Path.comp_toPath_eq_cons]
    exact Refines.cons ih (by simp)

/-- Refinement is compatible with routeway concatenation. -/
theorem comp {a b c : UniversalRouteQuiver W T}
    {γ₁ η₁ : Routeway W T a b} {γ₂ η₂ : Routeway W T b c}
    (h₁ : Refines γ₁ η₁) (h₂ : Refines γ₂ η₂) :
    Refines (γ₁.comp γ₂) (η₁.comp η₂) := by
  induction γ₂ with
  | nil =>
    rw [nil_iff] at h₂
    subst h₂
    simpa using h₁
  | cons γ₂' e ih =>
    cases h₂ with
    | cons h₂' hσ =>
      rw [Quiver.Path.comp_cons, ← Quiver.Path.comp_assoc]
      exact Refines.cons (ih h₂') hσ

private theorem exists_comp_of_comp {a b c : UniversalRouteQuiver W T}
    {γ₁ : Routeway W T a b} {γ₂ : Routeway W T b c} {θ : Routeway W T a c}
    (h : Refines (γ₁.comp γ₂) θ) :
    ∃ (θ₁ : Routeway W T a b) (θ₂ : Routeway W T b c),
      θ = θ₁.comp θ₂ ∧ Refines γ₁ θ₁ ∧ Refines γ₂ θ₂ := by
  induction γ₂ with
  | nil =>
    refine ⟨θ, .nil, by simp, by simpa using h, .nil⟩
  | cons γ₂' e ih =>
    rw [Quiver.Path.comp_cons] at h
    cases h with
    | @cons _ _ _ _ _ σ h₀ hσ =>
      obtain ⟨θ₁, θ₂', rfl, hθ₁, hθ₂'⟩ := ih h₀
      refine ⟨θ₁, θ₂'.comp σ, by simp [Quiver.Path.comp_assoc], hθ₁, Refines.cons hθ₂' hσ⟩

/-- Refinement is transitive. -/
theorem trans {a b : UniversalRouteQuiver W T} {γ η θ : Routeway W T a b}
    (h₁ : Refines γ η) (h₂ : Refines η θ) : Refines γ θ := by
  induction h₁ with
  | nil =>
    rw [nil_iff] at h₂
    subst h₂
    exact .nil
  | cons _ hσ ih =>
    obtain ⟨θ₁, θ₂, rfl, hθ₁, hθ₂⟩ := exists_comp_of_comp h₂
    have hθ₂_pos : 0 < θ₂.length := lt_of_lt_of_le hσ hθ₂.length_le
    exact Refines.cons (ih hθ₁) hθ₂_pos

/-- Refinement equips `Routeway W T a b` with a `Preorder`. -/
@[instance_reducible]
def instPreorder (a b : UniversalRouteQuiver W T) : Preorder (Routeway W T a b) where
  le := Refines
  le_refl := refl
  le_trans _ _ _ := trans

end Refines

/-! ### Presentation-Equivalence -/

/-- Two routeways `γ` and `η` with the same starting point and destination are
**presentation-equivalent** if `γ ⪯ η` and `η ⪯ γ`. -/
def PresentationEquiv {a b : UniversalRouteQuiver W T} (γ η : Routeway W T a b) : Prop :=
  Refines γ η ∧ Refines η γ

theorem presentationEquiv_def {a b : UniversalRouteQuiver W T} (γ η : Routeway W T a b) :
    PresentationEquiv γ η ↔ Refines γ η ∧ Refines η γ :=
  Iff.rfl

namespace PresentationEquiv

theorem refl {a b : UniversalRouteQuiver W T} (γ : Routeway W T a b) : PresentationEquiv γ γ :=
  ⟨Refines.refl γ, Refines.refl γ⟩

theorem symm {a b : UniversalRouteQuiver W T} {γ η : Routeway W T a b}
    (h : PresentationEquiv γ η) : PresentationEquiv η γ :=
  ⟨h.2, h.1⟩

theorem trans {a b : UniversalRouteQuiver W T} {γ η θ : Routeway W T a b}
    (h₁ : PresentationEquiv γ η) (h₂ : PresentationEquiv η θ) :
    PresentationEquiv γ θ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Presentation-equivalence is an equivalence relation on `Routeway W T a b`. -/
theorem equivalence (a b : UniversalRouteQuiver W T) :
    Equivalence (@PresentationEquiv W T a b) where
  refl := refl
  symm := symm
  trans := trans

/-- `Setoid` on `Routeway W T a b` induced by presentation-equivalence. -/
@[instance_reducible]
def instSetoid (a b : UniversalRouteQuiver W T) : Setoid (Routeway W T a b) where
  r := PresentationEquiv
  iseqv := equivalence a b

theorem length_eq {a b : UniversalRouteQuiver W T} {γ η : Routeway W T a b}
    (h : PresentationEquiv γ η) : γ.length = η.length :=
  le_antisymm h.1.length_le h.2.length_le

end PresentationEquiv

/-! ### Concatenation and Existence of Irreducible Refinements -/

/-- **Concatenation preserves irreducibility**: a concatenated
routeway `η₁.comp η₂` is `B`-irreducible if and only if both `η₁` and `η₂` are `B`-irreducible. -/
theorem IsIrreducibleRouteway.comp_iff (singleStep : T → W → W → Prop) (B : Set T)
    {a b c : UniversalRouteQuiver W T} (η₁ : Routeway W T a b) (η₂ : Routeway W T b c) :
    IsIrreducibleRouteway singleStep B (η₁.comp η₂) ↔
      IsIrreducibleRouteway singleStep B η₁ ∧ IsIrreducibleRouteway singleStep B η₂ := by
  induction η₂ with
  | nil => simp
  | cons η₂' e ih =>
    simp only [Quiver.Path.comp_cons, isIrreducibleRouteway_cons, ih]
    tauto

/-- Predicate stating that every individual route unit appearing in a routeway `γ` satisfies
`P`. -/
inductive ForallUnits (P : ∀ {x y : UniversalRouteQuiver W T}, (x ⟶ y) → Prop) :
    ∀ {a b : UniversalRouteQuiver W T}, Routeway W T a b → Prop
  | nil {a : UniversalRouteQuiver W T} :
      ForallUnits P (.nil : Routeway W T a a)
  | cons {a b c : UniversalRouteQuiver W T} {γ : Routeway W T a b} {e : b ⟶ c} :
      ForallUnits P γ → P e → ForallUnits P (γ.cons e)

@[simp]
theorem forallUnits_nil (P : ∀ {x y : UniversalRouteQuiver W T}, (x ⟶ y) → Prop)
    (a : UniversalRouteQuiver W T) :
    ForallUnits P (.nil : Routeway W T a a) :=
  .nil

@[simp]
theorem forallUnits_cons (P : ∀ {x y : UniversalRouteQuiver W T}, (x ⟶ y) → Prop)
    {a b c : UniversalRouteQuiver W T} (γ : Routeway W T a b) (e : b ⟶ c) :
    ForallUnits P (γ.cons e) ↔ ForallUnits P γ ∧ P e := by
  constructor
  · intro h
    cases h with
    | cons hγ he => exact ⟨hγ, he⟩
  · rintro ⟨hγ, he⟩
    exact .cons hγ he

@[simp]
theorem forallUnits_toPath (P : ∀ {x y : UniversalRouteQuiver W T}, (x ⟶ y) → Prop)
    {a b : UniversalRouteQuiver W T} (e : a ⟶ b) :
    ForallUnits P e.toPath ↔ P e := by
  simp [Quiver.Hom.toPath]

/-- **Existence of irreducible refinement**: if `γ` is a
finite routeway whose individual route units `e` appearing in `γ` each admit a `B`-irreducible
refinement `e.toPath ⪯ η_e`, then `γ` admits a global `B`-irreducible refinement. -/
theorem exists_irreducible_refinement (singleStep : T → W → W → Prop) (B : Set T)
    {a b : UniversalRouteQuiver W T} (γ : Routeway W T a b)
    (href : ForallUnits (fun {x y} (e : x ⟶ y) ↦
      ∃ η_e : Routeway W T x y,
        IsIrreducibleRouteway singleStep B η_e ∧ Refines e.toPath η_e) γ) :
    ∃ η : Routeway W T a b,
      IsIrreducibleRouteway singleStep B η ∧ Refines γ η := by
  induction γ with
  | nil =>
    exact ⟨.nil, .nil, .nil⟩
  | cons γ' e ih =>
    rw [forallUnits_cons] at href
    obtain ⟨η', hη'_irr, hη'_ref⟩ := ih href.1
    obtain ⟨η_e, hηe_irr, hηe_ref⟩ := href.2
    have hηe_pos : 0 < η_e.length := by
      have hlen : (e.toPath : Routeway W T _ _).length ≤ η_e.length := hηe_ref.length_le
      simp only [Quiver.Path.length_toPath] at hlen
      omega
    refine ⟨η'.comp η_e, ?_, Refines.cons hη'_ref hηe_pos⟩
    exact (IsIrreducibleRouteway.comp_iff singleStep B η' η_e).2 ⟨hη'_irr, hηe_irr⟩

/-! ### Non-Symmetry Counterexample (Section 4.2 Example) -/

/-- **Refinement is not symmetric** (Section 4.2 Example): on `Fin 3`, the one-step routeway
`0 \xRightarrow{0} 2` refines to the two-step routeway `0 \xRightarrow{1} 1 \xRightarrow{2} 2`,
whereas the two-step routeway cannot refine to the one-step routeway. -/
theorem not_symmetric_refines_example :
    ∃ (γ η : Routeway (Fin 3) (Fin 3)
      (UniversalRouteQuiver.equiv.symm 0) (UniversalRouteQuiver.equiv.symm 2)),
      Refines γ η ∧ ¬ Refines η γ := by
  let v0 : UniversalRouteQuiver (Fin 3) (Fin 3) := UniversalRouteQuiver.equiv.symm 0
  let v1 : UniversalRouteQuiver (Fin 3) (Fin 3) := UniversalRouteQuiver.equiv.symm 1
  let v2 : UniversalRouteQuiver (Fin 3) (Fin 3) := UniversalRouteQuiver.equiv.symm 2
  let e02 : v0 ⟶ v2 := some 0
  let e01 : v0 ⟶ v1 := some 1
  let e12 : v1 ⟶ v2 := some 2
  let γ : Routeway (Fin 3) (Fin 3) v0 v2 := e02.toPath
  let η : Routeway (Fin 3) (Fin 3) v0 v2 := e01.toPath.cons e12
  refine ⟨γ, η, ?_, ?_⟩
  · have hη : η = (Quiver.Path.nil : Routeway (Fin 3) (Fin 3) v0 v0).comp η := by simp
    rw [hη]
    exact Refines.cons .nil (by simp [η])
  · intro hrev
    have hlen : η.length ≤ γ.length := hrev.length_le
    simp [γ, η] at hlen

end Refinement

end Papers.arxiv_2504_04313

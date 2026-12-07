module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Purdy, Stefania Damato, "Distributive
   Laws of Monadic Containers", arXiv:2503.17191 (v2), https://arxiv.org/abs/2503.17191v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Functor.PolynomialFunctor.Dirichlet
public import PaperLib.CategoryTheory.Functor.PolynomialFunctor.FreeMonad
public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.PFunctor.Univariate.Basic

/-!
# Containers, Monadic Containers, and Sigma-Universes

Formalization of Section 3 (`mainmatter/monadic-cont.tex`) of Chris Purdy
and Stefania Damato, *"Distributive Laws of Monadic Containers"* (`arXiv:2503.17191v2`), using
Mathlib's `PFunctor` as the canonical carrier for containers `S ◁ P`, `PFunctor.Lens` and
`PFunctor.id` from `PaperLib.CategoryTheory.PolynomialFunctor.{FreeMonad,Dirichlet}` as the
canonical container morphisms and unit container, and `CategoryTheory.Monad (Type u)` for their
monad interpretations.

## Main declarations

- `Papers.arxiv_2503_17191.ContainerHom`: container morphisms `(u ◁ f) : (S ◁ P) → (T ◁ Q)`
  (abbreviation for `PFunctor.Lens`), functorial action on types, and equivalence with natural
  transformations `ContainerHom.equivNatTrans`.
- `Papers.arxiv_2503_17191.unitContainer` (abbreviation for `PFunctor.id`),
  `Papers.arxiv_2503_17191.coprodContainer`, `Papers.arxiv_2503_17191.maybeContainer`,
  `Papers.arxiv_2503_17191.listContainer`, `Papers.arxiv_2503_17191.tailContainerHom`,
  `Papers.arxiv_2503_17191.stateContainer`, `Papers.arxiv_2503_17191.constPUnitContainer`,
  `Papers.arxiv_2503_17191.readerContainer`: canonical container constructions from
  `mainmatter/monadic-cont.tex`.
- `Papers.arxiv_2503_17191.MonadicContainer`: monadic containers `(S ◁ P, ι, σ, pr)` (lax
  `Σ`-universes).
- `Papers.arxiv_2503_17191.MonadicContainerHom`: morphisms of monadic containers and their
  induced monad morphisms.
- `Papers.arxiv_2503_17191.MonadicContainer.toMonad`: monad interpretation
  `⟦S ◁ P, ι, σ, pr⟧^mc : CategoryTheory.Monad (Type u)`.
- `Papers.arxiv_2503_17191.SigmaUniverse`: `(1, Σ)`-type universes.

## Source correspondence

- `mainmatter/monadic-cont.tex`:
  - Container & container morphism definitions (`mainmatter/monadic-cont.tex:9,29`): `PFunctor`,
    `ContainerHom`, `ContainerHom.equivNatTrans`.
  - Container examples (`mainmatter/monadic-cont.tex:13,23,38`): `maybeContainer`, `listContainer`,
    `tailContainerHom`.
  - Container composition (Definition 3.7, `mainmatter/monadic-cont.tex:65`):
    `PFunctor.comp`.
  - Monadic container (Definition 3.8, `mainmatter/monadic-cont.tex:78`): `MonadicContainer`.
  - Monad interpretation (Definition 3.9, `mainmatter/monadic-cont.tex:116`):
    `MonadicContainer.toMonad`.
  - `Σ`-universe (Definition 3.10, `mainmatter/monadic-cont.tex:126`): `SigmaUniverse`.
- `mainmatter/composite-monad-cont.tex:14`: `MonadicContainerHom`.
-/

public section

namespace Papers.arxiv_2503_17191

open CategoryTheory

universe u v uA uB uA₁ uB₁ uA₂ uB₂ uA₃ uB₃

/-! ### 1. Container morphisms and functorial interpretation -/

/-- A container morphism `(u ◁ f) : C₁ → C₂` between containers `C₁ = S ◁ P` and `C₂ = T ◁ Q`,
consisting of a shape map `fwd : S → T` and a contravariant family of position maps
`bwd : ∀ s : S, Q (fwd s) → P s`, realized canonically via `PFunctor.Lens`. -/
abbrev ContainerHom (C₁ : PFunctor.{uA₁, uB₁}) (C₂ : PFunctor.{uA₂, uB₂}) :
    Type (max uA₁ uB₁ uA₂ uB₂) :=
  PaperLib.PFunctor.Lens C₁ C₂

namespace ContainerHom

/-- Action `⟦u ◁ f⟧_X : C₁.Obj X → C₂.Obj X` of a container morphism on a type `X`. -/
@[expose]
def app {C₁ : PFunctor.{uA₁, uB₁}} {C₂ : PFunctor.{uA₂, uB₂}}
    (φ : ContainerHom C₁ C₂) (X : Type v) (x : C₁.Obj X) : C₂.Obj X :=
  .mk (φ.fwd x.1) (x.2 ∘ φ.bwd x.1)

@[simp]
lemma app_mk {C₁ : PFunctor.{uA₁, uB₁}} {C₂ : PFunctor.{uA₂, uB₂}}
    (φ : ContainerHom C₁ C₂) {X : Type v} (s : C₁.A) (g : C₁.B s → X) :
    app φ X (.mk s g) = .mk (φ.fwd s) (g ∘ φ.bwd s) :=
  rfl

@[simp]
lemma app_id (C : PFunctor.{uA, uB}) (X : Type v) (x : C.Obj X) :
    app (PaperLib.PFunctor.Lens.id C) X x = x :=
  rfl

@[simp]
lemma app_comp {C₁ : PFunctor.{uA₁, uB₁}} {C₂ : PFunctor.{uA₂, uB₂}} {C₃ : PFunctor.{uA₃, uB₃}}
    (ψ : ContainerHom C₂ C₃) (φ : ContainerHom C₁ C₂) (X : Type v) (x : C₁.Obj X) :
    app (PaperLib.PFunctor.Lens.comp ψ φ) X x = app ψ X (app φ X x) :=
  rfl

/-- Naturality of `ContainerHom.app` with respect to `PFunctor.map`. -/
lemma naturality {C₁ : PFunctor.{uA₁, uB₁}} {C₂ : PFunctor.{uA₂, uB₂}}
    (φ : ContainerHom C₁ C₂) {X : Type v} {Y : Type u} (g : X → Y) (x : C₁.Obj X) :
    C₂.map g (app φ X x) = app φ Y (C₁.map g x) :=
  rfl

end ContainerHom

/-- Interpret a container `C : PFunctor.{u, u}` as an endofunctor `Type u ⥤ Type u`. -/
@[expose, simps obj]
def containerFunctor (C : PFunctor.{u, u}) : Type u ⥤ Type u where
  obj X := C.Obj X
  map f := ↾(C.map f)
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma containerFunctor_map_apply (C : PFunctor.{u, u}) {X Y : Type u} (f : X ⟶ Y) (x : C.Obj X) :
    (dsimp% (containerFunctor C).map f x) = C.map f x :=
  rfl

namespace ContainerHom

/-- Natural transformation `containerFunctor C₁ ⟶ containerFunctor C₂` induced by a container
morphism `φ : ContainerHom C₁ C₂`. -/
@[expose, simps]
def toNatTrans {C₁ C₂ : PFunctor.{u, u}} (φ : ContainerHom C₁ C₂) :
    containerFunctor C₁ ⟶ containerFunctor C₂ where
  app X := ↾(ContainerHom.app φ X)
  naturality _ _ _ := rfl

@[simp]
lemma toNatTrans_id (C : PFunctor.{u, u}) :
    toNatTrans (PaperLib.PFunctor.Lens.id C) = 𝟙 (containerFunctor C) :=
  rfl

@[simp]
lemma toNatTrans_comp {C₁ C₂ C₃ : PFunctor.{u, u}}
    (ψ : ContainerHom C₂ C₃) (φ : ContainerHom C₁ C₂) :
    toNatTrans (ψ.comp φ) = toNatTrans φ ≫ toNatTrans ψ :=
  rfl

/-- Full faithfulness of container interpretation: container morphisms `C₁ → C₂` are in natural
bijection with natural transformations `containerFunctor C₁ ⟶ containerFunctor C₂`. -/
@[expose]
def equivNatTrans (C₁ C₂ : PFunctor.{u, u}) :
    ContainerHom C₁ C₂ ≃ (containerFunctor C₁ ⟶ containerFunctor C₂) where
  toFun φ := toNatTrans φ
  invFun η :=
    { fwd s := (dsimp% η.app (C₁.B s) (.mk s _root_.id)).1
      bwd s := (dsimp% η.app (C₁.B s) (.mk s _root_.id)).2 }
  left_inv φ := by
    cases φ
    rfl
  right_inv η := by
    ext X ⟨s, g⟩
    have hnat := congrArg (fun k ↦ k (.mk s _root_.id)) (η.naturality (↾g))
    exact hnat.symm

@[simp]
lemma equivNatTrans_apply (C₁ C₂ : PFunctor.{u, u}) (φ : ContainerHom C₁ C₂) :
    equivNatTrans C₁ C₂ φ = toNatTrans φ :=
  rfl

@[simp]
lemma equivNatTrans_symm_apply (C₁ C₂ : PFunctor.{u, u})
    (η : containerFunctor C₁ ⟶ containerFunctor C₂) :
    (equivNatTrans C₁ C₂).symm η =
      { fwd s := (dsimp% η.app (C₁.B s) (.mk s _root_.id)).1
        bwd s := (dsimp% η.app (C₁.B s) (.mk s _root_.id)).2 } :=
  rfl

end ContainerHom

/-! ### 2. Standard container examples -/

/-- The unit container `⊤ ◁ (λ_. ⊤)` representing the identity functor, realized canonically via
`PFunctor.id`. -/
abbrev unitContainer : PFunctor.{u, u} :=
  PaperLib.PFunctor.id.{u}

/-- The coproduct (exception) container `(⊤ + E) ◁ Tr`, where `Tr (inl *) = ⊤` and
`Tr (inr e) = ⊥`. -/
abbrev coprodContainer (E : Type u) : PFunctor.{u, u} where
  A := PUnit.{u + 1} ⊕ E
  B
    | .inl _ => PUnit.{u + 1}
    | .inr _ => PEmpty.{u + 1}

@[simp]
lemma coprodContainer_A (E : Type u) : (coprodContainer E).A = (PUnit.{u + 1} ⊕ E) :=
  rfl

@[simp]
lemma coprodContainer_B_inl (E : Type u) (u : PUnit.{u + 1}) :
    (coprodContainer E).B (.inl u) = PUnit.{u + 1} :=
  rfl

@[simp]
lemma coprodContainer_B_inr (E : Type u) (e : E) :
    (coprodContainer E).B (.inr e) = PEmpty.{u + 1} :=
  rfl

/-- The maybe container `(⊤ + ⊤) ◁ Tr`, obtained as `coprodContainer PUnit.{u + 1}`.

Note on branch ordering: `mainmatter/monadic-cont.tex:15–19` defines `Maybe` positions with
`.inl` empty (`⊥`) and `.inr` unit (`⊤`), whereas Example 3.13
(`mainmatter/monadic-cont.tex:168–169`) and Example 5.5
(`mainmatter/composite-monad-cont.tex:65,79`) use `.inl` unit (`⊤`) and `.inr` empty (`⊥`).
`maybeContainer` adopts the latter convention via `coprodContainer PUnit.{u + 1}`. -/
abbrev maybeContainer : PFunctor.{u, u} :=
  coprodContainer PUnit.{u + 1}

/-- The list container `ℕ ◁ Fin`. -/
abbrev listContainer : PFunctor.{0, 0} where
  A := ℕ
  B n := Fin n

/-- Target container `(⊤ + ℕ) ◁ (inl * ↦ ⊥ | inr n ↦ Fin n)` for the list tail morphism. -/
abbrev tailTargetContainer : PFunctor.{0, 0} where
  A := PUnit.{1} ⊕ ℕ
  B
    | .inl _ => PEmpty.{1}
    | .inr n => Fin n

/-- The `tail` container morphism `listContainer → tailTargetContainer`
(`mainmatter/monadic-cont.tex:38–47`), sending `0` to `inl *` and `n + 1` to `inr n` with
position inclusion `Fin.succ`. -/
def tailContainerHom : ContainerHom listContainer tailTargetContainer where
  fwd
    | Nat.zero => .inl .unit
    | Nat.succ n => .inr n
  bwd
    | Nat.zero, p => PEmpty.elim p
    | Nat.succ _, p => p.succ

/-- The `tail` container morphism `listContainer → maybeContainer` sending `0` to `inr *`
(failure) and `n + 1` to `inl *` with position map `0 : Fin (n + 1)`. -/
def listTailToMaybeHom : ContainerHom listContainer maybeContainer where
  fwd
    | Nat.zero => .inr .unit
    | Nat.succ _ => .inl .unit
  bwd
    | Nat.zero, p => PEmpty.elim p
    | Nat.succ _, _ => ⟨0, Nat.succ_pos _⟩

/-- The state container `(S → S) ◁ (λ_. S)` for a state type `S`. -/
abbrev stateContainer (S : Type u) : PFunctor.{u, u} where
  A := S → S
  B _ := S

/-- The writer container `A ◁ (λ_. ⊤)` for a shape type `A`. -/
abbrev constPUnitContainer (A : Type u) : PFunctor.{u, u} where
  A := A
  B _ := PUnit.{u + 1}

/-- The reader container `⊤ ◁ (λ_. A)` for an environment type `A`. -/
abbrev readerContainer (A : Type u) : PFunctor.{u, u} where
  A := PUnit.{u + 1}
  B _ := A

/-! ### 3. Monadic containers and their monad interpretation -/

/-- A monadic container `(C, ι, σ, pr)` on `C = S ◁ P`, presented as a lax `Σ`-universe
(Definition `mcont` in `mainmatter/monadic-cont.tex:78`). -/
structure MonadicContainer (C : PFunctor.{uA, uB}) where
  /-- Unit shape `ι : S`. -/
  ι : C.A
  /-- Dependent sum (`container-full`) shape constructor `σ : ∀ s : S, (P s → S) → S`. -/
  σ : ∀ s : C.A, (C.B s → C.A) → C.A
  /-- Position projection `pr : P (σ s f) → Σ p : P s, P (f p)`. -/
  pr : ∀ {s : C.A} {f : C.B s → C.A}, C.B (σ s f) → Σ p : C.B s, C.B (f p)
  /-- Left unit law on shapes: `σ ι (λ_. s) = s`. -/
  left_unit_shape (s : C.A) : σ ι (fun _ ↦ s) = s
  /-- Left unit law on positions: `pr₂ p ≍ p` over `left_unit_shape s`. -/
  left_unit_pos {s : C.A} (p : C.B (σ ι (fun _ ↦ s))) :
    (pr p).2 ≍ p
  /-- Right unit law on shapes: `σ s (λ_. ι) = s`. -/
  right_unit_shape (s : C.A) : σ s (fun _ ↦ ι) = s
  /-- Right unit law on positions: `pr₁ p ≍ p` over `right_unit_shape s`. -/
  right_unit_pos {s : C.A} (p : C.B (σ s (fun _ ↦ ι))) :
    (pr p).1 ≍ p
  /-- Associativity law on shapes:
  `σ s (λ p. σ (f p) (g ∘ (p, -))) = σ (σ s f) (g ∘ pr)`. -/
  assoc_shape (s : C.A) (f : C.B s → C.A) (g : (Σ p : C.B s, C.B (f p)) → C.A) :
    σ s (fun p ↦ σ (f p) (fun p' ↦ g ⟨p, p'⟩)) = σ (σ s f) (g ∘ pr)
  /-- First associativity law on positions. -/
  assoc_pos_1 {s : C.A} {f : C.B s → C.A} {g : (Σ p : C.B s, C.B (f p)) → C.A}
    (p : C.B (σ s (fun p ↦ σ (f p) (fun p' ↦ g ⟨p, p'⟩)))) :
    (pr p).1 = (pr (pr (assoc_shape s f g ▸ p)).1).1
  /-- Second associativity law on positions (middle coordinate). -/
  assoc_pos_21 {s : C.A} {f : C.B s → C.A} {g : (Σ p : C.B s, C.B (f p)) → C.A}
    (p : C.B (σ s (fun p ↦ σ (f p) (fun p' ↦ g ⟨p, p'⟩)))) :
    (pr (pr p).2).1 ≍ (pr (pr (assoc_shape s f g ▸ p)).1).2
  /-- Third associativity law on positions (inner coordinate). -/
  assoc_pos_22 {s : C.A} {f : C.B s → C.A} {g : (Σ p : C.B s, C.B (f p)) → C.A}
    (p : C.B (σ s (fun p ↦ σ (f p) (fun p' ↦ g ⟨p, p'⟩)))) :
    (pr (pr p).2).2 ≍ (pr (assoc_shape s f g ▸ p)).2

namespace MonadicContainer

/-- Extensionality for monadic containers on the same underlying container `C`. -/
@[ext (iff := false)]
lemma ext {C : PFunctor.{uA, uB}} {M₁ M₂ : MonadicContainer C}
    (hι : M₁.ι = M₂.ι)
    (hσ : ∀ s f, M₁.σ s f = M₂.σ s f)
    (hpr : ∀ s f (p : C.B (M₁.σ s f)), M₁.pr p = M₂.pr (hσ s f ▸ p)) :
    M₁ = M₂ := by
  cases M₁ with
  | mk ι₁ σ₁ pr₁ lu_s₁ lu_p₁ ru_s₁ ru_p₁ as_s₁ as_p1₁ as_p21₁ as_p22₁ =>
  cases M₂ with
  | mk ι₂ σ₂ pr₂ lu_s₂ lu_p₂ ru_s₂ ru_p₂ as_s₂ as_p1₂ as_p21₂ as_p22₂ =>
  dsimp at hι hσ hpr
  subst hι
  have hσ_eq : σ₁ = σ₂ := funext fun s ↦ funext fun f ↦ hσ s f
  subst hσ_eq
  have hpr_eq : @pr₁ = @pr₂ := by
    funext s f p
    exact hpr s f p
  subst hpr_eq
  rfl

/-- Helper lemma relating dependent transport across `C.B` with `HEq`. -/
lemma eqRec_heq {C : PFunctor.{uA, uB}} {s₁ s₂ : C.A} (h : s₁ = s₂) (p : C.B s₁) :
    h ▸ p ≍ p := by
  subst h
  rfl

/-- Helper lemma for equality of elements of `C.Obj X` from equal shapes and `HEq` positions. -/
lemma mk_eq_of_heq {C : PFunctor.{uA, uB}} {X : Type v}
    {s₁ s₂ : C.A} {g₁ : C.B s₁ → X} {g₂ : C.B s₂ → X}
    (hs : s₁ = s₂) (hg : ∀ (p₁ : C.B s₁) (p₂ : C.B s₂), p₁ ≍ p₂ → g₁ p₁ = g₂ p₂) :
    PFunctor.Obj.mk s₁ g₁ = PFunctor.Obj.mk s₂ g₂ := by
  subst hs
  congr 1
  funext p
  exact hg p p HEq.rfl

/-- Helper lemma for dependent application equality under `Eq` on the index and `HEq` on the
fiber argument. -/
lemma app_snd_eq_of_heq {α : Type uA} {β : α → Type uB} {γ : Type v}
    (k : ∀ a : α, β a → γ) {a₁ a₂ : α} (ha : a₁ = a₂)
    {b₁ : β a₁} {b₂ : β a₂} (hb : b₁ ≍ b₂) :
    k a₁ b₁ = k a₂ b₂ := by
  subst ha
  rw [eq_of_heq hb]

/-- The monad `⟦S ◁ P, ι, σ, pr⟧^mc` on `Type u` associated to a monadic container. -/
@[expose]
def toMonad {C : PFunctor.{u, u}} (M : MonadicContainer C) : CategoryTheory.Monad (Type u) where
  toFunctor := containerFunctor C
  η :=
    { app _ := ↾fun a ↦ .mk M.ι (fun _ ↦ a)
      naturality _ _ _ := rfl }
  μ :=
    { app _ := ↾fun x ↦
        .mk (M.σ x.1 (fun p ↦ (x.2 p).1)) (fun q ↦ (x.2 (M.pr q).1).2 (M.pr q).2)
      naturality _ _ _ := rfl }
  assoc X := by
    ext ⟨s, f⟩
    change PFunctor.Obj.mk
        (M.σ s (fun p ↦ M.σ (f p).1 (fun p' ↦ ((f p).2 p').1)))
        (fun q ↦ ((f (M.pr q).1).2 (M.pr (M.pr q).2).1).2 (M.pr (M.pr q).2).2) =
      (PFunctor.Obj.mk
        (M.σ (M.σ s (fun p ↦ (f p).1)) (fun q ↦ ((f (M.pr q).1).2 (M.pr q).2).1))
        (fun q ↦ ((f (M.pr (M.pr q).1).1).2 (M.pr (M.pr q).1).2).2 (M.pr q).2) : C.Obj X)
    let h := M.assoc_shape s (fun p ↦ (f p).1) (fun pq ↦ ((f pq.1).2 pq.2).1)
    refine mk_eq_of_heq h ?_
    intro p₁ p₂ hp
    have hp₂ : p₂ = h ▸ p₁ := eq_of_heq (hp.symm.trans (eqRec_heq h p₁).symm)
    subst hp₂
    have h1 := M.assoc_pos_1 (f := fun p ↦ (f p).1) (g := fun pq ↦ ((f pq.1).2 pq.2).1) p₁
    have h21 := M.assoc_pos_21 (f := fun p ↦ (f p).1) (g := fun pq ↦ ((f pq.1).2 pq.2).1) p₁
    have h22 := M.assoc_pos_22 (f := fun p ↦ (f p).1) (g := fun pq ↦ ((f pq.1).2 pq.2).1) p₁
    refine app_snd_eq_of_heq
      (fun (ab : Σ a : C.B s, C.B (f a).1) (c : C.B ((f ab.1).2 ab.2).1) ↦
        ((f ab.1).2 ab.2).2 c)
      (Sigma.ext h1 h21) h22
  left_unit X := by
    ext ⟨s, g⟩
    change PFunctor.Obj.mk (M.σ M.ι (fun _ ↦ s)) (fun q ↦ g (M.pr q).2) =
      (PFunctor.Obj.mk s g : C.Obj X)
    refine mk_eq_of_heq (M.left_unit_shape s) ?_
    intro p₁ p₂ hp
    have h2 : (M.pr p₁).2 = p₂ := eq_of_heq ((M.left_unit_pos p₁).trans hp)
    rw [h2]
  right_unit X := by
    ext ⟨s, g⟩
    change PFunctor.Obj.mk (M.σ s (fun _ ↦ M.ι)) (fun q ↦ g (M.pr q).1) =
      (PFunctor.Obj.mk s g : C.Obj X)
    refine mk_eq_of_heq (M.right_unit_shape s) ?_
    intro p₁ p₂ hp
    have h1 : (M.pr p₁).1 = p₂ := eq_of_heq ((M.right_unit_pos p₁).trans hp)
    rw [h1]

@[simp]
lemma toMonad_obj {C : PFunctor.{u, u}} (M : MonadicContainer C) (X : Type u) :
    M.toMonad.obj X = C.Obj X :=
  rfl

@[simp]
lemma toMonad_η_app_apply {C : PFunctor.{u, u}} (M : MonadicContainer C) (X : Type u) (a : X) :
    (dsimp% M.toMonad.η.app X a) = .mk M.ι (fun _ ↦ a) :=
  rfl

@[simp]
lemma toMonad_μ_app_apply {C : PFunctor.{u, u}} (M : MonadicContainer C) (X : Type u)
    (x : C.Obj (C.Obj X)) :
    (dsimp% M.toMonad.μ.app X x) =
      .mk (M.σ x.1 (fun p ↦ (x.2 p).1)) (fun q ↦ (x.2 (M.pr q).1).2 (M.pr q).2) :=
  rfl

end MonadicContainer

/-- A monadic container morphism `(u ◁ f) : M₁ → M₂` between monadic containers on `C₁` and `C₂`,
preserving unit shapes, `σ`-shapes, and position projections `pr`. -/
structure MonadicContainerHom {C₁ : PFunctor.{uA₁, uB₁}} {C₂ : PFunctor.{uA₂, uB₂}}
    (M₁ : MonadicContainer C₁) (M₂ : MonadicContainer C₂) extends
    PaperLib.PFunctor.Lens C₁ C₂ where
  /-- Preservation of the unit shape `ι`. -/
  map_ι : fwd M₁.ι = M₂.ι
  /-- Preservation of `σ`-shapes. -/
  map_σ (s : C₁.A) (g : C₁.B s → C₁.A) :
    fwd (M₁.σ s g) = M₂.σ (fwd s) (fun q ↦ fwd (g (bwd s q)))
  /-- First projection compatibility. -/
  map_pr_1 {s : C₁.A} {g : C₁.B s → C₁.A} (q : C₂.B (fwd (M₁.σ s g))) :
    (M₁.pr (bwd (M₁.σ s g) q)).1 = bwd s (M₂.pr (map_σ s g ▸ q)).1
  /-- Second projection compatibility. -/
  map_pr_2 {s : C₁.A} {g : C₁.B s → C₁.A} (q : C₂.B (fwd (M₁.σ s g))) :
    (M₁.pr (bwd (M₁.σ s g) q)).2 ≍
      bwd (g (bwd s (M₂.pr (map_σ s g ▸ q)).1)) (M₂.pr (map_σ s g ▸ q)).2

namespace MonadicContainerHom

/-- Induced monad morphism `M₁.toMonad ⟶ M₂.toMonad` from a monadic container morphism. -/
@[expose]
def toMonadHom {C₁ C₂ : PFunctor.{u, u}}
    {M₁ : MonadicContainer C₁} {M₂ : MonadicContainer C₂}
    (φ : MonadicContainerHom M₁ M₂) : M₁.toMonad ⟶ M₂.toMonad where
  toNatTrans := ContainerHom.toNatTrans φ.toLens
  app_η X := by
    ext a
    exact congrArg (fun s ↦ (PFunctor.Obj.mk s (fun _ ↦ a) : C₂.Obj X)) φ.map_ι
  app_μ X := by
    ext ⟨s, g⟩
    change PFunctor.Obj.mk (φ.fwd (M₁.σ s (fun p ↦ (g p).1)))
        (fun q ↦ ((g (M₁.pr (φ.bwd _ q)).1).2 (M₁.pr (φ.bwd _ q)).2)) =
      (PFunctor.Obj.mk (M₂.σ (φ.fwd s) (fun q ↦ φ.fwd (g (φ.bwd s q)).1))
        (fun q ↦
          (g (φ.bwd s (M₂.pr q).1)).2 (φ.bwd (g (φ.bwd s (M₂.pr q).1)).1 (M₂.pr q).2)) :
        C₂.Obj X)
    let h := φ.map_σ s (fun p ↦ (g p).1)
    refine MonadicContainer.mk_eq_of_heq h ?_
    intro q₁ q₂ hq
    have hq₂ : q₂ = h ▸ q₁ := eq_of_heq (hq.symm.trans (MonadicContainer.eqRec_heq h q₁).symm)
    subst hq₂
    exact MonadicContainer.app_snd_eq_of_heq (fun p r ↦ (g p).2 r)
      (φ.map_pr_1 (g := fun p ↦ (g p).1) q₁)
      (φ.map_pr_2 (g := fun p ↦ (g p).1) q₁)

end MonadicContainerHom

/-! ### 4. Sigma-universes -/

/-- A `(1, Σ)`-type universe (`SigmaUniverse`) is a monadic container `(C, ι, σ, pr)` whose unit
position type `P ι` is equivalent to `⊤` and whose projection maps `pr : P (σ s f) → Σ p, P (f p)`
are equivalences. -/
structure SigmaUniverse (C : PFunctor.{uA, uB}) extends MonadicContainer C where
  /-- Equivalence `P ι ≃ ⊤`. -/
  un : C.B ι ≃ PUnit.{uB + 1}
  /-- Equivalence `P (σ s f) ≃ Σ p : P s, P (f p)` extending `pr`. -/
  prEquiv (s : C.A) (f : C.B s → C.A) : C.B (σ s f) ≃ Σ p : C.B s, C.B (f p)
  /-- Agreement of `prEquiv` with `pr`. -/
  prEquiv_apply {s : C.A} {f : C.B s → C.A} (p : C.B (σ s f)) : prEquiv s f p = pr p

end Papers.arxiv_2503_17191

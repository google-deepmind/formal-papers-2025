module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric M. Schmid Jr., Fernando Tohmé, and
   William Chin, "Sheaf Subcategories of Quiver Representations", arXiv:2510.23580,
   https://arxiv.org/abs/2510.23580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2510_23580.ReducedQuiver
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Comparison Equivalence and Projective Sheaves

Formalizes Sections 6.4 and 6.5 of Schmid–Tohmé–Chin (`arXiv:2510.23580`):
- `restrictPresheaf`, `extendPresheaf`, `extendRestrictIso`, `restrictExtendAdjunction`,
  `isIso_unit_iff_isSheaf_subcatTopology`, `isSheaf_extendPresheaf`, `extendToSheaf`,
  `sheafRestrictionEquiv`, and `sheafRestrictionEquivFullSubcat`
  (Theorem 6.6).
- `explicitSheafify`, `explicitSheafifyAdjunction`, `instHasSheafifySubcatTopology`,
  `presheafToSheafIsoExplicit`, and `sheafifiedYoneda`.
- Corollary 6.7(a)–(c):
  - (a) `sheafRestrictionEquivSheafifiedYonedaIso`, `projective_sheafifiedYoneda_of_mem`,
    `sheafifiedYoneda_generates`, and `enoughProjectives_sheaf_subcatTopology`;
  - (b) `sheafifiedYonedaIsoCoproductOfNotMem`, `projective_sheafifiedYoneda_of_not_mem`,
    and `isInitialSheafifiedYonedaOfIsEmptyRedPath`;
  - (c) `projective_presheaf_paths_iff_exists_coproduct_yoneda` and
    `projective_sheaf_subcatTopology_iff_exists_coproduct_sheafifiedYoneda`.
-/

namespace Papers.arxiv_2510_23580

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite Quiver TauCeti

universe u v u₁ v₁ w'

section PathBridgeExtra

/-- Morphism `ofVertex u ⟶ z` in `Paths R` from `Path u (toVertex z)`. -/
@[expose] def ofVertexToHom {R : Type u₁} [Quiver.{v₁} R] {u : R} {z : Paths R}
    (p : Path u (toVertex z)) : ofVertex u ⟶ z := p

theorem ofVertexToHom_comp {R : Type u₁} [Quiver.{v₁} R] {u : R} {z₁ z₂ : Paths R}
    (p : Path u (toVertex z₁)) (f : z₁ ⟶ z₂) :
    ofVertexToHom p ≫ f = ofVertexToHom (p.comp (homToPath f)) := rfl

theorem pathToHom_comp_ofVertexToHom {R : Type u₁} [Quiver.{v₁} R] {u₁ u₂ : R} {z : Paths R}
    (p : Path u₁ u₂) (q : Path u₂ (toVertex z)) :
    pathToHom p ≫ ofVertexToHom q = ofVertexToHom (p.comp q) := rfl

@[simp]
theorem ofVertexToHom_nil_ofVertex {R : Type u₁} [Quiver.{v₁} R] (u : R) :
    ofVertexToHom (z := ofVertex u) (Path.nil : Path u u) = 𝟙 (ofVertex u) := rfl

theorem homToOfVertex_nil_comp_ofVertexToHom_nil {R : Type u₁} [Quiver.{v₁} R] (z : Paths R) :
    homToOfVertex (z := z) (Path.nil : Path (toVertex z) (toVertex z)) ≫
      ofVertexToHom (u := toVertex z) (z := z) (Path.nil : Path (toVertex z) (toVertex z)) =
      𝟙 z := by
  apply homToPath_injective
  rfl

theorem ofVertexToHom_nil_comp_homToOfVertex_nil {R : Type u₁} [Quiver.{v₁} R] (z : Paths R) :
    ofVertexToHom (u := toVertex z) (z := z) (Path.nil : Path (toVertex z) (toVertex z)) ≫
      homToOfVertex (z := z) (Path.nil : Path (toVertex z) (toVertex z)) =
      𝟙 (ofVertex (toVertex z)) := by
  apply ofVertexHomToPath_injective
  rfl

end PathBridgeExtra

/-! ### Section 6.4: Theorem 6.6 (Comparison Equivalence) -/

section ComparisonEquivalence

variable {Q : Type u} [Quiver.{v} Q]

/-- Combinatorial transition step for right Kan extension along `reducedToPaths Q U`: composing a
$\Sigma$-free tail `tx : TailTo Q U x` with a path `p : Path x y` and splitting at the last
$\Sigma$-vertex visited. -/
noncomputable def extendStep (U : Set Q) {x y : Q} (tx : TailTo Q U x) (p : Path x y) :
    Σ ty : TailTo Q U y, Path tx.src ty.src :=
  let sp := splitAtLastMem U (tx.path.comp p)
  ⟨sp.1, (expandReducedPathEquiv U tx.src sp.1.src).symm sp.2.1⟩

theorem extendStep_spec (U : Set Q) {x y : Q} (tx : TailTo Q U x) (p : Path x y) :
    (expandReducedPath (extendStep U tx p).2).comp (extendStep U tx p).1.path =
      tx.path.comp p := by
  dsimp only [extendStep]
  rw [← expandReducedPathEquiv_apply (U := U),
    (expandReducedPathEquiv U tx.src _).apply_symm_apply]
  exact (splitAtLastMem U (tx.path.comp p)).2.2

@[simp]
theorem extendStep_nil (U : Set Q) {x : Q} (tx : TailTo Q U x) :
    extendStep U tx (Path.nil : Path x x) = ⟨tx, Path.nil⟩ := by
  have hspec := extendStep_spec U tx Path.nil
  rw [Path.comp_nil] at hspec
  have heq :
      (expandReducedPath (extendStep U tx Path.nil).2).comp (extendStep U tx Path.nil).1.path =
        (Path.nil : Path tx.src.val tx.src.val).comp tx.path := by
    rwa [Path.nil_comp]
  obtain ⟨ht, hp⟩ := splitAtLastMem_unique (t₁ := (extendStep U tx Path.nil).1) (t₂ := tx) heq
  rcases h_eq : extendStep U tx Path.nil with ⟨ty, P⟩
  rw [h_eq] at ht hp
  dsimp only at ht hp
  subst ht
  have hP : P = Path.nil := (expandReducedPathEquiv U ty.src ty.src).injective
    (by rw [expandReducedPathEquiv_apply, expandReducedPathEquiv_apply]; exact hp.eq)
  subst hP
  rfl

theorem extendStep_comp (U : Set Q) {x y z : Q} (tx : TailTo Q U x)
    (p₁ : Path x y) (p₂ : Path y z) :
    extendStep U tx (p₁.comp p₂) =
      ⟨(extendStep U (extendStep U tx p₁).1 p₂).1,
       (extendStep U tx p₁).2.comp (extendStep U (extendStep U tx p₁).1 p₂).2⟩ := by
  let s₁ := extendStep U tx p₁
  let s₂ := extendStep U s₁.1 p₂
  let s₁₂ := extendStep U tx (p₁.comp p₂)
  have hspec₁ : (expandReducedPath s₁.2).comp s₁.1.path = tx.path.comp p₁ :=
    extendStep_spec U tx p₁
  have hspec₂ : (expandReducedPath s₂.2).comp s₂.1.path = s₁.1.path.comp p₂ :=
    extendStep_spec U s₁.1 p₂
  have hspec₁₂ : (expandReducedPath s₁₂.2).comp s₁₂.1.path = tx.path.comp (p₁.comp p₂) :=
    extendStep_spec U tx (p₁.comp p₂)
  have heq :
      (expandReducedPath s₁₂.2).comp s₁₂.1.path =
        (expandReducedPath (s₁.2.comp s₂.2)).comp s₂.1.path := calc
    (expandReducedPath s₁₂.2).comp s₁₂.1.path
      = tx.path.comp (p₁.comp p₂) := hspec₁₂
    _ = (tx.path.comp p₁).comp p₂ := (Path.comp_assoc _ _ _).symm
    _ = ((expandReducedPath s₁.2).comp s₁.1.path).comp p₂ := by rw [hspec₁]
    _ = (expandReducedPath s₁.2).comp (s₁.1.path.comp p₂) := Path.comp_assoc _ _ _
    _ = (expandReducedPath s₁.2).comp ((expandReducedPath s₂.2).comp s₂.1.path) := by rw [hspec₂]
    _ = ((expandReducedPath s₁.2).comp (expandReducedPath s₂.2)).comp s₂.1.path :=
        (Path.comp_assoc _ _ _).symm
    _ = (expandReducedPath (s₁.2.comp s₂.2)).comp s₂.1.path := by rw [expandReducedPath_comp]
  obtain ⟨ht, hp⟩ := splitAtLastMem_unique (t₁ := s₁₂.1) (t₂ := s₂.1) heq
  change s₁₂ = ⟨s₂.1, s₁.2.comp s₂.2⟩
  rcases h_eq : s₁₂ with ⟨t₁₂, P₁₂⟩
  rw [h_eq] at ht hp
  dsimp only at ht hp
  subst ht
  have hP : P₁₂ = s₁.2.comp s₂.2 :=
    (expandReducedPathEquiv U tx.src s₂.1.src).injective
      (by rw [expandReducedPathEquiv_apply, expandReducedPathEquiv_apply]; exact hp.eq)
  subst hP
  rfl

theorem extendStep_tailToOfMem (U : Set Q) {w : Q} (t : TailTo Q U w) :
    extendStep U (tailToOfMem t.src.prop) t.path = ⟨t, Path.nil⟩ := by
  rcases t with ⟨⟨u, hu⟩, p, hdisj⟩
  have hspec := extendStep_spec U (tailToOfMem hu) p
  dsimp only [tailToOfMem] at hspec
  rw [Path.nil_comp] at hspec
  have heq :
      (expandReducedPath (extendStep U (tailToOfMem hu) p).2).comp
          (extendStep U (tailToOfMem hu) p).1.path =
        (Path.nil : Path u u).comp p := by
    rwa [Path.nil_comp]
  obtain ⟨ht, hp⟩ := splitAtLastMem_unique
    (t₁ := (extendStep U (tailToOfMem hu) p).1) (t₂ := ⟨⟨u, hu⟩, p, hdisj⟩) heq
  rcases h_eq : extendStep U (tailToOfMem hu) p with ⟨ty, P⟩
  rw [h_eq] at ht hp
  dsimp only [tailToOfMem] at P ht hp ⊢
  subst ht
  let u₀ : ReducedQuiver Q U := ⟨u, hu⟩
  have hP : P = (Path.nil : Path u₀ u₀) :=
    (expandReducedPathEquiv U u₀ u₀).injective
      (((expandReducedPathEquiv_apply P).trans hp.eq).trans
        (expandReducedPathEquiv_apply (Path.nil : Path u₀ u₀)).symm)
  subst hP
  rfl

theorem extendStep_of_mem_mem (U : Set Q) {u₁ u₂ : ReducedQuiver Q U} (P : Path u₁ u₂) :
    extendStep U (tailToOfMem u₁.prop) (expandReducedPath P) =
      ⟨tailToOfMem u₂.prop, P⟩ := by
  rcases u₁ with ⟨v₁, hv₁⟩
  rcases u₂ with ⟨v₂, hv₂⟩
  have hspec := extendStep_spec U (tailToOfMem hv₁) (expandReducedPath P)
  dsimp only [tailToOfMem] at hspec
  rw [Path.nil_comp] at hspec
  have heq :
      (expandReducedPath (extendStep U (tailToOfMem hv₁) (expandReducedPath P)).2).comp
          (extendStep U (tailToOfMem hv₁) (expandReducedPath P)).1.path =
        (expandReducedPath P).comp (tailToOfMem hv₂).path := by
    dsimp only [tailToOfMem]
    rwa [Path.comp_nil]
  obtain ⟨ht, hp⟩ := splitAtLastMem_unique
    (t₁ := (extendStep U (tailToOfMem hv₁) (expandReducedPath P)).1)
    (t₂ := tailToOfMem hv₂) heq
  rcases h_eq : extendStep U (tailToOfMem hv₁) (expandReducedPath P) with ⟨ty, P'⟩
  rw [h_eq] at ht hp
  dsimp only [tailToOfMem] at P' ht hp ⊢
  subst ht
  let w₁ : ReducedQuiver Q U := ⟨v₁, hv₁⟩
  let w₂ : ReducedQuiver Q U := ⟨v₂, hv₂⟩
  have hP : P' = P :=
    (expandReducedPathEquiv U w₁ w₂).injective
      (((expandReducedPathEquiv_apply P').trans hp.eq).trans
        (expandReducedPathEquiv_apply P).symm)
  subst hP
  rfl

/-- Restriction functor $i^* : \mathrm{PSh}(\mathrm{Paths}(Q)) \to
\mathrm{PSh}(\mathrm{Paths}(Q_\Sigma))$ along `reducedToPaths Q U`
(Section 6.4, Theorem 6.6). -/
@[expose] def restrictPresheaf (Q : Type u) [Quiver.{v} Q] (U : Set Q) :
    ((Paths Q)ᵒᵖ ⥤ Type (max u v w')) ⥤ ((Paths (ReducedQuiver Q U))ᵒᵖ ⥤ Type (max u v w')) :=
  (whiskeringLeft _ _ _).obj (reducedToPaths Q U).op

/-- Right Kan extension functor $i_* : \mathrm{PSh}(\mathrm{Paths}(Q_\Sigma)) \to
\mathrm{PSh}(\mathrm{Paths}(Q))$ defined explicitly via `TailTo`:
$(i_* F_0)(w) = \prod_{t \in \mathrm{TailTo}(Q, \Sigma, w)} F_0(t.\mathrm{src})$
(Theorem 6.6 & lines 855–857). -/
@[expose] noncomputable def extendPresheaf (Q : Type u) [Quiver.{v} Q] (U : Set Q) :
    ((Paths (ReducedQuiver Q U))ᵒᵖ ⥤ Type (max u v w')) ⥤ ((Paths Q)ᵒᵖ ⥤ Type (max u v w')) where
  obj F₀ :=
    { obj op_v := ∀ t : TailTo Q U (toVertex op_v.unop), F₀.obj (op (ofVertex t.src))
      map {op_w op_z} f :=
        TypeCat.ofHom fun y tz ↦
          let st := extendStep U tz (homToPath f.unop)
          F₀.map (pathToHom st.2).op (y st.1)
      map_id op_v := by
        ext y t
        change F₀.map (pathToHom (extendStep U t (homToPath (𝟙 op_v.unop))).2).op
          (y (extendStep U t (homToPath (𝟙 op_v.unop))).1) = y t
        rw [homToPath_id, extendStep_nil]
        simp
      map_comp {op_w op_y op_z} f g := by
        ext y tz
        change F₀.map (pathToHom (extendStep U tz (homToPath (g.unop ≫ f.unop))).2).op
            (y (extendStep U tz (homToPath (g.unop ≫ f.unop))).1) =
          F₀.map (pathToHom (extendStep U tz (homToPath g.unop)).2).op
            (F₀.map (pathToHom (extendStep U (extendStep U tz (homToPath g.unop)).1
              (homToPath f.unop)).2).op
              (y (extendStep U (extendStep U tz (homToPath g.unop)).1 (homToPath f.unop)).1))
        rw [homToPath_comp, extendStep_comp, pathToHom_comp, op_comp, F₀.map_comp]
        rfl }
  map {F₀ G₀} η :=
    { app op_v := TypeCat.ofHom fun y t ↦ η.app (op (ofVertex t.src)) (y t)
      naturality {op_w op_z} f := by
        ext y tz
        let st := extendStep U tz (homToPath f.unop)
        exact ConcreteCategory.congr_hom (η.naturality (pathToHom st.2).op) (y st.1) }
  map_id _ := by
    ext op_v y t
    rfl
  map_comp _ _ := by
    ext op_v y t
    rfl

/-- Natural isomorphism $i^* i_* \cong \mathbf{1}_{\mathrm{PSh}(\mathrm{Paths}(Q_\Sigma))}$
witnessing that right Kan extension along the fully faithful functor `reducedToPaths Q U` splits
restriction. -/
noncomputable def extendRestrictIso (Q : Type u) [Quiver.{v} Q] (U : Set Q) :
    extendPresheaf.{u, v, w'} Q U ⋙ restrictPresheaf Q U ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun F₀ ↦ NatIso.ofComponents
      (fun op_x ↦
        let x := op_x.unop
        { hom := TypeCat.ofHom fun y ↦
            F₀.map (homToOfVertex (z := x) (Path.nil : Path (toVertex x) (toVertex x))).op
              (y (tailToOfMem (toVertex x).prop))
          inv := TypeCat.ofHom fun a t ↦
            have ht_src : t.src = toVertex x :=
              congrArg TailTo.src (tailTo_eq_of_mem (toVertex x).prop t)
            F₀.map (eqToHom (congrArg ofVertex ht_src) ≫
              ofVertexToHom (u := toVertex x) (z := x) Path.nil).op a
          hom_inv_id := by
            ext y
            funext t
            have ht : t = tailToOfMem (toVertex x).prop := tailTo_eq_of_mem (toVertex x).prop t
            subst ht
            let t₀ : TailTo Q U (toVertex x).val := tailToOfMem (toVertex x).prop
            let b₀ : F₀.obj (op (ofVertex (toVertex x))) := y t₀
            have heq_hom :
                eqToHom (congrArg ofVertex
                  (congrArg TailTo.src (tailTo_eq_of_mem (toVertex x).prop t₀))) =
                  𝟙 (ofVertex (toVertex x)) := by
              exact eqToHom_refl (ofVertex (toVertex x)) _
            have hhom :
                eqToHom (congrArg ofVertex
                  (congrArg TailTo.src (tailTo_eq_of_mem (toVertex x).prop t₀))) ≫
                  ofVertexToHom (u := toVertex x) (z := x) Path.nil =
                ofVertexToHom (u := toVertex x) (z := x) Path.nil :=
              (congrArg (· ≫ ofVertexToHom (u := toVertex x) (z := x) Path.nil) heq_hom).trans
                (Category.id_comp _)
            have htot :
                (homToOfVertex (z := x) Path.nil).op ≫
                  (eqToHom (congrArg ofVertex
                    (congrArg TailTo.src (tailTo_eq_of_mem (toVertex x).prop t₀))) ≫
                    ofVertexToHom (u := toVertex x) (z := x) Path.nil).op =
                𝟙 (op (ofVertex (toVertex x))) :=
              (congrArg ((homToOfVertex (z := x) Path.nil).op ≫ ·)
                (congrArg Quiver.Hom.op hhom)).trans
                (op_comp.symm.trans
                  ((congrArg Quiver.Hom.op (ofVertexToHom_nil_comp_homToOfVertex_nil x)).trans
                    op_id))
            exact (ConcreteCategory.congr_hom (F₀.map_comp _ _).symm b₀).trans
              (ConcreteCategory.congr_hom (congrArg F₀.map htot |>.trans (F₀.map_id _)) b₀)
          inv_hom_id := by
            ext a
            let t₀ : TailTo Q U (toVertex x).val := tailToOfMem (toVertex x).prop
            have heq_hom :
                eqToHom (congrArg ofVertex
                  (congrArg TailTo.src (tailTo_eq_of_mem (toVertex x).prop t₀))) =
                  𝟙 (ofVertex (toVertex x)) :=
              eqToHom_refl (ofVertex (toVertex x)) _
            have hhom :
                eqToHom (congrArg ofVertex
                  (congrArg TailTo.src (tailTo_eq_of_mem (toVertex x).prop t₀))) ≫
                  ofVertexToHom (u := toVertex x) (z := x) Path.nil =
                ofVertexToHom (u := toVertex x) (z := x) Path.nil :=
              (congrArg (· ≫ ofVertexToHom (u := toVertex x) (z := x) Path.nil) heq_hom).trans
                (Category.id_comp _)
            have htot :
                (eqToHom (congrArg ofVertex
                  (congrArg TailTo.src (tailTo_eq_of_mem (toVertex x).prop t₀))) ≫
                  ofVertexToHom (u := toVertex x) (z := x) Path.nil).op ≫
                  (homToOfVertex (z := x) Path.nil).op =
                𝟙 (op x) := by
              refine (congrArg (· ≫ (homToOfVertex (z := x) Path.nil).op)
                (congrArg Quiver.Hom.op hhom)).trans ?_
              rw [← op_comp, homToOfVertex_nil_comp_ofVertexToHom_nil, op_id]
            exact (ConcreteCategory.congr_hom (F₀.map_comp _ _).symm a).trans
              (ConcreteCategory.congr_hom (congrArg F₀.map htot |>.trans (F₀.map_id _)) a) })
      fun {op_x₂ op_x₁} P ↦ by
        ext y
        let x₁ := op_x₁.unop
        let x₂ := op_x₂.unop
        let y_fun : ∀ t : TailTo Q U (toVertex x₂).val, F₀.obj (op (ofVertex t.src)) := y
        have hst :
            extendStep U (tailToOfMem (toVertex x₁).prop)
              (expandReducedPath (homToPath P.unop)) =
            ⟨tailToOfMem (toVertex x₂).prop, homToPath P.unop⟩ :=
          extendStep_of_mem_mem U (homToPath P.unop)
        have hstep_val :
            F₀.map (pathToHom (extendStep U (tailToOfMem (toVertex x₁).prop)
              (expandReducedPath (homToPath P.unop))).2).op
              (y_fun (extendStep U (tailToOfMem (toVertex x₁).prop)
                (expandReducedPath (homToPath P.unop))).1) =
            F₀.map (pathToHom (homToPath P.unop)).op (y_fun (tailToOfMem (toVertex x₂).prop)) := by
          rw [hst]
          rfl
        have h₁ : homToOfVertex (z := x₁) Path.nil ≫ pathToHom (homToPath P.unop) =
            P.unop ≫ homToOfVertex (z := x₂) Path.nil := by
          apply homToOfVertexPath_injective
          change (Path.nil : Path (toVertex x₁) (toVertex x₁)).comp (homToPath P.unop) =
            (homToPath P.unop).comp Path.nil
          rw [Path.nil_comp, Path.comp_nil]
        let b₂ := y_fun (tailToOfMem (toVertex x₂).prop)
        have hmid :
            F₀.map (homToOfVertex (z := x₁) Path.nil).op
              (F₀.map (pathToHom (homToPath P.unop)).op b₂) =
            F₀.map P (F₀.map (homToOfVertex (z := x₂) Path.nil).op b₂) := by
          have hl : F₀.map (homToOfVertex (z := x₁) Path.nil).op
              (F₀.map (pathToHom (homToPath P.unop)).op b₂) =
            F₀.map (homToOfVertex (z := x₁) Path.nil ≫ pathToHom (homToPath P.unop)).op b₂ := by
            rw [op_comp, F₀.map_comp]
            rfl
          have hr : F₀.map P (F₀.map (homToOfVertex (z := x₂) Path.nil).op b₂) =
            F₀.map (P.unop ≫ homToOfVertex (z := x₂) Path.nil).op b₂ := by
            rw [op_comp, F₀.map_comp]
            rfl
          rw [hl, hr, h₁]
        exact (congrArg (F₀.map (homToOfVertex (z := x₁) Path.nil).op) hstep_val).trans hmid)
    fun {F₀ G₀} η ↦ by
      ext op_x y
      let x := op_x.unop
      exact (ConcreteCategory.congr_hom
        (η.naturality (homToOfVertex (z := x) Path.nil).op)
        (y (tailToOfMem (toVertex x).prop))).symm

/-- Unit natural transformation $\eta : \mathbf{1} \to i_* i^*$ of the restriction–extension
adjunction. -/
@[expose] noncomputable def restrictExtendUnit (Q : Type u) [Quiver.{v} Q] (U : Set Q) :
    𝟭 ((Paths Q)ᵒᵖ ⥤ Type (max u v w')) ⟶ restrictPresheaf Q U ⋙ extendPresheaf Q U where
  app F :=
    { app op_v := TypeCat.ofHom fun x t ↦
        F.map (ofVertexToHom (u := t.src.val) (z := op_v.unop) t.path).op x
      naturality {op_w op_z} f := by
        ext x
        funext tz
        let st := extendStep U tz (homToPath f.unop)
        change F.map (ofVertexToHom (u := tz.src.val) (z := op_z.unop) tz.path).op (F.map f x) =
          F.map (pathToHom (expandReducedPath st.2)).op
            (F.map (ofVertexToHom (u := st.1.src.val) (z := op_w.unop) st.1.path).op x)
        have hlhs :
            F.map (ofVertexToHom (u := tz.src.val) (z := op_z.unop) tz.path).op (F.map f x) =
            F.map (ofVertexToHom (u := tz.src.val) (z := op_z.unop) tz.path ≫ f.unop).op x := by
          rw [op_comp, F.map_comp]
          rfl
        have hrhs :
            F.map (pathToHom (expandReducedPath st.2)).op
              (F.map (ofVertexToHom (u := st.1.src.val) (z := op_w.unop) st.1.path).op x) =
            F.map (pathToHom (expandReducedPath st.2) ≫
              ofVertexToHom (u := st.1.src.val) (z := op_w.unop) st.1.path).op x := by
          rw [op_comp, F.map_comp]
          rfl
        have hpath :
            ofVertexToHom (u := tz.src.val) (z := op_z.unop) tz.path ≫ f.unop =
              pathToHom (expandReducedPath st.2) ≫
                ofVertexToHom (u := st.1.src.val) (z := op_w.unop) st.1.path := by
          rw [ofVertexToHom_comp, pathToHom_comp_ofVertexToHom, extendStep_spec]
        rw [hlhs, hrhs, hpath] }
  naturality {F G} α := by
    ext op_v x
    funext t
    exact (ConcreteCategory.congr_hom
      (α.naturality (ofVertexToHom (u := t.src.val) (z := op_v.unop) t.path).op) x).symm

/-- Adjunction $i^* \dashv i_*$ between restriction and right Kan extension on presheaf categories.
-/
noncomputable def restrictExtendAdjunction (Q : Type u) [Quiver.{v} Q] (U : Set Q) :
    restrictPresheaf.{u, v, w'} Q U ⊣ extendPresheaf Q U :=
  Adjunction.mkOfUnitCounit
    { unit := restrictExtendUnit Q U
      counit := (extendRestrictIso Q U).hom
      left_triangle := by
        ext F op_x a
        let x := op_x.unop
        let a₀ : F.obj ((reducedToPaths Q U).op.obj op_x) := a
        let m₁ : ofVertex (toVertex x).val ⟶ (reducedToPaths Q U).obj x :=
          ofVertexToHom (u := (toVertex x).val) (z := (reducedToPaths Q U).obj x) Path.nil
        let m₂ : (reducedToPaths Q U).obj x ⟶ ofVertex (toVertex x).val :=
          (reducedToPaths Q U).map (homToOfVertex (z := x) Path.nil)
        have htot : m₂.op ≫ m₁.op = 𝟙 ((reducedToPaths Q U).op.obj op_x) := rfl
        exact (ConcreteCategory.congr_hom (F.map_comp m₂.op m₁.op).symm a₀).trans
          (ConcreteCategory.congr_hom (congrArg F.map htot |>.trans (F.map_id _)) a₀)
      right_triangle := by
        ext F₀ op_v y
        funext tv
        let y_fun : ∀ t : TailTo Q U (toVertex op_v.unop), F₀.obj (op (ofVertex t.src)) := y
        have hst : extendStep U (tailToOfMem tv.src.prop) tv.path = ⟨tv, Path.nil⟩ :=
          extendStep_tailToOfMem U tv
        have hstep_val :
            F₀.map (pathToHom (extendStep U (tailToOfMem tv.src.prop) tv.path).2).op
              (y_fun (extendStep U (tailToOfMem tv.src.prop) tv.path).1) =
            F₀.map (pathToHom (Path.nil : Path tv.src tv.src)).op (y_fun tv) := by
          rw [hst]
          rfl
        let n₁ : ofVertex tv.src ⟶ ofVertex tv.src :=
          pathToHom (Path.nil : Path tv.src tv.src)
        let n₂ : ofVertex tv.src ⟶ ofVertex (toVertex (ofVertex tv.src)) :=
          homToOfVertex (z := ofVertex tv.src) Path.nil
        have htot : n₂.op ≫ n₁.op = 𝟙 (op (ofVertex tv.src)) := rfl
        have hfin : F₀.map n₂.op (F₀.map n₁.op (y_fun tv)) = y_fun tv :=
          (ConcreteCategory.congr_hom (F₀.map_comp n₂.op n₁.op).symm (y_fun tv)).trans
            (ConcreteCategory.congr_hom (congrArg F₀.map htot |>.trans (F₀.map_id _)) (y_fun tv))
        exact (congrArg (F₀.map n₂.op) hstep_val).trans hfin }

/-- Unit isomorphism characterization: `(restrictExtendUnit Q U).app F` is an isomorphism iff $F$
is a $G_\Sigma$-sheaf. -/
theorem isIso_unit_iff_isSheaf_subcatTopology [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (F : (Paths Q)ᵒᵖ ⥤ Type (max u v w')) :
    IsIso ((restrictExtendUnit Q U).app F) ↔
      Presieve.IsSheaf (subcatTopology hQ U) F := by
  rw [NatTrans.isIso_iff_isIso_app, isSheaf_subcatTopology_iff_unrolled hQ U F]
  constructor
  · intro hiso w hw
    have hbij : Function.Bijective (((restrictExtendUnit Q U).app F).app (op (ofVertex w))) :=
      (isIso_iff_bijective (((restrictExtendUnit Q U).app F).app (op (ofVertex w)))).mp
        (hiso (op (ofVertex w)))
    let pullEqv := Equiv.piCongrLeft'
      (fun t : TailTo Q U w ↦ F.obj (op (ofVertex t.src.val))) (tailToEquivRedPath hw)
    have hcomp : pullEqv ∘ ((restrictExtendUnit Q U).app F).app (op (ofVertex w)) =
        unrolledMap F U w := by
      funext x r
      rfl
    rw [← hcomp]
    exact pullEqv.bijective.comp hbij
  · intro hunr op_v
    obtain ⟨w, hw_eq⟩ : ∃ w : Q, ofVertex w = op_v.unop := ⟨toVertex op_v.unop, rfl⟩
    have hop : op_v = op (ofVertex w) := congrArg op hw_eq.symm
    subst hop
    rw [isIso_iff_bijective]
    by_cases hw : w ∈ U
    · constructor
      · intro x₁ x₂ h
        have ht := congrFun h (tailToOfMem hw)
        change F.map (ofVertexToHom (u := w) (z := ofVertex w) Path.nil).op x₁ =
          F.map (ofVertexToHom (u := w) (z := ofVertex w) Path.nil).op x₂ at ht
        rw [ofVertexToHom_nil_ofVertex, op_id, F.map_id] at ht
        exact ht
      · intro y
        refine ⟨y (tailToOfMem hw), ?_⟩
        funext t
        have ht : t = tailToOfMem hw := tailTo_eq_of_mem hw t
        subst ht
        change F.map (ofVertexToHom (u := w) (z := ofVertex w) Path.nil).op
          (y (tailToOfMem hw)) = y (tailToOfMem hw)
        rw [ofVertexToHom_nil_ofVertex, op_id, F.map_id]
        rfl
    · have hbij := hunr w hw
      let pushEqv := (Equiv.piCongrLeft'
        (fun t : TailTo Q U w ↦ F.obj (op (ofVertex t.src.val))) (tailToEquivRedPath hw)).symm
      have hcomp : pushEqv ∘ unrolledMap F U w =
          ((restrictExtendUnit Q U).app F).app (op (ofVertex w)) := by
        funext x t
        rfl
      rw [← hcomp]
      exact pushEqv.bijective.comp hbij

/-- Every presheaf in the image of `extendPresheaf Q U` is a $G_\Sigma$-sheaf. -/
theorem isSheaf_extendPresheaf [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (F₀ : (Paths (ReducedQuiver Q U))ᵒᵖ ⥤ Type (max u v w')) :
    Presheaf.IsSheaf (subcatTopology hQ U) ((extendPresheaf Q U).obj F₀) := by
  rw [isSheaf_iff_isSheaf_of_type, ← isIso_unit_iff_isSheaf_subcatTopology hQ U]
  have hrt := (restrictExtendAdjunction.{u, v, w'} Q U).right_triangle_components F₀
  change (restrictExtendUnit Q U).app ((extendPresheaf Q U).obj F₀) ≫
    (extendPresheaf Q U).map ((extendRestrictIso Q U).hom.app F₀) = 𝟙 _ at hrt
  have _ : IsIso ((restrictExtendUnit Q U).app ((extendPresheaf Q U).obj F₀) ≫
      (extendPresheaf Q U).map ((extendRestrictIso Q U).hom.app F₀)) := by
    rw [hrt]
    infer_instance
  exact IsIso.of_isIso_comp_right
    ((restrictExtendUnit Q U).app ((extendPresheaf Q U).obj F₀))
    ((extendPresheaf Q U).map ((extendRestrictIso Q U).hom.app F₀))

/-- Sheaf-valued right Kan extension functor $\mathrm{PSh}(\mathrm{Paths}(Q_\Sigma)) \to
\mathrm{Sh}(\mathrm{Paths}(Q), G_\Sigma)$. -/
@[expose] noncomputable def extendToSheaf [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    ((Paths (ReducedQuiver Q U))ᵒᵖ ⥤ Type (max u v w')) ⥤
      Sheaf (subcatTopology hQ U) (Type (max u v w')) :=
  ObjectProperty.lift _ (extendPresheaf Q U) (isSheaf_extendPresheaf hQ U)

/-- Sheaf restriction functor $\mathrm{Sh}(\mathrm{Paths}(Q), G_\Sigma) \to
\mathrm{PSh}(\mathrm{Paths}(Q_\Sigma))$. -/
@[expose] noncomputable def restrictSheaf [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    Sheaf (subcatTopology hQ U) (Type (max u v w')) ⥤
      ((Paths (ReducedQuiver Q U))ᵒᵖ ⥤ Type (max u v w')) :=
  sheafToPresheaf (subcatTopology hQ U) (Type (max u v w')) ⋙ restrictPresheaf Q U

/-- Theorem 6.6: restriction along the inclusion of
$\Sigma$ induces an equivalence of categories
$\mathrm{Sh}(\mathrm{Paths}(Q), G_\Sigma) \simeq \mathrm{PSh}(\mathrm{Paths}(Q_\Sigma))$. -/
@[expose] noncomputable def sheafRestrictionEquiv [Finite Q] (hQ : Quiver.IsAcyclic Q)
    (U : Set Q) :
    Sheaf (subcatTopology hQ U) (Type (max u v w')) ≌
      ((Paths (ReducedQuiver Q U))ᵒᵖ ⥤ Type (max u v w')) :=
  CategoryTheory.Equivalence.mk
    (restrictSheaf hQ U)
    (extendToSheaf hQ U)
    (NatIso.ofComponents
      (fun F ↦
        have hF : Presieve.IsSheaf (subcatTopology hQ U) F.obj :=
          (isSheaf_iff_isSheaf_of_type (subcatTopology hQ U) F.obj).mp F.property
        have hIso : IsIso ((restrictExtendUnit.{u, v, w'} Q U).app F.obj) :=
          (isIso_unit_iff_isSheaf_subcatTopology hQ U F.obj).mpr hF
        { hom := ⟨(restrictExtendUnit.{u, v, w'} Q U).app F.obj⟩
          inv := ⟨@CategoryTheory.inv _ _ _ _ ((restrictExtendUnit.{u, v, w'} Q U).app F.obj) hIso⟩
          hom_inv_id := (sheafToPresheaf _ _).map_injective
            (@IsIso.hom_inv_id _ _ _ _ ((restrictExtendUnit.{u, v, w'} Q U).app F.obj) hIso)
          inv_hom_id := (sheafToPresheaf _ _).map_injective
            (@IsIso.inv_hom_id _ _ _ _ ((restrictExtendUnit.{u, v, w'} Q U).app F.obj) hIso) })
      fun {F G} f ↦ by
        apply (sheafToPresheaf (subcatTopology hQ U) (Type (max u v w'))).map_injective
        exact (restrictExtendUnit Q U).naturality f.hom)
    (extendRestrictIso Q U)

/-- Theorem 6.6 intermediate form (line 822): equivalence
$\mathrm{Sh}(\mathrm{Paths}(Q), G_\Sigma) \simeq \mathrm{PSh}(C|_\Sigma)$ with presheaves on the
full subcategory $C|_\Sigma$. -/
noncomputable def sheafRestrictionEquivFullSubcat [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    Sheaf (subcatTopology hQ U) (Type (max u v w')) ≌
      ((PathsSubcat Q U)ᵒᵖ ⥤ Type (max u v w')) :=
  (sheafRestrictionEquiv hQ U).trans
    (CategoryTheory.Equivalence.congrLeft (reducedPathsEquivFullSubcat Q U).op)

/-! ### Explicit Sheafification $a \cong i_* \circ i^*$ -/

/-- Explicit sheafification functor $a_{\mathrm{exp}} = i_* \circ i^* :
\mathrm{PSh}(\mathrm{Paths}(Q)) \to \mathrm{Sh}(\mathrm{Paths}(Q), G_\Sigma)$. -/
@[expose] noncomputable def explicitSheafify [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    ((Paths Q)ᵒᵖ ⥤ Type (max u v w')) ⥤ Sheaf (subcatTopology hQ U) (Type (max u v w')) :=
  restrictPresheaf Q U ⋙ extendToSheaf hQ U

/-- Adjunction `explicitSheafify hQ U ⊣ sheafToPresheaf (subcatTopology hQ U) _`. -/
noncomputable def explicitSheafifyAdjunction [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    explicitSheafify.{u, v, w'} hQ U ⊣
      sheafToPresheaf (subcatTopology hQ U) (Type (max u v w')) :=
  ((restrictExtendAdjunction Q U).comp (sheafRestrictionEquiv hQ U).symm.toAdjunction).ofNatIsoRight
    ((Functor.associator (restrictSheaf hQ U) (extendToSheaf hQ U)
        (sheafToPresheaf (subcatTopology hQ U) (Type (max u v w')))).symm ≪≫
      Functor.isoWhiskerRight (sheafRestrictionEquiv hQ U).unitIso.symm
        (sheafToPresheaf (subcatTopology hQ U) (Type (max u v w'))) ≪≫
      Functor.leftUnitor (sheafToPresheaf (subcatTopology hQ U) (Type (max u v w'))))

instance instPreservesLimitsRestrictPresheaf (U : Set Q) :
    PreservesLimits (restrictPresheaf.{u, v, w'} Q U) :=
  preservesLimits_of_evaluation _ fun k ↦
    preservesLimits_of_natIso (whiskeringLeftCompEvaluation (reducedToPaths Q U).op k).symm

instance instPreservesFiniteLimitsExplicitSheafify [Finite Q] (hQ : Quiver.IsAcyclic Q)
    (U : Set Q) : PreservesFiniteLimits (explicitSheafify.{u, v, w'} hQ U) := by
  let _ : (extendToSheaf.{u, v, w'} hQ U).IsRightAdjoint :=
    ⟨restrictSheaf hQ U, ⟨(sheafRestrictionEquiv hQ U).toAdjunction⟩⟩
  exact comp_preservesFiniteLimits (restrictPresheaf Q U) (extendToSheaf hQ U)

instance instHasSheafifySubcatTopology [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    HasSheafify (subcatTopology hQ U) (Type (max u v w')) :=
  HasSheafify.mk' (subcatTopology hQ U) (Type (max u v w')) (explicitSheafifyAdjunction hQ U)

/-- Canonical natural isomorphism between abstract `presheafToSheaf` and `explicitSheafify`. -/
noncomputable def presheafToSheafIsoExplicit [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    presheafToSheaf (subcatTopology hQ U) (Type (max u v w')) ≅
      explicitSheafify.{u, v, w'} hQ U :=
  (sheafificationAdjunction (subcatTopology hQ U) (Type (max u v w'))).leftAdjointUniq
    (explicitSheafifyAdjunction hQ U)

end ComparisonEquivalence

/-! ### Section 6.5: Corollary 6.7 (Projectives in $\mathrm{Sh}(C, G_\Sigma)$) -/

section ProjectivesInSheaves

/-- Pointwise sigma-presheaf $(\coprod_i D_i)(X) = \Sigma_i D_i(X)$ on `Cᵒᵖ ⥤ Type v₁`. -/
@[expose] def sigmaPresheaf {C : Type u₁} [Category.{v₁} C] {I : Type v₁}
    (D : I → (Cᵒᵖ ⥤ Type v₁)) : Cᵒᵖ ⥤ Type v₁ where
  obj X := Σ i : I, (D i).obj X
  map f := TypeCat.ofHom fun p ↦ ⟨p.1, (D p.1).map f p.2⟩
  map_id _ := TypeCat.homEquiv.injective (funext fun ⟨_, _⟩ ↦ by simp)
  map_comp _ _ := TypeCat.homEquiv.injective (funext fun ⟨_, _⟩ ↦ by simp)

/-- Canonical coproduct injection `D i ⟶ sigmaPresheaf D`. -/
@[expose] def sigmaPresheafInj {C : Type u₁} [Category.{v₁} C] {I : Type v₁}
    (D : I → (Cᵒᵖ ⥤ Type v₁)) (i : I) : D i ⟶ sigmaPresheaf D where
  app X := TypeCat.ofHom fun a ↦ ⟨i, a⟩
  naturality {X Y} f := by
    ext a
    rfl

/-- `sigmaPresheaf D` is a colimit cofan (coproduct) of `D` in `Cᵒᵖ ⥤ Type v₁`. -/
noncomputable def sigmaPresheafIsColimit {C : Type u₁} [Category.{v₁} C] {I : Type v₁}
    (D : I → (Cᵒᵖ ⥤ Type v₁)) :
    IsColimit (Cofan.mk (sigmaPresheaf D) (sigmaPresheafInj D)) :=
  Cofan.IsColimit.mk _
    (fun s ↦
      { app X := TypeCat.ofHom fun p ↦ (s.inj p.1).app X p.2
        naturality {X Y} f := by
          ext p
          rcases p with ⟨i, a⟩
          exact ConcreteCategory.congr_hom ((s.inj i).naturality f) a })
    (fun s i ↦ by
      ext X a
      rfl)
    (fun s m hm ↦ by
      ext X p
      rcases p with ⟨i, a⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm i) X) a)

/-- Canonical isomorphism `sigmaPresheaf D ≅ ∐ D` in `Cᵒᵖ ⥤ Type v₁`. -/
noncomputable def sigmaPresheafIsoCoproduct {C : Type u₁} [Category.{v₁} C] {I : Type v₁}
    (D : I → (Cᵒᵖ ⥤ Type v₁)) :
    sigmaPresheaf D ≅ ∐ D :=
  (sigmaPresheafIsColimit D).coconePointUniqueUpToIso (colimit.isColimit _)

/-- Every representable presheaf `yoneda.obj X` is projective in `Cᵒᵖ ⥤ Type v₁`. -/
theorem projective_yoneda_obj {C : Type u₁} [Category.{v₁} C] (X : C) :
    Projective (yoneda.obj X) where
  factors {E G} f e _ := by
    have _ : Epi (e.app (op X)) := ((evaluation Cᵒᵖ (Type v₁)).obj (op X)).map_epi e
    have hsurj : Function.Surjective (e.app (op X)) := surjective_of_epi (e.app (op X))
    obtain ⟨y, hy⟩ := hsurj (yonedaEquiv f)
    refine ⟨yonedaEquiv.symm y, yonedaEquiv.injective ?_⟩
    have hcomp : yonedaEquiv (yonedaEquiv.symm y ≫ e) = e.app (op X) y := by
      simp [yonedaEquiv]
    rw [hcomp, hy]

variable {Q : Type u} [Quiver.{v} Q]

/-- Sheafified representable $a\,y(w) \in \mathrm{Sh}(\mathrm{Paths}(Q), G_\Sigma)$ for a vertex
$w \in Q_0$ (Section 6.5, Corollary 6.7). -/
@[expose] noncomputable def sheafifiedYoneda [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (w : Q) :
    Sheaf (subcatTopology hQ U) (Type (max u v)) :=
  (presheafToSheaf (subcatTopology hQ U) (Type (max u v))).obj (yoneda.obj (ofVertex w))

/-- Natural isomorphism `restrictSheaf.obj (presheafToSheaf.obj P) ≅ restrictPresheaf.obj P`
exhibiting that sheafification followed by restriction to $\Sigma$ is isomorphic to direct
restriction to $\Sigma$. -/
@[expose] noncomputable def restrictSheafPresheafToSheafIso [Finite Q] (hQ : Quiver.IsAcyclic Q)
    (U : Set Q) (P : (Paths Q)ᵒᵖ ⥤ Type (max u v w')) :
    (restrictSheaf hQ U).obj
      ((presheafToSheaf (subcatTopology hQ U) (Type (max u v w'))).obj P) ≅
      (restrictPresheaf Q U).obj P :=
  (restrictSheaf hQ U).mapIso ((presheafToSheafIsoExplicit hQ U).app P) ≪≫
    (extendRestrictIso Q U).app ((restrictPresheaf Q U).obj P)

/-- Corollary 6.7(a), correspondence (lines 865–867): under the equivalence
of Theorem 6.6, $a\,y(u)$ for $u \in \Sigma$ corresponds to the representable $y_{Q_\Sigma}(u)$. -/
noncomputable def sheafRestrictionEquivSheafifiedYonedaIso [Finite Q] (hQ : Quiver.IsAcyclic Q)
    (U : Set Q) (u : ReducedQuiver Q U) :
    (sheafRestrictionEquiv.{u, v, 0} hQ U).functor.obj (sheafifiedYoneda hQ U u.val) ≅
      yoneda.obj (ofVertex u) :=
  restrictSheafPresheafToSheafIso.{u, v, 0} hQ U (yoneda.obj (ofVertex u.val)) ≪≫
    NatIso.ofComponents
      (fun op_x ↦
        { hom := TypeCat.ofHom
            fun (f : (reducedToPaths Q U).obj op_x.unop ⟶ (reducedToPaths Q U).obj (ofVertex u)) ↦
              (reducedToPathsFullyFaithful Q U).preimage (X := op_x.unop) (Y := ofVertex u) f
          inv := TypeCat.ofHom fun P ↦ (reducedToPaths Q U).map P
          hom_inv_id := by
            ext f
            let f' : (reducedToPaths Q U).obj op_x.unop ⟶ (reducedToPaths Q U).obj (ofVertex u) := f
            exact (reducedToPathsFullyFaithful Q U).map_preimage
              (X := op_x.unop) (Y := ofVertex u) f'
          inv_hom_id := by
            ext P
            exact (reducedToPathsFullyFaithful Q U).preimage_map P })
      fun {op_x₂ op_x₁} g ↦ by
        ext f
        let f' : (reducedToPaths Q U).obj op_x₂.unop ⟶ (reducedToPaths Q U).obj (ofVertex u) := f
        apply (reducedToPaths Q U).map_injective
        have hl :
            (reducedToPaths Q U).map
              ((reducedToPathsFullyFaithful Q U).preimage (X := op_x₁.unop) (Y := ofVertex u)
                ((reducedToPaths Q U).map g.unop ≫ f')) =
            (reducedToPaths Q U).map g.unop ≫ f' :=
          (reducedToPathsFullyFaithful Q U).map_preimage _
        have hr :
            (reducedToPaths Q U).map
              (g.unop ≫ (reducedToPathsFullyFaithful Q U).preimage
                (X := op_x₂.unop) (Y := ofVertex u) f') =
            (reducedToPaths Q U).map g.unop ≫ f' := by
          rw [Functor.map_comp, (reducedToPathsFullyFaithful Q U).map_preimage]
        exact hl.trans hr.symm

/-- Corollary 6.7(a), projectivity (line 865): for every $u \in \Sigma$,
$a\,y(u)$ is projective in $\mathrm{Sh}(\mathrm{Paths}(Q), G_\Sigma)$. -/
theorem projective_sheafifiedYoneda_of_mem [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (u : ReducedQuiver Q U) :
    Projective (sheafifiedYoneda hQ U u.val) := by
  rw [← (sheafRestrictionEquiv.{u, v, 0} hQ U).map_projective_iff]
  exact Projective.of_iso (sheafRestrictionEquivSheafifiedYonedaIso hQ U u).symm
    (projective_yoneda_obj (ofVertex u))

/-- Corollary 6.7(a), generation (lines 865–866): the sheafified
representables $\{ a\,y(u) \mid u \in \Sigma \}$ form a generating (separating) family of
$\mathrm{Sh}(\mathrm{Paths}(Q), G_\Sigma)$. -/
theorem sheafifiedYoneda_generates [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    {F G : Sheaf (subcatTopology hQ U) (Type (max u v))} (f₁ f₂ : F ⟶ G)
    (h : ∀ (u : ReducedQuiver Q U) (g : sheafifiedYoneda hQ U u.val ⟶ F), g ≫ f₁ = g ≫ f₂) :
    f₁ = f₂ := by
  apply (sheafRestrictionEquiv.{u, v, 0} hQ U).functor.map_injective
  ext op_x a
  obtain ⟨u, hu_eq⟩ : ∃ u : ReducedQuiver Q U, ofVertex u = op_x.unop :=
    ⟨toVertex op_x.unop, rfl⟩
  have hop : op_x = op (ofVertex u) := congrArg op hu_eq.symm
  subst hop
  let iso_u := sheafRestrictionEquivSheafifiedYonedaIso hQ U u
  let g₀ : (sheafRestrictionEquiv.{u, v, 0} hQ U).functor.obj (sheafifiedYoneda hQ U u.val) ⟶
      (sheafRestrictionEquiv.{u, v, 0} hQ U).functor.obj F :=
    iso_u.hom ≫ yonedaEquiv.symm a
  let g : sheafifiedYoneda hQ U u.val ⟶ F :=
    (sheafRestrictionEquiv.{u, v, 0} hQ U).fullyFaithfulFunctor.preimage g₀
  have hg_eq := congrArg (sheafRestrictionEquiv.{u, v, 0} hQ U).functor.map (h u g)
  rw [Functor.map_comp, Functor.map_comp,
    ((sheafRestrictionEquiv.{u, v, 0} hQ U).fullyFaithfulFunctor).map_preimage] at hg_eq
  have hcancel :
      yonedaEquiv.symm a ≫ (sheafRestrictionEquiv.{u, v, 0} hQ U).functor.map f₁ =
        yonedaEquiv.symm a ≫ (sheafRestrictionEquiv.{u, v, 0} hQ U).functor.map f₂ := by
    simpa [g₀, Iso.cancel_iso_hom_left] using iso_u.inv ≫= hg_eq
  have hyon := congrArg yonedaEquiv hcancel
  simpa [yonedaEquiv] using hyon

instance instHasColimitsSheafSubcatTopology [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    HasColimitsOfSize.{max u v w', max u v w'}
      (Sheaf (subcatTopology hQ U) (Type (max u v w'))) :=
  Adjunction.has_colimits_of_equivalence (sheafRestrictionEquiv.{u, v, w'} hQ U).functor

/-- Corollary 6.7(b), restriction formula (lines 869–871): for $w \notin
\Sigma$, the restriction of $a\,y(w)$ to $Q_\Sigma$ is naturally isomorphic to
$\coprod_{\pi \in \mathrm{Red}_\Sigma(w)} y_{Q_\Sigma}(s(\pi))$. -/
noncomputable def restrictSheafifiedYonedaIsoSigmaOfNotMem [Finite Q]
    (hQ : Quiver.IsAcyclic Q) {U : Set Q} {w : Q} (hw : w ∉ U) :
    (sheafRestrictionEquiv.{u, v, 0} hQ U).functor.obj (sheafifiedYoneda hQ U w) ≅
      sigmaPresheaf fun r : RedPath Q U w ↦ yoneda.obj (ofVertex r.src) :=
  restrictSheafPresheafToSheafIso.{u, v, 0} hQ U (yoneda.obj (ofVertex w)) ≪≫
    (NatIso.ofComponents
      (F := sigmaPresheaf fun r : RedPath Q U w ↦ yoneda.obj (ofVertex r.src))
      (G := (restrictPresheaf.{u, v, 0} Q U).obj (yoneda.obj (ofVertex w)))
      (fun op_x ↦
        let x := op_x.unop
        { hom := TypeCat.ofHom fun ⟨r, P⟩ ↦
            pathToHom (R := Q) ((expandReducedPath (homToOfVertexPath P)).comp r.path)
          inv := TypeCat.ofHom fun (f : ofVertex (toVertex x).val ⟶ ofVertex w) ↦
            let sp := splitAtLastMem U (ofVertexHomToPath (R := Q) f)
            ⟨tailToEquivRedPath hw sp.1,
             homToOfVertex (z := x)
               ((expandReducedPathEquiv U (toVertex x) sp.1.src).symm sp.2.1)⟩
          hom_inv_id := by
            ext p
            rcases p with ⟨r, P⟩
            let g := (expandReducedPath (homToOfVertexPath P)).comp r.path
            let sp := splitAtLastMem U (ofVertexHomToPath (R := Q) (pathToHom g))
            have huniq :
                sp.2.1.comp sp.1.path =
                  (expandReducedPath (homToOfVertexPath P)).comp
                    ((tailToEquivRedPath hw).symm r).path :=
              sp.2.2
            obtain ⟨ht, hp⟩ := splitAtLastMem_unique
              (t₁ := sp.1) (t₂ := (tailToEquivRedPath hw).symm r) huniq
            have hr : tailToEquivRedPath hw sp.1 = r := by
              rw [ht, Equiv.apply_symm_apply]
            change (⟨tailToEquivRedPath hw sp.1,
              homToOfVertex (z := x)
                ((expandReducedPathEquiv U (toVertex x) sp.1.src).symm sp.2.1)⟩ :
              Σ r' : RedPath Q U w, (x ⟶ ofVertex r'.src)) = ⟨r, P⟩
            refine Sigma.ext hr ?_
            have ht_src : sp.1.src = r.src := congrArg TailTo.src ht
            have hp_eq : sp.2.1 ≍ expandReducedPath (homToOfVertexPath P) := hp
            revert sp
            intro sp' huniq ht hr ht_src hp hp_eq
            rcases sp' with ⟨t₁, q₁, hq₁⟩
            dsimp only at ht ht_src hp_eq ⊢
            subst ht
            have hq_eq : q₁ = expandReducedPath (homToOfVertexPath P) := hp_eq.eq
            have hsymm :
                (expandReducedPathEquiv U (toVertex x) r.src).symm q₁ =
                  homToOfVertexPath P := by
              rw [hq_eq, ← expandReducedPathEquiv_apply (U := U), Equiv.symm_apply_apply]
            refine heq_of_eq ?_
            exact (congrArg (homToOfVertex (z := x)) hsymm).trans
              (homToOfVertex_homToOfVertexPath P)
          inv_hom_id := by
            ext f
            let sp := splitAtLastMem U (ofVertexHomToPath (R := Q) f)
            change pathToHom ((expandReducedPath
              (homToOfVertexPath (homToOfVertex (z := x)
                ((expandReducedPathEquiv U (toVertex x) sp.1.src).symm sp.2.1)))).comp
                (tailToEquivRedPath hw sp.1).path) = f
            rw [homToOfVertexPath_homToOfVertex, ← expandReducedPathEquiv_apply (U := U),
              (expandReducedPathEquiv U (toVertex x) sp.1.src).apply_symm_apply]
            have ht : (tailToEquivRedPath hw sp.1).path = sp.1.path := rfl
            rw [ht, sp.2.2]
            apply ofVertexHomToPath_injective (R := Q)
            rfl })
      fun {op_x₂ op_x₁} Q_hom ↦ TypeCat.homEquiv.injective (funext fun ⟨r, P⟩ ↦ by
        change pathToHom (R := Q)
            ((expandReducedPath (homToOfVertexPath (Q_hom.unop ≫ P))).comp r.path) =
          (reducedToPaths Q U).map Q_hom.unop ≫
            pathToHom (R := Q) ((expandReducedPath (homToOfVertexPath P)).comp r.path)
        have hmap : (reducedToPaths Q U).map Q_hom.unop =
            pathToHom (R := Q) (expandReducedPath (homToPath Q_hom.unop)) := rfl
        rw [hmap, homToOfVertexPath_comp, expandReducedPath_comp, Path.comp_assoc, pathToHom_comp]
        rfl)).symm

/-- Transporting a coproduct isomorphism `(sheafRestrictionEquiv.functor).obj X ≅ ∐ ...` back to
`Sheaf (subcatTopology hQ U) (Type (max u v))`. -/
noncomputable def isoCoproductOfRestrictIsoSigma [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    {I : Type (max u v)} {X : Sheaf (subcatTopology hQ U) (Type (max u v))}
    (idx : I → ReducedQuiver Q U)
    (hiso : (sheafRestrictionEquiv.{u, v, 0} hQ U).functor.obj X ≅
      sigmaPresheaf fun i : I ↦ yoneda.obj (ofVertex (idx i))) :
    X ≅ ∐ fun i : I ↦ sheafifiedYoneda hQ U (idx i).val := by
  let eqv := sheafRestrictionEquiv.{u, v, 0} hQ U
  let fam : I → Sheaf (subcatTopology hQ U) (Type (max u v)) :=
    fun i ↦ sheafifiedYoneda hQ U (idx i).val
  let fam₀ : I → ((Paths (ReducedQuiver Q U))ᵒᵖ ⥤ Type (max u v)) :=
    fun i ↦ yoneda.obj (ofVertex (idx i))
  have hcolim₀ := sigmaPresheafIsColimit fam₀
  let iso_diag : Discrete.functor fam₀ ≅ Discrete.functor fam ⋙ eqv.functor :=
    Discrete.natIso fun ⟨i⟩ ↦ (sheafRestrictionEquivSheafifiedYonedaIso hQ U (idx i)).symm
  let cocone_psh : Cocone (Discrete.functor fam ⋙ eqv.functor) :=
    (Cocone.precompose iso_diag.inv).obj (Cofan.mk (sigmaPresheaf fam₀) (sigmaPresheafInj fam₀))
  have hcolim_psh : IsColimit cocone_psh :=
    (IsColimit.precomposeInvEquiv iso_diag _).symm hcolim₀
  have hcolim_mapped : IsColimit (eqv.functor.mapCocone (colimit.cocone (Discrete.functor fam))) :=
    isColimitOfPreserves eqv.functor (colimit.isColimit (Discrete.functor fam))
  let iso_fx : eqv.functor.obj X ≅ eqv.functor.obj (∐ fam) :=
    hiso ≪≫ hcolim_psh.coconePointUniqueUpToIso hcolim_mapped
  exact eqv.fullyFaithfulFunctor.preimageIso iso_fx

/-- Corollary 6.7(b), coproduct decomposition (lines 868–871): for $w \notin
\Sigma$, there is an isomorphism
$a\,y(w) \cong \coprod_{\pi \in \mathrm{Red}_\Sigma(w)} a\,y(s(\pi))$ in
$\mathrm{Sh}(\mathrm{Paths}(Q), G_\Sigma)$. -/
noncomputable def sheafifiedYonedaIsoCoproductOfNotMem [Finite Q] (hQ : Quiver.IsAcyclic Q)
    {U : Set Q} {w : Q} (hw : w ∉ U) :
    sheafifiedYoneda hQ U w ≅
      ∐ fun r : RedPath Q U w ↦ sheafifiedYoneda hQ U r.src.val :=
  isoCoproductOfRestrictIsoSigma hQ U (fun r : RedPath Q U w ↦ r.src)
    (restrictSheafifiedYonedaIsoSigmaOfNotMem hQ hw)

/-- Corollary 6.7(b), projectivity (line 872): for every $w \notin \Sigma$,
$a\,y(w)$ is projective in $\mathrm{Sh}(\mathrm{Paths}(Q), G_\Sigma)$ (hence $a\,y(w)$ is
projective for all $w \in Q_0$). -/
theorem projective_sheafifiedYoneda_of_not_mem [Finite Q] (hQ : Quiver.IsAcyclic Q)
    {U : Set Q} {w : Q} (hw : w ∉ U) :
    Projective (sheafifiedYoneda hQ U w) := by
  let _ : ∀ r : RedPath Q U w, Projective (sheafifiedYoneda hQ U r.src.val) :=
    fun r ↦ projective_sheafifiedYoneda_of_mem hQ U r.src
  exact Projective.of_iso (sheafifiedYonedaIsoCoproductOfNotMem hQ hw).symm inferInstance

/-- Every sheafified representable $a\,y(w)$ ($w \in Q_0$) is projective in
$\mathrm{Sh}(\mathrm{Paths}(Q), G_\Sigma)$. -/
theorem projective_sheafifiedYoneda [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q) (w : Q) :
    Projective (sheafifiedYoneda hQ U w) := by
  by_cases hw : w ∈ U
  · exact projective_sheafifiedYoneda_of_mem hQ U ⟨w, hw⟩
  · exact projective_sheafifiedYoneda_of_not_mem hQ hw

/-- Corollary 6.7(b), initial object case (line 873): when $w \notin \Sigma$
and $\mathrm{Red}_\Sigma(w) = \varnothing$, $a\,y(w)$ is an initial object of
$\mathrm{Sh}(\mathrm{Paths}(Q), G_\Sigma)$. -/
noncomputable def isInitialSheafifiedYonedaOfIsEmptyRedPath [Finite Q]
    (hQ : Quiver.IsAcyclic Q) {U : Set Q} {w : Q} (hw : w ∉ U)
    [IsEmpty (RedPath Q U w)] :
    IsInitial (sheafifiedYoneda hQ U w) := by
  let eqv := sheafRestrictionEquiv.{u, v, 0} hQ U
  let iso₀ := restrictSheafifiedYonedaIsoSigmaOfNotMem hQ hw
  refine IsInitial.ofUniqueHom
    (fun G ↦ eqv.fullyFaithfulFunctor.preimage
      (iso₀.hom ≫
        { app op_x := TypeCat.ofHom fun p ↦ isEmptyElim p.1
          naturality {X Y} _ :=
            TypeCat.homEquiv.injective (funext fun p ↦ isEmptyElim p.1) }))
    fun G m ↦ eqv.functor.map_injective ?_
  rw [eqv.fullyFaithfulFunctor.map_preimage, ← Iso.cancel_iso_inv_left iso₀]
  ext op_x p
  exact isEmptyElim p.1

/-! ### Corollary 6.7(c): Complete classification of projectives -/

private theorem ofVertex_hom_eq_eqToHom_of_isAcyclic {R : Type u₁} [Quiver.{v₁} R]
    (hR : Quiver.IsAcyclic R) {u w : R} (f : ofVertex u ⟶ ofVertex w) (hw : w = u) :
    f = eqToHom (congrArg ofVertex hw.symm) := by
  subst hw
  have hlen : (ofVertexHomToPath f).length = 0 := by
    by_contra hne
    exact hR.not_length_pos (ofVertexHomToPath f) (Nat.pos_of_ne_zero hne)
  apply ofVertexHomToPath_injective
  rw [eqToHom_refl, ofVertexHomToPath_id]
  rcases hp : ofVertexHomToPath f with _ | ⟨g, a⟩
  · rfl
  · rw [hp] at hlen
    simp at hlen

/-- For any acyclic quiver $R$, every projective presheaf $P : (\mathrm{Paths}(R))^{\mathrm{op}} \to
\mathrm{Type}(\max u_1 v_1)$ is isomorphic to a coproduct of representable presheaves $y(u)$
(proof of Corollary 6.7(c), lines 893–897). -/
theorem projective_presheaf_paths_iff_exists_coproduct_yoneda {R : Type u₁} [Quiver.{v₁} R]
    (hR : Quiver.IsAcyclic R) (P : (Paths R)ᵒᵖ ⥤ Type (max u₁ v₁)) :
    Projective P ↔
      ∃ (I : Type (max u₁ v₁)) (idx : I → R),
        Nonempty (P ≅ ∐ fun i : I ↦ yoneda.obj (ofVertex (idx i))) := by
  constructor
  · intro hP
    let _ : Projective P := hP
    let J := Σ u : R, P.obj (op (ofVertex u))
    let Y := sigmaPresheaf fun j : J ↦ yoneda.obj (ofVertex j.1)
    let π : Y ⟶ P :=
      { app op_x := TypeCat.ofHom fun ⟨j, f⟩ ↦ P.map f.op j.2
        naturality {op_x₂ op_x₁} g := by
          ext p
          rcases p with ⟨j, f⟩
          change P.map (g.unop ≫ f).op j.2 = P.map g (P.map f.op j.2)
          rw [op_comp, P.map_comp]
          rfl }
    have hπ_epi : Epi π := by
      rw [NatTrans.epi_iff_epi_app]
      intro op_x
      rw [epi_iff_surjective]
      intro b
      let x := op_x.unop
      let a : P.obj (op (ofVertex (toVertex x))) :=
        P.map (ofVertexToHom (u := toVertex x) (z := x) Path.nil).op b
      refine ⟨⟨⟨toVertex x, a⟩, homToOfVertex (z := x) Path.nil⟩, ?_⟩
      change P.map (homToOfVertex (z := x) Path.nil).op
        (P.map (ofVertexToHom (u := toVertex x) (z := x) Path.nil).op b) = b
      have hmap : P.map (homToOfVertex (z := x) Path.nil).op
          (P.map (ofVertexToHom (u := toVertex x) (z := x) Path.nil).op b) =
        P.map (homToOfVertex (z := x) Path.nil ≫
          ofVertexToHom (u := toVertex x) (z := x) Path.nil).op b := by
        rw [op_comp, P.map_comp]
        rfl
      rw [hmap, homToOfVertex_nil_comp_ofVertexToHom_nil, op_id, P.map_id]
      rfl
    let _ : Epi π := hπ_epi
    let s : P ⟶ Y := Projective.factorThru (𝟙 P) π
    have hsπ : s ≫ π = 𝟙 P := Projective.factorThru_comp (𝟙 P) π
    let e : Y ⟶ Y := π ≫ s
    have hse : s ≫ e = s := by
      change s ≫ (π ≫ s) = s
      rw [← Category.assoc, hsπ, Category.id_comp]
    have hee : e ≫ e = e := by
      change (π ≫ s) ≫ (π ≫ s) = π ≫ s
      rw [Category.assoc, ← Category.assoc s π s, hsπ, Category.id_comp]
    let ιJ (j : J) : Y.obj (op (ofVertex j.1)) := ⟨j, 𝟙 (ofVertex j.1)⟩
    let φ (j : J) : J := (e.app (op (ofVertex j.1)) (ιJ j)).1
    let pJ (j : J) : ofVertex j.1 ⟶ ofVertex (φ j).1 := (e.app (op (ofVertex j.1)) (ιJ j)).2
    have he_formula : ∀ {x : Paths R} (j : J) (f : x ⟶ ofVertex j.1),
        e.app (op x) ⟨j, f⟩ = ⟨φ j, f ≫ pJ j⟩ := by
      intro x j f
      have hnat := ConcreteCategory.congr_hom (e.naturality f.op) (ιJ j)
      change e.app (op x) ⟨j, f ≫ 𝟙 (ofVertex j.1)⟩ = ⟨φ j, f ≫ pJ j⟩ at hnat
      rwa [Category.comp_id] at hnat
    have hpJ_id : ∀ (j : J) (hj : φ j = j),
        pJ j = eqToHom (congrArg (fun k : J ↦ ofVertex k.1) hj.symm) :=
      fun j hj ↦ ofVertex_hom_eq_eqToHom_of_isAcyclic hR (pJ j) (congrArg Sigma.fst hj)
    let I := { k : J // φ k = k }
    have hs_mem : ∀ {x : Paths R} (b : P.obj (op x)),
        φ (s.app (op x) b).1 = (s.app (op x) b).1 := by
      intro x b
      have hsb := ConcreteCategory.congr_hom (NatTrans.congr_app hse (op x)) b
      change e.app (op x) (s.app (op x) b) = s.app (op x) b at hsb
      rcases hs_eq : s.app (op x) b with ⟨j, f⟩
      rw [hs_eq, he_formula j f] at hsb
      exact congrArg Sigma.fst hsb
    let isoSigma : P ≅ sigmaPresheaf (fun i : I ↦ yoneda.obj (ofVertex i.1.1)) :=
      NatIso.ofComponents
        (fun op_x ↦
          let x := op_x.unop
          { hom := TypeCat.ofHom fun b ↦
              ⟨⟨(s.app op_x b).1, hs_mem b⟩, (s.app op_x b).2⟩
            inv := TypeCat.ofHom fun ⟨i, f⟩ ↦
              π.app op_x ⟨i.1, f⟩
            hom_inv_id := by
              ext b
              exact ConcreteCategory.congr_hom (NatTrans.congr_app hsπ op_x) b
            inv_hom_id := TypeCat.homEquiv.injective (funext fun ⟨⟨k, hk⟩, f⟩ ↦ by
              have htot : s.app op_x (π.app op_x ⟨k, f⟩) = ⟨k, f⟩ := by
                change e.app op_x ⟨k, f⟩ = ⟨k, f⟩
                rw [he_formula k f]
                have h_gen : ∀ (k' : J) (hk' : k' = k) (p' : ofVertex k.1 ⟶ ofVertex k'.1),
                    p' = eqToHom (congrArg (fun j : J ↦ ofVertex j.1) hk'.symm) →
                    (⟨k', f ≫ p'⟩ : Σ j : J, (x ⟶ ofVertex j.1)) = ⟨k, f⟩ := by
                  rintro k' rfl p' rfl
                  simp
                exact h_gen (φ k) hk (pJ k) (hpJ_id k hk)
              let liftY : (u : Y.obj op_x) → φ u.1 = u.1 →
                  Σ i : I, (x ⟶ ofVertex i.1.1) :=
                fun u hu ↦ ⟨⟨u.1, hu⟩, u.2⟩
              have h_lift : ∀ (u₁ u₂ : Y.obj op_x) (h₁ : φ u₁.1 = u₁.1) (h₂ : φ u₂.1 = u₂.1),
                  u₁ = u₂ → liftY u₁ h₁ = liftY u₂ h₂ := by
                rintro u₁ _ h₁ h₂ rfl
                rfl
              exact h_lift (s.app op_x (π.app op_x ⟨k, f⟩)) ⟨k, f⟩
                (hs_mem (π.app op_x ⟨k, f⟩)) hk htot) })
        fun {op_x₂ op_x₁} g ↦ TypeCat.homEquiv.injective (funext fun b ↦ by
          have hsnat : s.app op_x₁ (P.map g b) =
              (⟨(s.app op_x₂ b).1, g.unop ≫ (s.app op_x₂ b).2⟩ : Y.obj op_x₁) :=
            ConcreteCategory.congr_hom (s.naturality g) b
          let liftY : (u : Y.obj op_x₁) → φ u.1 = u.1 →
              Σ i : I, (op_x₁.unop ⟶ ofVertex i.1.1) :=
            fun u hu ↦ ⟨⟨u.1, hu⟩, u.2⟩
          have h_lift : ∀ (u₁ u₂ : Y.obj op_x₁) (h₁ : φ u₁.1 = u₁.1) (h₂ : φ u₂.1 = u₂.1),
              u₁ = u₂ → liftY u₁ h₁ = liftY u₂ h₂ := by
            rintro u₁ _ h₁ h₂ rfl
            rfl
          exact h_lift (s.app op_x₁ (P.map g b))
            ⟨(s.app op_x₂ b).1, g.unop ≫ (s.app op_x₂ b).2⟩
            (hs_mem (P.map g b)) (hs_mem b) hsnat)
    exact ⟨I, fun i ↦ i.1.1, ⟨isoSigma ≪≫ sigmaPresheafIsoCoproduct _⟩⟩
  · rintro ⟨I, idx, ⟨isoP⟩⟩
    let _ : ∀ i : I, Projective (yoneda.obj (ofVertex (idx i))) :=
      fun i ↦ projective_yoneda_obj (ofVertex (idx i))
    exact Projective.of_iso isoP.symm inferInstance

/-- Corollary 6.7(c) (lines 874–875): the projective objects of
$\mathrm{Sh}(\mathrm{Paths}(Q), G_\Sigma)$ are up to isomorphism exactly the coproducts of the
sheafified representables $a\,y(u)$ with $u \in \Sigma$. -/
theorem projective_sheaf_subcatTopology_iff_exists_coproduct_sheafifiedYoneda [Finite Q]
    (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (F : Sheaf (subcatTopology hQ U) (Type (max u v))) :
    Projective F ↔
      ∃ (I : Type (max u v)) (idx : I → ReducedQuiver Q U),
        Nonempty (F ≅ ∐ fun i : I ↦ sheafifiedYoneda hQ U (idx i).val) := by
  let eqv := sheafRestrictionEquiv.{u, v, 0} hQ U
  constructor
  · intro hF
    have hF₀ : Projective (eqv.functor.obj F) :=
      (eqv.map_projective_iff F).mpr hF
    obtain ⟨I, idx, ⟨iso₀⟩⟩ :=
      (projective_presheaf_paths_iff_exists_coproduct_yoneda
        (isAcyclic_reducedQuiver hQ U) (eqv.functor.obj F)).mp hF₀
    exact ⟨I, idx,
      ⟨isoCoproductOfRestrictIsoSigma hQ U idx
        (iso₀ ≪≫ (sigmaPresheafIsoCoproduct _).symm)⟩⟩
  · rintro ⟨I, idx, ⟨isoF⟩⟩
    let _ : ∀ i : I, Projective (sheafifiedYoneda hQ U (idx i).val) :=
      fun i ↦ projective_sheafifiedYoneda_of_mem hQ U (idx i)
    exact Projective.of_iso isoF.symm inferInstance

/-- Every $G_\Sigma$-sheaf topos has enough projectives (immediate from Corollary 6.7(a),(c)). -/
theorem enoughProjectives_sheaf_subcatTopology [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    EnoughProjectives (Sheaf (subcatTopology hQ U) (Type (max u v))) :=
  (sheafRestrictionEquiv.{u, v, 0} hQ U).symm.enoughProjectives_iff.mp
    { presentation F₀ := by
        let J := Σ u : ReducedQuiver Q U, F₀.obj (op (ofVertex u))
        let fam : J → ((Paths (ReducedQuiver Q U))ᵒᵖ ⥤ Type (max u v)) :=
          fun j ↦ yoneda.obj (ofVertex j.1)
        let π₀ : sigmaPresheaf fam ⟶ F₀ :=
          { app op_x := TypeCat.ofHom fun ⟨j, f⟩ ↦ F₀.map f.op j.2
            naturality {op_x₂ op_x₁} g := by
              ext p
              rcases p with ⟨j, f⟩
              change F₀.map (g.unop ≫ f).op j.2 = F₀.map g (F₀.map f.op j.2)
              rw [op_comp, F₀.map_comp]
              rfl }
        have hπ₀_epi : Epi π₀ := by
          rw [NatTrans.epi_iff_epi_app]
          intro op_x
          rw [epi_iff_surjective]
          intro b
          let x := op_x.unop
          let a := F₀.map (ofVertexToHom (u := toVertex x) (z := x) Path.nil).op b
          refine ⟨⟨⟨toVertex x, a⟩, homToOfVertex (z := x) Path.nil⟩, ?_⟩
          change F₀.map (homToOfVertex (z := x) Path.nil).op
            (F₀.map (ofVertexToHom (u := toVertex x) (z := x) Path.nil).op b) = b
          have hmap : F₀.map (homToOfVertex (z := x) Path.nil).op
              (F₀.map (ofVertexToHom (u := toVertex x) (z := x) Path.nil).op b) =
            F₀.map (homToOfVertex (z := x) Path.nil ≫
              ofVertexToHom (u := toVertex x) (z := x) Path.nil).op b := by
            rw [op_comp, F₀.map_comp]
            rfl
          rw [hmap, homToOfVertex_nil_comp_ofVertexToHom_nil, op_id, F₀.map_id]
          rfl
        let _ : ∀ j : J, Projective (fam j) := fun j ↦ projective_yoneda_obj (ofVertex j.1)
        let _ : Projective (sigmaPresheaf fam) :=
          Projective.of_iso (sigmaPresheafIsoCoproduct fam).symm inferInstance
        let _ : Epi π₀ := hπ₀_epi
        exact ⟨{ p := sigmaPresheaf fam, f := π₀ }⟩ }

end ProjectivesInSheaves

end

end Papers.arxiv_2510_23580

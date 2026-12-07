module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Lynch, Markus Lohmayer, "Directories:
   A Convenient and Well-Behaved Formalism for Hierarchical Organization in Categorical Systems
   Theory", arXiv:2504.19389, https://arxiv.org/abs/2504.19389v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19389.Directories
public import PaperLib.CategoryTheory.Monad.Cartesian
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Cartesian Polynomial Functors and Cartesianness of `dtryMonad`

Formalization of cartesian polynomial functors (`preservesPullbacks_toFunctor`,
`isCartesianNatTrans_toNatTrans_iff`), whiskering and Beck distributive-law closure
(`isCartesianMonad_compMonad`), and cartesianness of `maybeMonad`, `FreeTree`,
`neRecordMaybeDistributiveLaw`, and `dtryMonad` from Owen Lynch and Markus Lohmayer,
*"Directories: A Convenient and Well-Behaved Formalism for Hierarchical Organization in
Categorical Systems Theory"* (`arXiv:2504.19389v2`).

## Main declarations

* `preservesPullbacks_toFunctor`, `instPreservesPullbacksToFunctor`, `PFunctorHom.onDir`,
  `toNatTrans`, `isCartesianNatTrans_toNatTrans_iff`: pullback preservation and cartesianness of
  polynomial container morphisms.
* `isCartesianNatTrans_whiskerLeft`, `isCartesianNatTrans_whiskerRight`,
  `isCartesianMonad_compMonad`: whiskering and Beck distributive-law composition of cartesian
  monads.
* `isCartesianMonad_maybe`, `isCartesianMonad_freeTree`,
  `isCartesianNatTrans_neRecordMaybeHalfDistributiveLaw`,
  `isCartesianNatTrans_neRecordMaybeDistributiveLaw`, `isCartesianMonad_dtry`: cartesianness of
  the directory polynomial monad `dtryMonad Sym`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ConcreteCategory

universe v u v₁ v₂ v₃ u₁ u₂ u₃

/-! ### Part 1: Cartesian Polynomial Functors & `IsCartesianMonad (dtryMonad Sym)` -/

section CartesianPolynomial

private lemma pFunctor_isPullback {P : PFunctor.{u, u}} {W X Y Z : Type u}
    {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z} (h : IsPullback t l r b) :
    IsPullback ((toFunctor P).map t) ((toFunctor P).map l)
      ((toFunctor P).map r) ((toFunctor P).map b) := by
  obtain ⟨hw, hinj, hex⟩ := (Types.isPullback_iff t r l b).mp h
  refine (Types.isPullback_iff _ _ _ _).mpr ⟨by rw [← (toFunctor P).map_comp,
      ← (toFunctor P).map_comp, hw], ?_, ?_⟩
  · rintro ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ ⟨ht, hl⟩
    change PFunctor.Obj.mk a₁ (t ∘ g₁) = PFunctor.Obj.mk a₂ (t ∘ g₂) at ht
    change PFunctor.Obj.mk a₁ (l ∘ g₁) = PFunctor.Obj.mk a₂ (l ∘ g₂) at hl
    injection ht with ha hgt
    subst ha
    have hgt' := eq_of_heq hgt
    injection hl with _ hgl
    congr 1; funext d
    exact hinj (g₁ d) (g₂ d) ⟨congrFun hgt' d, congrFun hgl d⟩
  · rintro ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ hrb
    change PFunctor.Obj.mk a₁ (r ∘ g₁) = PFunctor.Obj.mk a₂ (b ∘ g₂) at hrb
    injection hrb with ha hgrb
    subst ha
    have hgrb' := eq_of_heq hgrb
    have hchoice : ∀ d : P.B a₁, ∃ w : W, t w = g₁ d ∧ l w = g₂ d :=
      fun d ↦ hex (g₁ d) (g₂ d) (congrFun hgrb' d)
    refine ⟨PFunctor.Obj.mk a₁ fun d ↦ (hchoice d).choose, ?_, ?_⟩
    · exact congrArg (PFunctor.Obj.mk a₁) (funext fun d ↦ (hchoice d).choose_spec.1)
    · exact congrArg (PFunctor.Obj.mk a₁) (funext fun d ↦ (hchoice d).choose_spec.2)

/-- Every polynomial container functor `toFunctor P` preserves pullbacks in `Type u`. -/
theorem preservesPullbacks_toFunctor (P : PFunctor.{u, u}) :
    PreservesLimitsOfShape WalkingCospan (toFunctor P) := by
  refine ⟨fun {K} ↦ ?_⟩
  let f := K.map WalkingCospan.Hom.inl
  let g := K.map WalkingCospan.Hom.inr
  suffices PreservesLimit (cospan f g) (toFunctor P) from
    preservesLimit_of_iso_diagram (toFunctor P) (diagramIsoCospan K).symm
  apply preservesLimit_of_preserves_limit_cone (Types.pullbackLimitCone f g).isLimit
  have hpb : IsPullback ((Types.pullbackCone f g).fst) ((Types.pullbackCone f g).snd) f g :=
    { w := (Types.pullbackCone f g).condition
      isLimit' := ⟨(Types.pullbackLimitCone f g).isLimit⟩ }
  exact ((Types.pullbackCone f g).isLimitMapConeEquiv (toFunctor P)).symm
    (pFunctor_isPullback hpb).isLimit

instance instPreservesPullbacksToFunctor (P : PFunctor.{u, u}) :
    PreservesLimitsOfShape WalkingCospan (toFunctor P) :=
  preservesPullbacks_toFunctor P

/-- Contravariant direction map of a polynomial container morphism `f : PFunctorHom P Q`. -/
abbrev PFunctorHom.onDir {P Q : PFunctor.{u, u}} (f : PFunctorHom P Q) (a : P.A) :
    Q.B (f.toPos a) → P.B a :=
  f.back a

/-- Realizes `f : PFunctorHom P Q` as a natural transformation `toFunctor P ⟶ toFunctor Q`. -/
abbrev toNatTrans {P Q : PFunctor.{u, u}} (f : PFunctorHom P Q) : toFunctor P ⟶ toFunctor Q :=
  pFunctorHomToNatTrans f

/-- A polynomial container morphism `f : PFunctorHom P Q` induces a cartesian natural transformation
if and only if its contravariant direction map `f.onDir a` is bijective for every position `a`. -/
theorem isCartesianNatTrans_toNatTrans_iff {P Q : PFunctor.{u, u}} (f : PFunctorHom P Q) :
    IsCartesianNatTrans (toNatTrans f) ↔ ∀ a : P.A, Function.Bijective (f.onDir a) := by
  rw [isCartesianNatTrans_iff]
  constructor
  · intro hCart a
    classical
    let uBool : ULift.{u} Bool ⟶ PUnit.{u + 1} := TypeCat.ofHom fun _ ↦ PUnit.unit
    obtain ⟨_, hinjB, hexB⟩ := (Types.isPullback_iff _ _ _ _).mp (hCart uBool)
    constructor
    · intro d₁ d₂ hd
      let hTest : Q.B (f.toPos a) → ULift.{u} Bool :=
        fun d ↦ ULift.up (decide (d = d₁) && decide (d ≠ d₂))
      have hcomm : (toFunctor Q).map uBool (PFunctor.Obj.mk (f.toPos a) hTest) =
          (toNatTrans f).app PUnit.{u + 1} (PFunctor.Obj.mk a fun _ ↦ PUnit.unit) :=
        congrArg (PFunctor.Obj.mk (f.toPos a)) (funext fun _ ↦ rfl)
      obtain ⟨⟨a', k⟩, hkQ, hkP⟩ := hexB (PFunctor.Obj.mk (f.toPos a) hTest)
        (PFunctor.Obj.mk a fun _ ↦ PUnit.unit) hcomm
      change PFunctor.Obj.mk a' _ = PFunctor.Obj.mk a _ at hkP
      injection hkP with ha' _
      subst ha'
      change PFunctor.Obj.mk (f.toPos a') (k ∘ f.onDir a') =
        PFunctor.Obj.mk (f.toPos a') hTest at hkQ
      injection hkQ with _ hkfun
      have eq1 : k (f.onDir a' d₁) = hTest d₁ := congrFun hkfun d₁
      have eq2 : k (f.onDir a' d₂) = hTest d₂ := congrFun hkfun d₂
      rw [hd] at eq1
      have h12 : hTest d₁ = hTest d₂ := eq1.symm.trans eq2
      dsimp [hTest] at h12
      by_contra hne
      simp [hne] at h12
    · intro b
      let g₁ : P.B a → ULift.{u} Bool := fun x ↦ ULift.up (decide (x = b))
      let g₂ : P.B a → ULift.{u} Bool := fun _ ↦ ULift.up false
      by_contra hnot
      have hsame : (toNatTrans f).app (ULift.{u} Bool) (PFunctor.Obj.mk a g₁) =
          (toNatTrans f).app (ULift.{u} Bool) (PFunctor.Obj.mk a g₂) := by
        refine congrArg (PFunctor.Obj.mk (f.toPos a)) (funext fun d ↦ ?_)
        dsimp [PFunctorHom.onDir, g₁, g₂]
        have hdb : f.onDir a d ≠ b := fun h ↦ hnot ⟨d, h⟩
        simp [hdb]
      have heq := hinjB (PFunctor.Obj.mk a g₁) (PFunctor.Obj.mk a g₂) ⟨hsame, rfl⟩
      injection heq with _ hg
      have hgb := congrFun hg b
      dsimp [g₁, g₂] at hgb
      simp at hgb
  · intro hbij X Y k
    refine (Types.isPullback_iff _ _ _ _).mpr ⟨((toNatTrans f).naturality k).symm, ?_, ?_⟩
    · rintro ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ ⟨hQ, hY⟩
      change PFunctor.Obj.mk a₁ (k ∘ g₁) = PFunctor.Obj.mk a₂ (k ∘ g₂) at hY
      injection hY with ha _
      subst ha
      change PFunctor.Obj.mk (f.toPos a₁) (g₁ ∘ f.onDir a₁) =
        PFunctor.Obj.mk (f.toPos a₁) (g₂ ∘ f.onDir a₁) at hQ
      injection hQ with _ hgQ
      congr 1; funext b
      obtain ⟨d, rfl⟩ := (hbij a₁).2 b
      exact congrFun hgQ d
    · rintro ⟨q, hX⟩ ⟨a, hY⟩ hcomm
      change PFunctor.Obj.mk q (k ∘ hX) = PFunctor.Obj.mk (f.toPos a) (hY ∘ f.onDir a) at hcomm
      injection hcomm with hq hfun
      subst hq
      let e : Q.B (f.toPos a) ≃ P.B a := Equiv.ofBijective (f.onDir a) (hbij a)
      have hfun' : k ∘ hX = hY ∘ e := eq_of_heq hfun
      refine ⟨PFunctor.Obj.mk a (hX ∘ e.symm), ?_, ?_⟩
      · exact congrArg (PFunctor.Obj.mk (f.toPos a)) (funext fun d ↦ by
          change hX (e.symm (e d)) = hX d; rw [e.symm_apply_apply])
      · exact congrArg (PFunctor.Obj.mk a) (funext fun b ↦ by
          change k (hX (e.symm b)) = hY b
          have h1 := congrFun hfun' (e.symm b); dsimp at h1
          rwa [e.apply_symm_apply] at h1)

end CartesianPolynomial

section WhiskeringAndBeckComposite

/-- Pre-whiskering a cartesian natural transformation `α : F₁ ⟶ F₂` by any functor `H` yields a
cartesian natural transformation. -/
theorem isCartesianNatTrans_whiskerLeft {B : Type u₁} [Category.{v₁} B]
    {C : Type u₂} [Category.{v₂} C] {D : Type u₃} [Category.{v₃} D]
    (H : B ⥤ C) {F₁ F₂ : C ⥤ D} {α : F₁ ⟶ F₂} (hα : IsCartesianNatTrans α) :
    IsCartesianNatTrans (Functor.whiskerLeft H α) := by
  rw [isCartesianNatTrans_iff] at hα ⊢
  exact fun _ _ f ↦ hα (H.map f)

/-- Post-whiskering a cartesian natural transformation `α : F₁ ⟶ F₂` by a pullback-preserving
functor `G` yields a cartesian natural transformation. -/
theorem isCartesianNatTrans_whiskerRight {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]
    {F₁ F₂ : C ⥤ D} {α : F₁ ⟶ F₂} (hα : IsCartesianNatTrans α)
    (G : D ⥤ E) [PreservesLimitsOfShape WalkingCospan G] :
    IsCartesianNatTrans (Functor.whiskerRight α G) := by
  rw [isCartesianNatTrans_iff] at hα ⊢
  exact fun _ _ f ↦ (hα f).map G

/-- If `S` and `T` are cartesian monads on `C` and `l : Monad.DistributiveLaw S T` has a cartesian
underlying natural transformation, then the Beck composite monad `l.compMonad` is cartesian. -/
theorem isCartesianMonad_compMonad {C : Type u} [Category.{v} C] {S T : Monad C}
    (l : Monad.DistributiveLaw S T) (hS : IsCartesianMonad S) (hT : IsCartesianMonad T)
    (hl : IsCartesianNatTrans l.toNatTrans) :
    IsCartesianMonad l.compMonad := by
  have := hS.preservesPullbacks
  have := hT.preservesPullbacks
  rw [isCartesianMonad_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [Monad.DistributiveLaw.compMonad_def]
    exact Limits.comp_preservesLimitsOfShape (S : C ⥤ C) (T : C ⥤ C)
  · rw [isCartesianNatTrans_iff]
    intro X Y f
    change IsPullback (S.η.app X ≫ T.η.app (S.obj X)) f
      (T.map (S.map f)) (S.η.app Y ≫ T.η.app (S.obj Y))
    exact (hS.isPullback_η f).paste_horiz (hT.isPullback_η (S.map f))
  · rw [isCartesianNatTrans_iff]
    intro X Y f
    change IsPullback
      (T.map (l.app (S.obj X)) ≫ T.μ.app (S.obj (S.obj X)) ≫ T.map (S.μ.app X))
      (T.map (S.map (T.map (S.map f))))
      (T.map (S.map f))
      (T.map (l.app (S.obj Y)) ≫ T.μ.app (S.obj (S.obj Y)) ≫ T.map (S.μ.app Y))
    exact (hT.map_isPullback (hl.isPullback (S.map f))).paste_horiz
      ((hT.isPullback_μ (S.map (S.map f))).paste_horiz (hT.map_isPullback (hS.isPullback_μ f)))

end WhiskeringAndBeckComposite

section DtryCartesian

private lemma option_isPullback {W X Y Z : Type u}
    {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z} (h : IsPullback t l r b) :
    IsPullback (maybeMonad.map t) (maybeMonad.map l) (maybeMonad.map r) (maybeMonad.map b) := by
  obtain ⟨hw, hinj, hex⟩ := (Types.isPullback_iff t r l b).mp h
  refine (Types.isPullback_iff _ _ _ _).mpr ⟨by rw [← maybeMonad.map_comp,
      ← maybeMonad.map_comp, hw], ?_, ?_⟩
  · rintro (_ | w₁) (_ | w₂) ⟨ht, hl⟩
    · rfl
    · cases ht
    · cases ht
    · exact congrArg some (hinj w₁ w₂ ⟨Option.some.inj ht, Option.some.inj hl⟩)
  · rintro (_ | x) (_ | y) hrb
    · exact ⟨none, rfl, rfl⟩
    · cases hrb
    · cases hrb
    · obtain ⟨w, htw, hlw⟩ := hex x y (Option.some.inj hrb)
      exact ⟨some w, congrArg some htw, congrArg some hlw⟩

/-- The `Maybe` (`Option`) monad on `Type u` is a cartesian monad. -/
theorem isCartesianMonad_maybe : IsCartesianMonad maybeMonad.{u} := by
  have hpres : PreservesLimitsOfShape WalkingCospan (maybeMonad.{u} : Type u ⥤ Type u) := by
    refine ⟨fun {K} ↦ ?_⟩
    let f := K.map WalkingCospan.Hom.inl
    let g := K.map WalkingCospan.Hom.inr
    suffices PreservesLimit (cospan f g) (maybeMonad.{u} : Type u ⥤ Type u) from
      preservesLimit_of_iso_diagram (maybeMonad.{u} : Type u ⥤ Type u) (diagramIsoCospan K).symm
    apply preservesLimit_of_preserves_limit_cone (Types.pullbackLimitCone f g).isLimit
    have hpb : IsPullback ((Types.pullbackCone f g).fst) ((Types.pullbackCone f g).snd) f g :=
      { w := (Types.pullbackCone f g).condition
        isLimit' := ⟨(Types.pullbackLimitCone f g).isLimit⟩ }
    exact ((Types.pullbackCone f g).isLimitMapConeEquiv _).symm (option_isPullback hpb).isLimit
  rw [isCartesianMonad_iff]
  refine ⟨hpres, ?_, ?_⟩
  · rw [isCartesianNatTrans_iff]
    intro X Y f
    refine (Types.isPullback_iff _ _ _ _).mpr ⟨(maybeMonad.η.naturality f).symm, ?_, ?_⟩
    · intro x₁ x₂ ⟨h1, _⟩
      exact Option.some.inj h1
    · intro o y h
      cases o with
      | none => cases h
      | some x =>
        change some (f x) = some y at h
        exact ⟨x, rfl, Option.some.inj h⟩
  · rw [isCartesianNatTrans_iff]
    intro X Y f
    refine (Types.isPullback_iff _ _ _ _).mpr ⟨(maybeMonad.μ.naturality f).symm, ?_, ?_⟩
    · rintro (_ | _ | x₁) (_ | _ | x₂) ⟨h1, h2⟩
      · rfl
      · cases h2
      · cases h1
      · cases h2
      · rfl
      · cases h1
      · cases h1
      · cases h1
      · congr 2; exact Option.some.inj h1
    · rintro (_ | x) ooy h
      · cases ooy with
        | none => exact ⟨none, rfl, rfl⟩
        | some oy =>
          cases oy with
          | none => exact ⟨some none, rfl, rfl⟩
          | some _ => cases h
      · cases ooy with
        | none => cases h
        | some oy =>
          cases oy with
          | none => cases h
          | some y =>
            change some (f x) = some y at h
            exact ⟨some (some x), rfl, congrArg (some ∘ some) (Option.some.inj h)⟩

private def freeTreeJoin {P : PFunctor.{u, u}} {X : Type u} :
    FreeTree P (FreeTree P X) → FreeTree P X
  | .pure t => t
  | .node a g => .node a fun b ↦ freeTreeJoin (g b)

private lemma freeTree_μ_eq_join (P : PFunctor.{u, u}) (X : Type u) :
    ∀ t : FreeTree P (FreeTree P X),
      (freeEndofunctorMonad (freeTreeAdjunction P)).μ.app X t = freeTreeJoin t
  | .pure _ => rfl
  | .node a g =>
    (freeEndofunctorMonad_freeTree_μ_node P X a g).trans
      (congrArg (FreeTree.node a) (funext fun b ↦ freeTree_μ_eq_join P X (g b)))

private lemma freeTreeJoin_inj {P : PFunctor.{u, u}} {X Y : Type u} (f : X → Y) :
    ∀ t₁ t₂ : FreeTree P (FreeTree P X),
      freeTreeJoin t₁ = freeTreeJoin t₂ →
      FreeTree.map (FreeTree.map f) t₁ = FreeTree.map (FreeTree.map f) t₂ →
      t₁ = t₂
  | .pure _, .pure _, hμ, _ => congrArg FreeTree.pure hμ
  | .pure _, .node _ _, _, hmap => by cases hmap
  | .node _ _, .pure _, _, hmap => by cases hmap
  | .node a₁ g₁, .node a₂ g₂, hμ, hmap => by
    injection hmap with ha hgmap
    subst ha
    have hgmap' := eq_of_heq hgmap
    change FreeTree.node a₁ (fun b ↦ freeTreeJoin (g₁ b)) =
      FreeTree.node a₁ (fun b ↦ freeTreeJoin (g₂ b)) at hμ
    injection hμ with _ hgμ
    congr 1; funext b
    exact freeTreeJoin_inj f (g₁ b) (g₂ b) (congrFun hgμ b) (congrFun hgmap' b)

private lemma freeTreeJoin_surj {P : PFunctor.{u, u}} {X Y : Type u} (f : X → Y) :
    ∀ (ty : FreeTree P (FreeTree P Y)) (tx : FreeTree P X),
      FreeTree.map f tx = freeTreeJoin ty →
      ∃ txx : FreeTree P (FreeTree P X),
        freeTreeJoin txx = tx ∧ FreeTree.map (FreeTree.map f) txx = ty
  | .pure _, tx, h => ⟨.pure tx, rfl, congrArg FreeTree.pure h⟩
  | .node _ _, .pure _, h => by cases h
  | .node a g, .node a' k, h => by
    change FreeTree.node a' (fun b ↦ FreeTree.map f (k b)) =
      FreeTree.node a (fun b ↦ freeTreeJoin (g b)) at h
    injection h with ha hk
    subst ha
    have hk' := eq_of_heq hk
    have hchild : ∀ b : P.B a', ∃ txx : FreeTree P (FreeTree P X),
        freeTreeJoin txx = k b ∧ FreeTree.map (FreeTree.map f) txx = g b :=
      fun b ↦ freeTreeJoin_surj f (g b) (k b) (congrFun hk' b)
    exact ⟨.node a' fun b ↦ (hchild b).choose,
      congrArg (FreeTree.node a') (funext fun b ↦ (hchild b).choose_spec.1),
      congrArg (FreeTree.node a') (funext fun b ↦ (hchild b).choose_spec.2)⟩

/-- For every polynomial container `P`, the free monad `freeEndofunctorMonad (freeTreeAdjunction P)`
is a cartesian monad. -/
theorem isCartesianMonad_freeTree (P : PFunctor.{u, u}) :
    IsCartesianMonad (freeEndofunctorMonad (freeTreeAdjunction P)) := by
  let M := freeEndofunctorMonad (freeTreeAdjunction P)
  rw [isCartesianMonad_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [freeEndofunctorMonad_freeTree_toFunctor]
    exact preservesLimitsOfShape_of_natIso (freeTreeFunctorIsoContainer P).symm
  · rw [isCartesianNatTrans_iff]
    intro X Y f
    refine (Types.isPullback_iff _ _ _ _).mpr ⟨(M.η.naturality f).symm, ?_, ?_⟩
    · intro x₁ x₂ ⟨h1, _⟩
      rw [freeEndofunctorMonad_freeTree_η_app_apply,
        freeEndofunctorMonad_freeTree_η_app_apply] at h1
      injection h1
    · intro (tx : FreeTree P X) (y : Y) h
      rw [freeEndofunctorMonad_freeTree_η_app_apply] at h
      cases tx with
      | pure x =>
        change FreeTree.pure (f x) = FreeTree.pure y at h
        injection h with hfx
        exact ⟨x, rfl, hfx⟩
      | node _ _ => cases h
  · rw [isCartesianNatTrans_iff]
    intro X Y f
    refine (Types.isPullback_iff _ _ _ _).mpr ⟨(M.μ.naturality f).symm, ?_, ?_⟩
    · intro t₁ t₂ ⟨h1, h2⟩
      have h1' : freeTreeJoin t₁ = freeTreeJoin t₂ :=
        (freeTree_μ_eq_join P X t₁).symm.trans (h1.trans (freeTree_μ_eq_join P X t₂))
      exact freeTreeJoin_inj f t₁ t₂ h1' h2
    · intro tx ty h
      have h' : FreeTree.map f tx = freeTreeJoin ty := h.trans (freeTree_μ_eq_join P Y ty)
      obtain ⟨txx, hj, hm⟩ := freeTreeJoin_surj f ty tx h'
      exact ⟨txx, (freeTree_μ_eq_join P X txx).trans hj, hm⟩

private lemma filterNothings_eq_some_iff {Sym : Type u} {α : Type v}
    (ds : NonEmptyRecord Sym (Option α)) (r : NonEmptyRecord Sym α) :
    filterNothings ds = some r ↔
      (∀ s, s ∈ r.fst.1 ↔ ∃ hs : s ∈ ds.fst.1, (ds.snd ⟨s, hs⟩).isSome = true) ∧
      ∀ (s : Sym) (hs_r : s ∈ r.fst.1) (hs_ds : s ∈ ds.fst.1),
        ds.snd ⟨s, hs_ds⟩ = some (r.snd ⟨s, hs_r⟩) := by
  constructor
  · intro h
    have hrec : r.toRecord = Record.filterSome ds.toRecord :=
      NonEmptyRecord.toRecord_of_coerce_eq_some h
    have hkeys : ∀ s, s ∈ r.fst.1 ↔ ∃ hs : s ∈ ds.fst.1, (ds.snd ⟨s, hs⟩).isSome = true := by
      intro s
      have hm : s ∈ r.toRecord.fst ↔ s ∈ (Record.filterSome ds.toRecord).fst := by rw [hrec]
      exact hm.trans (Record.mem_filterSome_fst ds.toRecord s)
    refine ⟨hkeys, fun s hs_r hs_ds ↦ ?_⟩
    obtain ⟨_, hsome⟩ := (hkeys s).mp hs_r
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    have hs_fs : s ∈ (Record.filterSome ds.toRecord).fst :=
      (Record.mem_filterSome_fst ds.toRecord s).mpr ⟨hs_ds, hsome⟩
    have hval_fs : (Record.filterSome ds.toRecord).snd ⟨s, hs_fs⟩ = v :=
      Record.filterSome_snd_eq ds.toRecord s hs_fs hs_ds hv
    have hr_val : r.snd ⟨s, hs_r⟩ = v := by
      have hheq : r.toRecord.snd ≍ (Record.filterSome ds.toRecord).snd := by rw [hrec]
      have harg : (⟨s, hs_r⟩ : { x : Sym // x ∈ r.toRecord.fst }) ≍
          (⟨s, hs_fs⟩ : { x : Sym // x ∈ (Record.filterSome ds.toRecord).fst }) := by
        have hfst : r.toRecord.fst = (Record.filterSome ds.toRecord).fst :=
          congrArg PFunctor.Obj.fst hrec
        rcases r with ⟨⟨Ur, hUr⟩, fr⟩
        change Ur = (Record.filterSome ds.toRecord).fst at hfst
        subst hfst; rfl
      exact (congr_heq hheq harg).trans hval_fs
    rw [hv, hr_val]
  · rintro ⟨hkeys, hvals⟩
    obtain ⟨x₀, hx₀_r⟩ := r.fst.2
    have hne : (Record.filterSome ds.toRecord).fst.Nonempty :=
      ⟨x₀, (Record.mem_filterSome_fst ds.toRecord x₀).mpr ((hkeys x₀).mp hx₀_r)⟩
    have hco : filterNothings ds =
        some (PFunctor.Obj.mk (P := neRecordPFunctor Sym)
          ⟨(Record.filterSome ds.toRecord).fst, hne⟩ (Record.filterSome ds.toRecord).snd) := by
      change (if h : (Record.filterSome ds.toRecord).fst.Nonempty then
        some (PFunctor.Obj.mk (P := neRecordPFunctor Sym)
          ⟨(Record.filterSome ds.toRecord).fst, h⟩
          (Record.filterSome ds.toRecord).snd) else none) = _
      exact dite_eq_left_of_eq_true (eq_true hne)
    rw [hco]; congr 1
    refine NonEmptyRecord.ext_keys ?_ ?_
    · apply Finset.ext; intro s
      exact (Record.mem_filterSome_fst ds.toRecord s).trans (hkeys s).symm
    · intro s hs_fs
      have hs_r : s ∈ r.fst.1 := (hkeys s).mpr ((Record.mem_filterSome_fst ds.toRecord s).mp hs_fs)
      obtain ⟨hs_ds, _⟩ := (Record.mem_filterSome_fst ds.toRecord s).mp hs_fs
      exact Record.filterSome_snd_eq ds.toRecord s hs_fs hs_ds (hvals s hs_r hs_ds)

private lemma filterNothings_pullback {Sym X Y : Type u} (f : X → Y) :
    (∀ ds₁ ds₂ : NonEmptyRecord Sym (Option X),
      filterNothings ds₁ = filterNothings ds₂ ∧
        (neRecordPFunctor Sym).map (Option.map f) ds₁ =
          (neRecordPFunctor Sym).map (Option.map f) ds₂ → ds₁ = ds₂) ∧
    (∀ (orx : Option (NonEmptyRecord Sym X)) (dsy : NonEmptyRecord Sym (Option Y)),
      Option.map ((neRecordPFunctor Sym).map f) orx = filterNothings dsy →
      ∃ dsx : NonEmptyRecord Sym (Option X),
        filterNothings dsx = orx ∧ (neRecordPFunctor Sym).map (Option.map f) dsx = dsy) := by
  constructor
  · rintro ⟨⟨U₁, hU₁⟩, g₁⟩ ⟨⟨U₂, hU₂⟩, g₂⟩ ⟨hfilt, hmap⟩
    change PFunctor.Obj.mk (P := neRecordPFunctor Sym) ⟨U₁, hU₁⟩ (Option.map f ∘ g₁) =
      PFunctor.Obj.mk (P := neRecordPFunctor Sym) ⟨U₂, hU₂⟩ (Option.map f ∘ g₂) at hmap
    injection hmap with hU hgmap
    cases hU
    have hgmap' : Option.map f ∘ g₁ = Option.map f ∘ g₂ := eq_of_heq hgmap
    congr 1; funext s
    have hc : Option.map f (g₁ s) = Option.map f (g₂ s) := congrFun hgmap' s
    rcases h1 : g₁ s with _ | x₁ <;> rcases h2 : g₂ s with _ | x₂
    · rfl
    · rw [h1, h2] at hc; cases hc
    · rw [h1, h2] at hc; cases hc
    · rcases hf1 : filterNothings (PFunctor.Obj.mk (P := neRecordPFunctor Sym) ⟨U₁, hU₁⟩ g₁)
        with _ | r
      · have hn : g₁ s = none := (filterNothings_eq_none_iff
          (PFunctor.Obj.mk (P := neRecordPFunctor Sym) ⟨U₁, hU₁⟩ g₁)).mp hf1 s
        rw [h1] at hn; cases hn
      · have hf2 : filterNothings (PFunctor.Obj.mk (P := neRecordPFunctor Sym) ⟨U₁, hU₁⟩ g₂) =
            some r := hfilt.symm.trans hf1
        obtain ⟨hkeys1, hvals1⟩ := (filterNothings_eq_some_iff _ r).mp hf1
        obtain ⟨_, hvals2⟩ := (filterNothings_eq_some_iff _ r).mp hf2
        have hs_r : s.1 ∈ r.fst.1 := (hkeys1 s.1).mpr ⟨s.2, by
          change (g₁ ⟨s.1, s.2⟩).isSome = true
          have hs_eq : (⟨s.1, s.2⟩ : { x : Sym // x ∈ U₁ }) = s := Subtype.ext rfl
          rw [hs_eq, h1]; rfl⟩
        have hv1 : g₁ s = some (r.snd ⟨s.1, hs_r⟩) := hvals1 s.1 hs_r s.2
        have hv2 : g₂ s = some (r.snd ⟨s.1, hs_r⟩) := hvals2 s.1 hs_r s.2
        exact congrArg some ((Option.some.inj (hv1.symm.trans h1)).symm.trans
          (Option.some.inj (hv2.symm.trans h2)))
  · rintro (_ | rx) ⟨⟨U, hU⟩, gy⟩ hcomm
    · refine ⟨PFunctor.Obj.mk (P := neRecordPFunctor Sym) ⟨U, hU⟩ fun _ ↦ none,
        (filterNothings_eq_none_iff _).mpr fun _ ↦ rfl, ?_⟩
      have hall := (filterNothings_eq_none_iff
        (PFunctor.Obj.mk (P := neRecordPFunctor Sym) ⟨U, hU⟩ gy)).mp hcomm.symm
      exact congrArg (PFunctor.Obj.mk (P := neRecordPFunctor Sym) ⟨U, hU⟩)
        (funext fun s ↦ (hall s).symm)
    · obtain ⟨hkeys, hvals⟩ := (filterNothings_eq_some_iff
        (PFunctor.Obj.mk (P := neRecordPFunctor Sym) ⟨U, hU⟩ gy) _).mp hcomm.symm
      classical
      let gx : { s : Sym // s ∈ U } → Option X := fun s ↦
        if hs : s.1 ∈ rx.fst.1 then some (rx.snd ⟨s.1, hs⟩) else none
      refine ⟨PFunctor.Obj.mk (P := neRecordPFunctor Sym) ⟨U, hU⟩ gx, ?_, ?_⟩
      · refine (filterNothings_eq_some_iff _ rx).mpr
          ⟨fun s ↦ ?_, fun s hs_rx hs_U ↦ ?_⟩
        · constructor
          · intro hs_rx
            obtain ⟨hs_U, _⟩ := (hkeys s).mp hs_rx
            refine ⟨hs_U, ?_⟩
            change (if hs : s ∈ rx.fst.1 then some (rx.snd ⟨s, hs⟩) else none).isSome = true
            rw [dite_eq_left_of_eq_true (eq_true hs_rx)]; rfl
          · rintro ⟨hs_U, hsome⟩
            change (if hs : s ∈ rx.fst.1 then some (rx.snd ⟨s, hs⟩) else none).isSome = true
              at hsome
            by_cases hs_rx : s ∈ rx.fst.1
            · exact hs_rx
            · rw [dite_eq_right_of_eq_false (eq_false hs_rx)] at hsome; cases hsome
        · change (if hs : s ∈ rx.fst.1 then some (rx.snd ⟨s, hs⟩) else none) =
            some (rx.snd ⟨s, hs_rx⟩)
          exact dite_eq_left_of_eq_true (eq_true hs_rx)
      · refine congrArg (PFunctor.Obj.mk (P := neRecordPFunctor Sym) ⟨U, hU⟩) (funext fun s ↦ ?_)
        change Option.map f (if hs : s.1 ∈ rx.fst.1 then some (rx.snd ⟨s, hs⟩) else none) = gy s
        by_cases hs_rx : s.1 ∈ rx.fst.1
        · rw [dite_eq_left_of_eq_true (eq_true hs_rx)]
          exact (hvals s.1 hs_rx s.2).symm
        · rw [dite_eq_right_of_eq_false (eq_false hs_rx)]
          rcases hgy : gy s with _ | _
          · rfl
          · exfalso
            refine hs_rx ((hkeys s.1).mpr ⟨s.2, ?_⟩)
            change (gy s).isSome = true; rw [hgy]; rfl

/-- The half-distributive law `neRecordMaybeHalfDistributiveLaw Sym` (`filterNothings`) is a
cartesian natural transformation. -/
theorem isCartesianNatTrans_neRecordMaybeHalfDistributiveLaw (Sym : Type u) :
    IsCartesianNatTrans (neRecordMaybeHalfDistributiveLaw Sym).toNatTrans := by
  rw [isCartesianNatTrans_iff]
  intro X Y f
  exact (Types.isPullback_iff _ _ _ _).mpr
    ⟨((neRecordMaybeHalfDistributiveLaw Sym).toNatTrans.naturality f).symm,
      (filterNothings_pullback f).1, (filterNothings_pullback f).2⟩

private def dtryNEDistrib {Sym X : Type u} : DtryNE Sym (Option X) → Option (DtryNE Sym X)
  | .pure mx => Option.map FreeTree.pure mx
  | .node U g => Option.map FreeTree.join (filterNothings ⟨U, fun s ↦ dtryNEDistrib (g s)⟩)

private lemma neRecordMaybeDistrib_eq (Sym X : Type u) :
    ∀ t : DtryNE Sym (Option X), (neRecordMaybeDistributiveLaw Sym).app X t = dtryNEDistrib t
  | .pure mx => neRecordMaybeDistrib_pure Sym X mx
  | .node U g =>
    (neRecordMaybeDistrib_join Sym X ⟨U, g⟩).trans
      (congrArg (fun k ↦ Option.map FreeTree.join (filterNothings ⟨U, k⟩))
        (funext fun s ↦ neRecordMaybeDistrib_eq Sym X (g s)))

private lemma dtryNEDistrib_naturality {Sym X Y : Type u} (f : X → Y) (t : DtryNE Sym (Option X)) :
    dtryNEDistrib (FreeTree.map (Option.map f) t) =
      Option.map (FreeTree.map f) (dtryNEDistrib t) := by
  have hnat := types_congr_hom
    ((neRecordMaybeDistributiveLaw Sym).toNatTrans.naturality (TypeCat.ofHom f)) t
  exact (neRecordMaybeDistrib_eq Sym Y _).symm.trans
    (hnat.trans (congrArg (Option.map (FreeTree.map f)) (neRecordMaybeDistrib_eq Sym X t)))

private lemma dtryNEDistrib_inj {Sym X Y : Type u} (f : X → Y) :
    ∀ t₁ t₂ : DtryNE Sym (Option X),
      dtryNEDistrib t₁ = dtryNEDistrib t₂ →
      FreeTree.map (Option.map f) t₁ = FreeTree.map (Option.map f) t₂ →
      t₁ = t₂
  | .pure mx₁, .pure mx₂, hd, hmap => by
    injection hmap with hopt
    cases mx₁ <;> cases mx₂
    · rfl
    · cases hopt
    · cases hopt
    · dsimp [dtryNEDistrib, Option.map] at hd
      injection hd with hp; injection hp with hx; subst hx; rfl
  | .pure _, .node _ _, _, hmap => by cases hmap
  | .node _ _, .pure _, _, hmap => by cases hmap
  | .node U₁ g₁, .node U₂ g₂, hd, hmap => by
    injection hmap with hU hgmap
    subst hU
    have hgmap' := eq_of_heq hgmap
    dsimp [dtryNEDistrib] at hd
    have hfilt : filterNothings ⟨U₁, fun s ↦ dtryNEDistrib (g₁ s)⟩ =
        filterNothings ⟨U₁, fun s ↦ dtryNEDistrib (g₂ s)⟩ := by
      rcases hf1 : filterNothings ⟨U₁, fun s ↦ dtryNEDistrib (g₁ s)⟩ with _ | r₁ <;>
        rcases hf2 : filterNothings ⟨U₁, fun s ↦ dtryNEDistrib (g₂ s)⟩ with _ | r₂
      · rfl
      · rw [hf1, hf2] at hd; cases hd
      · rw [hf1, hf2] at hd; cases hd
      · rw [hf1, hf2] at hd; dsimp [Option.map] at hd
        injection hd with hj; exact congrArg some (FreeTree.join_injective hj)
    have hnat_rec : (neRecordPFunctor Sym).map (Option.map (FreeTree.map f))
          ⟨U₁, fun s ↦ dtryNEDistrib (g₁ s)⟩ =
        (neRecordPFunctor Sym).map (Option.map (FreeTree.map f))
          ⟨U₁, fun s ↦ dtryNEDistrib (g₂ s)⟩ :=
      congrArg (PFunctor.Obj.mk (P := neRecordPFunctor Sym) U₁) (funext fun s ↦
        (dtryNEDistrib_naturality f (g₁ s)).symm.trans
          ((congrArg dtryNEDistrib (congrFun hgmap' s)).trans (dtryNEDistrib_naturality f (g₂ s))))
    have hrec_eq := (filterNothings_pullback (FreeTree.map f)).1 _ _ ⟨hfilt, hnat_rec⟩
    injection hrec_eq with _ hgd
    congr 1; funext s
    exact dtryNEDistrib_inj f (g₁ s) (g₂ s) (congrFun hgd s) (congrFun hgmap' s)

private lemma dtryNEDistrib_surj {Sym X Y : Type u} (f : X → Y) (ty : DtryNE Sym (Option Y)) :
    ∀ ox : Option (DtryNE Sym X),
      Option.map (FreeTree.map f) ox = dtryNEDistrib ty →
      ∃ tx : DtryNE Sym (Option X),
        dtryNEDistrib tx = ox ∧ FreeTree.map (Option.map f) tx = ty := by
  induction ty with
  | pure my =>
    intro ox h
    dsimp [dtryNEDistrib] at h
    cases ox with
    | none =>
      cases my with
      | none => exact ⟨.pure none, rfl, rfl⟩
      | some _ => cases h
    | some t =>
      cases my with
      | none => cases h
      | some _ =>
        dsimp [Option.map] at h; injection h with ht
        cases t with
        | pure x =>
          rw [FreeTree.map_pure] at ht; injection ht with hfx
          exact ⟨.pure (some x), rfl, congrArg (FreeTree.pure ∘ some) hfx⟩
        | node _ _ => cases ht
  | node U gy ih =>
    intro ox h
    dsimp [dtryNEDistrib] at h
    have hex_rec : ∃ rOx : Option (NonEmptyRecord Sym (DtryNE Sym X)),
        Option.map FreeTree.join rOx = ox ∧
        Option.map ((neRecordPFunctor Sym).map (FreeTree.map f)) rOx =
          filterNothings ⟨U, fun s ↦ dtryNEDistrib (gy s)⟩ := by
      rcases hfy : filterNothings ⟨U, fun s ↦ dtryNEDistrib (gy s)⟩ with _ | ry
      · rw [hfy] at h; cases ox with | none => exact ⟨none, rfl, rfl⟩ | some _ => cases h
      · rw [hfy] at h; cases ox with
        | none => cases h
        | some tx =>
          dsimp [Option.map] at h; injection h with htx
          cases tx with
          | pure _ => cases htx
          | node U' gx =>
            rcases ry with ⟨Uy, gry⟩
            change FreeTree.node U' (FreeTree.map f ∘ gx) = FreeTree.node Uy gry at htx
            injection htx with hU' hg'; subst hU'
            exact ⟨some ⟨U', gx⟩, rfl, congrArg some
              (congrArg (PFunctor.Obj.mk (P := neRecordPFunctor Sym) U') (eq_of_heq hg'))⟩
    obtain ⟨rOx, hrOx_join, hrOx_comm⟩ := hex_rec
    obtain ⟨⟨U_pre, g_ox⟩, hfilt_ox, hmap_ox⟩ :=
      (filterNothings_pullback (FreeTree.map f)).2 rOx _ hrOx_comm
    change PFunctor.Obj.mk (P := neRecordPFunctor Sym) U_pre
        (Option.map (FreeTree.map f) ∘ g_ox) =
      PFunctor.Obj.mk (P := neRecordPFunctor Sym) U (fun s ↦ dtryNEDistrib (gy s)) at hmap_ox
    injection hmap_ox with hU_eq hg_ox_eq; subst hU_eq
    have hg_ox_eq' := eq_of_heq hg_ox_eq
    have hchild : ∀ s : { x : Sym // x ∈ U_pre.1 }, ∃ tx : DtryNE Sym (Option X),
        dtryNEDistrib tx = g_ox s ∧ FreeTree.map (Option.map f) tx = gy s :=
      fun s ↦ ih s (g_ox s) (congrFun hg_ox_eq' s)
    refine ⟨.node U_pre fun s ↦ (hchild s).choose, ?_,
      congrArg (FreeTree.node U_pre) (funext fun s ↦ (hchild s).choose_spec.2)⟩
    dsimp [dtryNEDistrib]
    have hrec : (⟨U_pre, fun s ↦ dtryNEDistrib (hchild s).choose⟩ :
        NonEmptyRecord Sym (Option (DtryNE Sym X))) = ⟨U_pre, g_ox⟩ :=
      congrArg (PFunctor.Obj.mk (P := neRecordPFunctor Sym) U_pre)
        (funext fun s ↦ (hchild s).choose_spec.1)
    rw [hrec, hfilt_ox, hrOx_join]

/-- The Beck distributive law `neRecordMaybeDistributiveLaw Sym` is a cartesian natural
transformation. -/
theorem isCartesianNatTrans_neRecordMaybeDistributiveLaw (Sym : Type u) :
    IsCartesianNatTrans (neRecordMaybeDistributiveLaw Sym).toNatTrans := by
  rw [isCartesianNatTrans_iff]
  intro X Y f
  refine (Types.isPullback_iff _ _ _ _).mpr
    ⟨((neRecordMaybeDistributiveLaw Sym).toNatTrans.naturality f).symm, ?_, ?_⟩
  · intro t₁ t₂ ⟨h1, h2⟩
    have h1' : dtryNEDistrib t₁ = dtryNEDistrib t₂ :=
      (neRecordMaybeDistrib_eq Sym X t₁).symm.trans (h1.trans (neRecordMaybeDistrib_eq Sym X t₂))
    exact dtryNEDistrib_inj f t₁ t₂ h1' h2
  · intro ox ty h
    obtain ⟨tx, hd, hm⟩ := dtryNEDistrib_surj f ty ox
      (h.trans (neRecordMaybeDistrib_eq Sym Y ty))
    exact ⟨tx, (neRecordMaybeDistrib_eq Sym X tx).trans hd, hm⟩

/-- The directory polynomial monad `dtryMonad Sym` on `Type u` is a cartesian monad. -/
theorem isCartesianMonad_dtry (Sym : Type u) : IsCartesianMonad (dtryMonad Sym) :=
  isCartesianMonad_compMonad (neRecordMaybeDistributiveLaw Sym)
    (isCartesianMonad_freeTree (neRecordPFunctor Sym))
    isCartesianMonad_maybe
    (isCartesianNatTrans_neRecordMaybeDistributiveLaw Sym)

end DtryCartesian

end Papers.arxiv_2504_19389

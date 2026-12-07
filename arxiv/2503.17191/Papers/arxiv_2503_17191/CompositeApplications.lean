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

public import Papers.arxiv_2503_17191.CompatibleCompositeConstruction

/-!
# Distributive Laws from Compatible Composites and Applications

Formalization of Section 5 (`mainmatter/composite-monad-cont.tex:41–84`) of Chris
Purdy and Stefania Damato, *"Distributive Laws of Monadic Containers"* (`arXiv:2503.17191v2`),
extracting a monadic container distributive law from a compatible composite, establishing the
bijection between compatible composites and distributive laws under the singleton position
assumption (`[Subsingleton (C_S.B M_S.ι)] [Subsingleton (C_T.B M_T.ι)]`), proving
non-surjectivity when `[Subsingleton (C_S.B M_S.ι)]` fails, and formalizing the Zappa–Szép
product of monoids, the reader compatible composite, and the refinement-type `Σ`-universe
augmentation.

## Main declarations

- `Papers.arxiv_2503_17191.MonadicDistributiveLaw.ofCompatibleComposite`: extracts a monadic
  container distributive law `MonadicDistributiveLaw M_T M_S` (of `M_S` over `M_T` under Beck's
  convention) from a compatible composite of `M_S` over `M_T`
  (`mainmatter/composite-monad-cont.tex:41–47`), assuming `[Subsingleton (C_S.B M_S.ι)]` and
  `[Subsingleton (C_T.B M_T.ι)]`.
- `Papers.arxiv_2503_17191.compatibleCompositeEquivDistributiveLaw`,
  `Papers.arxiv_2503_17191.CompatibleComposite.ofDistributiveLaw_not_surjective`,
  `Papers.arxiv_2503_17191.MonadicDistributiveLaw.ofCompatibleComposite_formula_counterexample`:
  equivalence between `CompatibleComposite M_S M_T` and `MonadicDistributiveLaw M_T M_S` under
  `[Subsingleton (C_S.B M_S.ι)] [Subsingleton (C_T.B M_T.ι)]`, and counterexamples showing
  non-surjectivity of `CompatibleComposite.ofDistributiveLaw` and failure of the unguarded
  `(u, v)` formula without `[Subsingleton (C_S.B M_S.ι)]`.
- `Papers.arxiv_2503_17191.zappaSzepMonoid`,
  `Papers.arxiv_2503_17191.zappaSzep_compatibleComposite_shape`: Zappa–Szép product monoid on
  `A × B` induced by a matched pair of monoid actions via Proposition 5.2
  (`mainmatter/composite-monad-cont.tex:49`).
- `Papers.arxiv_2503_17191.readerCompatibleComposite`,
  `Papers.arxiv_2503_17191.ofDistributiveLaw_readerDistrLaw`: compatible composite for the
  reader monadic container (`mainmatter/composite-monad-cont.tex:51–57`).
- `Papers.arxiv_2503_17191.refinementCompatibleComposite`,
  `Papers.arxiv_2503_17191.refinementSigmaUniverse`,
  `Papers.arxiv_2503_17191.refinementAugment`,
  `Papers.arxiv_2503_17191.refinementAugment_injective`,
  `Papers.arxiv_2503_17191.refinementAugmentPosEquiv`: refinement-type `Σ`-universe
  augmentation (Example 5.5 in `mainmatter/composite-monad-cont.tex:61–84`).

## Formalization notes

In v2, `mainmatter/composite-monad-cont.tex:44` still writes swapped `ι^T`/`ι^S` unit shapes
(`(ι^T, λ_. s)` and `λ_. ι^S`), and `mainmatter/composite-monad-cont.tex:22,41–47` omits the
subsingleton unit-position hypotheses `[Subsingleton (C_S.B M_S.ι)]` and
`[Subsingleton (C_T.B M_T.ι)]`; see `Papers/arxiv_2503_17191/README.md`
`## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2503_17191

open CategoryTheory

universe u

/-!
### 1. Distributive law from a compatible composite (`mainmatter/composite-monad-cont.tex:41–47`)
-/

section CompatibleToDistrLaw

/-- Pack `C_S.Obj (C_T.Obj X)` into `(C_S.comp C_T).Obj X`. -/
@[expose]
def packComp {C_S C_T : PFunctor.{u, u}} (X : Type u) (w : C_S.Obj (C_T.Obj X)) :
    (C_S.comp C_T).Obj X :=
  .mk ⟨w.1, fun p ↦ (w.2 p).1⟩ (fun pq ↦ (w.2 pq.1).2 pq.2)

/-- Unpack `(C_S.comp C_T).Obj X` into `C_S.Obj (C_T.Obj X)`. -/
@[expose]
def unpackComp {C_S C_T : PFunctor.{u, u}} (X : Type u) (z : (C_S.comp C_T).Obj X) :
    C_S.Obj (C_T.Obj X) :=
  .mk z.1.1 (fun p ↦ .mk (z.1.2 p) (fun q ↦ z.2 ⟨p, q⟩))

@[simp]
lemma packComp_unpackComp {C_S C_T : PFunctor.{u, u}} (X : Type u) (z : (C_S.comp C_T).Obj X) :
    packComp X (unpackComp X z) = z := by
  cases z with
  | mk s g =>
    cases s
    rfl

@[simp]
lemma unpackComp_packComp {C_S C_T : PFunctor.{u, u}} (X : Type u) (w : C_S.Obj (C_T.Obj X)) :
    unpackComp X (packComp X w) = w := by
  cases w
  rfl

lemma packComp_natural {C_S C_T : PFunctor.{u, u}} {X Y : Type u} (h : X → Y)
    (w : C_S.Obj (C_T.Obj X)) :
    (C_S.comp C_T).map h (packComp X w) = packComp Y (C_S.map (C_T.map h) w) :=
  rfl

lemma unpackComp_natural {C_S C_T : PFunctor.{u, u}} {X Y : Type u} (h : X → Y)
    (z : (C_S.comp C_T).Obj X) :
    C_S.map (C_T.map h) (unpackComp X z) = unpackComp Y ((C_S.comp C_T).map h z) :=
  rfl

/-- Middle unitary law in monadic form: `μ^{ST} ∘ inl_{ST X} ∘ S(inr_X) = packComp_X`. -/
lemma middle_monad_law {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) (X : Type u) (z : (C_S.comp C_T).Obj X) :
    (c.toMonadicContainer.toMonad.μ.app X).hom'.toFun
      ((c.inlHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X)).hom'.toFun
        ((M_S.toMonad.toFunctor.map (c.inrHom.toMonadHom.app X)).hom'.toFun
          (unpackComp X z))) = z := by
  rcases z with ⟨⟨s, f⟩, g⟩
  change PFunctor.Obj.mk (c.σ ⟨s, fun _ ↦ M_T.ι⟩ (fun pq ↦ ⟨M_S.ι, fun _ ↦ f pq.1⟩))
      (fun pq ↦ g ⟨(c.pr pq).1.1, (c.pr pq).2.2⟩) =
    (PFunctor.Obj.mk ⟨s, f⟩ g : (C_S.comp C_T).Obj X)
  let h := c.middle_shape s f
  refine MonadicContainer.mk_eq_of_heq h ?_
  intro pq₁ pq₂ hpq
  have hpq₂ : pq₂ = h ▸ pq₁ := eq_of_heq (hpq.symm.trans (MonadicContainer.eqRec_heq h pq₁).symm)
  subst hpq₂
  have hinv : h.symm ▸ (h ▸ pq₁) = pq₁ :=
    eq_of_heq ((MonadicContainer.eqRec_heq h.symm (h ▸ pq₁)).trans
      (MonadicContainer.eqRec_heq h pq₁))
  have h1 : (c.pr pq₁).1.1 = (h ▸ pq₁).1 := by
    have hm := c.middle_pos_1 (h ▸ pq₁)
    rwa [hinv] at hm
  have h2 : (c.pr pq₁).2.2 ≍ (h ▸ pq₁).2 := by
    have hm := c.middle_pos_2 (h ▸ pq₁)
    rwa [hinv] at hm
  exact MonadicContainer.app_snd_eq_of_heq (fun p q ↦ g ⟨p, q⟩) h1 h2

/-- Categorical morphism `M_S.toMonad.obj (M_T.toMonad.obj X) ⟶ c.toMonadicContainer.toMonad.obj X`
packing a nested container object into a composite container object. -/
@[expose]
def packCompHom {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (_c : CompatibleComposite M_S M_T) (X : Type u) :
    M_S.toMonad.obj (M_T.toMonad.obj X) ⟶ _c.toMonadicContainer.toMonad.obj X :=
  ↾fun (w : M_S.toMonad.obj (M_T.toMonad.obj X)) ↦
    (packComp X w : _c.toMonadicContainer.toMonad.obj X)

/-- Categorical morphism `c.toMonadicContainer.toMonad.obj X ⟶ M_S.toMonad.obj (M_T.toMonad.obj X)`
unpacking a composite container object into a nested container object. -/
@[expose]
def unpackCompHom {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (_c : CompatibleComposite M_S M_T) (X : Type u) :
    _c.toMonadicContainer.toMonad.obj X ⟶ M_S.toMonad.obj (M_T.toMonad.obj X) :=
  ↾fun (z : _c.toMonadicContainer.toMonad.obj X) ↦
    (unpackComp X z : M_S.toMonad.obj (M_T.toMonad.obj X))

private lemma packComp_as_monad_hom {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) (X : Type u) :
    packCompHom c X =
      M_S.toMonad.map (c.inrHom.toMonadHom.app X) ≫
        c.inlHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
          c.toMonadicContainer.toMonad.μ.app X := by
  ext w
  have h := middle_monad_law c X (packComp X w)
  rw [unpackComp_packComp X w] at h
  exact h.symm

private lemma packComp_unpackComp_hom {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) (X : Type u) :
    unpackCompHom c X ≫ packCompHom c X = 𝟙 (c.toMonadicContainer.toMonad.obj X) := by
  ext z; exact packComp_unpackComp X z

private lemma unpackComp_packComp_hom {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) (X : Type u) :
    packCompHom c X ≫ unpackCompHom c X = 𝟙 (M_S.toMonad.obj (M_T.toMonad.obj X)) := by
  ext w; exact unpackComp_packComp X w

private lemma cancel_packComp {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) {Z X : Type u}
    {f g : Z ⟶ M_S.toMonad.obj (M_T.toMonad.obj X)}
    (h : f ≫ packCompHom c X = g ≫ packCompHom c X) : f = g := by
  rw [← Category.comp_id f, ← unpackComp_packComp_hom c X, ← Category.assoc, h,
    Category.assoc, unpackComp_packComp_hom c X, Category.comp_id]

private lemma packComp_natural_hom {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) {X Y : Type u} (h : X ⟶ Y) :
    M_S.toMonad.map (M_T.toMonad.map h) ≫ packCompHom c Y =
      packCompHom c X ≫ c.toMonadicContainer.toMonad.map h := by
  ext w; exact (packComp_natural h.hom'.toFun w).symm

private lemma inl_stμ {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) (X : Type u) :
    M_S.toMonad.map (c.toMonadicContainer.toMonad.μ.app X) ≫
        c.inlHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
        c.toMonadicContainer.toMonad.μ.app X =
      c.inlHom.toMonadHom.app
          (c.toMonadicContainer.toMonad.obj (c.toMonadicContainer.toMonad.obj X)) ≫
        c.toMonadicContainer.toMonad.μ.app (c.toMonadicContainer.toMonad.obj X) ≫
        c.toMonadicContainer.toMonad.μ.app X := by
  rw [← Category.assoc, c.inlHom.toMonadHom.naturality (c.toMonadicContainer.toMonad.μ.app X),
    Category.assoc, c.toMonadicContainer.toMonad.assoc X]
  rfl

private lemma inr_stμ {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) (X : Type u) :
    M_T.toMonad.map (c.toMonadicContainer.toMonad.μ.app X) ≫
        c.inrHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
        c.toMonadicContainer.toMonad.μ.app X =
      c.inrHom.toMonadHom.app
          (c.toMonadicContainer.toMonad.obj (c.toMonadicContainer.toMonad.obj X)) ≫
        c.toMonadicContainer.toMonad.μ.app (c.toMonadicContainer.toMonad.obj X) ≫
        c.toMonadicContainer.toMonad.μ.app X := by
  rw [← Category.assoc, c.inrHom.toMonadHom.naturality (c.toMonadicContainer.toMonad.μ.app X),
    Category.assoc, c.toMonadicContainer.toMonad.assoc X]
  rfl

private lemma packComp_map_inr_μ {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) (X : Type u) :
    packCompHom c (M_T.toMonad.obj X) ≫
        c.toMonadicContainer.toMonad.map (c.inrHom.toMonadHom.app X) ≫
        c.toMonadicContainer.toMonad.μ.app X =
      M_S.toMonad.map (M_T.toMonad.μ.app X) ≫ packCompHom c X := by
  calc
    packCompHom c (M_T.toMonad.obj X) ≫
        c.toMonadicContainer.toMonad.map (c.inrHom.toMonadHom.app X) ≫
        c.toMonadicContainer.toMonad.μ.app X
      = M_S.toMonad.map (M_T.toMonad.map (c.inrHom.toMonadHom.app X)) ≫
          packCompHom c (c.toMonadicContainer.toMonad.obj X) ≫
          c.toMonadicContainer.toMonad.μ.app X := by
        rw [← Category.assoc, ← packComp_natural_hom c (c.inrHom.toMonadHom.app X), Category.assoc]
    _ = M_S.toMonad.map (M_T.toMonad.map (c.inrHom.toMonadHom.app X) ≫
          c.inrHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
          c.toMonadicContainer.toMonad.μ.app X) ≫
          c.inlHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
          c.toMonadicContainer.toMonad.μ.app X := by
        rw [packComp_as_monad_hom c (c.toMonadicContainer.toMonad.obj X)]
        simp only [Category.assoc, ← inl_stμ c X, Functor.map_comp]
    _ = M_S.toMonad.map (M_T.toMonad.μ.app X) ≫ packCompHom c X := by
        rw [← Category.assoc _ (c.inrHom.toMonadHom.app _), ← c.inrHom.toMonadHom.app_μ X,
          Functor.map_comp, packComp_as_monad_hom c X, Category.assoc]

private lemma map_packComp_μ {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) (X : Type u) :
    M_S.toMonad.map (packCompHom c X) ≫
        c.inlHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
        c.toMonadicContainer.toMonad.μ.app X =
      M_S.toMonad.μ.app (M_T.toMonad.obj X) ≫ packCompHom c X := by
  calc
    M_S.toMonad.map (packCompHom c X) ≫
        c.inlHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
        c.toMonadicContainer.toMonad.μ.app X
      = M_S.toMonad.map (M_S.toMonad.map (c.inrHom.toMonadHom.app X)) ≫
          (M_S.toMonad.map (c.inlHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X)) ≫
            c.inlHom.toMonadHom.app
              (c.toMonadicContainer.toMonad.obj (c.toMonadicContainer.toMonad.obj X)) ≫
            c.toMonadicContainer.toMonad.μ.app (c.toMonadicContainer.toMonad.obj X)) ≫
          c.toMonadicContainer.toMonad.μ.app X := by
        rw [packComp_as_monad_hom c X]
        simp only [Functor.map_comp, Category.assoc, inl_stμ c X]
    _ = M_S.toMonad.μ.app (M_T.toMonad.obj X) ≫ packCompHom c X := by
        rw [← Category.assoc (M_S.toMonad.map (c.inlHom.toMonadHom.app _)),
          ← c.inlHom.toMonadHom.app_μ (c.toMonadicContainer.toMonad.obj X)]
        simp only [← Category.assoc]
        erw [M_S.toMonad.μ.naturality (c.inrHom.toMonadHom.app X)]
        rw [Category.assoc, Category.assoc, ← packComp_as_monad_hom c X]

/-- Component of the Beck distributive law `M_T.toMonad ⋙ M_S.toMonad ⟶ M_S.toMonad ⋙ M_T.toMonad`
induced by `c : CompatibleComposite M_S M_T` (`mainmatter/composite-monad-cont.tex:41–47`). -/
@[expose]
def compDistrHom {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) (X : Type u) :
    M_T.toMonad.obj (M_S.toMonad.obj X) ⟶ M_S.toMonad.obj (M_T.toMonad.obj X) :=
  M_T.toMonad.map (c.inlHom.toMonadHom.app X) ≫
    c.inrHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
      c.toMonadicContainer.toMonad.μ.app X ≫ unpackCompHom c X

private lemma compDistrHom_pack {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) (X : Type u) :
    compDistrHom c X ≫ packCompHom c X =
      M_T.toMonad.map (c.inlHom.toMonadHom.app X) ≫
        c.inrHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
          c.toMonadicContainer.toMonad.μ.app X := by
  simp only [compDistrHom, Category.assoc, packComp_unpackComp_hom, Category.comp_id]

private lemma compDistrHom_naturality {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) {X Y : Type u} (h : X ⟶ Y) :
    M_T.toMonad.map (M_S.toMonad.map h) ≫ compDistrHom c Y =
      compDistrHom c X ≫ M_S.toMonad.map (M_T.toMonad.map h) := by
  refine cancel_packComp c ?_
  rw [Category.assoc, compDistrHom_pack c Y, Category.assoc, packComp_natural_hom c h,
    ← Category.assoc (compDistrHom c X), compDistrHom_pack c X,
    ← Category.assoc, ← Category.assoc, ← Functor.map_comp, c.inlHom.toMonadHom.naturality h,
    Functor.map_comp, Category.assoc, Category.assoc,
    ← Category.assoc (M_T.toMonad.map (c.toMonadicContainer.toMonad.map h)),
    c.inrHom.toMonadHom.naturality (c.toMonadicContainer.toMonad.map h), Category.assoc]
  erw [c.toMonadicContainer.toMonad.μ.naturality h]
  simp only [Category.assoc]

private lemma compDistrHom_mid {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) (X : Type u) :
    M_T.toMonad.map (packCompHom c X) ≫
        c.inrHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
        c.toMonadicContainer.toMonad.μ.app X =
      compDistrHom c (M_T.toMonad.obj X) ≫ M_S.toMonad.map (M_T.toMonad.μ.app X) ≫
        packCompHom c X := by
  calc
    M_T.toMonad.map (packCompHom c X) ≫
        c.inrHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
        c.toMonadicContainer.toMonad.μ.app X
      = (M_T.toMonad.map (M_S.toMonad.map (c.inrHom.toMonadHom.app X)) ≫
          compDistrHom c (c.toMonadicContainer.toMonad.obj X)) ≫
          packCompHom c (c.toMonadicContainer.toMonad.obj X) ≫
          c.toMonadicContainer.toMonad.μ.app X := by
        rw [packComp_as_monad_hom c X]
        simp only [Functor.map_comp, Category.assoc, inr_stμ c X]
        rw [← Category.assoc (compDistrHom c _), compDistrHom_pack c _]
        simp only [Category.assoc]
    _ = compDistrHom c (M_T.toMonad.obj X) ≫
          (packCompHom c (M_T.toMonad.obj X) ≫
            c.toMonadicContainer.toMonad.map (c.inrHom.toMonadHom.app X) ≫
            c.toMonadicContainer.toMonad.μ.app X) := by
        rw [compDistrHom_naturality c (c.inrHom.toMonadHom.app X), Category.assoc,
          ← Category.assoc (M_S.toMonad.map _), packComp_natural_hom c (c.inrHom.toMonadHom.app X),
          Category.assoc]
    _ = compDistrHom c (M_T.toMonad.obj X) ≫ M_S.toMonad.map (M_T.toMonad.μ.app X) ≫
          packCompHom c X := by
        rw [packComp_map_inr_μ c X]

/-- The Beck monad distributive law `M_T.toMonad ⋙ M_S.toMonad ⟶ M_S.toMonad ⋙ M_T.toMonad`
induced by a compatible composite `c : CompatibleComposite M_S M_T`. -/
@[expose]
def catDistrLawOfCompatibleComposite {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) :
    CategoryTheory.Monad.DistributiveLaw M_T.toMonad M_S.toMonad where
  app X := compDistrHom c X
  naturality {X Y} h := by exact compDistrHom_naturality c h
  unit_left X := by
    have hcat :
        M_T.toMonad.η.app (M_S.toMonad.obj X) ≫
            M_T.toMonad.map (c.inlHom.toMonadHom.app X) ≫
            c.inrHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
            c.toMonadicContainer.toMonad.μ.app X =
          c.inlHom.toMonadHom.app X := by
      rw [← Category.assoc, ← M_T.toMonad.η.naturality (c.inlHom.toMonadHom.app X),
        Category.assoc, ← Category.assoc (M_T.toMonad.η.app _), c.inrHom.toMonadHom.app_η,
        c.toMonadicContainer.toMonad.left_unit]
      simp only [Functor.id_obj, Functor.id_map, Category.comp_id]
    ext w
    exact congrArg (unpackComp X) (congrFun (congrArg (fun k ↦ k.hom'.toFun) hcat) w)
  unit_right X := by
    have hcat :
        M_T.toMonad.map (M_S.toMonad.η.app X) ≫
            M_T.toMonad.map (c.inlHom.toMonadHom.app X) ≫
            c.inrHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
            c.toMonadicContainer.toMonad.μ.app X =
          c.inrHom.toMonadHom.app X := by
      rw [← Category.assoc, ← Functor.map_comp, c.inlHom.toMonadHom.app_η,
        ← Category.assoc, c.inrHom.toMonadHom.naturality (c.toMonadicContainer.toMonad.η.app X),
        Category.assoc]
      simp only [Functor.id_obj, c.toMonadicContainer.toMonad.right_unit, Category.comp_id]
    ext w
    exact congrArg (unpackComp X) (congrFun (congrArg (fun k ↦ k.hom'.toFun) hcat) w)
  mul_left X := by
    refine cancel_packComp c ?_
    have hpack :
        M_T.toMonad.map ((M_T.toMonad.map (c.inlHom.toMonadHom.app X) ≫
            c.inrHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X)) ≫
            c.toMonadicContainer.toMonad.μ.app X) =
          M_T.toMonad.map (compDistrHom c X ≫ packCompHom c X) := by
      rw [Category.assoc, compDistrHom_pack c X]
    calc
      (M_T.toMonad.μ.app (M_S.toMonad.obj X) ≫ compDistrHom c X) ≫ packCompHom c X
        = M_T.toMonad.μ.app (M_S.toMonad.obj X) ≫
            M_T.toMonad.map (c.inlHom.toMonadHom.app X) ≫
            c.inrHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
            c.toMonadicContainer.toMonad.μ.app X := by
          rw [Category.assoc, compDistrHom_pack c X]
      _ = M_T.toMonad.map (M_T.toMonad.map (c.inlHom.toMonadHom.app X)) ≫
            (M_T.toMonad.μ.app (c.toMonadicContainer.toMonad.obj X) ≫
              c.inrHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X)) ≫
            c.toMonadicContainer.toMonad.μ.app X := by
          rw [← Category.assoc, ← M_T.toMonad.μ.naturality (c.inlHom.toMonadHom.app X),
            Category.assoc, Category.assoc]
          rfl
      _ = M_T.toMonad.map (compDistrHom c X ≫ packCompHom c X) ≫
            c.inrHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
            c.toMonadicContainer.toMonad.μ.app X := by
          rw [c.inrHom.toMonadHom.app_μ (c.toMonadicContainer.toMonad.obj X)]
          simp only [Category.assoc, ← inr_stμ c X]
          simp only [← Category.assoc, ← Functor.map_comp]
          rw [hpack, Category.assoc]
      _ = (M_T.toMonad.map (compDistrHom c X) ≫
              compDistrHom c (M_T.toMonad.obj X) ≫
              M_S.toMonad.map (M_T.toMonad.μ.app X)) ≫ packCompHom c X := by
          simp only [Functor.map_comp, Category.assoc, compDistrHom_mid c X]
  mul_right X := by
    refine cancel_packComp c ?_
    have hpack_s :
        M_S.toMonad.map (M_T.toMonad.map (c.inlHom.toMonadHom.app X)) ≫
          M_S.toMonad.map (c.inrHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X)) ≫
          M_S.toMonad.map (c.toMonadicContainer.toMonad.μ.app X) =
        M_S.toMonad.map (compDistrHom c X) ≫ M_S.toMonad.map (packCompHom c X) := by
      rw [← Functor.map_comp, ← Functor.map_comp, ← compDistrHom_pack c X, Functor.map_comp]
    calc
      (M_T.toMonad.map (M_S.toMonad.μ.app X) ≫ compDistrHom c X) ≫ packCompHom c X
        = M_T.toMonad.map (M_S.toMonad.μ.app X ≫ c.inlHom.toMonadHom.app X) ≫
            c.inrHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
            c.toMonadicContainer.toMonad.μ.app X := by
          rw [Category.assoc, compDistrHom_pack c X, ← Category.assoc, ← Functor.map_comp]
      _ = M_T.toMonad.map (M_S.toMonad.map (c.inlHom.toMonadHom.app X)) ≫
            M_T.toMonad.map (c.inlHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X)) ≫
            c.inrHom.toMonadHom.app
              (c.toMonadicContainer.toMonad.obj (c.toMonadicContainer.toMonad.obj X)) ≫
            c.toMonadicContainer.toMonad.μ.app (c.toMonadicContainer.toMonad.obj X) ≫
            c.toMonadicContainer.toMonad.μ.app X := by
          rw [c.inlHom.toMonadHom.app_μ X, Functor.map_comp, Functor.map_comp]
          simp only [Category.assoc, ← inr_stμ c X]
      _ = M_T.toMonad.map (M_S.toMonad.map (c.inlHom.toMonadHom.app X)) ≫
            compDistrHom c (c.toMonadicContainer.toMonad.obj X) ≫
            packCompHom c (c.toMonadicContainer.toMonad.obj X) ≫
            c.toMonadicContainer.toMonad.μ.app X := by
          rw [← Category.assoc (compDistrHom c _), compDistrHom_pack c _]
          simp only [Category.assoc]
      _ = compDistrHom c (M_S.toMonad.obj X) ≫
            (M_S.toMonad.map (M_T.toMonad.map (c.inlHom.toMonadHom.app X)) ≫
              M_S.toMonad.map (c.inrHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X)) ≫
              M_S.toMonad.map (c.toMonadicContainer.toMonad.μ.app X)) ≫
            c.inlHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj X) ≫
            c.toMonadicContainer.toMonad.μ.app X := by
          rw [← Category.assoc, compDistrHom_naturality c (c.inlHom.toMonadHom.app X),
            packComp_as_monad_hom c (c.toMonadicContainer.toMonad.obj X)]
          simp only [Category.assoc, inl_stμ c X]
      _ = (compDistrHom c (M_S.toMonad.obj X) ≫
              M_S.toMonad.map (compDistrHom c X) ≫
              M_S.toMonad.μ.app (M_T.toMonad.obj X)) ≫ packCompHom c X := by
          rw [hpack_s, Category.assoc, Category.assoc, Category.assoc, map_packComp_μ c X]

/-- Monadic container distributive law `MonadicDistributiveLaw M_T M_S` (of `M_S` over `M_T` under
Beck's convention) extracted from a compatible composite `c : CompatibleComposite M_S M_T`
(`mainmatter/composite-monad-cont.tex:41–47`, where line 44 writes swapped `ι^T`/`ι^S` unit
shapes), assuming `[Subsingleton (C_S.B M_S.ι)]` and `[Subsingleton (C_T.B M_T.ι)]` (see
`MonadicDistributiveLaw.ofCompatibleComposite_formula_counterexample` and
`Papers/arxiv_2503_17191/README.md` `## Formalization Notes`). -/
@[expose]
def MonadicDistributiveLaw.ofCompatibleComposite {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T)
    [Subsingleton (C_S.B M_S.ι)] [Subsingleton (C_T.B M_T.ι)] :
    MonadicDistributiveLaw M_T M_S :=
  MonadicDistributiveLaw.ofCatDistributiveLaw (catDistrLawOfCompatibleComposite c)

@[simp]
lemma MonadicDistributiveLaw.ofCompatibleComposite_u₁ {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T)
    [Subsingleton (C_S.B M_S.ι)] [Subsingleton (C_T.B M_T.ι)]
    (t : C_T.A) (f : C_T.B t → C_S.A) :
    (MonadicDistributiveLaw.ofCompatibleComposite c).u₁ t f =
      (c.σ ⟨M_S.ι, fun _ ↦ t⟩ (fun pq ↦ ⟨f pq.2, fun _ ↦ M_T.ι⟩)).1 :=
  rfl

@[simp]
lemma MonadicDistributiveLaw.ofCompatibleComposite_u₂ {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T)
    [Subsingleton (C_S.B M_S.ι)] [Subsingleton (C_T.B M_T.ι)]
    (t : C_T.A) (f : C_T.B t → C_S.A)
    (p : C_S.B ((MonadicDistributiveLaw.ofCompatibleComposite c).u₁ t f)) :
    (MonadicDistributiveLaw.ofCompatibleComposite c).u₂ t f p =
      (c.σ ⟨M_S.ι, fun _ ↦ t⟩ (fun pq ↦ ⟨f pq.2, fun _ ↦ M_T.ι⟩)).2 p :=
  rfl

@[simp]
lemma MonadicDistributiveLaw.ofCompatibleComposite_v₁ {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T)
    [Subsingleton (C_S.B M_S.ι)] [Subsingleton (C_T.B M_T.ι)]
    {t : C_T.A} {f : C_T.B t → C_S.A}
    (p : C_S.B ((MonadicDistributiveLaw.ofCompatibleComposite c).u₁ t f))
    (q : C_T.B ((MonadicDistributiveLaw.ofCompatibleComposite c).u₂ t f p)) :
    (MonadicDistributiveLaw.ofCompatibleComposite c).v₁ p q = (c.pr ⟨p, q⟩).1.2 :=
  rfl

@[simp]
lemma MonadicDistributiveLaw.ofCompatibleComposite_v₂ {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T)
    [Subsingleton (C_S.B M_S.ι)] [Subsingleton (C_T.B M_T.ι)]
    {t : C_T.A} {f : C_T.B t → C_S.A}
    (p : C_S.B ((MonadicDistributiveLaw.ofCompatibleComposite c).u₁ t f))
    (q : C_T.B ((MonadicDistributiveLaw.ofCompatibleComposite c).u₂ t f p)) :
    (MonadicDistributiveLaw.ofCompatibleComposite c).v₂ p q = (c.pr ⟨p, q⟩).2.1 :=
  rfl

private lemma distr_v_eq_of_heq {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S) {t : C_T.A} {f : C_T.B t → C_S.A}
    {p₁ p₂ : C_S.B (d.u₁ t f)} (hp : p₁ = p₂)
    {q₁ : C_T.B (d.u₂ t f p₁)} {q₂ : C_T.B (d.u₂ t f p₂)} (hq : q₁ ≍ q₂) :
    d.v₁ p₁ q₁ = d.v₁ p₂ q₂ ∧ d.v₂ p₁ q₁ ≍ d.v₂ p₂ q₂ := by
  subst hp
  cases eq_of_heq hq
  exact ⟨rfl, HEq.rfl⟩

lemma ofCompatibleComposite_ofDistributiveLaw {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    [Subsingleton (C_S.B M_S.ι)] [Subsingleton (C_T.B M_T.ι)] :
    MonadicDistributiveLaw.ofCompatibleComposite (CompatibleComposite.ofDistributiveLaw d) = d := by
  have hu₁ : ∀ (t : C_T.A) (f : C_T.B t → C_S.A),
      (MonadicDistributiveLaw.ofCompatibleComposite
        (CompatibleComposite.ofDistributiveLaw d)).u₁ t f = d.u₁ t f := fun t f ↦
    M_S.left_unit_shape (d.u₁ t f)
  have hu₂ : ∀ (t : C_T.A) (f : C_T.B t → C_S.A)
      (p : C_S.B ((MonadicDistributiveLaw.ofCompatibleComposite
        (CompatibleComposite.ofDistributiveLaw d)).u₁ t f)),
      (MonadicDistributiveLaw.ofCompatibleComposite
        (CompatibleComposite.ofDistributiveLaw d)).u₂ t f p = d.u₂ t f (hu₁ t f ▸ p) := by
    intro t f p
    let p' : C_S.B (M_S.σ M_S.ι (fun _ ↦ d.u₁ t f)) := p
    have hp : (M_S.pr p').2 = hu₁ t f ▸ p' :=
      eq_of_heq ((M_S.left_unit_pos p').trans (MonadicContainer.eqRec_heq _ p').symm)
    change M_T.σ (d.u₂ t f (M_S.pr p').2) (fun _ ↦ M_T.ι) = d.u₂ t f (hu₁ t f ▸ p')
    rw [M_T.right_unit_shape, hp]
  have hv : ∀ (t : C_T.A) (f : C_T.B t → C_S.A)
      (p : C_S.B ((MonadicDistributiveLaw.ofCompatibleComposite
        (CompatibleComposite.ofDistributiveLaw d)).u₁ t f))
      (q : C_T.B ((MonadicDistributiveLaw.ofCompatibleComposite
        (CompatibleComposite.ofDistributiveLaw d)).u₂ t f p)),
      (MonadicDistributiveLaw.ofCompatibleComposite
        (CompatibleComposite.ofDistributiveLaw d)).v₁ p q = d.v₁ (hu₁ t f ▸ p) (hu₂ t f p ▸ q) ∧
      (MonadicDistributiveLaw.ofCompatibleComposite
        (CompatibleComposite.ofDistributiveLaw d)).v₂ p q ≍
          d.v₂ (hu₁ t f ▸ p) (hu₂ t f p ▸ q) := by
    intro t f p q
    let p' : C_S.B (M_S.σ M_S.ι (fun _ ↦ d.u₁ t f)) := p
    let q' : C_T.B (M_T.σ (d.u₂ t f (M_S.pr p').2) (fun _ ↦ M_T.ι)) := q
    have hp : (M_S.pr p').2 = hu₁ t f ▸ p' :=
      eq_of_heq ((M_S.left_unit_pos p').trans (MonadicContainer.eqRec_heq _ p').symm)
    have hq : (M_T.pr q').1 ≍ hu₂ t f p ▸ q :=
      (M_T.right_unit_pos q').trans (MonadicContainer.eqRec_heq _ q).symm
    exact distr_v_eq_of_heq d hp hq
  exact MonadicDistributiveLaw.ext hu₁ hu₂
    (fun _ _ p q ↦ (hv _ _ p q).1) (fun _ _ p q ↦ (hv _ _ p q).2)

lemma ofDistributiveLaw_ofCompatibleComposite {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T)
    [Subsingleton (C_S.B M_S.ι)] [Subsingleton (C_T.B M_T.ι)] :
    CompatibleComposite.ofDistributiveLaw (MonadicDistributiveLaw.ofCompatibleComposite c) = c := by
  let d := MonadicDistributiveLaw.ofCompatibleComposite c
  let c' := CompatibleComposite.ofDistributiveLaw d
  have hcat_d : MonadicDistributiveLaw.toCatDistributiveLaw d =
      catDistrLawOfCompatibleComposite c :=
    (MonadicDistributiveLaw.equivCatDistributiveLaw M_T M_S).right_inv
      (catDistrLawOfCompatibleComposite c)
  have hμ_eq : ∀ (x : (C_S.comp C_T).A) (g : (C_S.comp C_T).B x → (C_S.comp C_T).A),
      PFunctor.Obj.mk (c'.σ x g) (fun r ↦ c'.pr r) =
        PFunctor.Obj.mk (c.σ x g) (fun r ↦ c.pr r) := by
    intro x g
    let Y := Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (g pq)
    let z : (C_S.comp C_T).Obj ((C_S.comp C_T).Obj Y) :=
      .mk x (fun pq ↦ .mk (g pq) (fun pq' ↦ ⟨pq, pq'⟩))
    have h_step :
        M_S.toMonad.map (M_T.toMonad.map (packCompHom c Y)) ≫
            packCompHom c (c.toMonadicContainer.toMonad.obj Y) ≫
            c.toMonadicContainer.toMonad.μ.app Y =
          M_S.toMonad.map (compDistrHom c (M_T.toMonad.obj Y)) ≫
            M_S.toMonad.μ.app (M_T.toMonad.obj (M_T.toMonad.obj Y)) ≫
            M_S.toMonad.map (M_T.toMonad.μ.app Y) ≫ packCompHom c Y := by
      calc
        M_S.toMonad.map (M_T.toMonad.map (packCompHom c Y)) ≫
            packCompHom c (c.toMonadicContainer.toMonad.obj Y) ≫
            c.toMonadicContainer.toMonad.μ.app Y
          = M_S.toMonad.map (M_T.toMonad.map (packCompHom c Y) ≫
              c.inrHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj Y) ≫
              c.toMonadicContainer.toMonad.μ.app Y) ≫
              c.inlHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj Y) ≫
              c.toMonadicContainer.toMonad.μ.app Y := by
            rw [packComp_as_monad_hom c (c.toMonadicContainer.toMonad.obj Y)]
            simp only [Functor.map_comp, Category.assoc, ← inl_stμ c Y]
        _ = M_S.toMonad.map (compDistrHom c (M_T.toMonad.obj Y)) ≫
              (M_S.toMonad.map (M_S.toMonad.map (M_T.toMonad.μ.app Y)) ≫
                M_S.toMonad.map (packCompHom c Y) ≫
                c.inlHom.toMonadHom.app (c.toMonadicContainer.toMonad.obj Y) ≫
                c.toMonadicContainer.toMonad.μ.app Y) := by
            rw [compDistrHom_mid c Y]
            simp only [Functor.map_comp, Category.assoc]
        _ = M_S.toMonad.map (compDistrHom c (M_T.toMonad.obj Y)) ≫
              M_S.toMonad.μ.app (M_T.toMonad.obj (M_T.toMonad.obj Y)) ≫
              M_S.toMonad.map (M_T.toMonad.μ.app Y) ≫ packCompHom c Y := by
            rw [map_packComp_μ c Y, ← Category.assoc (M_S.toMonad.map (M_S.toMonad.map _))]
            erw [M_S.toMonad.μ.naturality (M_T.toMonad.μ.app Y)]
            rw [Category.assoc]
            rfl
    have h_id :
        unpackCompHom c (c.toMonadicContainer.toMonad.obj Y) ≫
            M_S.toMonad.map (M_T.toMonad.map (unpackCompHom c Y)) ≫
            M_S.toMonad.map (M_T.toMonad.map (packCompHom c Y)) ≫
            packCompHom c (c.toMonadicContainer.toMonad.obj Y) =
          𝟙 (c.toMonadicContainer.toMonad.obj (c.toMonadicContainer.toMonad.obj Y)) := by
      rw [← Category.assoc (M_S.toMonad.map _), ← M_S.toMonad.toFunctor.map_comp,
        ← M_T.toMonad.toFunctor.map_comp, packComp_unpackComp_hom c Y,
        M_T.toMonad.toFunctor.map_id, M_S.toMonad.toFunctor.map_id, Category.id_comp,
        packComp_unpackComp_hom c (c.toMonadicContainer.toMonad.obj Y)]
    have h_full :
        c.toMonadicContainer.toMonad.μ.app Y =
          unpackCompHom c (c.toMonadicContainer.toMonad.obj Y) ≫
            M_S.toMonad.map (M_T.toMonad.map (unpackCompHom c Y)) ≫
            M_S.toMonad.map (compDistrHom c (M_T.toMonad.obj Y)) ≫
            M_S.toMonad.μ.app (M_T.toMonad.obj (M_T.toMonad.obj Y)) ≫
            M_S.toMonad.map (M_T.toMonad.μ.app Y) ≫ packCompHom c Y := by
      calc c.toMonadicContainer.toMonad.μ.app Y
        _ = 𝟙 (c.toMonadicContainer.toMonad.obj (c.toMonadicContainer.toMonad.obj Y)) ≫
              c.toMonadicContainer.toMonad.μ.app Y := (Category.id_comp _).symm
        _ = _ := by rw [← h_id]; simp only [Category.assoc, h_step]
    have h_calc := congrFun (congrArg (fun k ↦ k.hom'.toFun) h_full) z
    have h_map_d :
        M_S.toMonad.map (compDistrHom c (M_T.toMonad.obj Y)) =
          M_S.toMonad.map
            ((MonadicDistributiveLaw.toCatDistributiveLaw d).app (M_T.toMonad.obj Y)) :=
      congrArg (fun l ↦ M_S.toMonad.map (l.app (M_T.toMonad.obj Y))) hcat_d.symm
    have h_rhs_d :
        (c'.toMonadicContainer.toMonad.μ.app Y).hom'.toFun z =
          (unpackCompHom c (c.toMonadicContainer.toMonad.obj Y) ≫
            M_S.toMonad.map (M_T.toMonad.map (unpackCompHom c Y)) ≫
            M_S.toMonad.map
              ((MonadicDistributiveLaw.toCatDistributiveLaw d).app (M_T.toMonad.obj Y)) ≫
            M_S.toMonad.μ.app (M_T.toMonad.obj (M_T.toMonad.obj Y)) ≫
            M_S.toMonad.map (M_T.toMonad.μ.app Y) ≫ packCompHom c Y).hom'.toFun z := rfl
    rw [← h_map_d] at h_rhs_d
    exact h_rhs_d.trans h_calc.symm
  refine CompatibleComposite.ext (fun x g ↦ congrArg PFunctor.Obj.fst (hμ_eq x g)) fun x g r ↦ ?_
  have h := hμ_eq x g
  have hs : c'.σ x g = c.σ x g := congrArg PFunctor.Obj.fst h
  have hfun : (fun r ↦ c'.pr r) ≍ (fun r ↦ c.pr r) := (Sigma.mk.inj_iff.mp h).2
  exact heq_of_eq (congr_heq hfun (MonadicContainer.eqRec_heq hs r).symm)

/-- Bijection between compatible composite monadic containers of `M_S` over `M_T` and monadic
container distributive laws of `M_S` over `M_T` (`MonadicDistributiveLaw M_T M_S` under Beck's
convention; `mainmatter/composite-monad-cont.tex:22`), assuming `[Subsingleton (C_S.B M_S.ι)]`
and `[Subsingleton (C_T.B M_T.ι)]` (see `Papers/arxiv_2503_17191/README.md`
`## Formalization Notes`). -/
@[expose]
def compatibleCompositeEquivDistributiveLaw {C_S C_T : PFunctor.{u, u}}
    (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T)
    [Subsingleton (C_S.B M_S.ι)] [Subsingleton (C_T.B M_T.ι)] :
    CompatibleComposite M_S M_T ≃ MonadicDistributiveLaw M_T M_S where
  toFun c := MonadicDistributiveLaw.ofCompatibleComposite c
  invFun := CompatibleComposite.ofDistributiveLaw
  left_inv c := ofDistributiveLaw_ofCompatibleComposite c
  right_inv d := ofCompatibleComposite_ofDistributiveLaw d

@[simp]
lemma compatibleCompositeEquivDistributiveLaw_apply {C_S C_T : PFunctor.{u, u}}
    (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T)
    [Subsingleton (C_S.B M_S.ι)] [Subsingleton (C_T.B M_T.ι)]
    (c : CompatibleComposite M_S M_T) :
    compatibleCompositeEquivDistributiveLaw M_S M_T c =
      MonadicDistributiveLaw.ofCompatibleComposite c :=
  rfl

@[simp]
lemma compatibleCompositeEquivDistributiveLaw_symm_apply {C_S C_T : PFunctor.{u, u}}
    (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T)
    [Subsingleton (C_S.B M_S.ι)] [Subsingleton (C_T.B M_T.ι)]
    (d : MonadicDistributiveLaw M_T M_S) :
    (compatibleCompositeEquivDistributiveLaw M_S M_T).symm d =
      CompatibleComposite.ofDistributiveLaw d :=
  rfl

private lemma reader_compB_fst_eq {A : Type u} {C : PFunctor.{u, u}}
    {x₁ x₂ : ((readerContainer A).comp C).A} (hx : x₁ = x₂)
    (y : ((readerContainer A).comp C).B x₁) :
    (hx ▸ y).1 = y.1 := by
  subst hx
  rfl

private lemma reader_compB_snd_heq {A : Type u} {C : PFunctor.{u, u}}
    {x₁ x₂ : ((readerContainer A).comp C).A} (hx : x₁ = x₂)
    (y : ((readerContainer A).comp C).B x₁) :
    (hx ▸ y).2 ≍ y.2 := by
  subst hx
  exact HEq.rfl

private lemma reader_compB_heq {A : Type u} {C : PFunctor.{u, u}}
    {x₁ x₂ : ((readerContainer A).comp C).A} (hx : x₁ = x₂)
    {a₁ a₂ : A} (ha : a₁ = a₂)
    {q₁ : C.B (x₁.2 a₁)} {q₂ : C.B (x₂.2 a₂)} (hq : q₁ ≍ q₂) :
    (⟨a₁, q₁⟩ : ((readerContainer A).comp C).B x₁) ≍
      (⟨a₂, q₂⟩ : ((readerContainer A).comp C).B x₂) := by
  subst hx
  subst ha
  cases eq_of_heq hq
  exact HEq.rfl

@[instance_reducible]
private def boolAndMonoid : Monoid Bool where
  mul := (· && ·)
  mul_assoc := Bool.and_assoc
  one := true
  one_mul := Bool.true_and
  mul_one := Bool.and_true

private def cBadRW_σ
    (x : ((readerContainer Bool).comp (constPUnitContainer Bool)).A)
    (g : ((readerContainer Bool).comp (constPUnitContainer Bool)).B x →
      ((readerContainer Bool).comp (constPUnitContainer Bool)).A) :
    ((readerContainer Bool).comp (constPUnitContainer Bool)).A :=
  ⟨.unit, fun q ↦ x.2 q && (g ⟨q, .unit⟩).2 (cond (x.2 q) q true)⟩

private lemma cBadRW_assoc_shape
    (x : ((readerContainer Bool).comp (constPUnitContainer Bool)).A)
    (f : ((readerContainer Bool).comp (constPUnitContainer Bool)).B x →
      ((readerContainer Bool).comp (constPUnitContainer Bool)).A)
    (g : (Σ pq : ((readerContainer Bool).comp (constPUnitContainer Bool)).B x,
      ((readerContainer Bool).comp (constPUnitContainer Bool)).B (f pq)) →
      ((readerContainer Bool).comp (constPUnitContainer Bool)).A) :
    cBadRW_σ x (fun pq ↦ cBadRW_σ (f pq) (fun pq' ↦ g ⟨pq, pq'⟩)) =
      cBadRW_σ (cBadRW_σ x f) (fun r ↦ g ⟨⟨r.1, .unit⟩, ⟨cond (x.2 r.1) r.1 true, .unit⟩⟩) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun q ↦ ?_))
  cases hx : x.2 q <;> simp [cBadRW_σ, hx]

private def cBadRW :
    CompatibleComposite (readerMonadicContainer Bool) (@writerMonadicContainer Bool boolAndMonoid)
    where
  σ := cBadRW_σ
  pr {x _} pq := ⟨⟨pq.1, .unit⟩, ⟨cond (x.2 pq.1) pq.1 true, .unit⟩⟩
  left_unit_shape | ⟨⟨⟩, _⟩ => rfl
  left_unit_pos {x} pq := by rcases x with ⟨⟨⟩, f⟩; rcases pq with ⟨q, ⟨⟩⟩; exact HEq.rfl
  right_unit_shape | ⟨⟨⟩, f⟩ => Sigma.ext rfl (heq_of_eq (funext fun q ↦ Bool.and_true (f q)))
  right_unit_pos {x} pq := by rcases x with ⟨⟨⟩, f⟩; rcases pq with ⟨q, ⟨⟩⟩; exact HEq.rfl
  assoc_shape := cBadRW_assoc_shape
  assoc_pos_1 {x f g} r :=
    Sigma.ext (reader_compB_fst_eq (cBadRW_assoc_shape x f g) r).symm HEq.rfl
  assoc_pos_21 {x f g} r := by
    have hr1 := reader_compB_fst_eq (cBadRW_assoc_shape x f g) r
    exact reader_compB_heq (congrArg (fun q ↦ f ⟨q, .unit⟩) hr1.symm)
      (congrArg (fun q ↦ cond (x.2 q) q true) hr1.symm) HEq.rfl
  assoc_pos_22 {x f g} r := by
    have hr1 := reader_compB_fst_eq (cBadRW_assoc_shape x f g) r
    have hq0 : ∀ a b q : Bool, cond b (cond a q true) true = cond (a && b) q true := by
      intro a b q; cases a <;> cases b <;> cases q <;> rfl
    have h21 : (⟨cond (x.2 r.1) r.1 true, .unit⟩ :
          ((readerContainer Bool).comp (constPUnitContainer Bool)).B (f ⟨r.1, .unit⟩)) ≍
        (⟨cond (x.2 (cBadRW_assoc_shape x f g ▸ r).1)
            (cBadRW_assoc_shape x f g ▸ r).1 true, .unit⟩ :
          ((readerContainer Bool).comp (constPUnitContainer Bool)).B
            (f ⟨(cBadRW_assoc_shape x f g ▸ r).1, .unit⟩)) :=
      reader_compB_heq (congrArg (fun q ↦ f ⟨q, .unit⟩) hr1.symm)
        (congrArg (fun q ↦ cond (x.2 q) q true) hr1.symm) HEq.rfl
    have hidx : (⟨⟨r.1, .unit⟩, ⟨cond (x.2 r.1) r.1 true, .unit⟩⟩ :
          Σ pq : ((readerContainer Bool).comp (constPUnitContainer Bool)).B x,
            ((readerContainer Bool).comp (constPUnitContainer Bool)).B (f pq)) =
        ⟨⟨(cBadRW_assoc_shape x f g ▸ r).1, .unit⟩,
          ⟨cond (x.2 (cBadRW_assoc_shape x f g ▸ r).1)
            (cBadRW_assoc_shape x f g ▸ r).1 true, .unit⟩⟩ :=
      Sigma.ext (Sigma.ext hr1.symm HEq.rfl) h21
    exact reader_compB_heq (congrArg g hidx) (by rw [hr1]; exact hq0 _ _ _) HEq.rfl
  inl_map_σ _ _ := rfl
  inl_map_pr_1 _ := rfl
  inl_map_pr_2 _ := HEq.rfl
  inr_map_σ _ _ := rfl
  inr_map_pr_1 _ := rfl
  inr_map_pr_2 _ := HEq.rfl
  middle_shape s _ := by cases s; rfl
  middle_pos_1 {s f} pq := by
    have hshape : (⟨.unit, fun q ↦ true && f q⟩ :
        ((readerContainer Bool).comp (constPUnitContainer Bool)).A) = ⟨s, f⟩ := by
      cases s; rfl
    exact reader_compB_fst_eq hshape.symm pq
  middle_pos_2 pq := by rcases pq with ⟨q, ⟨⟩⟩; exact HEq.rfl

/-- Necessity of `[Subsingleton (C_S.B M_S.ι)]` in
`MonadicDistributiveLaw.ofCompatibleComposite` and `compatibleCompositeEquivDistributiveLaw`:
taking `M_S := readerMonadicContainer Bool` (so `¬ Subsingleton (C_S.B M_S.ι)`) and
`M_T := writerMonadicContainer Bool` with `(true, &&)` (so `Subsingleton (C_T.B M_T.ι)`), there is
a compatible composite `c : CompatibleComposite M_S M_T` outside the image of
`CompatibleComposite.ofDistributiveLaw`. -/
theorem CompatibleComposite.ofDistributiveLaw_not_surjective :
    ∃ (C_S C_T : PFunctor.{0, 0}) (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T),
      ¬ Subsingleton (C_S.B M_S.ι) ∧ Subsingleton (C_T.B M_T.ι) ∧
        ∃ c : CompatibleComposite M_S M_T,
          ∀ d : MonadicDistributiveLaw M_T M_S, CompatibleComposite.ofDistributiveLaw d ≠ c := by
  let M_S := readerMonadicContainer Bool
  let M_T := @writerMonadicContainer Bool boolAndMonoid
  refine ⟨readerContainer Bool, constPUnitContainer Bool, M_S, M_T,
    fun h ↦ Bool.false_ne_true (@Subsingleton.elim Bool h false true), inferInstance, cBadRW,
    fun d hd ↦ ?_⟩
  let x₀ : ((readerContainer Bool).comp (constPUnitContainer Bool)).A := ⟨.unit, fun _ ↦ false⟩
  let g₀ : ((readerContainer Bool).comp (constPUnitContainer Bool)).B x₀ →
      ((readerContainer Bool).comp (constPUnitContainer Bool)).A :=
    fun _ ↦ ⟨.unit, fun _ ↦ true⟩
  have hσ : (CompatibleComposite.ofDistributiveLaw d).σ x₀ g₀ = cBadRW.σ x₀ g₀ :=
    congrArg (fun (k : CompatibleComposite M_S M_T) ↦ k.σ x₀ g₀) hd
  have hpr : ∀ {k₁ k₂ : CompatibleComposite M_S M_T} (hk : k₁ = k₂)
      (r : ((readerContainer Bool).comp (constPUnitContainer Bool)).B (k₁.σ x₀ g₀)),
      (k₁.pr r).2.1 =
        (k₂.pr (congrArg (fun (k : CompatibleComposite M_S M_T) ↦ k.σ x₀ g₀) hk ▸ r)).2.1
    | _, _, rfl, _ => rfl
  have heval := hpr hd ⟨false, .unit⟩
  have hrec : (hσ ▸ (⟨false, .unit⟩ :
      ((readerContainer Bool).comp (constPUnitContainer Bool)).B
        ((CompatibleComposite.ofDistributiveLaw d).σ x₀ g₀))) = ⟨false, .unit⟩ :=
    eq_of_heq (MonadicContainer.eqRec_heq hσ ⟨false, .unit⟩)
  rw [hrec] at heval
  exact Bool.false_ne_true ((eq_of_heq (d.unit_ιT_p₂ (s := false) false .unit)).symm.trans heval)

/-- Direct counterexample to the unguarded Proposition `mainmatter/composite-monad-cont.tex:41–47`
`(u, v)` formula when `[Subsingleton (C_S.B M_S.ι)]` fails: on `C_S := readerContainer Bool` and
`C_T := constPUnitContainer Bool`, taking `M_S := readerMonadicContainer Bool` and
`M_T := writerMonadicContainer Bool` with `(true, &&)` yields `c : CompatibleComposite M_S M_T`
with `(c.pr ⟨false, .unit⟩).2.1 = true ≠ false`, so no `d : MonadicDistributiveLaw M_T M_S` can
satisfy the Proposition `(u₁, u₂, v₁, v₂)` equations for `c` (`d.unit_ιT_p₂` forces
`d.v₂ false .unit = false`). -/
theorem MonadicDistributiveLaw.ofCompatibleComposite_formula_counterexample :
    let C_S := readerContainer Bool
    let C_T := constPUnitContainer Bool
    ∃ (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T)
      (c : CompatibleComposite M_S M_T),
      ¬ Subsingleton (C_S.B M_S.ι) ∧ Subsingleton (C_T.B M_T.ι) ∧
        (c.pr (x := ⟨M_S.ι, fun _ ↦ false⟩) (g := fun _ ↦ ⟨M_S.ι, fun _ ↦ M_T.ι⟩)
          ⟨false, .unit⟩).2.1 ≠ false ∧
        ¬ ∃ d : MonadicDistributiveLaw M_T M_S,
          (∀ t f, d.u₁ t f =
            (c.σ ⟨M_S.ι, fun _ ↦ t⟩ (fun pq ↦ ⟨f pq.2, fun _ ↦ M_T.ι⟩)).1) ∧
          (∀ t f p, d.u₂ t f p =
            (c.σ ⟨M_S.ι, fun _ ↦ t⟩ (fun pq ↦ ⟨f pq.2, fun _ ↦ M_T.ι⟩)).2 p) ∧
          (∀ (t : C_T.A) (f : C_T.B t → C_S.A) (p : C_S.B (d.u₁ t f)) (q : C_T.B (d.u₂ t f p))
            (p' : C_S.B (c.σ ⟨M_S.ι, fun _ ↦ t⟩ (fun pq ↦ ⟨f pq.2, fun _ ↦ M_T.ι⟩)).1)
            (q' : C_T.B ((c.σ ⟨M_S.ι, fun _ ↦ t⟩ (fun pq ↦ ⟨f pq.2, fun _ ↦ M_T.ι⟩)).2 p')),
            p ≍ p' → q ≍ q' →
              d.v₁ p q = (c.pr ⟨p', q'⟩).1.2 ∧ d.v₂ p q ≍ (c.pr ⟨p', q'⟩).2.1) := by
  let M_S := readerMonadicContainer Bool
  let M_T := @writerMonadicContainer Bool boolAndMonoid
  refine ⟨M_S, M_T, cBadRW,
    fun h ↦ Bool.false_ne_true (@Subsingleton.elim Bool h false true), inferInstance,
    Bool.false_ne_true.symm, ?_⟩
  rintro ⟨d, _, _, hv⟩
  have hv2_c := eq_of_heq (hv false (fun _ ↦ M_S.ι) false .unit false .unit HEq.rfl HEq.rfl).2
  have hv2_d : d.v₂ (s := false) (f := fun _ ↦ M_S.ι) false .unit = false :=
    eq_of_heq (d.unit_ιT_p₂ (s := false) false .unit)
  exact Bool.false_ne_true (hv2_d.symm.trans hv2_c)

end CompatibleToDistrLaw

/-! ### 2. Zappa–Szép product of monoids (`mainmatter/composite-monad-cont.tex:49`) -/

section ZappaSzep

/-- Zappa–Szép product monoid on `A × B` induced by a matched pair of monoid actions
`(α : B → A → A, β : B → A → B)` (`mainmatter/composite-monad-cont.tex:49`). -/
@[instance_reducible]
def zappaSzepMonoid {A B : Type u} [Monoid A] [Monoid B]
    (mp : MatchedPairMonoidActions A B) : Monoid (A × B) where
  one := (1, 1)
  mul x y := (x.1 * mp.α x.2 y.1, mp.β x.2 y.1 * y.2)
  one_mul x := by
    rcases x with ⟨a, b⟩
    change (1 * mp.α 1 a, mp.β 1 a * b) = (a, b)
    rw [mp.α_act_one, mp.β_one, one_mul, one_mul]
  mul_one x := by
    rcases x with ⟨a, b⟩
    change (a * mp.α b 1, mp.β b 1 * 1) = (a, b)
    rw [mp.α_one, mp.β_act_one, mul_one, mul_one]
  mul_assoc x y z := by
    rcases x with ⟨a₁, b₁⟩
    rcases y with ⟨a₂, b₂⟩
    rcases z with ⟨a₃, b₃⟩
    change (a₁ * mp.α b₁ a₂ * mp.α (mp.β b₁ a₂ * b₂) a₃,
        mp.β (mp.β b₁ a₂ * b₂) a₃ * b₃) =
      (a₁ * mp.α b₁ (a₂ * mp.α b₂ a₃),
        mp.β b₁ (a₂ * mp.α b₂ a₃) * (mp.β b₂ a₃ * b₃))
    rw [mp.α_act_mul, mp.α_mul, mp.β_mul, mp.β_act_mul, mul_assoc, mul_assoc]
  npow := @npowRec (A × B) ⟨(1, 1)⟩ ⟨fun x y ↦ (x.1 * mp.α x.2 y.1, mp.β x.2 y.1 * y.2)⟩
  npow_zero _ := rfl
  npow_succ _ _ := rfl

/-- Canonical equivalence between `A × B` and the shapes of
`(constPUnitContainer A).comp (constPUnitContainer B)`. -/
def prodEquivCompConstPUnitA (A B : Type u) :
    A × B ≃ ((constPUnitContainer A).comp (constPUnitContainer B)).A where
  toFun p := ⟨p.1, fun _ ↦ p.2⟩
  invFun s := (s.1, s.2 .unit)
  left_inv | (_, _) => rfl
  right_inv | ⟨_, _⟩ => rfl

/-- Transport of a monadic container on `(constPUnitContainer A).comp (constPUnitContainer B)`
across `prodEquivCompConstPUnitA A B` to a monadic container on `constPUnitContainer (A × B)`. -/
def compConstPUnitToProdContainer {A B : Type u}
    (M : MonadicContainer ((constPUnitContainer A).comp (constPUnitContainer B))) :
    MonadicContainer (constPUnitContainer (A × B)) where
  ι := (prodEquivCompConstPUnitA A B).symm M.ι
  σ s f := (prodEquivCompConstPUnitA A B).symm
    (M.σ (prodEquivCompConstPUnitA A B s) (fun _ ↦ prodEquivCompConstPUnitA A B (f .unit)))
  pr _ := ⟨.unit, .unit⟩
  left_unit_shape s := by
    have hι : (prodEquivCompConstPUnitA A B) ((prodEquivCompConstPUnitA A B).symm M.ι) = M.ι :=
      (prodEquivCompConstPUnitA A B).apply_symm_apply M.ι
    rw [hι, M.left_unit_shape]
    exact (prodEquivCompConstPUnitA A B).symm_apply_apply s
  left_unit_pos _ := HEq.rfl
  right_unit_shape s := by
    have hι : (fun _ : ((constPUnitContainer A).comp (constPUnitContainer B)).B
          (prodEquivCompConstPUnitA A B s) ↦
        prodEquivCompConstPUnitA A B ((prodEquivCompConstPUnitA A B).symm M.ι)) =
        fun _ ↦ M.ι :=
      funext fun _ ↦ (prodEquivCompConstPUnitA A B).apply_symm_apply M.ι
    rw [hι, M.right_unit_shape]
    exact (prodEquivCompConstPUnitA A B).symm_apply_apply s
  right_unit_pos _ := HEq.rfl
  assoc_shape s f g := by
    have h1 : (fun _ : ((constPUnitContainer A).comp (constPUnitContainer B)).B
          (prodEquivCompConstPUnitA A B s) ↦
        prodEquivCompConstPUnitA A B ((prodEquivCompConstPUnitA A B).symm
          (M.σ (prodEquivCompConstPUnitA A B (f .unit))
            (fun _ ↦ prodEquivCompConstPUnitA A B (g ⟨.unit, .unit⟩))))) =
        fun _ ↦ M.σ (prodEquivCompConstPUnitA A B (f .unit))
          (fun _ ↦ prodEquivCompConstPUnitA A B (g ⟨.unit, .unit⟩)) :=
      funext fun _ ↦ (prodEquivCompConstPUnitA A B).apply_symm_apply _
    have hM := M.assoc_shape (prodEquivCompConstPUnitA A B s)
      (fun _ ↦ prodEquivCompConstPUnitA A B (f .unit))
      (fun _ ↦ prodEquivCompConstPUnitA A B (g ⟨.unit, .unit⟩))
    rw [h1, (prodEquivCompConstPUnitA A B).apply_symm_apply, hM]
    rfl
  assoc_pos_1 _ := rfl
  assoc_pos_21 _ := HEq.rfl
  assoc_pos_22 _ := HEq.rfl

/-- The composite monadic container on `(A ◁ (λ_. ⊤)) ∘ (B ◁ (λ_. ⊤))` constructed from
`matchedPairEquivWriterDistrLaw A B mp` has unit `(1, 1)`, multiplication given by the Zappa–Szép
product formula, and induces `zappaSzepMonoid mp` under `monadicContainerConstPUnitEquivMonoid`
(`mainmatter/composite-monad-cont.tex:49`). -/
theorem zappaSzep_compatibleComposite_shape {A B : Type u} [Monoid A] [Monoid B]
    (mp : MatchedPairMonoidActions A B) (a₁ a₂ : A) (b₁ b₂ : B) :
    let c := CompatibleComposite.ofDistributiveLaw (matchedPairEquivWriterDistrLaw A B mp)
    let res := c.σ ⟨a₁, fun _ ↦ b₁⟩ (fun _ ↦ ⟨a₂, fun _ ↦ b₂⟩)
    c.toMonadicContainer.ι = ⟨(1 : A), fun _ ↦ (1 : B)⟩ ∧
      (c.toMonadicContainer.ι.1, c.toMonadicContainer.ι.2 .unit) = (zappaSzepMonoid mp).one ∧
      (res.1, res.2 .unit) = (zappaSzepMonoid mp).mul (a₁, b₁) (a₂, b₂) ∧
      monadicContainerConstPUnitEquivMonoid (A × B)
        (compConstPUnitToProdContainer c.toMonadicContainer) = zappaSzepMonoid mp := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  ext ⟨_, _⟩ ⟨_, _⟩ <;> rfl

end ZappaSzep

/-! ### 3. Reader compatible composite (`mainmatter/composite-monad-cont.tex:51–57`) -/

section ReaderComposite

private lemma reader_comp_assoc_shape {A : Type u} {C : PFunctor.{u, u}} (M : MonadicContainer C)
    (x : ((readerContainer A).comp C).A)
    (f : ((readerContainer A).comp C).B x → ((readerContainer A).comp C).A)
    (g : (Σ pq : ((readerContainer A).comp C).B x, ((readerContainer A).comp C).B (f pq)) →
      ((readerContainer A).comp C).A) :
    (⟨.unit, fun a ↦ M.σ (x.2 a) (fun p ↦ M.σ ((f ⟨a, p⟩).2 a)
        (fun p' ↦ (g ⟨⟨a, p⟩, ⟨a, p'⟩⟩).2 a))⟩ : ((readerContainer A).comp C).A) =
      ⟨.unit, fun a ↦ M.σ (M.σ (x.2 a) (fun p ↦ (f ⟨a, p⟩).2 a))
        (fun q ↦ (g ⟨⟨a, (M.pr q).1⟩, ⟨a, (M.pr q).2⟩⟩).2 a)⟩ := by
  congr 1; funext a
  exact M.assoc_shape (x.2 a) (fun p ↦ (f ⟨a, p⟩).2 a)
    (fun pp' ↦ (g ⟨⟨a, pp'.1⟩, ⟨a, pp'.2⟩⟩).2 a)

private lemma reader_comp_inl_shape {A : Type u} {C : PFunctor.{u, u}} (M : MonadicContainer C) :
    (⟨.unit, fun _ ↦ M.ι⟩ : ((readerContainer A).comp C).A) =
      ⟨.unit, fun _ ↦ M.σ M.ι (fun _ ↦ M.ι)⟩ := by
  congr 1; funext _; exact (M.left_unit_shape M.ι).symm

private lemma reader_comp_mid_shape {A : Type u} {C : PFunctor.{u, u}} (M : MonadicContainer C)
    (s : (readerContainer A).A) (f : A → C.A) :
    (⟨.unit, fun a ↦ M.σ M.ι (fun _ ↦ f a)⟩ : ((readerContainer A).comp C).A) = ⟨s, f⟩ := by
  cases s; congr 1; funext a; exact M.left_unit_shape (f a)

private lemma reader_assoc_aux {A : Type u} {C : PFunctor.{u, u}} (M : MonadicContainer C)
    (x : ((readerContainer A).comp C).A)
    (f : ((readerContainer A).comp C).B x → ((readerContainer A).comp C).A)
    (g : (Σ pq : ((readerContainer A).comp C).B x, ((readerContainer A).comp C).B (f pq)) →
      ((readerContainer A).comp C).A)
    {a₁ a₂ : A} (ha : a₁ = a₂)
    {q₁ : C.B (M.σ (x.2 a₁) (fun p ↦ M.σ ((f ⟨a₁, p⟩).2 a₁)
      (fun p' ↦ (g ⟨⟨a₁, p⟩, ⟨a₁, p'⟩⟩).2 a₁)))}
    {q₂ : C.B (M.σ (M.σ (x.2 a₂) (fun p ↦ (f ⟨a₂, p⟩).2 a₂))
      (fun q ↦ (g ⟨⟨a₂, (M.pr q).1⟩, ⟨a₂, (M.pr q).2⟩⟩).2 a₂))}
    (hq : q₁ ≍ q₂) :
    (⟨a₁, (M.pr q₁).1⟩ : ((readerContainer A).comp C).B x) = ⟨a₂, (M.pr (M.pr q₂).1).1⟩ ∧
    (⟨a₁, (M.pr (M.pr q₁).2).1⟩ : ((readerContainer A).comp C).B (f ⟨a₁, (M.pr q₁).1⟩)) ≍
      (⟨a₂, (M.pr (M.pr q₂).1).2⟩ :
        ((readerContainer A).comp C).B (f ⟨a₂, (M.pr (M.pr q₂).1).1⟩)) ∧
    (⟨a₁, (M.pr (M.pr q₁).2).2⟩ :
        ((readerContainer A).comp C).B (g ⟨⟨a₁, (M.pr q₁).1⟩, ⟨a₁, (M.pr (M.pr q₁).2).1⟩⟩)) ≍
      (⟨a₂, (M.pr q₂).2⟩ :
        ((readerContainer A).comp C).B
          (g ⟨⟨a₂, (M.pr (M.pr q₂).1).1⟩, ⟨a₂, (M.pr (M.pr q₂).1).2⟩⟩)) := by
  subst ha
  let hM := M.assoc_shape (x.2 a₁) (fun p ↦ (f ⟨a₁, p⟩).2 a₁)
    (fun pp' ↦ (g ⟨⟨a₁, pp'.1⟩, ⟨a₁, pp'.2⟩⟩).2 a₁)
  have hq₂ : q₂ = hM ▸ q₁ :=
    eq_of_heq (hq.symm.trans (MonadicContainer.eqRec_heq hM q₁).symm)
  subst hq₂
  have hp1 : (M.pr q₁).1 = (M.pr (M.pr (hM ▸ q₁)).1).1 :=
    M.assoc_pos_1 (f := fun p ↦ (f ⟨a₁, p⟩).2 a₁)
      (g := fun pp' ↦ (g ⟨⟨a₁, pp'.1⟩, ⟨a₁, pp'.2⟩⟩).2 a₁) q₁
  have hp21 : (M.pr (M.pr q₁).2).1 ≍ (M.pr (M.pr (hM ▸ q₁)).1).2 :=
    M.assoc_pos_21 (f := fun p ↦ (f ⟨a₁, p⟩).2 a₁)
      (g := fun pp' ↦ (g ⟨⟨a₁, pp'.1⟩, ⟨a₁, pp'.2⟩⟩).2 a₁) q₁
  have hp22 : (M.pr (M.pr q₁).2).2 ≍ (M.pr (hM ▸ q₁)).2 :=
    M.assoc_pos_22 (f := fun p ↦ (f ⟨a₁, p⟩).2 a₁)
      (g := fun pp' ↦ (g ⟨⟨a₁, pp'.1⟩, ⟨a₁, pp'.2⟩⟩).2 a₁) q₁
  have h21 :
      (⟨a₁, (M.pr (M.pr q₁).2).1⟩ : ((readerContainer A).comp C).B (f ⟨a₁, (M.pr q₁).1⟩)) ≍
        (⟨a₁, (M.pr (M.pr (hM ▸ q₁)).1).2⟩ :
          ((readerContainer A).comp C).B (f ⟨a₁, (M.pr (M.pr (hM ▸ q₁)).1).1⟩)) :=
    reader_compB_heq (congrArg (fun p ↦ f ⟨a₁, p⟩) hp1) rfl hp21
  have hidx :
      (⟨⟨a₁, (M.pr q₁).1⟩, ⟨a₁, (M.pr (M.pr q₁).2).1⟩⟩ :
          Σ pq : ((readerContainer A).comp C).B x, ((readerContainer A).comp C).B (f pq)) =
        ⟨⟨a₁, (M.pr (M.pr (hM ▸ q₁)).1).1⟩, ⟨a₁, (M.pr (M.pr (hM ▸ q₁)).1).2⟩⟩ :=
    Sigma.ext (Sigma.ext rfl (heq_of_eq hp1)) h21
  exact ⟨Sigma.ext rfl (heq_of_eq hp1), h21,
    reader_compB_heq (congrArg g hidx) rfl hp22⟩

/-- Explicit compatible composite of `readerMonadicContainer A` over `(C, M)`
(`mainmatter/composite-monad-cont.tex:51–57`). -/
def readerCompatibleComposite (A : Type u) {C : PFunctor.{u, u}} (M : MonadicContainer C) :
    CompatibleComposite (readerMonadicContainer A) M where
  σ x g := ⟨.unit, fun a ↦ M.σ (x.2 a) (fun p ↦ (g ⟨a, p⟩).2 a)⟩
  pr pq := ⟨⟨pq.1, (M.pr pq.2).1⟩, ⟨pq.1, (M.pr pq.2).2⟩⟩
  left_unit_shape x := by
    rcases x with ⟨⟨⟩, f⟩; congr 1; funext a; exact M.left_unit_shape (f a)
  left_unit_pos {x} pq := by
    rcases x with ⟨⟨⟩, f⟩; rcases pq with ⟨a, p⟩
    have hx : (⟨.unit, f⟩ : ((readerContainer A).comp C).A) =
        ⟨.unit, fun b ↦ M.σ M.ι (fun _ ↦ f b)⟩ := by
      congr 1; funext b; exact (M.left_unit_shape (f b)).symm
    exact reader_compB_heq hx rfl (M.left_unit_pos p)
  right_unit_shape x := by
    rcases x with ⟨⟨⟩, f⟩; congr 1; funext a; exact M.right_unit_shape (f a)
  right_unit_pos {x} pq := by
    rcases x with ⟨⟨⟩, f⟩; rcases pq with ⟨a, p⟩
    have hx : (⟨.unit, f⟩ : ((readerContainer A).comp C).A) =
        ⟨.unit, fun b ↦ M.σ (f b) (fun _ ↦ M.ι)⟩ := by
      congr 1; funext b; exact (M.right_unit_shape (f b)).symm
    exact reader_compB_heq hx rfl (M.right_unit_pos p)
  assoc_shape x f g := by exact reader_comp_assoc_shape M x f g
  assoc_pos_1 {x f g} r := by
    exact (reader_assoc_aux M x f g (reader_compB_fst_eq (reader_comp_assoc_shape M x f g) r).symm
      (reader_compB_snd_heq (reader_comp_assoc_shape M x f g) r).symm).1
  assoc_pos_21 {x f g} r := by
    exact (reader_assoc_aux M x f g (reader_compB_fst_eq (reader_comp_assoc_shape M x f g) r).symm
      (reader_compB_snd_heq (reader_comp_assoc_shape M x f g) r).symm).2.1
  assoc_pos_22 {x f g} r := by
    exact (reader_assoc_aux M x f g (reader_compB_fst_eq (reader_comp_assoc_shape M x f g) r).symm
      (reader_compB_snd_heq (reader_comp_assoc_shape M x f g) r).symm).2.2
  inl_map_σ u _ := by cases u; exact reader_comp_inl_shape M
  inl_map_pr_1 {s g} q := by exact (reader_compB_fst_eq (reader_comp_inl_shape M) q).symm
  inl_map_pr_2 {s g} q := by exact heq_of_eq (reader_compB_fst_eq (reader_comp_inl_shape M) q).symm
  inr_map_σ _ _ := rfl
  inr_map_pr_1 _ := rfl
  inr_map_pr_2 _ := HEq.rfl
  middle_shape s f := by exact reader_comp_mid_shape M s f
  middle_pos_1 {s f} pq := by exact reader_compB_fst_eq (reader_comp_mid_shape M s f).symm pq
  middle_pos_2 {s f} pq := by
    exact (M.left_unit_pos ((reader_comp_mid_shape M s f).symm ▸ pq).2).trans
      (reader_compB_snd_heq (reader_comp_mid_shape M s f).symm pq)

/-- Applying `CompatibleComposite.ofDistributiveLaw` to `readerDistrLaw A M` produces
`readerCompatibleComposite A M` (`mainmatter/composite-monad-cont.tex:51–57`). -/
theorem ofDistributiveLaw_readerDistrLaw (A : Type u) {C : PFunctor.{u, u}}
    (M : MonadicContainer C) :
    CompatibleComposite.ofDistributiveLaw (readerDistrLaw A M) =
      readerCompatibleComposite A M :=
  CompatibleComposite.ext (fun _ _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

end ReaderComposite

/-!
### 4. Refinement-type `Σ`-universe augmentation (`mainmatter/composite-monad-cont.tex:61–84`)
-/

section RefinementUniverse

/-- Compatible composite of a `Σ`-universe `U` over the `Maybe` monadic container `(⊤ + ⊤) ◁ Tr`,
constructed from `coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}` (Example 5.5 in
`mainmatter/composite-monad-cont.tex:61–80`). -/
@[expose]
def refinementCompatibleComposite {C : PFunctor.{u, u}} (U : SigmaUniverse C) :
    CompatibleComposite U.toMonadicContainer (coprodMonadicContainer PUnit.{u + 1}) :=
  CompatibleComposite.ofDistributiveLaw (coprodDistrLaw U.toMonadicContainer PUnit.{u + 1})

private lemma refinement_u1_inl {C : PFunctor.{u, u}} (U : SigmaUniverse C)
    {b : PUnit.{u + 1} ⊕ PUnit.{u + 1}} {u : PUnit.{u + 1}} (hb : b = .inl u)
    (f : (coprodContainer PUnit.{u + 1}).B b → (C.comp (coprodContainer PUnit.{u + 1})).A)
    (q : (coprodContainer PUnit.{u + 1}).B b) :
    (coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₁ b (fun q' ↦ (f q').1) = (f q).1 := by
  subst hb; cases u; cases q; rfl

@[simp]
lemma refinementCompatibleComposite_σ_fst {C : PFunctor.{u, u}} (U : SigmaUniverse C)
    (x : (C.comp (coprodContainer PUnit.{u + 1})).A)
    (g : (C.comp (coprodContainer PUnit.{u + 1})).B x →
      (C.comp (coprodContainer PUnit.{u + 1})).A) :
    ((refinementCompatibleComposite U).σ x g).1 =
      U.σ x.1 (fun p ↦ match h : x.2 p with
        | .inl _ => (g ⟨p, h.symm ▸ PUnit.unit⟩).1
        | .inr _ => U.ι) := by
  refine congrArg (U.σ x.1) (funext fun p ↦ ?_)
  split
  · next _ h => exact refinement_u1_inl U h (fun q' ↦ g ⟨p, q'⟩) (h.symm ▸ PUnit.unit)
  · next v h =>
    have haux : ∀ (b : PUnit.{u + 1} ⊕ PUnit.{u + 1}) (_ : b = .inr v)
        (f : (coprodContainer PUnit.{u + 1}).B b → (C.comp (coprodContainer PUnit.{u + 1})).A),
        (coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₁ b (fun q' ↦ (f q').1) = U.ι := by
      intro b hb _; subst hb; rfl
    exact haux (x.2 p) h (fun q' ↦ g ⟨p, q'⟩)

lemma refinementCompatibleComposite_σ_snd_inl {C : PFunctor.{u, u}} (U : SigmaUniverse C)
    (x : (C.comp (coprodContainer PUnit.{u + 1})).A)
    (g : (C.comp (coprodContainer PUnit.{u + 1})).B x →
      (C.comp (coprodContainer PUnit.{u + 1})).A)
    (p : C.B ((refinementCompatibleComposite U).σ x g).1)
    {u : PUnit.{u + 1}} (h : x.2 (U.pr p).1 = .inl u) :
    ∃ p₂ : C.B (g ⟨(U.pr p).1, h.symm ▸ PUnit.unit⟩).1,
      p₂ ≍ (U.pr p).2 ∧
        ((refinementCompatibleComposite U).σ x g).2 p =
          (g ⟨(U.pr p).1, h.symm ▸ PUnit.unit⟩).2 p₂ := by
  have haux :
      ∀ (b : PUnit.{u + 1} ⊕ PUnit.{u + 1})
        (f : (coprodContainer PUnit.{u + 1}).B b → (C.comp (coprodContainer PUnit.{u + 1})).A)
        (hb : b = .inl u)
        (p₂ : C.B ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₁ b
          (fun q ↦ (f q).1))),
        ∃ p₂' : C.B (f (hb.symm ▸ PUnit.unit)).1,
          p₂' ≍ p₂ ∧
            (coprodMonadicContainer PUnit.{u + 1}).σ
              ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₂ b
                (fun q ↦ (f q).1) p₂)
              (fun r ↦ (f ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).v₁ p₂ r)).2
                ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).v₂ p₂ r)) =
              (f (hb.symm ▸ PUnit.unit)).2 p₂' := by
    intro b f hb p₂
    subst hb
    cases u
    exact ⟨p₂, HEq.rfl, rfl⟩
  exact haux (x.2 (U.pr p).1) (fun q ↦ g ⟨(U.pr p).1, q⟩) h (U.pr p).2

@[simp]
lemma refinementCompatibleComposite_σ_snd_inr {C : PFunctor.{u, u}} (U : SigmaUniverse C)
    (x : (C.comp (coprodContainer PUnit.{u + 1})).A)
    (g : (C.comp (coprodContainer PUnit.{u + 1})).B x →
      (C.comp (coprodContainer PUnit.{u + 1})).A)
    (p : C.B ((refinementCompatibleComposite U).σ x g).1)
    {u : PUnit.{u + 1}} (h : x.2 (U.pr p).1 = .inr u) :
    ((refinementCompatibleComposite U).σ x g).2 p = .inr u := by
  have haux :
      ∀ (b : PUnit.{u + 1} ⊕ PUnit.{u + 1})
        (f : (coprodContainer PUnit.{u + 1}).B b → (C.comp (coprodContainer PUnit.{u + 1})).A)
        (hb : b = .inr u)
        (p₂ : C.B ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₁ b
          (fun q ↦ (f q).1))),
        (coprodMonadicContainer PUnit.{u + 1}).σ
          ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₂ b (fun q ↦ (f q).1) p₂)
          (fun r ↦ (f ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).v₁ p₂ r)).2
            ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).v₂ p₂ r)) =
          .inr u := by
    intro b f hb _
    subst hb
    rfl
  exact haux (x.2 (U.pr p).1) (fun q ↦ g ⟨(U.pr p).1, q⟩) h (U.pr p).2

private lemma refinement_pr_aux {C : PFunctor.{u, u}} (U : SigmaUniverse C)
    (b : PUnit.{u + 1} ⊕ PUnit.{u + 1})
    (f : (coprodContainer PUnit.{u + 1}).B b → (C.comp (coprodContainer PUnit.{u + 1})).A)
    (p₂ : C.B ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₁ b (fun q ↦ (f q).1)))
    (q : (coprodContainer PUnit.{u + 1}).B
      ((coprodMonadicContainer PUnit.{u + 1}).σ
        ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₂ b (fun q ↦ (f q).1) p₂)
        (fun r ↦ (f ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).v₁ p₂ r)).2
          ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).v₂ p₂ r)))) :
    let d := coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}
    let M_T := coprodMonadicContainer PUnit.{u + 1}
    d.v₁ p₂ (M_T.pr q).1 ≍ PUnit.unit ∧
      d.v₂ p₂ (M_T.pr q).1 ≍ p₂ ∧
      (M_T.pr q).2 ≍ q := by
  cases b with
  | inl u => cases u; exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩
  | inr _ => exact PEmpty.elim q

lemma refinementCompatibleComposite_pr {C : PFunctor.{u, u}} (U : SigmaUniverse C)
    {x : (C.comp (coprodContainer PUnit.{u + 1})).A}
    {g : (C.comp (coprodContainer PUnit.{u + 1})).B x →
      (C.comp (coprodContainer PUnit.{u + 1})).A}
    (pq : (C.comp (coprodContainer PUnit.{u + 1})).B
      ((refinementCompatibleComposite U).σ x g)) :
    ((refinementCompatibleComposite U).pr pq).1.1 = (U.pr pq.1).1 ∧
      ((refinementCompatibleComposite U).pr pq).1.2 ≍ PUnit.unit ∧
      ((refinementCompatibleComposite U).pr pq).2.1 ≍ (U.pr pq.1).2 ∧
      ((refinementCompatibleComposite U).pr pq).2.2 ≍ pq.2 := by
  rcases pq with ⟨p, q⟩
  exact ⟨rfl, refinement_pr_aux U (x.2 (U.pr p).1) (fun q' ↦ g ⟨(U.pr p).1, q'⟩)
    (U.pr p).2 q⟩

/-- Fiber equivalence on `coprodContainer PUnit.{u + 1}` positions underlying
`refinementSigmaUniverse.prEquiv`. -/
def refinementFiberEquiv {C : PFunctor.{u, u}} (U : SigmaUniverse C)
    (b : PUnit.{u + 1} ⊕ PUnit.{u + 1})
    (f : (coprodContainer PUnit.{u + 1}).B b → (C.comp (coprodContainer PUnit.{u + 1})).A) :
    (Σ p₂ : C.B ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₁ b (fun q ↦ (f q).1)),
      (coprodContainer PUnit.{u + 1}).B
        ((coprodMonadicContainer PUnit.{u + 1}).σ
          ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₂ b (fun q ↦ (f q).1) p₂)
          (fun r ↦ (f ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).v₁ p₂ r)).2
            ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).v₂ p₂ r)))) ≃
    (Σ q₁ : (coprodContainer PUnit.{u + 1}).B b,
      (C.comp (coprodContainer PUnit.{u + 1})).B (f q₁)) :=
  match b with
  | .inl _ =>
    { toFun pq := ⟨.unit, ⟨pq.1, pq.2⟩⟩
      invFun | ⟨.unit, ⟨p₂, q₂⟩⟩ => ⟨p₂, q₂⟩
      left_inv _ := rfl
      right_inv | ⟨.unit, ⟨_, _⟩⟩ => rfl }
  | .inr _ =>
    { toFun pq := PEmpty.elim pq.2
      invFun qp := PEmpty.elim qp.1
      left_inv pq := PEmpty.elim pq.2
      right_inv qp := PEmpty.elim qp.1 }

private lemma refinement_pr_eq_fiber {C : PFunctor.{u, u}} (U : SigmaUniverse C)
    {x : (C.comp (coprodContainer PUnit.{u + 1})).A}
    {g : (C.comp (coprodContainer PUnit.{u + 1})).B x →
      (C.comp (coprodContainer PUnit.{u + 1})).A}
    (p : C.B ((refinementCompatibleComposite U).σ x g).1)
    (q : (coprodContainer PUnit.{u + 1}).B (((refinementCompatibleComposite U).σ x g).2 p)) :
    (refinementCompatibleComposite U).pr ⟨p, q⟩ =
      let r := refinementFiberEquiv U (x.2 (U.pr p).1) (fun q' ↦ g ⟨(U.pr p).1, q'⟩)
        ⟨(U.pr p).2, q⟩
      ⟨⟨(U.pr p).1, r.1⟩, r.2⟩ := by
  have haux :
      ∀ (b : PUnit.{u + 1} ⊕ PUnit.{u + 1})
        (f : (coprodContainer PUnit.{u + 1}).B b → (C.comp (coprodContainer PUnit.{u + 1})).A)
        (p₂ : C.B ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₁ b (fun q' ↦ (f q').1)))
        (q' : (coprodContainer PUnit.{u + 1}).B
          ((coprodMonadicContainer PUnit.{u + 1}).σ
            ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₂ b (fun q'' ↦ (f q'').1) p₂)
            (fun r ↦ (f ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).v₁ p₂ r)).2
              ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).v₂ p₂ r)))),
        (⟨(coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).v₁ p₂
            ((coprodMonadicContainer PUnit.{u + 1}).pr q').1,
          ⟨(coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).v₂ p₂
              ((coprodMonadicContainer PUnit.{u + 1}).pr q').1,
            ((coprodMonadicContainer PUnit.{u + 1}).pr q').2⟩⟩ :
            Σ q₁ : (coprodContainer PUnit.{u + 1}).B b,
              (C.comp (coprodContainer PUnit.{u + 1})).B (f q₁)) =
          refinementFiberEquiv U b f ⟨p₂, q'⟩ := by
    intro b f p₂ q'
    cases b with
    | inl u => cases u; rfl
    | inr _ => exact PEmpty.elim q'
  exact congrArg
    (fun (r : Σ q₁ : (coprodContainer PUnit.{u + 1}).B (x.2 (U.pr p).1),
        (C.comp (coprodContainer PUnit.{u + 1})).B (g ⟨(U.pr p).1, q₁⟩)) ↦
      (⟨⟨(U.pr p).1, r.1⟩, r.2⟩ :
        Σ ab : (C.comp (coprodContainer PUnit.{u + 1})).B x,
          (C.comp (coprodContainer PUnit.{u + 1})).B (g ab)))
    (haux (x.2 (U.pr p).1) (fun q' ↦ g ⟨(U.pr p).1, q'⟩) (U.pr p).2 q)

/-- Fiber type of inner positions over a pair `⟨a, b⟩` in `refinementCompatibleComposite U`. -/
def refinementFiberB {C : PFunctor.{u, u}} (U : SigmaUniverse C)
    (x : (C.comp (coprodContainer PUnit.{u + 1})).A)
    (g : (C.comp (coprodContainer PUnit.{u + 1})).B x →
      (C.comp (coprodContainer PUnit.{u + 1})).A)
    (ab : Σ a : C.B x.1, C.B
      ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₁ (x.2 a)
        (fun q' ↦ (g ⟨a, q'⟩).1))) : Type u :=
  (coprodContainer PUnit.{u + 1}).B
    ((coprodMonadicContainer PUnit.{u + 1}).σ
      ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₂ (x.2 ab.1)
        (fun q' ↦ (g ⟨ab.1, q'⟩).1) ab.2)
      (fun r' ↦ (g ⟨ab.1,
        (coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).v₁ ab.2 r'⟩).2
        ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).v₂ ab.2 r')))

/-- Explicit inverse of `(refinementCompatibleComposite U).pr` at `(x, g)`. -/
def refinementPrInv {C : PFunctor.{u, u}} (U : SigmaUniverse C)
    (x : (C.comp (coprodContainer PUnit.{u + 1})).A)
    (g : (C.comp (coprodContainer PUnit.{u + 1})).B x →
      (C.comp (coprodContainer PUnit.{u + 1})).A)
    (pair : Σ ab : (C.comp (coprodContainer PUnit.{u + 1})).B x,
      (C.comp (coprodContainer PUnit.{u + 1})).B (g ab)) :
    (C.comp (coprodContainer PUnit.{u + 1})).B
      ((refinementCompatibleComposite U).σ x g) :=
  let fU : C.B x.1 → C.A := fun a ↦
    (coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₁ (x.2 a) (fun q' ↦ (g ⟨a, q'⟩).1)
  let r := (refinementFiberEquiv U (x.2 pair.1.1) (fun q' ↦ g ⟨pair.1.1, q'⟩)).symm
    ⟨pair.1.2, pair.2⟩
  let p : C.B (U.σ x.1 fU) := (U.prEquiv x.1 fU).symm ⟨pair.1.1, r.1⟩
  have hpr : U.pr p = ⟨pair.1.1, r.1⟩ := by
    rw [← U.prEquiv_apply]
    exact (U.prEquiv x.1 fU).apply_symm_apply ⟨pair.1.1, r.1⟩
  ⟨p, cast (congrArg (refinementFiberB U x g) hpr.symm) r.2⟩

private lemma refinement_fiber_eval_eq {C : PFunctor.{u, u}} (U : SigmaUniverse C)
    (x : (C.comp (coprodContainer PUnit.{u + 1})).A)
    (g : (C.comp (coprodContainer PUnit.{u + 1})).B x →
      (C.comp (coprodContainer PUnit.{u + 1})).A)
    {a₁ a₂ : Σ a : C.B x.1, C.B ((coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₁
      (x.2 a) (fun q' ↦ (g ⟨a, q'⟩).1))}
    (ha : a₁ = a₂)
    {q₁ : refinementFiberB U x g a₁} {q₂ : refinementFiberB U x g a₂} (hq : q₁ ≍ q₂) :
    (let r := refinementFiberEquiv U (x.2 a₁.1) (fun q' ↦ g ⟨a₁.1, q'⟩) ⟨a₁.2, q₁⟩
     (⟨⟨a₁.1, r.1⟩, r.2⟩ :
       Σ ab : (C.comp (coprodContainer PUnit.{u + 1})).B x,
         (C.comp (coprodContainer PUnit.{u + 1})).B (g ab))) =
    (let r := refinementFiberEquiv U (x.2 a₂.1) (fun q' ↦ g ⟨a₂.1, q'⟩) ⟨a₂.2, q₂⟩
     (⟨⟨a₂.1, r.1⟩, r.2⟩ :
       Σ ab : (C.comp (coprodContainer PUnit.{u + 1})).B x,
         (C.comp (coprodContainer PUnit.{u + 1})).B (g ab))) := by
  subst ha
  cases eq_of_heq hq
  rfl

private lemma sigma_comp_unpack_heq {C₁ C₂ : PFunctor.{u, u}}
    {x : (C₁.comp C₂).A} {f : (C₁.comp C₂).B x → (C₁.comp C₂).A}
    {a₁ a₂ : C₁.B x.1} {q₁ : C₂.B (x.2 a₁)} {q₂ : C₂.B (x.2 a₂)}
    {b₁ : (C₁.comp C₂).B (f ⟨a₁, q₁⟩)} {b₂ : (C₁.comp C₂).B (f ⟨a₂, q₂⟩)}
    (h : (⟨⟨a₁, q₁⟩, b₁⟩ : Σ ab : (C₁.comp C₂).B x, (C₁.comp C₂).B (f ab)) =
      ⟨⟨a₂, q₂⟩, b₂⟩) :
    a₁ = a₂ ∧ (⟨q₁, b₁⟩ : Σ q : C₂.B (x.2 a₁), (C₁.comp C₂).B (f ⟨a₁, q⟩)) ≍
      (⟨q₂, b₂⟩ : Σ q : C₂.B (x.2 a₂), (C₁.comp C₂).B (f ⟨a₂, q⟩)) := by
  have ha : a₁ = a₂ := congrArg (fun z ↦ z.1.1) h
  have hq : q₁ ≍ q₂ :=
    (CompatibleComposite.compB_heq_unpack rfl (heq_of_eq (congrArg Sigma.fst h))).2
  subst ha
  cases eq_of_heq hq
  have hb : b₁ = b₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  subst hb
  exact ⟨rfl, HEq.rfl⟩

private lemma refinement_pr_left_inv {C : PFunctor.{u, u}} (U : SigmaUniverse C)
    (x : (C.comp (coprodContainer PUnit.{u + 1})).A)
    (g : (C.comp (coprodContainer PUnit.{u + 1})).B x →
      (C.comp (coprodContainer PUnit.{u + 1})).A)
    (pq : (C.comp (coprodContainer PUnit.{u + 1})).B
      ((refinementCompatibleComposite U).σ x g)) :
    refinementPrInv U x g ((refinementCompatibleComposite U).pr pq) = pq := by
  rcases pq with ⟨p, q⟩
  let fU : C.B x.1 → C.A := fun a ↦
    (coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₁ (x.2 a) (fun q' ↦ (g ⟨a, q'⟩).1)
  let p' : C.B (U.σ x.1 fU) := p
  have hpr_eq := refinement_pr_eq_fiber U p' q
  obtain ⟨ha, hy⟩ := sigma_comp_unpack_heq hpr_eq
  have hstep :
      ∀ {a₁ a₂ : C.B x.1} (_ : a₁ = a₂)
        {y₁ : Σ q₁ : (coprodContainer PUnit.{u + 1}).B (x.2 a₁),
          (C.comp (coprodContainer PUnit.{u + 1})).B (g ⟨a₁, q₁⟩)}
        {y₂ : Σ q₁ : (coprodContainer PUnit.{u + 1}).B (x.2 a₂),
          (C.comp (coprodContainer PUnit.{u + 1})).B (g ⟨a₂, q₁⟩)}
        (_ : y₁ ≍ y₂),
        (⟨a₁, ((refinementFiberEquiv U (x.2 a₁) (fun q' ↦ g ⟨a₁, q'⟩)).symm y₁).1⟩ :
          Σ a : C.B x.1, C.B (fU a)) =
        ⟨a₂, ((refinementFiberEquiv U (x.2 a₂) (fun q' ↦ g ⟨a₂, q'⟩)).symm y₂).1⟩ ∧
        ((refinementFiberEquiv U (x.2 a₁) (fun q' ↦ g ⟨a₁, q'⟩)).symm y₁).2 ≍
        ((refinementFiberEquiv U (x.2 a₂) (fun q' ↦ g ⟨a₂, q'⟩)).symm y₂).2 := by
    intro a₁ a₂ ha' y₁ y₂ hy'
    subst ha'
    cases eq_of_heq hy'
    exact ⟨rfl, HEq.rfl⟩
  obtain ⟨hk, hr2⟩ := hstep ha hy
  let pair := (refinementCompatibleComposite U).pr ⟨p', q⟩
  let r := (refinementFiberEquiv U (x.2 pair.1.1) (fun q' ↦ g ⟨pair.1.1, q'⟩)).symm
    ⟨pair.1.2, pair.2⟩
  have hid :
      (refinementFiberEquiv U (x.2 (U.pr p').1) (fun q' ↦ g ⟨(U.pr p').1, q'⟩)).symm
        (refinementFiberEquiv U (x.2 (U.pr p').1) (fun q' ↦ g ⟨(U.pr p').1, q'⟩)
          ⟨(U.pr p').2, q⟩) = ⟨(U.pr p').2, q⟩ :=
    (refinementFiberEquiv U (x.2 (U.pr p').1) (fun q' ↦ g ⟨(U.pr p').1, q'⟩)).symm_apply_apply
      ⟨(U.pr p').2, q⟩
  have hk' : (⟨pair.1.1, r.1⟩ : Σ a : C.B x.1, C.B (fU a)) = U.pr p' := by
    change (⟨pair.1.1, r.1⟩ : Σ a : C.B x.1, C.B (fU a)) = ⟨(U.pr p').1, (U.pr p').2⟩
    refine hk.trans ?_
    rw [hid]
  have hp_eq : (U.prEquiv x.1 fU).symm ⟨pair.1.1, r.1⟩ = p' := by
    rw [hk', ← U.prEquiv_apply]
    exact (U.prEquiv x.1 fU).symm_apply_apply p'
  have hpr : U.pr ((U.prEquiv x.1 fU).symm ⟨pair.1.1, r.1⟩) = ⟨pair.1.1, r.1⟩ := by
    rw [← U.prEquiv_apply]
    exact (U.prEquiv x.1 fU).apply_symm_apply ⟨pair.1.1, r.1⟩
  have hcast : cast (congrArg (refinementFiberB U x g) hpr.symm) r.2 ≍ r.2 :=
    cast_heq (congrArg (refinementFiberB U x g) hpr.symm) r.2
  have hq_eq : r.2 ≍ q := by
    refine hr2.trans ?_
    rw [hid]
    exact HEq.rfl
  exact Sigma.ext hp_eq (hcast.trans hq_eq)

private lemma refinement_pr_right_inv {C : PFunctor.{u, u}} (U : SigmaUniverse C)
    (x : (C.comp (coprodContainer PUnit.{u + 1})).A)
    (g : (C.comp (coprodContainer PUnit.{u + 1})).B x →
      (C.comp (coprodContainer PUnit.{u + 1})).A)
    (pair : Σ ab : (C.comp (coprodContainer PUnit.{u + 1})).B x,
      (C.comp (coprodContainer PUnit.{u + 1})).B (g ab)) :
    (refinementCompatibleComposite U).pr (refinementPrInv U x g pair) = pair := by
  rcases pair with ⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩⟩
  let fU : C.B x.1 → C.A := fun a ↦
    (coprodDistrLaw U.toMonadicContainer PUnit.{u + 1}).u₁ (x.2 a) (fun q' ↦ (g ⟨a, q'⟩).1)
  let r := (refinementFiberEquiv U (x.2 p₁) (fun q' ↦ g ⟨p₁, q'⟩)).symm ⟨q₁, ⟨p₂, q₂⟩⟩
  let p : C.B (U.σ x.1 fU) := (U.prEquiv x.1 fU).symm ⟨p₁, r.1⟩
  have hpr : U.pr p = ⟨p₁, r.1⟩ := by
    rw [← U.prEquiv_apply]
    exact (U.prEquiv x.1 fU).apply_symm_apply ⟨p₁, r.1⟩
  have hcast : cast (congrArg (refinementFiberB U x g) hpr.symm) r.2 ≍ r.2 :=
    cast_heq (congrArg (refinementFiberB U x g) hpr.symm) r.2
  refine (refinement_pr_eq_fiber U p _).trans ?_
  refine (refinement_fiber_eval_eq U x g hpr hcast).trans ?_
  have happly : refinementFiberEquiv U (x.2 p₁) (fun q' ↦ g ⟨p₁, q'⟩) r = ⟨q₁, ⟨p₂, q₂⟩⟩ :=
    (refinementFiberEquiv U (x.2 p₁) (fun q' ↦ g ⟨p₁, q'⟩)).apply_symm_apply ⟨q₁, ⟨p₂, q₂⟩⟩
  rw [happly]

/-- The refinement-type `Σ`-universe on `C ∘ ((⊤ + ⊤) ◁ Tr)` augmenting a `Σ`-universe `U`
(Example 5.5 in `mainmatter/composite-monad-cont.tex:61–80`). -/
def refinementSigmaUniverse {C : PFunctor.{u, u}} (U : SigmaUniverse C) :
    SigmaUniverse (C.comp (coprodContainer PUnit.{u + 1})) where
  toMonadicContainer := (refinementCompatibleComposite U).toMonadicContainer
  un :=
    { toFun _ := .unit
      invFun _ := ⟨U.un.symm .unit, .unit⟩
      left_inv pq := by
        rcases pq with ⟨p, u⟩
        cases u
        refine Sigma.ext ?_ HEq.rfl
        exact U.un.injective (Subsingleton.elim _ _)
      right_inv _ := rfl }
  prEquiv x g :=
    { toFun := (refinementCompatibleComposite U).pr
      invFun := refinementPrInv U x g
      left_inv pq := by exact refinement_pr_left_inv U x g pq
      right_inv pair := by exact refinement_pr_right_inv U x g pair }
  prEquiv_apply _ := rfl

/-- Canonical embedding of codes `s : C.A` of `U` into the refinement-type `Σ`-universe via the
always-true predicate `λ_. inl ★` (`mainmatter/composite-monad-cont.tex:83`). -/
@[expose]
def refinementAugment {C : PFunctor.{u, u}} (_U : SigmaUniverse C) (s : C.A) :
    (C.comp (coprodContainer PUnit.{u + 1})).A :=
  ⟨s, fun _ ↦ .inl .unit⟩

/-- Every code in `U` has a unique image in `refinementSigmaUniverse U`
(`mainmatter/composite-monad-cont.tex:83`). -/
theorem refinementAugment_injective {C : PFunctor.{u, u}} (U : SigmaUniverse C) :
    Function.Injective (refinementAugment U) :=
  fun _ _ h ↦ congrArg Sigma.fst h

/-- The type decoded by `refinementAugment U s` is equivalent to the original type `C.B s`
(`mainmatter/composite-monad-cont.tex:83`). -/
@[expose]
def refinementAugmentPosEquiv {C : PFunctor.{u, u}} (U : SigmaUniverse C) (s : C.A) :
    (C.comp (coprodContainer PUnit.{u + 1})).B (refinementAugment U s) ≃ C.B s where
  toFun pq := pq.1
  invFun p := ⟨p, .unit⟩
  left_inv | ⟨_, .unit⟩ => rfl
  right_inv _ := rfl

@[simp]
lemma refinementAugmentPosEquiv_apply {C : PFunctor.{u, u}} (U : SigmaUniverse C) (s : C.A)
    (pq : (C.comp (coprodContainer PUnit.{u + 1})).B (refinementAugment U s)) :
    refinementAugmentPosEquiv U s pq = pq.1 :=
  rfl

@[simp]
lemma refinementAugmentPosEquiv_symm_apply {C : PFunctor.{u, u}} (U : SigmaUniverse C) (s : C.A)
    (p : C.B s) :
    (refinementAugmentPosEquiv U s).symm p = ⟨p, .unit⟩ :=
  rfl

end RefinementUniverse

end Papers.arxiv_2503_17191

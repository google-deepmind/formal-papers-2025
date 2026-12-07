module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. van Nispen, "Coherent Conditions:
   Algebraic Geometry for Arbitrary Classes of Algebras", arXiv:2510.23647,
   https://arxiv.org/abs/2510.23647. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23647.ZariskiTopology

/-!
# K-Spectra of Free Algebras, Disjunctive Systems, and Standard Universal Algebraic Geometry

This module formalizes Section 3 of `arXiv:2510.23647v1` inside
`namespace Papers.arxiv_2510_23647`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), using the canonical upstream carrier `Language.Quasivariety.freeObj V.toQuasivariety`
for the free `V`-algebra `F_V(X)`:

- Section 3.1 (Free-algebra bridge & evaluation API): `freeObj_models_variety`, `freeObjQuotMk`,
  `freeObjEquivFreeAlgebra`, `evalFree`, quotient presentation of every `V`-model, equational
  satisfaction `satisfiesFreeSystem`, representative-independence of equational systems, kernel
  characterization of Zariski closed sets (`image_zariskiZero_freeObj` and its generalization to
  arbitrary algebras `image_zariskiZeroSpec_specOfClass`, Lemma 3.1).
- Section 3.1 (Disjunctive systems & Generalised Nullstellensatz Part II): nonempty finite
  disjunctions `DisjEq`, semantics and entailment predicates (`DisjEq.HoldsAt`,
  `satisfiesDisjSystem`, `entailsDisj`, `entailsEq`, `entailsCongDisj`, `entailsCongEq`), closed
  form of Zariski topologically closed sets (`iInter_iUnion_principalClosedSpec_freeObj`,
  Lemma 3.2), disjunctive zero sets `disjZero`, monotonicity equivalence
  (`disjZero_subset_iff_entailsDisj`, Lemma 3.3), Theorem 3.4 (Generalised Nullstellensatz
  Part II: `generalisedNullstellensatz_part_two`, `subset_radSet_freeObj_iff_entailsEq`,
  `radSet_freeObj_iff_entailsEq_singleton`), and the empty-set characterization via
  `PUnit ∉ IS(K)`.
- Section 3.2 (Connections with standard universal algebraic geometry): the variety of all
  `L`-algebras `univVariety`, algebraic sets `algSet`, radical equations `radEq` and congruences
  `radEqCong`, affine closure operator `affineClosureOp`, kernel map `affineToSpec`, the
  quasi-isomorphism theorem (`isQuasiIsomorphism_affineToSpec`, Theorem 3.5), topological
  equivalence, and the radical congruence identity (`radEqCong_eq_psiSpec_image_affineToSpec`,
  Proposition 3.6).

## Main declarations

- `Papers.arxiv_2510_23647.freeObj_models_variety`, `Papers.arxiv_2510_23647.freeObjQuotMk`,
  `Papers.arxiv_2510_23647.freeObjEquivFreeAlgebra`, `Papers.arxiv_2510_23647.evalFree`,
  `Papers.arxiv_2510_23647.quotientKerEvalFreeIdEquiv`: free-algebra bridge and evaluation API.
- `Papers.arxiv_2510_23647.satisfiesFreeSystem`,
  `Papers.arxiv_2510_23647.image_zariskiZero_freeObj`,
  `Papers.arxiv_2510_23647.image_zariskiZeroSpec_specOfClass`: equational systems and Lemma 3.1.
- `Papers.arxiv_2510_23647.DisjEq`, `Papers.arxiv_2510_23647.disjZero`,
  `Papers.arxiv_2510_23647.iInter_iUnion_principalClosedSpec_freeObj`,
  `Papers.arxiv_2510_23647.isClosed_zariskiTopology_iff_exists_disjZero`,
  `Papers.arxiv_2510_23647.disjZero_subset_iff_entailsDisj`,
  `Papers.arxiv_2510_23647.generalisedNullstellensatz_part_two`,
  `Papers.arxiv_2510_23647.zariskiClosure_isClosed_empty_iff_punit_notMem_classS`:
  disjunctive systems, Nullstellensatz Part II, and the empty-set remark.
- `Papers.arxiv_2510_23647.univVariety`, `Papers.arxiv_2510_23647.algSet`,
  `Papers.arxiv_2510_23647.radEq`, `Papers.arxiv_2510_23647.radEqCong`,
  `Papers.arxiv_2510_23647.affineClosureOp`, `Papers.arxiv_2510_23647.affineToSpec`,
  `Papers.arxiv_2510_23647.isQuasiIsomorphism_affineToSpec`,
  `Papers.arxiv_2510_23647.radEqCong_eq_psiSpec_image_affineToSpec`:
  connections with standard universal algebraic geometry.

## Source correspondence

- `UAGfromCoherentConditions.tex` (`arXiv:2510.23647v1`, submitted 2025-10-25, updated 2025-10-29):
  Section 1.1 (representative-independence of equational systems on free algebras), Section 3.1
  (Lemmas 3.1–3.3, Definition 3.1, Theorem 3.4, and empty-set remark), and Section 3.2
  (Definition 3.2, Theorem 3.5, Proposition 3.6).

## Formalization notes

The characterization of Zariski-closedness of `∅` via `PUnit ∉ IS(K)` requires the free algebra
`F_V(X)` to be nonempty (e.g. `[Nonempty X]`), since the quotient of an empty structure modulo `⊤`
is empty rather than isomorphic to `PUnit`.
-/

public section

universe u v w w' w''

open FirstOrder CategoryTheory
open FirstOrder.Language (Congruence FreeAlgebra Quasivariety Term Variety)
open Papers.arxiv_2510_23647.ClosureSys
open scoped Papers.arxiv_2510_23647.ClosureSys

namespace Papers.arxiv_2510_23647

/-! ### Free-Algebra Bridge and Evaluation API -/

section FreeAlgebraAPI

variable {L : Language.{u, v}}

/-- The free `V.toQuasivariety`-model on `X` is a model of the variety `V`. -/
theorem freeObj_models_variety (V : L.Variety) (X : Type w') :
    V.Models (Quasivariety.freeObj V.toQuasivariety X) :=
  (V.toQuasivariety_models_iff _).mp (Quasivariety.freeObj V.toQuasivariety X).models

/-- Canonical quotient `L`-homomorphism from `L.Term X` onto the free `V`-algebra on `X`. -/
def freeObjQuotMk (V : L.Variety) (X : Type w') :
    L.Term X →[L] Quasivariety.freeObj V.toQuasivariety X :=
  (Quasivariety.qCong V.toQuasivariety (⊥ : L.Congruence (L.Term X))).quotMk
/-- Definitional equality for `freeObjQuotMk`. -/
theorem freeObjQuotMk_def (V : L.Variety) (X : Type w') :
    freeObjQuotMk V X =
      (Quasivariety.qCong V.toQuasivariety (⊥ : L.Congruence (L.Term X))).quotMk := by rfl
/-- The canonical quotient homomorphism `freeObjQuotMk V X` is surjective. -/
theorem freeObjQuotMk_surjective (V : L.Variety) (X : Type w') :
    Function.Surjective (freeObjQuotMk V X) :=
  (Quasivariety.qCong V.toQuasivariety (⊥ : L.Congruence (L.Term X))).quotMk_surjective
/-- Applying `freeObjQuotMk V X` to a variable term yields the canonical generator `freeVar`. -/
@[simp, grind =] theorem freeObjQuotMk_var (V : L.Variety) (X : Type w') (x : X) :
    freeObjQuotMk V X (Term.var x) = Quasivariety.freeVar V.toQuasivariety X x := by rfl

private theorem freeAlgebra_models_variety (V : L.Variety) (X : Type w') :
    V.Models (FreeAlgebra (Language.modelsFinEquations.{u, v, max u w'} V.equations) X) := by
  intro e he u
  let K_V := Language.modelsFinEquations.{u, v, max u w'} V.equations
  choose σ hσ using fun i : Fin e.1 ↦ FreeAlgebra.quotMk_surjective K_V X (u i)
  have hu : FreeAlgebra.quotMk K_V X ∘ σ = u := funext hσ
  rw [← hu, FreeAlgebra.realize_term_quotMk, FreeAlgebra.realize_term_quotMk,
    FreeAlgebra.quotMk_eq_iff, Language.equationalCongruence_rel]
  exact fun A hA ↦ (Language.mem_modelsFinEquations_iff.mp hA e he).subst σ

/-- Canonical `L`-isomorphism bridging `Quasivariety.freeObj V.toQuasivariety X` and
`FreeAlgebra (Language.modelsFinEquations V.equations) X`. -/
def freeObjEquivFreeAlgebra (V : L.Variety) (X : Type w') :
    Quasivariety.freeObj V.toQuasivariety X ≃[L]
      FreeAlgebra (Language.modelsFinEquations.{u, v, max u w'} V.equations) X := by
  let K_V := Language.modelsFinEquations.{u, v, max u w'} V.equations
  let toHom : Quasivariety.freeObj V.toQuasivariety X →[L] FreeAlgebra K_V X :=
    Quasivariety.freeLift
      (B := Variety.ModelCat.of V (FreeAlgebra K_V X) (freeAlgebra_models_variety V X))
      (FreeAlgebra.iot K_V X)
  have hFmem : Bundled.of (c := L.Structure) (Quasivariety.freeObj V.toQuasivariety X) ∈ K_V :=
    (V.models_iff_mem_modelsFinEquations _).mp (freeObj_models_variety V X)
  let invHom : FreeAlgebra K_V X →[L] Quasivariety.freeObj V.toQuasivariety X :=
    FreeAlgebra.lift (fun _ _ ht ↦ ht _ hFmem) (Quasivariety.freeVar V.toQuasivariety X)
  have hleft : invHom.comp toHom = Language.Hom.id L _ := Quasivariety.freeObj_hom_ext fun _ ↦ rfl
  have hright : toHom.comp invHom = Language.Hom.id L _ := FreeAlgebra.hom_ext fun _ ↦ rfl
  exact
    { toFun := toHom, invFun := invHom
      left_inv := DFunLike.congr_fun hleft, right_inv := DFunLike.congr_fun hright
      map_fun' := toHom.map_fun'
      map_rel' := fun r x ↦
        ⟨fun hr ↦ by
          have hinv := invHom.map_rel r (toHom ∘ x) hr
          have heq : invHom ∘ (toHom ∘ x) = x := funext fun i ↦ DFunLike.congr_fun hleft (x i)
          rwa [heq] at hinv,
         toHom.map_rel r x⟩ }
/-- `freeObjEquivFreeAlgebra` maps canonical generators `freeVar` to `FreeAlgebra.iot`. -/
@[simp, grind =] theorem freeObjEquivFreeAlgebra_freeVar (V : L.Variety) (X : Type w') (x : X) :
    freeObjEquivFreeAlgebra V X (Quasivariety.freeVar V.toQuasivariety X x) =
      FreeAlgebra.iot (Language.modelsFinEquations.{u, v, max u w'} V.equations) X x := by rfl
/-- `(freeObjEquivFreeAlgebra V X).symm` maps `FreeAlgebra.iot` to `freeVar`. -/
@[simp, grind =] theorem freeObjEquivFreeAlgebra_symm_iot (V : L.Variety) (X : Type w') (x : X) :
    (freeObjEquivFreeAlgebra V X).symm
        (FreeAlgebra.iot (Language.modelsFinEquations.{u, v, max u w'} V.equations) X x) =
      Quasivariety.freeVar V.toQuasivariety X x := by rfl
/-- `freeObjEquivFreeAlgebra` intertwines `freeObjQuotMk` with `FreeAlgebra.quotMk`. -/
@[simp, grind =] theorem freeObjEquivFreeAlgebra_freeObjQuotMk (V : L.Variety) (X : Type w')
    (t : L.Term X) :
    freeObjEquivFreeAlgebra V X (freeObjQuotMk V X t) =
      FreeAlgebra.quotMk (Language.modelsFinEquations.{u, v, max u w'} V.equations) X t :=
  DFunLike.congr_fun (Term.hom_ext fun _ ↦ rfl :
    (freeObjEquivFreeAlgebra V X).toHom.comp (freeObjQuotMk V X) =
      FreeAlgebra.quotMk (Language.modelsFinEquations.{u, v, max u w'} V.equations) X) t
/-- `(freeObjEquivFreeAlgebra V X).symm` intertwines `FreeAlgebra.quotMk` with `freeObjQuotMk`. -/
@[simp, grind =] theorem freeObjEquivFreeAlgebra_symm_quotMk (V : L.Variety) (X : Type w')
    (t : L.Term X) :
    (freeObjEquivFreeAlgebra V X).symm
        (FreeAlgebra.quotMk (Language.modelsFinEquations.{u, v, max u w'} V.equations) X t) =
      freeObjQuotMk V X t :=
  DFunLike.congr_fun (Term.hom_ext fun _ ↦ rfl :
    (freeObjEquivFreeAlgebra V X).symm.toHom.comp
        (FreeAlgebra.quotMk (Language.modelsFinEquations.{u, v, max u w'} V.equations) X) =
      freeObjQuotMk V X) t

variable {V : L.Variety} {X : Type w'} {A : Type w} [L.Structure A]

/-- Evaluation `L`-homomorphism `F_V(X) →[L] A` induced by a valuation `a : X → A`. -/
def evalFree (hA : V.Models A) (a : X → A) : Quasivariety.freeObj V.toQuasivariety X →[L] A :=
  Quasivariety.freeLift (B := Variety.ModelCat.of V A hA) a
/-- Definitional equality for `evalFree`. -/
theorem evalFree_def (hA : V.Models A) (a : X → A) :
    evalFree hA a = Quasivariety.freeLift (B := Variety.ModelCat.of V A hA) a := by rfl
/-- Evaluating `evalFree hA a` on a generator `freeVar` yields `a x`. -/
@[simp, grind =] theorem evalFree_freeVar (hA : V.Models A) (a : X → A) (x : X) :
    evalFree hA a (Quasivariety.freeVar V.toQuasivariety X x) = a x := by rfl
/-- Evaluating `evalFree hA a` on a term class `freeObjQuotMk V X t` realizes `t` at `a`. -/
@[simp, grind =] theorem evalFree_freeObjQuotMk (hA : V.Models A) (a : X → A) (t : L.Term X) :
    evalFree hA a (freeObjQuotMk V X t) = t.realize a := by rfl
/-- Every `L`-homomorphism `F_V(X) →[L] A` is the evaluation map determined on generators. -/
theorem evalFree_comp_freeVar_self (hA : V.Models A)
    (f : Quasivariety.freeObj V.toQuasivariety X →[L] A) :
    evalFree hA (fun x ↦ f (Quasivariety.freeVar V.toQuasivariety X x)) = f :=
  Quasivariety.freeObj_hom_ext fun _ ↦ rfl
/-- Characterization of when an `L`-homomorphism out of `F_V(X)` equals `evalFree hA a`. -/
theorem eq_evalFree_iff (hA : V.Models A)
    {f : Quasivariety.freeObj V.toQuasivariety X →[L] A} {a : X → A} :
    f = evalFree hA a ↔ ∀ x : X, f (Quasivariety.freeVar V.toQuasivariety X x) = a x :=
  ⟨fun h x ↦ by rw [h, evalFree_freeVar],
    fun h ↦ Quasivariety.freeObj_hom_ext fun x ↦ by rw [h, evalFree_freeVar]⟩
/-- The canonical evaluation map `F_V(A) →[L] A` induced by `id : A → A` is surjective. -/
theorem evalFree_id_surjective (hA : V.Models A) : Function.Surjective (evalFree hA id) :=
  fun a ↦ ⟨Quasivariety.freeVar V.toQuasivariety A a, rfl⟩
/-- Every `V`-model `A` over an algebraic language is `L`-isomorphic to a quotient of `F_V(A)`. -/
noncomputable def quotientKerEvalFreeIdEquiv [L.IsAlgebraic] (hA : V.Models A) :
    (Congruence.ker (evalFree hA id)).Quotient ≃[L] A :=
  Congruence.quotientKerEquivOfSurjective (evalFree hA id) (evalFree_id_surjective hA)

end FreeAlgebraAPI

/-! ### Equational Systems on Free Algebras and Evaluation Kernels -/

section FreeSystems

variable {L : Language.{u, v}}

section SatFree

variable {V : L.Variety} {X : Type w'} {A : Type w} [L.Structure A]

/-- Satisfaction of an equation system `T ⊆ F_V(X) × F_V(X)` at a valuation `a : X → A`. -/
def satisfiesFreeSystem (hA : V.Models A)
    (T : Set (Quasivariety.freeObj V.toQuasivariety X × Quasivariety.freeObj V.toQuasivariety X))
    (a : X → A) : Prop :=
  ∀ p ∈ T, evalFree hA a p.1 = evalFree hA a p.2
/-- Definitional equality for `satisfiesFreeSystem`. -/
theorem satisfiesFreeSystem_def (hA : V.Models A)
    (T : Set (Quasivariety.freeObj V.toQuasivariety X × Quasivariety.freeObj V.toQuasivariety X))
    (a : X → A) :
    satisfiesFreeSystem hA T a = ∀ p ∈ T, evalFree hA a p.1 = evalFree hA a p.2 := by rfl
/-- Unfolding characterization of `satisfiesFreeSystem`. -/
@[simp, grind =] theorem satisfiesFreeSystem_iff (hA : V.Models A)
    (T : Set (Quasivariety.freeObj V.toQuasivariety X × Quasivariety.freeObj V.toQuasivariety X))
    (a : X → A) :
    satisfiesFreeSystem hA T a ↔ ∀ p ∈ T, evalFree hA a p.1 = evalFree hA a p.2 := Iff.rfl
/-- A valuation satisfies a free equational system `T` iff `T` lies in the kernel of `evalFree`. -/
theorem satisfiesFreeSystem_iff_subset_ker (hA : V.Models A)
    (T : Set (Quasivariety.freeObj V.toQuasivariety X × Quasivariety.freeObj V.toQuasivariety X))
    (a : X → A) :
    satisfiesFreeSystem hA T a ↔ T ⊆ {p | Congruence.ker (evalFree hA a) p.1 p.2} := Iff.rfl
/-- Satisfaction of the quotient image of a term equation system `T'` in `F_V(X) × F_V(X)` agrees
with ordinary term-realization satisfaction of `T'`. -/
theorem satisfiesFreeSystem_image_freeObjQuotMk_iff (hA : V.Models A)
    (T' : Set (L.Term X × L.Term X)) (a : X → A) :
    satisfiesFreeSystem hA (Prod.map (freeObjQuotMk V X) (freeObjQuotMk V X) '' T') a ↔
      ∀ p ∈ T', p.1.realize a = p.2.realize a := by
  constructor
  · rintro h ⟨t₁, t₂⟩ hp
    simpa only [Prod.map_apply, evalFree_freeObjQuotMk] using h _ ⟨(t₁, t₂), hp, rfl⟩
  · rintro h _ ⟨⟨t₁, t₂⟩, hp, rfl⟩
    simpa only [Prod.map_apply, evalFree_freeObjQuotMk] using h (t₁, t₂) hp
/-- Any two choices of term representatives with the same image in `F_V(X) × F_V(X)` define the
same equational satisfaction predicate on every `V`-model `A`. -/
theorem satisfiesTermSystem_congr_of_image_freeObjQuotMk_eq (hA : V.Models A)
    {T₁' T₂' : Set (L.Term X × L.Term X)}
    (h : Prod.map (freeObjQuotMk V X) (freeObjQuotMk V X) '' T₁' =
      Prod.map (freeObjQuotMk V X) (freeObjQuotMk V X) '' T₂') (a : X → A) :
    (∀ p ∈ T₁', p.1.realize a = p.2.realize a) ↔ ∀ p ∈ T₂', p.1.realize a = p.2.realize a := by
  rw [← satisfiesFreeSystem_image_freeObjQuotMk_iff hA T₁' a,
    ← satisfiesFreeSystem_image_freeObjQuotMk_iff hA T₂' a, h]

end SatFree

/-- Characterization of Zariski zero sets in the `Φ_V(K)`-spectrum of the free algebra `F_V(X)` as
kernels of evaluation homomorphisms into members of `K` satisfying the equation system `T`. -/
theorem image_zariskiZero_freeObj [L.IsAlgebraic] (V : L.Variety)
    {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations) (X : Type w')
    (T : Set (Quasivariety.freeObj V.toQuasivariety X × Quasivariety.freeObj V.toQuasivariety X)) :
    Subtype.val ''
        zariskiZero (phi V K : CoherentCondition.{u, v, max u w'} V)
          (freeObj_models_variety V X) T =
      {θ : L.Congruence (Quasivariety.freeObj V.toQuasivariety X) |
        ∃ (A : Bundled.{w} L.Structure) (hAK : A ∈ K) (a : X → A),
          θ = Congruence.ker
            (evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a) ∧
          satisfiesFreeSystem ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) T a} := by
  change Subtype.val '' zariskiZeroSpec (specOfClass K _) T = _
  ext θ
  simp only [Set.mem_image, Subtype.exists, mem_zariskiZeroSpec_iff, exists_and_right,
    exists_eq_right, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hθspec, hT⟩
    obtain ⟨A, hAK, f, rfl⟩ := mem_specOfClass_iff_exists_ker.mp hθspec
    let hA := (V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)
    let a : X → A := fun x ↦ f (Quasivariety.freeVar V.toQuasivariety X x)
    have hf : evalFree hA a = f := evalFree_comp_freeVar_self hA f
    exact ⟨A, hAK, a, by rw [hf], fun p hp ↦ by rw [hf]; exact hT p hp⟩
  · rintro ⟨A, hAK, a, rfl, hsat⟩
    let hA := (V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)
    exact ⟨mem_specOfClass_iff_exists_ker.mpr ⟨A, hAK, evalFree hA a, rfl⟩, fun p hp ↦ hsat p hp⟩

/-- Along any surjective `L`-homomorphism `π : A₀ →[L] B`, a congruence `θ` on `B` belongs to
`specOfClass K B` iff its pullback `θ.comap π` belongs to `specOfClass K A₀`. -/
theorem comap_mem_specOfClass_iff_of_surjective [L.IsAlgebraic]
    {K : Set (Bundled.{w} L.Structure)} {A₀ : Type w'} {B : Type w''}
    [L.Structure A₀] [L.Structure B] {π : A₀ →[L] B} (hπ : Function.Surjective π)
    (θ : L.Congruence B) :
    θ ∈ specOfClass K B ↔ θ.comap π ∈ specOfClass K A₀ := by
  refine ⟨comap_mem_specOfClass π, fun hcom ↦ ?_⟩
  obtain ⟨C, hCK, ⟨e⟩⟩ := hcom
  have hker : θ.comap π = Congruence.ker (θ.quotMk.comp π) := by ext x y; simp
  let g : (θ.comap π).Quotient →[L] θ.Quotient := (θ.comap π).lift (θ.quotMk.comp π) hker.le
  have hgbij : Function.Bijective g :=
    ⟨(Congruence.injective_lift_iff (c := θ.comap π) hker.le).mpr hker,
      (Congruence.surjective_lift_iff (c := θ.comap π) hker.le).mpr (θ.quotMk_surjective.comp hπ)⟩
  exact ⟨C, hCK, ⟨e.comp (Language.Equiv.ofBijective g hgbij).symm.toEmbedding⟩⟩

/-- Generalization of the kernel characterization to an arbitrary algebra `B`: Zariski zero sets
in `specOfClass K B` consist of kernels of homomorphisms `B →[L] A` (`A ∈ K`) satisfying `S`. -/
theorem image_zariskiZeroSpec_specOfClass [L.IsAlgebraic]
    (K : Set (Bundled.{w} L.Structure)) {B : Type w'} [L.Structure B] (S : Set (B × B)) :
    Subtype.val '' zariskiZeroSpec (specOfClass K B) S =
      {θ : L.Congruence B |
        ∃ A ∈ K, ∃ f : B →[L] A, θ = Congruence.ker f ∧ ∀ p ∈ S, f p.1 = f p.2} := by
  ext θ
  simp only [Set.mem_image, Subtype.exists, mem_zariskiZeroSpec_iff, exists_and_right,
    exists_eq_right, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hθ, hS⟩
    obtain ⟨A, hAK, f, rfl⟩ := mem_specOfClass_iff_exists_ker.mp hθ
    exact ⟨A, hAK, f, rfl, fun p hp ↦ hS p hp⟩
  · rintro ⟨A, hAK, f, rfl, hS⟩
    exact ⟨mem_specOfClass_iff_exists_ker.mpr ⟨A, hAK, f, rfl⟩, fun p hp ↦ hS p hp⟩

end FreeSystems

/-! ### Disjunctive Systems and Generalised Nullstellensatz Part II -/

section DisjunctiveSystems

variable {L : Language.{u, v}}

/-- A nonempty finite disjunction of equations `p₀ ≈ q₀ ∨ … ∨ p_n ≈ q_n` over a carrier `F`. -/
structure DisjEq (F : Type*) where
  /-- One less than the positive number of equational disjuncts. -/
  len : ℕ
  /-- Nonempty finite family of equational clauses `p ≈ q`. -/
  clauses : Fin (len + 1) → F × F

/-- Embed a single equation pair `(p, q)` as a unary disjunction in `DisjEq F`. -/
@[expose] def DisjEq.ofPair {F : Type*} (p : F × F) : DisjEq F := ⟨0, fun _ ↦ p⟩
/-- Definitional equality for `DisjEq.ofPair`. -/
theorem DisjEq.ofPair_def {F : Type*} (p : F × F) : DisjEq.ofPair p = ⟨0, fun _ ↦ p⟩ := by rfl
/-- Length field of `DisjEq.ofPair p`. -/
@[simp, grind =] theorem DisjEq.ofPair_len {F : Type*} (p : F × F) :
    (DisjEq.ofPair p).len = 0 := by rfl
/-- Clause lookup of `DisjEq.ofPair p`. -/
@[simp, grind =] theorem DisjEq.ofPair_clauses {F : Type*} (p : F × F) (k : Fin 1) :
    (DisjEq.ofPair p).clauses k = p := by rfl

section DisjSemantics

variable {V : L.Variety} {X : Type w'}

/-- Satisfaction of a single nonempty finite disjunction `Φ` at a valuation `a : X → A`. -/
def DisjEq.HoldsAt {A : Type w} [L.Structure A] (hA : V.Models A)
    (Φ : DisjEq (Quasivariety.freeObj V.toQuasivariety X)) (a : X → A) : Prop :=
  ∃ k : Fin (Φ.len + 1), evalFree hA a (Φ.clauses k).1 = evalFree hA a (Φ.clauses k).2
/-- Unfolding characterization of `DisjEq.HoldsAt`. -/
@[simp, grind =] theorem DisjEq.holdsAt_iff {A : Type w} [L.Structure A] (hA : V.Models A)
    (Φ : DisjEq (Quasivariety.freeObj V.toQuasivariety X)) (a : X → A) :
    Φ.HoldsAt hA a ↔
      ∃ k : Fin (Φ.len + 1), evalFree hA a (Φ.clauses k).1 = evalFree hA a (Φ.clauses k).2 :=
  Iff.rfl
/-- A unary disjunction `DisjEq.ofPair p` holds at `a` iff `evalFree hA a p.1 = evalFree hA a p.2`.
-/
theorem DisjEq.holdsAt_ofPair_iff {A : Type w} [L.Structure A] (hA : V.Models A)
    (p : Quasivariety.freeObj V.toQuasivariety X × Quasivariety.freeObj V.toQuasivariety X)
    (a : X → A) :
    (DisjEq.ofPair p).HoldsAt hA a ↔ evalFree hA a p.1 = evalFree hA a p.2 :=
  ⟨fun ⟨_, hk⟩ ↦ hk, fun h ↦ ⟨0, h⟩⟩

/-- Satisfaction of a disjunctive system `S : Set (DisjEq (F_V(X)))` at a valuation `a : X → A`. -/
def satisfiesDisjSystem {A : Type w} [L.Structure A] (hA : V.Models A)
    (S : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X))) (a : X → A) : Prop :=
  ∀ Φ ∈ S, Φ.HoldsAt hA a
/-- Unfolding characterization of `satisfiesDisjSystem`. -/
@[grind =] theorem satisfiesDisjSystem_iff {A : Type w} [L.Structure A] (hA : V.Models A)
    (S : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X))) (a : X → A) :
    satisfiesDisjSystem hA S a ↔ ∀ Φ ∈ S, Φ.HoldsAt hA a := Iff.rfl
/-- Satisfaction of a disjunctive system of single equations reduces to `satisfiesFreeSystem`. -/
theorem satisfiesDisjSystem_image_ofPair_iff {A : Type w} [L.Structure A] (hA : V.Models A)
    (T : Set (Quasivariety.freeObj V.toQuasivariety X × Quasivariety.freeObj V.toQuasivariety X))
    (a : X → A) :
    satisfiesDisjSystem hA (DisjEq.ofPair '' T) a ↔ satisfiesFreeSystem hA T a :=
  ⟨fun h p hp ↦ (DisjEq.holdsAt_ofPair_iff hA p a).mp (h _ ⟨p, hp, rfl⟩),
   fun h _ ⟨p, hp, hpEq⟩ ↦ hpEq ▸ (DisjEq.holdsAt_ofPair_iff hA p a).mpr (h p hp)⟩

variable (K : Set (Bundled.{w} L.Structure))
  (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations)

/-- Semantic entailment `K ⊨ (⋀ S₁) → (⋀ S₂)` between two disjunctive systems over `F_V(X)`. -/
def entailsDisj (S₁ S₂ : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X))) : Prop :=
  ∀ (A : Bundled.{w} L.Structure) (hAK : A ∈ K) (a : X → A),
    satisfiesDisjSystem ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) S₁ a →
    satisfiesDisjSystem ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) S₂ a
/-- Unfolding characterization of `entailsDisj`. -/
@[grind =] theorem entailsDisj_iff
    (S₁ S₂ : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X))) :
    entailsDisj K hKV S₁ S₂ ↔
      ∀ (A : Bundled.{w} L.Structure) (hAK : A ∈ K) (a : X → A),
        satisfiesDisjSystem ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) S₁ a →
        satisfiesDisjSystem ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) S₂ a := Iff.rfl

/-- Semantic entailment `K ⊨ T₁ → T₂` between two equational systems over `F_V(X)`. -/
def entailsEq
    (T₁ T₂ : Set (Quasivariety.freeObj V.toQuasivariety X ×
      Quasivariety.freeObj V.toQuasivariety X)) : Prop :=
  ∀ (A : Bundled.{w} L.Structure) (hAK : A ∈ K) (a : X → A),
    satisfiesFreeSystem ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) T₁ a →
    satisfiesFreeSystem ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) T₂ a
/-- Unfolding characterization of `entailsEq`. -/
@[grind =] theorem entailsEq_iff
    (T₁ T₂ : Set (Quasivariety.freeObj V.toQuasivariety X ×
      Quasivariety.freeObj V.toQuasivariety X)) :
    entailsEq K hKV T₁ T₂ ↔
      ∀ (A : Bundled.{w} L.Structure) (hAK : A ∈ K) (a : X → A),
        satisfiesFreeSystem ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) T₁ a →
        satisfiesFreeSystem ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) T₂ a := Iff.rfl

/-- Disjunctive entailment between embedded equation systems agrees with equational entailment. -/
theorem entailsDisj_image_ofPair_iff
    (T₁ T₂ : Set (Quasivariety.freeObj V.toQuasivariety X ×
      Quasivariety.freeObj V.toQuasivariety X)) :
    entailsDisj K hKV (DisjEq.ofPair '' T₁) (DisjEq.ofPair '' T₂) ↔ entailsEq K hKV T₁ T₂ := by
  simp only [entailsDisj_iff, entailsEq_iff, satisfiesDisjSystem_image_ofPair_iff]

/-- Semantic entailment `K ⊨ θ → (⋀ S)` from a congruence `θ` on `F_V(X)` to a disjunctive system
`S`. -/
def entailsCongDisj (θ : L.Congruence (Quasivariety.freeObj V.toQuasivariety X))
    (S : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X))) : Prop :=
  ∀ (A : Bundled.{w} L.Structure) (hAK : A ∈ K) (a : X → A),
    (∀ x y, θ x y →
      evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a x =
      evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a y) →
    satisfiesDisjSystem ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) S a
/-- Unfolding characterization of `entailsCongDisj`. -/
@[grind =] theorem entailsCongDisj_iff
    (θ : L.Congruence (Quasivariety.freeObj V.toQuasivariety X))
    (S : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X))) :
    entailsCongDisj K hKV θ S ↔
      ∀ (A : Bundled.{w} L.Structure) (hAK : A ∈ K) (a : X → A),
        (∀ x y, θ x y →
          evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a x =
          evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a y) →
        satisfiesDisjSystem ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) S a := Iff.rfl

/-- Semantic entailment `K ⊨ θ → T` from a congruence `θ` on `F_V(X)` to an equation system `T`. -/
def entailsCongEq (θ : L.Congruence (Quasivariety.freeObj V.toQuasivariety X))
    (T : Set (Quasivariety.freeObj V.toQuasivariety X × Quasivariety.freeObj V.toQuasivariety X)) :
    Prop :=
  ∀ (A : Bundled.{w} L.Structure) (hAK : A ∈ K) (a : X → A),
    (∀ x y, θ x y →
      evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a x =
      evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a y) →
    satisfiesFreeSystem ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) T a
/-- Unfolding characterization of `entailsCongEq`. -/
@[grind =] theorem entailsCongEq_iff
    (θ : L.Congruence (Quasivariety.freeObj V.toQuasivariety X))
    (T : Set (Quasivariety.freeObj V.toQuasivariety X × Quasivariety.freeObj V.toQuasivariety X)) :
    entailsCongEq K hKV θ T ↔
      ∀ (A : Bundled.{w} L.Structure) (hAK : A ∈ K) (a : X → A),
        (∀ x y, θ x y →
          evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a x =
          evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a y) →
        satisfiesFreeSystem ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) T a := Iff.rfl

/-- Entailment from a congruence to an embedded equation system agrees with `entailsCongEq`. -/
theorem entailsCongDisj_image_ofPair_iff
    (θ : L.Congruence (Quasivariety.freeObj V.toQuasivariety X))
    (T : Set (Quasivariety.freeObj V.toQuasivariety X × Quasivariety.freeObj V.toQuasivariety X)) :
    entailsCongDisj K hKV θ (DisjEq.ofPair '' T) ↔ entailsCongEq K hKV θ T := by
  simp only [entailsCongDisj_iff, entailsCongEq_iff, satisfiesDisjSystem_image_ofPair_iff]

/-- A finite union of principal Zariski closed sets in `specOfClass K (F_V(X))` consists precisely
of those congruences `θ` for which `K` entails the corresponding disjunction from `θ`. -/
theorem iUnion_principalClosedSpec_freeObj {n : ℕ}
    (ε : Fin n →
      Quasivariety.freeObj V.toQuasivariety X × Quasivariety.freeObj V.toQuasivariety X) :
    (⋃ k : Fin n,
        principalClosedSpec (specOfClass K (Quasivariety.freeObj V.toQuasivariety X))
          (ε k).1 (ε k).2) =
      {θ : specOfClass K (Quasivariety.freeObj V.toQuasivariety X) |
        ∀ (A : Bundled.{w} L.Structure) (hAK : A ∈ K) (a : X → A),
          (∀ x y, θ.1 x y →
            evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a x =
            evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a y) →
          ∃ k : Fin n,
            evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a (ε k).1 =
            evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a (ε k).2} := by
  ext θ
  simp only [Set.mem_iUnion, mem_principalClosedSpec_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨k, hk⟩ _ _ _ hθ ↦ ⟨k, hθ _ _ hk⟩, fun h ↦ ?_⟩
  obtain ⟨A, hAK, ⟨e⟩⟩ := θ.2
  let hA := (V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)
  let f : Quasivariety.freeObj V.toQuasivariety X →[L] A := e.toHom.comp θ.1.quotMk
  let a : X → A := fun x ↦ f (Quasivariety.freeVar V.toQuasivariety X x)
  have hf : evalFree hA a = f := evalFree_comp_freeVar_self hA f
  have hθa : ∀ x y, θ.1 x y → evalFree hA a x = evalFree hA a y := fun x y hxy ↦ by
    rw [hf]; change e (θ.1.quotMk x) = e (θ.1.quotMk y); rw [Congruence.quotMk_eq_iff.mpr hxy]
  obtain ⟨k, hk⟩ := h A hAK a hθa
  rw [hf] at hk
  exact ⟨k, Congruence.quotMk_eq_iff.mp (e.injective hk)⟩

/-- Arbitrary intersections of finite unions of principal Zariski closed sets in
`specOfClass K (F_V(X))` are cut out by semantic entailment in `K`. -/
theorem iInter_iUnion_principalClosedSpec_freeObj {I : Sort*} {n : I → ℕ}
    (ε : ∀ i, Fin (n i) →
      Quasivariety.freeObj V.toQuasivariety X × Quasivariety.freeObj V.toQuasivariety X) :
    (⋂ i, ⋃ k : Fin (n i),
        principalClosedSpec (specOfClass K (Quasivariety.freeObj V.toQuasivariety X))
          (ε i k).1 (ε i k).2) =
      {θ : specOfClass K (Quasivariety.freeObj V.toQuasivariety X) |
        ∀ (A : Bundled.{w} L.Structure) (hAK : A ∈ K) (a : X → A),
          (∀ x y, θ.1 x y →
            evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a x =
            evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a y) →
          ∀ i, ∃ k : Fin (n i),
            evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a (ε i k).1 =
            evalFree ((V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)) a (ε i k).2} := by
  ext θ
  simp only [Set.mem_iInter, iUnion_principalClosedSpec_freeObj K hKV, Set.mem_ofPred_eq]
  exact ⟨fun h A hAK a hθ i ↦ h i A hAK a hθ, fun h i A hAK a hθ ↦ h A hAK a hθ i⟩

/-- The zero locus `V_φ(S)` of a disjunctive system `S` in `specOfClass K (F_V(X))`. -/
def disjZero (S : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X))) :
    Set (specOfClass K (Quasivariety.freeObj V.toQuasivariety X)) :=
  {θ | entailsCongDisj K hKV θ.1 S}
/-- Definitional equality for `disjZero`. -/
theorem disjZero_def (S : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X))) :
    disjZero K hKV S = {θ | entailsCongDisj K hKV θ.1 S} := by rfl
/-- Membership characterization for `disjZero`. -/
@[simp, grind =] theorem mem_disjZero_iff
    {S : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X))}
    {θ : specOfClass K (Quasivariety.freeObj V.toQuasivariety X)} :
    θ ∈ disjZero K hKV S ↔ entailsCongDisj K hKV θ.1 S := Iff.rfl

/-- `disjZero K hKV S` is the intersection over `Φ ∈ S` of the finite unions of principal closed
sets corresponding to the clauses of `Φ`. -/
theorem disjZero_eq_biInter_iUnion
    (S : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X))) :
    disjZero K hKV S =
      ⋂ Φ ∈ S, ⋃ k : Fin (Φ.len + 1),
        principalClosedSpec (specOfClass K (Quasivariety.freeObj V.toQuasivariety X))
          (Φ.clauses k).1 (Φ.clauses k).2 := by
  have h := iInter_iUnion_principalClosedSpec_freeObj K hKV (I := S)
    (n := fun Φ ↦ Φ.1.len + 1) (fun Φ k ↦ Φ.1.clauses k)
  ext θ
  have hθ := Set.ext_iff.mp h θ
  simp only [Set.mem_iInter, Subtype.forall, Set.mem_ofPred_eq] at hθ
  rw [mem_disjZero_iff, entailsCongDisj_iff, Set.mem_iInter₂, hθ]
  simp only [satisfiesDisjSystem_iff, DisjEq.holdsAt_iff]

/-- Every disjunctive zero set `disjZero K hKV S` is closed in `zariskiTopologySpec`. -/
theorem isClosed_zariskiTopologySpec_disjZero
    (S : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X))) :
    @_root_.IsClosed _
      (zariskiTopologySpec (specOfClass K (Quasivariety.freeObj V.toQuasivariety X)))
      (disjZero K hKV S) := by
  let _ : TopologicalSpace (specOfClass K (Quasivariety.freeObj V.toQuasivariety X)) :=
    zariskiTopologySpec (specOfClass K (Quasivariety.freeObj V.toQuasivariety X))
  rw [disjZero_eq_biInter_iUnion]
  exact isClosed_biInter fun _ _ ↦ isClosed_iUnion_of_finite fun _ ↦
    isClosed_zariskiTopologySpec_zariskiZeroSpec _ _

/-- Inclusion of disjunctive zero sets in `specOfClass K (F_V(X))` is equivalent to semantic
entailment between the disjunctive systems in `K`. -/
theorem disjZero_subset_iff_entailsDisj [L.IsAlgebraic]
    (S₁ S₂ : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X))) :
    disjZero K hKV S₁ ⊆ disjZero K hKV S₂ ↔ entailsDisj K hKV S₁ S₂ := by
  constructor
  · intro hsub A hAK a h1
    let hA := (V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)
    let θ : specOfClass K (Quasivariety.freeObj V.toQuasivariety X) :=
      ⟨Congruence.ker (evalFree hA a), ⟨A, hAK, ⟨Congruence.kerLiftEmbedding (evalFree hA a)⟩⟩⟩
    have hθ1 : θ ∈ disjZero K hKV S₁ := by
      rw [disjZero_eq_biInter_iUnion]
      refine Set.mem_iInter₂.mpr fun Φ hΦ ↦ ?_
      obtain ⟨k, hk⟩ := h1 Φ hΦ
      exact Set.mem_iUnion.mpr ⟨k, mem_principalClosedSpec_iff.mpr hk⟩
    exact (mem_disjZero_iff K hKV).mp (hsub hθ1) A hAK a fun _ _ hxy ↦ hxy
  · intro hent θ hθ1 A hAK a hθa
    exact hent A hAK a ((mem_disjZero_iff K hKV).mp hθ1 A hAK a hθa)

end DisjSemantics

private theorem zariskiClosureSpec_isClosed_empty_iff_top_notMem {A : Type w'} [L.Structure A]
    (S : Set (L.Congruence A)) :
    (zariskiClosureSpec S).IsClosed ∅ ↔ (⊤ : L.Congruence A) ∉ S := by
  rw [zariskiClosureSpec_isClosed_iff]
  refine ⟨fun ⟨T, hT⟩ htop ↦
      Set.notMem_empty (⟨⊤, htop⟩ : S) (hT.symm ▸ fun _ _ ↦ trivial),
    fun htop ↦ ⟨Set.univ, ?_⟩⟩
  ext θ
  simp only [Set.mem_empty_iff_false, mem_zariskiZeroSpec_iff, Set.mem_univ, forall_const,
    false_iff]
  intro hall
  exact htop ((Congruence.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall (x, y)⟩ : θ.1 = ⊤) ▸ θ.2)

section NullstellensatzII

variable [L.IsAlgebraic] (V : L.Variety) {K : Set (Bundled.{w} L.Structure)}
  (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations) (X : Type w')

/-- Equation-system specialization for `zariskiZero (phi V K) (freeObj_models_variety V X) T`. -/
theorem zariskiZero_freeObj_eq_entailsCongEq
    (T : Set (Quasivariety.freeObj V.toQuasivariety X × Quasivariety.freeObj V.toQuasivariety X)) :
    zariskiZero (phi V K : CoherentCondition.{u, v, max u w'} V) (freeObj_models_variety V X) T =
      {θ : (phi V K : CoherentCondition.{u, v, max u w'} V).spec
          (Quasivariety.freeObj V.toQuasivariety X) (freeObj_models_variety V X) |
        entailsCongEq K hKV θ.1 T} := by
  change zariskiZeroSpec (specOfClass K _) T = _
  rw [zariskiZeroSpec_eq_iInter_principal]
  have h := iInter_iUnion_principalClosedSpec_freeObj K hKV (I := T) (n := fun _ ↦ 1)
    (fun p _ ↦ p.1)
  ext θ
  have hθ := Set.ext_iff.mp h θ
  simp only [Set.mem_iInter, Set.mem_iUnion, Unique.exists_iff, Set.mem_ofPred_eq,
    Subtype.forall] at hθ
  rw [Set.mem_iInter, Subtype.forall, hθ]
  change _ ↔ entailsCongEq K hKV θ.1 T
  simp only [entailsCongEq_iff, satisfiesFreeSystem_iff]

/-- On embedded single equations, `disjZero` coincides with `zariskiZero (phi V K)`. -/
theorem disjZero_image_ofPair
    (T : Set (Quasivariety.freeObj V.toQuasivariety X × Quasivariety.freeObj V.toQuasivariety X)) :
    disjZero K hKV (DisjEq.ofPair '' T) =
      zariskiZero (phi V K : CoherentCondition.{u, v, max u w'} V)
        (freeObj_models_variety V X) T := by
  rw [zariskiZero_freeObj_eq_entailsCongEq V hKV X T]
  ext θ
  exact entailsCongDisj_image_ofPair_iff K hKV θ.1 T

/-- A nonempty subset of the `Φ_V(K)`-spectrum of `F_V(X)` is Zariski topologically closed iff it
is the zero set `disjZero K hKV S` of some disjunctive system `S`. -/
theorem isClosed_zariskiTopology_iff_exists_disjZero
    {Y : Set ((phi V K : CoherentCondition.{u, v, max u w'} V).spec
      (Quasivariety.freeObj V.toQuasivariety X) (freeObj_models_variety V X))}
    (hYne : Y.Nonempty) :
    @_root_.IsClosed _
      (zariskiTopology (phi V K : CoherentCondition.{u, v, max u w'} V)
        (freeObj_models_variety V X)) Y ↔
      ∃ S : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X)), Y = disjZero K hKV S := by
  classical
  let F := Quasivariety.freeObj V.toQuasivariety X
  constructor
  · intro hY
    change @_root_.IsClosed _ (zariskiTopologySpec (specOfClass K F)) Y at hY
    rw [zariskiTopologySpec_eq_generateFrom_principal] at hY
    change @_root_.IsClosed _ (TopologicalSpace.generateFrom (compl '' _)) Y at hY
    obtain ⟨ℱ, hℱ, hYeq⟩ := (isClosed_generateFrom_compl_iff _).mp hY
    have hGne : ∀ G ∈ ℱ, G.Nonempty := by
      intro G hG; by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty; subst hempty
      obtain ⟨θ, hθ⟩ := hYne; rw [hYeq] at hθ
      obtain ⟨_, hmem, _⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter₂.mp hθ ∅ hG)
      exact Finset.notMem_empty _ hmem
    let pairOf : ∀ (G : ℱ) (A : G.1), F × F := fun G A ↦
      let hm : ∃ a₀ a₁ : F, A.1 = principalClosedSpec (specOfClass K F) a₀ a₁ := hℱ G.1 G.2 A.1 A.2
      (hm.choose, hm.choose_spec.choose)
    have hpair : ∀ (G : ℱ) (A : G.1),
        A.1 = principalClosedSpec (specOfClass K F) (pairOf G A).1 (pairOf G A).2 := fun G A ↦
      (hℱ G.1 G.2 A.1 A.2).choose_spec.choose_spec
    let disjOf : ℱ → DisjEq F := fun G ↦
      let e : Fin ((G.1.card - 1) + 1) ≃ G.1 :=
        (finCongr (Nat.sub_add_cancel (Finset.Nonempty.card_pos (hGne G.1 G.2)))).trans
          G.1.equivFin.symm
      ⟨G.1.card - 1, fun k ↦ pairOf G (e k)⟩
    refine ⟨Set.range disjOf, ?_⟩
    rw [disjZero_eq_biInter_iUnion, Set.biInter_range, hYeq]
    ext θ
    constructor
    · intro hθ
      refine Set.mem_iInter.mpr fun ⟨G, hG⟩ ↦ ?_
      obtain ⟨A, hAG, hθA⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter₂.mp hθ G hG)
      let e : Fin ((G.card - 1) + 1) ≃ G :=
        (finCongr (Nat.sub_add_cancel (Finset.Nonempty.card_pos (hGne G hG)))).trans
          G.equivFin.symm
      refine Set.mem_iUnion.mpr ⟨e.symm ⟨A, hAG⟩, ?_⟩
      change θ ∈ principalClosedSpec (specOfClass K F)
        (pairOf ⟨G, hG⟩ (e (e.symm ⟨A, hAG⟩))).1 (pairOf ⟨G, hG⟩ (e (e.symm ⟨A, hAG⟩))).2
      rw [e.apply_symm_apply, ← hpair ⟨G, hG⟩ ⟨A, hAG⟩]; exact hθA
    · intro hθ
      refine Set.mem_iInter₂.mpr fun G hG ↦ ?_
      obtain ⟨k, hθk⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hθ ⟨G, hG⟩)
      let e : Fin ((G.card - 1) + 1) ≃ G :=
        (finCongr (Nat.sub_add_cancel (Finset.Nonempty.card_pos (hGne G hG)))).trans
          G.equivFin.symm
      exact Set.mem_iUnion₂.mpr ⟨(e k).1, (e k).2, by rw [hpair ⟨G, hG⟩ (e k)]; exact hθk⟩
  · rintro ⟨S, rfl⟩
    exact isClosed_zariskiTopologySpec_disjZero K hKV S

/-- Equational radical inclusion in the free algebra `F_V(X)` is equivalent to semantic entailment
in `K`. -/
theorem subset_radSet_freeObj_iff_entailsEq
    (T₁ T₂ : Set (Quasivariety.freeObj V.toQuasivariety X ×
      Quasivariety.freeObj V.toQuasivariety X)) :
    T₁ ⊆ {p | radSet (phi V K : CoherentCondition.{u, v, max u w'} V)
        (freeObj_models_variety V X) T₂ p.1 p.2} ↔
      entailsEq K hKV T₂ T₁ := by
  let F := Quasivariety.freeObj V.toQuasivariety X
  change (∀ p ∈ T₁, radSetSpec (specOfClass K F) T₂ p.1 p.2) ↔ entailsEq K hKV T₂ T₁
  rw [← psiSpec_zariskiZeroSpec (specOfClass K F) T₂,
    subset_psiSpec_iff (specOfClass K F) T₁ (zariskiZeroSpec (specOfClass K F) T₂)]
  have h1 := disjZero_image_ofPair V hKV X T₁
  have h2 := disjZero_image_ofPair V hKV X T₂
  change zariskiZero (phi V K : CoherentCondition.{u, v, max u w'} V)
      (freeObj_models_variety V X) T₂ ⊆
    zariskiZero (phi V K : CoherentCondition.{u, v, max u w'} V)
      (freeObj_models_variety V X) T₁ ↔ _
  rw [← h2, ← h1]
  exact (disjZero_subset_iff_entailsDisj K hKV _ _).trans (entailsDisj_image_ofPair_iff K hKV T₂ T₁)

/-- Pointwise characterization of the `Φ_V(K)`-radical of an equation system `T` on `F_V(X)` via
semantic entailment of single equations in `K`. -/
theorem radSet_freeObj_iff_entailsEq_singleton
    (T : Set (Quasivariety.freeObj V.toQuasivariety X × Quasivariety.freeObj V.toQuasivariety X))
    (p q : Quasivariety.freeObj V.toQuasivariety X) :
    radSet (phi V K : CoherentCondition.{u, v, max u w'} V) (freeObj_models_variety V X) T p q ↔
      entailsEq K hKV T {(p, q)} := by
  simpa using subset_radSet_freeObj_iff_entailsEq V hKV X {(p, q)} T

/-- Generalised Nullstellensatz Part II for `φ = Φ_V(K)` on the free algebra `F_V(X)`:
characterizes nonempty Zariski topologically closed sets via disjunctive systems, disjunctive
zero-set inclusion via semantic entailment, equational zero sets via congruence entailment, and
radical inclusion via equational entailment. -/
theorem generalisedNullstellensatz_part_two :
    let F := Quasivariety.freeObj V.toQuasivariety X
    let φ : CoherentCondition.{u, v, max u w'} V := phi V K
    let hF := freeObj_models_variety V X
    (∀ Y : Set (φ.spec F hF), Y.Nonempty →
      (@_root_.IsClosed _ (zariskiTopology φ hF) Y ↔ ∃ S : Set (DisjEq F), Y = disjZero K hKV S)) ∧
    (∀ S₁ S₂ : Set (DisjEq F), disjZero K hKV S₁ ⊆ disjZero K hKV S₂ ↔ entailsDisj K hKV S₁ S₂) ∧
    (∀ T₁ : Set (F × F), zariskiZero φ hF T₁ = {θ : φ.spec F hF | entailsCongEq K hKV θ.1 T₁}) ∧
    (∀ T₁ T₂ : Set (F × F), T₁ ⊆ {p | radSet φ hF T₂ p.1 p.2} ↔ entailsEq K hKV T₂ T₁) :=
  ⟨fun _ hYne ↦ isClosed_zariskiTopology_iff_exists_disjZero V hKV X hYne,
    fun S₁ S₂ ↦ disjZero_subset_iff_entailsDisj K hKV S₁ S₂,
    fun T₁ ↦ zariskiZero_freeObj_eq_entailsCongEq V hKV X T₁,
    fun T₁ T₂ ↦ subset_radSet_freeObj_iff_entailsEq V hKV X T₁ T₂⟩

/-- The empty subset of `Spec^φ F_V(X)` is cut out by some disjunctive system iff `∅` is Zariski
closed. -/
theorem exists_disjZero_eq_empty_iff_isClosed_empty :
    (∃ S : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X)), disjZero K hKV S = ∅) ↔
      (zariskiClosure (phi V K : CoherentCondition.{u, v, max u w'} V)
        (freeObj_models_variety V X)).IsClosed ∅ := by
  let F := Quasivariety.freeObj V.toQuasivariety X
  change (∃ S : Set (DisjEq F), disjZero K hKV S = ∅) ↔
    (zariskiClosureSpec (specOfClass K F)).IsClosed ∅
  rw [zariskiClosureSpec_isClosed_empty_iff_top_notMem]
  constructor
  · rintro ⟨S, hS⟩ htop
    have hmem : (⟨⊤, htop⟩ : specOfClass K F) ∈ disjZero K hKV S := by
      rw [disjZero_eq_biInter_iUnion]
      exact Set.mem_iInter₂.mpr fun Φ _ ↦
        Set.mem_iUnion.mpr ⟨(0 : Fin (Φ.len + 1)), mem_principalClosedSpec_iff.mpr trivial⟩
    exact Set.notMem_empty _ (hS ▸ hmem)
  · intro htop
    refine ⟨DisjEq.ofPair '' (Set.univ : Set (F × F)), ?_⟩
    rw [disjZero_image_ofPair V hKV X]
    change zariskiZeroSpec (specOfClass K F) Set.univ = ∅
    ext θ
    simp only [mem_zariskiZeroSpec_iff, Set.mem_univ, forall_const, Set.mem_empty_iff_false,
      iff_false]
    intro hall
    exact htop ((Congruence.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall (x, y)⟩ : θ.1 = ⊤) ▸ θ.2)

/-- Whenever `F_V(X)` is nonempty, `∅` is Zariski closed in `Spec^φ F_V(X)` iff `PUnit ∉ IS(K)`. -/
theorem zariskiClosure_isClosed_empty_iff_punit_notMem_classS
    [Nonempty (Quasivariety.freeObj V.toQuasivariety X)] :
    (zariskiClosure (phi V K : CoherentCondition.{u, v, max u w'} V)
      (freeObj_models_variety V X)).IsClosed ∅ ↔
      Bundled.of (c := L.Structure) PUnit.{w + 1} ∉ Language.classS K := by
  let F := Quasivariety.freeObj V.toQuasivariety X
  change (zariskiClosureSpec (specOfClass K F)).IsClosed ∅ ↔ _
  rw [zariskiClosureSpec_isClosed_empty_iff_top_notMem]
  refine not_congr ?_
  rw [mem_specOfClass_iff, Language.mem_classS_iff]
  let eTop : (⊤ : L.Congruence F).Quotient ≃[L] PUnit.{w + 1} := Language.topQuotientEquivPUnit F
  exact ⟨fun ⟨A, hAK, ⟨e⟩⟩ ↦ ⟨A, hAK, ⟨e.comp eTop.symm.toEmbedding⟩⟩,
    fun ⟨A, hAK, ⟨e⟩⟩ ↦ ⟨A, hAK, ⟨e.comp eTop.toEmbedding⟩⟩⟩

/-- Corollary for a nonempty generator type `X`: `∅` is Zariski closed in `Spec^φ F_V(X)` iff
`PUnit ∉ IS(K)`. -/
theorem zariskiClosure_isClosed_empty_iff_punit_notMem_classS_of_nonempty [Nonempty X] :
    (zariskiClosure (phi V K : CoherentCondition.{u, v, max u w'} V)
      (freeObj_models_variety V X)).IsClosed ∅ ↔
      Bundled.of (c := L.Structure) PUnit.{w + 1} ∉ Language.classS K := by
  have _ : Nonempty (Quasivariety.freeObj V.toQuasivariety X) :=
    ⟨Quasivariety.freeVar V.toQuasivariety X (Classical.arbitrary X)⟩
  exact zariskiClosure_isClosed_empty_iff_punit_notMem_classS V X

/-- Combined empty-set characterization for nonempty `F_V(X)`: `∅` is a disjunctive zero set iff
`PUnit ∉ IS(K)`. -/
theorem exists_disjZero_eq_empty_iff_punit_notMem_classS
    [Nonempty (Quasivariety.freeObj V.toQuasivariety X)] :
    (∃ S : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X)), disjZero K hKV S = ∅) ↔
      Bundled.of (c := L.Structure) PUnit.{w + 1} ∉ Language.classS K :=
  (exists_disjZero_eq_empty_iff_isClosed_empty V hKV X).trans
    (zariskiClosure_isClosed_empty_iff_punit_notMem_classS V X)

end NullstellensatzII

end DisjunctiveSystems

/-! ### Connections with Standard Universal Algebraic Geometry -/

section StandardUAG

/-- The variety of all `L`-structures, defined by the empty set of equations. -/
def univVariety (L : Language.{u, v}) : L.Variety := ⟨∅⟩
/-- Definitional equality for `univVariety`. -/
theorem univVariety_def (L : Language.{u, v}) : univVariety L = ⟨∅⟩ := by rfl
/-- The defining equation set of `univVariety L` is empty. -/
@[simp] theorem univVariety_equations (L : Language.{u, v}) : (univVariety L).equations = ∅ := by
  rfl
/-- Every `L`-structure is a model of `univVariety L`. -/
theorem univVariety_models {L : Language.{u, v}} (B : Type w) [L.Structure B] :
    (univVariety L).Models B :=
  fun _ h ↦ False.elim h

/-- The algebraic set `V_A(T) ⊆ A^X` cut out by a set of term equations `T` over `X`. -/
def algSet {L : Language.{u, v}} (A : Type w) [L.Structure A] {X : Type w'}
    (T : Set (L.Term X × L.Term X)) : Set (X → A) :=
  {a | ∀ p ∈ T, p.1.realize a = p.2.realize a}
/-- Definitional equality for `algSet`. -/
theorem algSet_def {L : Language.{u, v}} (A : Type w) [L.Structure A] {X : Type w'}
    (T : Set (L.Term X × L.Term X)) :
    algSet A T = {a | ∀ p ∈ T, p.1.realize a = p.2.realize a} := by rfl
/-- Membership characterization for `algSet A T`. -/
@[simp, grind =] theorem mem_algSet_iff {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {X : Type w'} {T : Set (L.Term X × L.Term X)} {a : X → A} :
    a ∈ algSet A T ↔ ∀ p ∈ T, p.1.realize a = p.2.realize a := Iff.rfl

/-- Indexed intersections of algebraic sets are algebraic sets. -/
theorem iInter_algSet {L : Language.{u, v}} {ι : Sort*} (A : Type w) [L.Structure A] {X : Type w'}
    (T : ι → Set (L.Term X × L.Term X)) :
    (⋂ i, algSet A (T i)) = algSet A (⋃ i, T i) := by
  ext a
  simp only [Set.mem_iInter, mem_algSet_iff, Set.mem_iUnion, forall_exists_index]
  exact ⟨fun h p i hp ↦ h i p hp, fun h i p hp ↦ h p i hp⟩

/-- Arbitrary intersections of algebraic sets remain algebraic sets. -/
theorem sInter_range_algSet (L : Language.{u, v}) (A : Type w) [L.Structure A] (X : Type w')
    {ℱ : Set (Set (X → A))} (hℱ : ℱ ⊆ Set.range (algSet (L := L) A (X := X))) :
    ⋂₀ ℱ ∈ Set.range (algSet (L := L) A (X := X)) := by
  choose T hT using fun F : ℱ ↦ hℱ F.2
  refine ⟨⋃ F : ℱ, T F, ?_⟩
  rw [← iInter_algSet, Set.sInter_eq_biInter, Set.biInter_eq_iInter]
  exact Set.iInter_congr fun F ↦ hT F

/-- The radical set of equations `Rad(Y)` holding on every point of `Y ⊆ A^X`. -/
def radEq {L : Language.{u, v}} (A : Type w) [L.Structure A] {X : Type w'} (Y : Set (X → A)) :
    Set (L.Term X × L.Term X) :=
  {p | ∀ a ∈ Y, p.1.realize a = p.2.realize a}
/-- Definitional equality for `radEq`. -/
theorem radEq_def {L : Language.{u, v}} (A : Type w) [L.Structure A] {X : Type w'}
    (Y : Set (X → A)) :
    radEq (L := L) A Y = {p | ∀ a ∈ Y, p.1.realize a = p.2.realize a} := by rfl
/-- Membership characterization for `radEq A Y`. -/
@[simp, grind =] theorem mem_radEq_iff {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {X : Type w'} {Y : Set (X → A)} {p : L.Term X × L.Term X} :
    p ∈ radEq A Y ↔ ∀ a ∈ Y, p.1.realize a = p.2.realize a := Iff.rfl

/-- The radical congruence `θ_{Rad(Y)}` on `L.Term X` corresponding to `Y ⊆ A^X`. -/
def radEqCong {L : Language.{u, v}} (A : Type w) [L.Structure A] {X : Type w'} (Y : Set (X → A)) :
    L.Congruence (L.Term X) :=
  ⨅ a ∈ Y, Congruence.ker (Term.evalHom a)
/-- Definitional equality for `radEqCong`. -/
theorem radEqCong_def {L : Language.{u, v}} (A : Type w) [L.Structure A] {X : Type w'}
    (Y : Set (X → A)) :
    radEqCong (L := L) A Y = ⨅ a ∈ Y, Congruence.ker (Term.evalHom a) := by rfl
/-- Relation characterization of `radEqCong A Y`. -/
@[simp, grind =] theorem radEqCong_rel {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {X : Type w'} (Y : Set (X → A)) (t₁ t₂ : L.Term X) :
    radEqCong A Y t₁ t₂ ↔ ∀ a ∈ Y, t₁.realize a = t₂.realize a := by
  simp only [radEqCong_def, Congruence.iInf_rel, Congruence.ker_rel, Term.evalHom_apply]
/-- Two terms are related by `radEqCong A Y` iff their pair belongs to `radEq A Y`. -/
theorem radEqCong_rel_iff_mem_radEq {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {X : Type w'} (Y : Set (X → A)) (t₁ t₂ : L.Term X) :
    radEqCong A Y t₁ t₂ ↔ (t₁, t₂) ∈ radEq A Y := by simp
/-- `radEqCong A Y` coincides with the congruence on `L.Term X` generated by `radEq A Y`. -/
theorem radEqCong_eq_conGenSet_radEq {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {X : Type w'} (Y : Set (X → A)) :
    radEqCong (L := L) A Y = Congruence.conGenSet (radEq A Y) :=
  le_antisymm
    (fun t₁ t₂ ht ↦ Congruence.le_conGenSet_of_mem ((radEqCong_rel_iff_mem_radEq A Y t₁ t₂).mp ht))
    (Congruence.conGenSet_le_iff.mpr fun p hp ↦ (radEqCong_rel_iff_mem_radEq A Y p.1 p.2).mpr hp)

/-- The affine closure operator `𝔸^X(A)` on `Set (X → A)` whose closed sets are `algSet A T`. -/
def affineClosureOp (L : Language.{u, v}) (A : Type w) [L.Structure A] (X : Type w') :
    ClosureOperator (Set (X → A)) :=
  ofInterClosed (Set.range (algSet (L := L) A (X := X))) fun _ hℱ ↦ sInter_range_algSet L A X hℱ
/-- Definitional equality for `affineClosureOp`. -/
theorem affineClosureOp_def (L : Language.{u, v}) (A : Type w) [L.Structure A] (X : Type w') :
    affineClosureOp L A X =
      ofInterClosed (Set.range (algSet (L := L) A (X := X))) fun _ hℱ ↦
        sInter_range_algSet L A X hℱ := by rfl
/-- A subset of `X → A` is closed for `affineClosureOp L A X` iff it is an algebraic set. -/
@[simp, grind =] theorem affineClosureOp_isClosed_iff (L : Language.{u, v}) (A : Type w)
    [L.Structure A] (X : Type w') {Y : Set (X → A)} :
    (affineClosureOp L A X).IsClosed Y ↔ ∃ T : Set (L.Term X × L.Term X), Y = algSet A T := by
  change Y ∈ Set.range (algSet (L := L) A (X := X)) ↔ _
  exact ⟨fun ⟨T, hT⟩ ↦ ⟨T, hT.symm⟩, fun ⟨T, hT⟩ ↦ ⟨T, hT.symm⟩⟩

section AffineToSpec

variable (L : Language.{u, v}) [L.IsAlgebraic] (A : Type w) [L.Structure A] (X : Type w')

/-- Canonical map `α : (X → A) → Spec^{{A}} (L.Term X)` sending `a` to `ker (Term.evalHom a)`. -/
def affineToSpec (a : X → A) :
    specOfClass ({Bundled.of (c := L.Structure) A} : Set (Bundled.{w} L.Structure)) (L.Term X) :=
  ⟨Congruence.ker (Term.evalHom a),
    ⟨Bundled.of (c := L.Structure) A, Set.mem_singleton _,
      ⟨Congruence.kerLiftEmbedding (Term.evalHom a)⟩⟩⟩
/-- Definitional equality for `affineToSpec`. -/
theorem affineToSpec_def (a : X → A) :
    affineToSpec L A X a =
      ⟨Congruence.ker (Term.evalHom a),
        ⟨Bundled.of (c := L.Structure) A, Set.mem_singleton _,
          ⟨Congruence.kerLiftEmbedding (Term.evalHom a)⟩⟩⟩ := by rfl
/-- Underlying congruence of `affineToSpec L A X a`. -/
@[simp, grind =] theorem coe_affineToSpec (a : X → A) :
    (affineToSpec L A X a : L.Congruence (L.Term X)) = Congruence.ker (Term.evalHom a) := by rfl

/-- The kernel map `affineToSpec L A X` is surjective onto `Spec^{{A}} (L.Term X)`. -/
theorem affineToSpec_surjective : Function.Surjective (affineToSpec L A X) := by
  intro θ
  obtain ⟨B, hB, f, hf⟩ := mem_specOfClass_iff_exists_ker.mp θ.2
  rw [Set.mem_singleton_iff] at hB; subst hB
  refine ⟨(f : L.Term X → A) ∘ Term.var, Subtype.ext ?_⟩
  rw [coe_affineToSpec, Term.evalHom_comp_var_self f, hf]

/-- Preimage of a Zariski zero set under `affineToSpec L A X` equals the algebraic set `algSet`. -/
theorem affineToSpec_preimage_zariskiZeroSpec (T : Set (L.Term X × L.Term X)) :
    affineToSpec L A X ⁻¹'
        zariskiZeroSpec (specOfClass {Bundled.of (c := L.Structure) A} (L.Term X)) T =
      algSet A T := by ext a; simp

/-- Direct image of an algebraic set under `affineToSpec L A X` equals the Zariski zero set. -/
theorem affineToSpec_image_algSet (T : Set (L.Term X × L.Term X)) :
    affineToSpec L A X '' algSet A T =
      zariskiZeroSpec (specOfClass {Bundled.of (c := L.Structure) A} (L.Term X)) T := by
  rw [← affineToSpec_preimage_zariskiZeroSpec L A X T,
    (affineToSpec_surjective L A X).image_preimage]

/-- The map `affineToSpec L A X` is a quasi-isomorphism from the affine closure system
`affineClosureOp L A X` to the Zariski closure system on `Spec^{{A}} (L.Term X)`. -/
theorem isQuasiIsomorphism_affineToSpec :
    IsQuasiIsomorphism (affineClosureOp L A X)
      (zariskiClosureSpec (specOfClass {Bundled.of (c := L.Structure) A} (L.Term X)))
      (affineToSpec L A X) := by
  have hm : IsClosureMorphism (affineClosureOp L A X)
      (zariskiClosureSpec (specOfClass {Bundled.of (c := L.Structure) A} (L.Term X)))
      (affineToSpec L A X) := by
    intro Z hZ
    obtain ⟨T, rfl⟩ := (zariskiClosureSpec_isClosed_iff _).mp hZ
    rw [affineToSpec_preimage_zariskiZeroSpec, affineClosureOp_isClosed_iff]; exact ⟨T, rfl⟩
  refine ⟨hm, ?_, ?_, ?_⟩
  · intro Y hY
    obtain ⟨T, rfl⟩ := (affineClosureOp_isClosed_iff L A X).mp hY
    rw [affineToSpec_image_algSet, zariskiClosureSpec_isClosed_iff]; exact ⟨T, rfl⟩
  · intro Z₁ Z₂ heq
    have hpre : affineToSpec L A X ⁻¹' (Z₁ : Set _) = affineToSpec L A X ⁻¹' (Z₂ : Set _) :=
      congrArg Subtype.val heq
    apply Subtype.ext
    calc
      (Z₁ : Set _) = affineToSpec L A X '' (affineToSpec L A X ⁻¹' (Z₁ : Set _)) :=
        ((affineToSpec_surjective L A X).image_preimage _).symm
      _ = affineToSpec L A X '' (affineToSpec L A X ⁻¹' (Z₂ : Set _)) := by rw [hpre]
      _ = (Z₂ : Set _) := (affineToSpec_surjective L A X).image_preimage _
  · intro Y
    obtain ⟨T, hYT⟩ := (affineClosureOp_isClosed_iff L A X).mp Y.2
    refine ⟨⟨zariskiZeroSpec (specOfClass {Bundled.of (c := L.Structure) A} (L.Term X)) T,
      (zariskiClosureSpec_isClosed_iff _).mpr ⟨T, rfl⟩⟩, Subtype.ext ?_⟩
    change affineToSpec L A X ⁻¹' zariskiZeroSpec _ T = (Y : Set (X → A))
    rw [affineToSpec_preimage_zariskiZeroSpec, ← hYT]

/-- The affine closure operator `affineClosureOp L A X` is topological iff the Zariski closure
operator on `Spec^{{A}} (L.Term X)` is topological. -/
theorem isTopological_affineClosureOp_iff_zariskiClosureSpec :
    IsTopological (affineClosureOp L A X) ↔
      IsTopological
        (zariskiClosureSpec (specOfClass {Bundled.of (c := L.Structure) A} (L.Term X))) :=
  (isQuasiIsomorphism_affineToSpec L A X).isTopological_iff

end AffineToSpec

/-- For every subset `Y ⊆ A^X`, the radical congruence `radEqCong A Y` equals `psiSpec` of the
direct image of `Y` under `affineToSpec L A X`. -/
theorem radEqCong_eq_psiSpec_image_affineToSpec (L : Language.{u, v}) [L.IsAlgebraic] (A : Type w)
    [L.Structure A] {X : Type w'} (Y : Set (X → A)) :
    radEqCong A Y =
      psiSpec (specOfClass {Bundled.of (c := L.Structure) A} (L.Term X))
        (affineToSpec L A X '' Y) := by ext t₁ t₂; simp

end StandardUAG

end Papers.arxiv_2510_23647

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

public import Papers.arxiv_2503_17191.DistributiveLaws

/-!
# Mixed Distributive Laws of Monadic and Directed Containers

Formalization of directed containers (Definition 3.15, `mainmatter/monadic-cont.tex:195`) and
Section 6 (`mainmatter/mixed-distr-laws.tex`) of Chris Purdy and Stefania Damato,
*"Distributive Laws of Monadic Containers"* (`arXiv:2503.17191v2`), characterizing
monadic-directed and directed-monadic container distributive laws, proving uniqueness of the
writer-reader mixed law, and establishing the 2×2 correspondence table between writer/reader
distributive laws and matching pairs of monoid actions versus functional monoid actions.

## Main declarations

- `Papers.arxiv_2503_17191.DirectedContainer`,
  `Papers.arxiv_2503_17191.DirectedContainer.toComonad`: Ahman–Chapman–Uustalu directed
  containers `(S ◁ P, o, ↓, ⊕)` (Definition 3.15, `mainmatter/monadic-cont.tex:195`) and their
  comonad interpretation on `Type u`.
- `Papers.arxiv_2503_17191.writerDirectedContainer`,
  `Papers.arxiv_2503_17191.readerDirectedContainer`,
  `Papers.arxiv_2503_17191.directedContainerReaderEquivMonoid`: writer and reader directed
  containers and the bijection with monoids.
- `Papers.arxiv_2503_17191.MonadicDirectedDistributiveLaw`: distributive laws of a monadic
  container over a directed container (Definition 6.1,
  `mainmatter/mixed-distr-laws.tex:5`).
- `Papers.arxiv_2503_17191.writerReaderMixedLaw`,
  `Papers.arxiv_2503_17191.unique_writerReaderMixedLaw`: unique monadic-directed distributive
  law of the reader monadic container over the writer directed container.
- `Papers.arxiv_2503_17191.FunctionalMonoidAction`,
  `Papers.arxiv_2503_17191.functionalMonoidActionEquivMonadicDirectedDistrLaw`: functional monoid
  actions `(A → B) → A → A` and their bijection with monadic-directed distributive laws of
  `writerMonadicContainer B` over `readerDirectedContainer A`.
- `Papers.arxiv_2503_17191.DirectedMonadicDistributiveLaw`,
  `Papers.arxiv_2503_17191.matchedPairEquivDirectedMonadicDistrLaw`: directed-monadic container
  distributive laws (Definition 6.2, `mainmatter/mixed-distr-laws.tex:39`) and
  their bijection with matching pairs of monoid actions for `writerMonadicContainer B` and
  `readerDirectedContainer A`.

## Source correspondence

- `mainmatter/monadic-cont.tex:195`: `DirectedContainer`,
  `DirectedContainer.toComonad`.
- `mainmatter/mixed-distr-laws.tex`:
  - Monadic-directed distributive law (Definition 6.1,
    `mainmatter/mixed-distr-laws.tex:5`): `MonadicDirectedDistributiveLaw`.
  - Directed-monadic distributive law (Definition 6.2,
    `mainmatter/mixed-distr-laws.tex:39`): `DirectedMonadicDistributiveLaw`.
  - Writer-reader mixed distributive law & uniqueness (Example 6.3 & Lemma 6.4,
    `mainmatter/mixed-distr-laws.tex:72,80`):
    `writerReaderMixedLaw`, `unique_writerReaderMixedLaw`.
  - Functional monoid actions (`mainmatter/mixed-distr-laws.tex:89–98`):
    `FunctionalMonoidAction`, `functionalMonoidActionEquivMonadicDirectedDistrLaw`.
  - Directed-monadic matching pairs (`mainmatter/mixed-distr-laws.tex:100–113`):
    `matchedPairEquivDirectedMonadicDistrLaw`.
-/

public section

namespace Papers.arxiv_2503_17191

open CategoryTheory

universe u uA uB uA₁ uB₁ uA₂ uB₂

/-! ### 1. Directed containers and their comonad interpretation -/

/-- A directed container `(C, o, subshape, compPos)` on `C = S ◁ P` (Ahman, Chapman, and
Uustalu; Definition `dcont` in `mainmatter/monadic-cont.tex:195`), presenting comonads on
container functors. -/
structure DirectedContainer (C : PFunctor.{uA, uB}) where
  /-- Root position `o : ∀ {s : S}, P s`. -/
  o : ∀ {s : C.A}, C.B s
  /-- Subshape map `s ↓ p : S` at position `p : P s`. -/
  subshape : ∀ (s : C.A), C.B s → C.A
  /-- Position composition `p ⊕ p' : P s` for `p : P s` and `p' : P (s ↓ p)`. -/
  compPos : ∀ {s : C.A} (p : C.B s), C.B (subshape s p) → C.B s
  /-- Root subshape law `s ↓ o = s`. -/
  subshape_o (s : C.A) : subshape s o = s
  /-- Left unit law on positions: `o ⊕ p ≍ p` over `subshape_o s`. -/
  compPos_o_left {s : C.A} (p : C.B (subshape s o)) : compPos o p ≍ p
  /-- Right unit law on positions: `p ⊕ o = p`. -/
  compPos_o_right {s : C.A} (p : C.B s) : compPos p o = p
  /-- Subshape associativity law: `s ↓ (p ⊕ p') = (s ↓ p) ↓ p'`. -/
  subshape_compPos {s : C.A} (p : C.B s) (p' : C.B (subshape s p)) :
    subshape s (compPos p p') = subshape (subshape s p) p'
  /-- Position associativity law: `p ⊕ (p' ⊕ p'') = (p ⊕ p') ⊕ p''`. -/
  compPos_assoc {s : C.A} (p : C.B s) (p' : C.B (subshape s p))
      (p'' : C.B (subshape (subshape s p) p')) :
    compPos p (compPos p' p'') = compPos (compPos p p') ((subshape_compPos p p').symm ▸ p'')

namespace DirectedContainer

/-- Extensionality for directed containers on the same underlying container `C`. -/
@[ext (iff := false)]
lemma ext {C : PFunctor.{uA, uB}} {D₁ D₂ : DirectedContainer C}
    (ho : ∀ s, @D₁.o s = @D₂.o s)
    (hsub : ∀ s p, D₁.subshape s p = D₂.subshape s p)
    (hcomp : ∀ s (p : C.B s) (p' : C.B (D₁.subshape s p)),
      D₁.compPos p p' = D₂.compPos p (hsub s p ▸ p')) :
    D₁ = D₂ := by
  cases D₁ with
  | mk o₁ sub₁ comp₁ so₁ cl₁ cr₁ sc₁ ca₁ =>
  cases D₂ with
  | mk o₂ sub₂ comp₂ so₂ cl₂ cr₂ sc₂ ca₂ =>
  dsimp at ho hsub hcomp
  have ho_eq : @o₁ = @o₂ := funext fun s ↦ ho s
  subst ho_eq
  have hsub_eq : sub₁ = sub₂ := funext fun s ↦ funext fun p ↦ hsub s p
  subst hsub_eq
  have hcomp_eq : @comp₁ = @comp₂ := by
    funext s p p'
    exact hcomp s p p'
  subst hcomp_eq
  rfl

/-- The comonad on `Type u` associated to a directed container `(C, D)`. -/
@[expose]
def toComonad {C : PFunctor.{u, u}} (D : DirectedContainer C) :
    CategoryTheory.Comonad (Type u) where
  toFunctor := containerFunctor C
  ε :=
    { app _ := ↾fun x ↦ x.2 D.o
      naturality _ _ _ := rfl }
  δ :=
    { app _ := ↾fun x ↦ .mk x.1 (fun p ↦ .mk (D.subshape x.1 p) (fun p' ↦ x.2 (D.compPos p p')))
      naturality _ _ _ := rfl }
  left_counit X := by
    ext ⟨s, g⟩
    change PFunctor.Obj.mk (D.subshape s D.o) (fun p' ↦ g (D.compPos D.o p')) =
      (PFunctor.Obj.mk s g : C.Obj X)
    refine MonadicContainer.mk_eq_of_heq (D.subshape_o s) ?_
    intro p₁ p₂ hp
    exact congrArg g (eq_of_heq ((D.compPos_o_left p₁).trans hp))
  right_counit X := by
    ext ⟨s, g⟩
    change PFunctor.Obj.mk s (fun p ↦ g (D.compPos p D.o)) = (PFunctor.Obj.mk s g : C.Obj X)
    congr 1
    funext p
    exact congrArg g (D.compPos_o_right p)
  coassoc X := by
    ext ⟨s, g⟩
    change PFunctor.Obj.mk s (fun p ↦ PFunctor.Obj.mk (D.subshape s p)
        (fun p' ↦ PFunctor.Obj.mk (D.subshape (D.subshape s p) p')
          (fun p'' ↦ g (D.compPos p (D.compPos p' p''))))) =
      (PFunctor.Obj.mk s (fun p ↦ PFunctor.Obj.mk (D.subshape s p)
        (fun p' ↦ PFunctor.Obj.mk (D.subshape s (D.compPos p p'))
          (fun p'' ↦ g (D.compPos (D.compPos p p') p'')))) : C.Obj (C.Obj (C.Obj X)))
    refine congrArg (PFunctor.Obj.mk s) (funext fun p ↦
      congrArg (PFunctor.Obj.mk (D.subshape s p)) (funext fun p' ↦ ?_))
    refine MonadicContainer.mk_eq_of_heq (D.subshape_compPos p p').symm ?_
    intro p''₁ p''₂ hp''
    have hp''₂ : p''₂ = (D.subshape_compPos p p').symm ▸ p''₁ :=
      eq_of_heq (hp''.symm.trans (MonadicContainer.eqRec_heq _ p''₁).symm)
    subst hp''₂
    exact congrArg g (D.compPos_assoc p p' p''₁)

end DirectedContainer

/-- The writer directed container on `A ◁ (λ_. ⊤)` for any type `A`
(`mainmatter/mixed-distr-laws.tex:73`). -/
@[expose]
def writerDirectedContainer (A : Type u) : DirectedContainer (constPUnitContainer A) where
  o := .unit
  subshape a _ := a
  compPos _ _ := .unit
  subshape_o _ := rfl
  compPos_o_left _ := HEq.rfl
  compPos_o_right _ := rfl
  subshape_compPos _ _ := rfl
  compPos_assoc _ _ _ := rfl

/-- The reader directed container on `⊤ ◁ (λ_. A)` induced by a monoid `(A, *, 1)`
(`mainmatter/mixed-distr-laws.tex:89`). -/
@[expose]
def readerDirectedContainer (A : Type u) [Monoid A] : DirectedContainer (readerContainer A) where
  o := 1
  subshape _ _ := .unit
  compPos a₁ a₂ := a₁ * a₂
  subshape_o _ := rfl
  compPos_o_left a := heq_of_eq (one_mul a)
  compPos_o_right a := mul_one a
  subshape_compPos _ _ := rfl
  compPos_assoc a₁ a₂ a₃ := (mul_assoc a₁ a₂ a₃).symm

/-- Bijection between directed containers on `⊤ ◁ (λ_. A)` and `Monoid A` structures. -/
@[expose]
def directedContainerReaderEquivMonoid (A : Type u) :
    DirectedContainer (readerContainer A) ≃ Monoid A where
  toFun D :=
    { mul a₁ a₂ := D.compPos a₁ a₂
      mul_assoc a₁ a₂ a₃ := (D.compPos_assoc (s := .unit) a₁ a₂ a₃).symm
      one := D.o
      one_mul a := eq_of_heq (D.compPos_o_left (s := .unit) a)
      mul_one a := D.compPos_o_right a
      npow_zero _ := rfl
      npow_succ _ _ := rfl }
  invFun inst := @readerDirectedContainer A inst
  left_inv D := by
    cases D
    exact DirectedContainer.ext (fun | .unit => rfl) (fun | .unit, _ => Subsingleton.elim _ _)
      (fun | .unit, _, _ => rfl)
  right_inv _ := Monoid.ext rfl

@[simp]
lemma directedContainerReaderEquivMonoid_apply (A : Type u)
    (D : DirectedContainer (readerContainer A)) :
    directedContainerReaderEquivMonoid A D =
      { mul a₁ a₂ := D.compPos a₁ a₂
        mul_assoc a₁ a₂ a₃ := (D.compPos_assoc (s := .unit) a₁ a₂ a₃).symm
        one := D.o
        one_mul a := eq_of_heq (D.compPos_o_left (s := .unit) a)
        mul_one a := D.compPos_o_right a
        npow_zero _ := rfl
        npow_succ _ _ := rfl } :=
  rfl

@[simp]
lemma directedContainerReaderEquivMonoid_symm_apply (A : Type u) (inst : Monoid A) :
    (directedContainerReaderEquivMonoid A).symm inst = @readerDirectedContainer A inst :=
  rfl

/-! ### 2. Monadic-directed distributive laws -/

/-- A monadic-directed container distributive law of a monadic container `(C_T, M_T)` over a
directed container `(C_S, D_S)` (Definition `mc-cont-distr-law` in
`mainmatter/mixed-distr-laws.tex:5–6`). -/
structure MonadicDirectedDistributiveLaw {C_T : PFunctor.{uA₁, uB₁}} {C_S : PFunctor.{uA₂, uB₂}}
    (M_T : MonadicContainer C_T) (D_S : DirectedContainer C_S) where
  /-- Outer shape map `u₁ : ∀ s : S, (P s → T) → T`. -/
  u₁ : ∀ s : C_S.A, (C_S.B s → C_T.A) → C_T.A
  /-- Inner shape map `u₂ : ∀ (s : S) (f : P s → T), Q (u₁ s f) → S`. -/
  u₂ : ∀ (s : C_S.A) (f : C_S.B s → C_T.A), C_T.B (u₁ s f) → C_S.A
  /-- First position map `v₁ : ∀ {s f} (q : Q (u₁ s f)), P (u₂ s f q) → P s`. -/
  v₁ : ∀ {s : C_S.A} {f : C_S.B s → C_T.A} (q : C_T.B (u₁ s f)), C_S.B (u₂ s f q) → C_S.B s
  /-- Second position map `v₂ : ∀ {s f} (q : Q (u₁ s f)) (p : P (u₂ s f q)), Q (f (v₁ q p))`. -/
  v₂ : ∀ {s : C_S.A} {f : C_S.B s → C_T.A} (q : C_T.B (u₁ s f)) (p : C_S.B (u₂ s f q)),
    C_T.B (f (v₁ q p))
  /-- Root shape law `unit-oS-s`: `u₁ s f = f o`. -/
  unit_oS_s (s : C_S.A) (f : C_S.B s → C_T.A) : u₁ s f = f D_S.o
  /-- Root first position law `unit-oS-p₁`. -/
  unit_oS_p₁ {s : C_S.A} {f : C_S.B s → C_T.A} (q : C_T.B (u₁ s f)) :
    v₁ q D_S.o = D_S.o
  /-- Root second position law `unit-oS-p₂`. -/
  unit_oS_p₂ {s : C_S.A} {f : C_S.B s → C_T.A} (q : C_T.B (u₁ s f)) :
    v₂ q D_S.o ≍ q
  /-- Subshape law `mul-S-s₃`. -/
  mul_S_s₃ (s : C_S.A) (f : C_S.B s → C_T.A) (q : C_T.B (u₁ s f))
      (p : C_S.B (u₂ s f q)) :
    D_S.subshape (u₂ s f q) p =
      u₂ (D_S.subshape s (v₁ q p)) (fun p' ↦ f (D_S.compPos (v₁ q p) p'))
        (((unit_oS_s (D_S.subshape s (v₁ q p))
            (fun p' ↦ f (D_S.compPos (v₁ q p) p'))).trans
          (congrArg f (D_S.compPos_o_right (v₁ q p)))).symm ▸ v₂ q p)
  /-- Position composition law `mul-S-p₁`. -/
  mul_S_p₁ {s : C_S.A} {f : C_S.B s → C_T.A} (q : C_T.B (u₁ s f))
      (p : C_S.B (u₂ s f q)) (p' : C_S.B (D_S.subshape (u₂ s f q) p)) :
    v₁ q (D_S.compPos p p') =
      D_S.compPos (v₁ q p)
        (v₁ (((unit_oS_s (D_S.subshape s (v₁ q p))
            (fun p' ↦ f (D_S.compPos (v₁ q p) p'))).trans
          (congrArg f (D_S.compPos_o_right (v₁ q p)))).symm ▸ v₂ q p)
          (mul_S_s₃ s f q p ▸ p'))
  /-- Position composition law `mul-S-p₂`. -/
  mul_S_p₂ {s : C_S.A} {f : C_S.B s → C_T.A} (q : C_T.B (u₁ s f))
      (p : C_S.B (u₂ s f q)) (p' : C_S.B (D_S.subshape (u₂ s f q) p)) :
    v₂ q (D_S.compPos p p') ≍
      v₂ (((unit_oS_s (D_S.subshape s (v₁ q p))
            (fun p' ↦ f (D_S.compPos (v₁ q p) p'))).trans
          (congrArg f (D_S.compPos_o_right (v₁ q p)))).symm ▸ v₂ q p)
        (mul_S_s₃ s f q p ▸ p')
  /-- Monadic unit shape law `unit-ιT-s₂`. -/
  unit_ιT_s₂ (s : C_S.A) (q : C_T.B (u₁ s (fun _ ↦ M_T.ι))) :
    u₂ s (fun _ ↦ M_T.ι) q = s
  /-- Monadic unit position law `unit-ιT-p₁`. -/
  unit_ιT_p₁ {s : C_S.A} (q : C_T.B (u₁ s (fun _ ↦ M_T.ι))) (p : C_S.B (u₂ s (fun _ ↦ M_T.ι) q)) :
    v₁ q p ≍ p
  /-- Monadic unit position law `unit-ιT-p₂`. -/
  unit_ιT_p₂ {s : C_S.A} (q : C_T.B (u₁ s (fun _ ↦ M_T.ι))) (p : C_S.B (u₂ s (fun _ ↦ M_T.ι) q)) :
    v₂ q p ≍ q
  /-- Monadic multiplication shape law `mul-T-s₂`. -/
  mul_T_s₂ (s : C_S.A) (f : C_S.B s → C_T.A) (g : (Σ p : C_S.B s, C_T.B (f p)) → C_T.A)
      (q : C_T.B (u₁ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)))) :
    u₂ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)) q =
      u₂ (u₂ s f ((unit_oS_s s f).symm ▸ (M_T.pr (unit_oS_s s _ ▸ q)).1))
        (fun p ↦ g ⟨v₁ ((unit_oS_s s f).symm ▸ (M_T.pr (unit_oS_s s _ ▸ q)).1) p,
          v₂ ((unit_oS_s s f).symm ▸ (M_T.pr (unit_oS_s s _ ▸ q)).1) p⟩)
        (by
          let q₁ : C_T.B (u₁ s f) := (unit_oS_s s f).symm ▸ (M_T.pr (unit_oS_s s _ ▸ q)).1
          have hq1 : v₁ q₁ D_S.o = D_S.o := unit_oS_p₁ q₁
          have hq2 : v₂ q₁ D_S.o ≍ (M_T.pr (unit_oS_s s _ ▸ q)).1 :=
            (unit_oS_p₂ q₁).trans (MonadicContainer.eqRec_heq (unit_oS_s s f).symm _)
          have hpair :
              (⟨v₁ q₁ D_S.o, v₂ q₁ D_S.o⟩ : Σ p : C_S.B s, C_T.B (f p)) =
                ⟨D_S.o, (M_T.pr (unit_oS_s s _ ▸ q)).1⟩ :=
            Sigma.ext hq1 hq2
          exact ((unit_oS_s (u₂ s f q₁)
              (fun p ↦ g ⟨v₁ q₁ p, v₂ q₁ p⟩)).trans (congrArg g hpair)).symm ▸
            (M_T.pr (unit_oS_s s _ ▸ q)).2)
  /-- Monadic multiplication position law `mul-T-p₁`. -/
  mul_T_p₁ {s : C_S.A} {f : C_S.B s → C_T.A} (g : (Σ p : C_S.B s, C_T.B (f p)) → C_T.A)
      (q : C_T.B (u₁ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩))))
      (p : C_S.B (u₂ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)) q)) :
    v₁ ((unit_oS_s s f).symm ▸ (M_T.pr (unit_oS_s s _ ▸ q)).1)
        (v₁ (f := fun p ↦ g ⟨v₁ ((unit_oS_s s f).symm ▸ (M_T.pr (unit_oS_s s _ ▸ q)).1) p,
          v₂ ((unit_oS_s s f).symm ▸ (M_T.pr (unit_oS_s s _ ▸ q)).1) p⟩) (by
          let q₁ : C_T.B (u₁ s f) := (unit_oS_s s f).symm ▸ (M_T.pr (unit_oS_s s _ ▸ q)).1
          have hq1 : v₁ q₁ D_S.o = D_S.o := unit_oS_p₁ q₁
          have hq2 : v₂ q₁ D_S.o ≍ (M_T.pr (unit_oS_s s _ ▸ q)).1 :=
            (unit_oS_p₂ q₁).trans (MonadicContainer.eqRec_heq (unit_oS_s s f).symm _)
          have hpair :
              (⟨v₁ q₁ D_S.o, v₂ q₁ D_S.o⟩ : Σ p : C_S.B s, C_T.B (f p)) =
                ⟨D_S.o, (M_T.pr (unit_oS_s s _ ▸ q)).1⟩ :=
            Sigma.ext hq1 hq2
          exact ((unit_oS_s (u₂ s f q₁)
              (fun p ↦ g ⟨v₁ q₁ p, v₂ q₁ p⟩)).trans (congrArg g hpair)).symm ▸
            (M_T.pr (unit_oS_s s _ ▸ q)).2)
          (mul_T_s₂ s f g q ▸ p)) =
      v₁ q p
  /-- Monadic multiplication position law `mul-T-p₂₁`. -/
  mul_T_p₂₁ {s : C_S.A} {f : C_S.B s → C_T.A} (g : (Σ p : C_S.B s, C_T.B (f p)) → C_T.A)
      (q : C_T.B (u₁ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩))))
      (p : C_S.B (u₂ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)) q)) :
    v₂ ((unit_oS_s s f).symm ▸ (M_T.pr (unit_oS_s s _ ▸ q)).1)
        (v₁ (f := fun p ↦ g ⟨v₁ ((unit_oS_s s f).symm ▸ (M_T.pr (unit_oS_s s _ ▸ q)).1) p,
          v₂ ((unit_oS_s s f).symm ▸ (M_T.pr (unit_oS_s s _ ▸ q)).1) p⟩) (by
          let q₁ : C_T.B (u₁ s f) := (unit_oS_s s f).symm ▸ (M_T.pr (unit_oS_s s _ ▸ q)).1
          have hq1 : v₁ q₁ D_S.o = D_S.o := unit_oS_p₁ q₁
          have hq2 : v₂ q₁ D_S.o ≍ (M_T.pr (unit_oS_s s _ ▸ q)).1 :=
            (unit_oS_p₂ q₁).trans (MonadicContainer.eqRec_heq (unit_oS_s s f).symm _)
          have hpair :
              (⟨v₁ q₁ D_S.o, v₂ q₁ D_S.o⟩ : Σ p : C_S.B s, C_T.B (f p)) =
                ⟨D_S.o, (M_T.pr (unit_oS_s s _ ▸ q)).1⟩ :=
            Sigma.ext hq1 hq2
          exact ((unit_oS_s (u₂ s f q₁)
              (fun p ↦ g ⟨v₁ q₁ p, v₂ q₁ p⟩)).trans (congrArg g hpair)).symm ▸
            (M_T.pr (unit_oS_s s _ ▸ q)).2)
          (mul_T_s₂ s f g q ▸ p)) ≍
      (M_T.pr (v₂ q p)).1
  /-- Monadic multiplication position law `mul-T-p₂₂`. -/
  mul_T_p₂₂ {s : C_S.A} {f : C_S.B s → C_T.A} (g : (Σ p : C_S.B s, C_T.B (f p)) → C_T.A)
      (q : C_T.B (u₁ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩))))
      (p : C_S.B (u₂ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)) q)) :
    v₂ (f := fun p ↦ g ⟨v₁ ((unit_oS_s s f).symm ▸ (M_T.pr (unit_oS_s s _ ▸ q)).1) p,
        v₂ ((unit_oS_s s f).symm ▸ (M_T.pr (unit_oS_s s _ ▸ q)).1) p⟩) (by
        let q₁ : C_T.B (u₁ s f) := (unit_oS_s s f).symm ▸ (M_T.pr (unit_oS_s s _ ▸ q)).1
        have hq1 : v₁ q₁ D_S.o = D_S.o := unit_oS_p₁ q₁
        have hq2 : v₂ q₁ D_S.o ≍ (M_T.pr (unit_oS_s s _ ▸ q)).1 :=
          (unit_oS_p₂ q₁).trans (MonadicContainer.eqRec_heq (unit_oS_s s f).symm _)
        have hpair :
            (⟨v₁ q₁ D_S.o, v₂ q₁ D_S.o⟩ : Σ p : C_S.B s, C_T.B (f p)) =
              ⟨D_S.o, (M_T.pr (unit_oS_s s _ ▸ q)).1⟩ :=
          Sigma.ext hq1 hq2
        exact ((unit_oS_s (u₂ s f q₁)
            (fun p ↦ g ⟨v₁ q₁ p, v₂ q₁ p⟩)).trans (congrArg g hpair)).symm ▸
          (M_T.pr (unit_oS_s s _ ▸ q)).2)
        (mul_T_s₂ s f g q ▸ p) ≍
      (M_T.pr (v₂ q p)).2

namespace MonadicDirectedDistributiveLaw

/-- Extensionality for monadic-directed container distributive laws. -/
lemma ext {C_T : PFunctor.{uA₁, uB₁}} {C_S : PFunctor.{uA₂, uB₂}}
    {M_T : MonadicContainer C_T} {D_S : DirectedContainer C_S}
    {d₁ d₂ : MonadicDirectedDistributiveLaw M_T D_S}
    (hu₁ : ∀ s f, d₁.u₁ s f = d₂.u₁ s f)
    (hu₂ : ∀ s f (q : C_T.B (d₁.u₁ s f)), d₁.u₂ s f q = d₂.u₂ s f (hu₁ s f ▸ q))
    (hv₁ : ∀ s f (q : C_T.B (d₁.u₁ s f)) (p : C_S.B (d₁.u₂ s f q)),
      d₁.v₁ q p = d₂.v₁ (hu₁ s f ▸ q) (hu₂ s f q ▸ p))
    (hv₂ : ∀ s f (q : C_T.B (d₁.u₁ s f)) (p : C_S.B (d₁.u₂ s f q)),
      d₁.v₂ q p ≍ d₂.v₂ (f := f) (hu₁ s f ▸ q) (hu₂ s f q ▸ p)) :
    d₁ = d₂ := by
  cases d₁ with
  | mk u1₁ u2₁ v1₁ v2₁ a1 b1 c1 d1' e1 f1 g1 h1 i1 j1 k1 l1 m1 =>
  cases d₂ with
  | mk u1₂ u2₂ v1₂ v2₂ a2 b2 c2 d2' e2 f2 g2 h2 i2 j2 k2 l2 m2 =>
  dsimp at hu₁ hu₂ hv₁ hv₂
  have hu₁_eq : u1₁ = u1₂ := funext fun s ↦ funext fun f ↦ hu₁ s f
  subst hu₁_eq
  have hu₂_eq : u2₁ = u2₂ := funext fun s ↦ funext fun f ↦ funext fun q ↦ hu₂ s f q
  subst hu₂_eq
  dsimp at hv₁ hv₂
  have hv₁_eq : @v1₁ = @v1₂ := by
    funext s f q p
    exact hv₁ s f q p
  subst hv₁_eq
  have hv₂_eq : @v2₁ = @v2₂ := by
    funext s f q p
    exact eq_of_heq (hv₂ s f q p)
  subst hv₂_eq
  rfl

end MonadicDirectedDistributiveLaw

/-- Canonical monadic-directed distributive law of the reader monadic container `⊤ ◁ (λ_. B)`
over the writer directed container `A ◁ (λ_. ⊤)` (`writer-reader-mixed-law`,
`mainmatter/mixed-distr-laws.tex:72`). -/
@[expose]
def writerReaderMixedLaw (A B : Type u) :
    MonadicDirectedDistributiveLaw (readerMonadicContainer B) (writerDirectedContainer A) where
  u₁ _ _ := .unit
  u₂ a _ _ := a
  v₁ _ _ := .unit
  v₂ b _ := b
  unit_oS_s _ _ := rfl
  unit_oS_p₁ _ := rfl
  unit_oS_p₂ _ := HEq.rfl
  mul_S_s₃ _ _ _ _ := rfl
  mul_S_p₁ _ _ _ := rfl
  mul_S_p₂ _ _ _ := HEq.rfl
  unit_ιT_s₂ _ _ := rfl
  unit_ιT_p₁ _ _ := HEq.rfl
  unit_ιT_p₂ _ _ := HEq.rfl
  mul_T_s₂ _ _ _ _ := rfl
  mul_T_p₁ _ _ _ := rfl
  mul_T_p₂₁ _ _ _ := HEq.rfl
  mul_T_p₂₂ _ _ _ := HEq.rfl

/-- Uniqueness of the monadic-directed distributive law of `⊤ ◁ (λ_. B)` over `A ◁ (λ_. ⊤)`
(`writer-reader-mixed-law-unique`, `mainmatter/mixed-distr-laws.tex:80`). -/
theorem unique_writerReaderMixedLaw (A B : Type u)
    (d : MonadicDirectedDistributiveLaw (readerMonadicContainer B) (writerDirectedContainer A)) :
    d = writerReaderMixedLaw A B := by
  have hu₁ : ∀ (a : A) (f : PUnit.{u + 1} → PUnit.{u + 1}), d.u₁ a f = .unit := fun _ _ ↦ rfl
  have hu₂ : ∀ (a : A) (f : PUnit.{u + 1} → PUnit.{u + 1}) (b : B), d.u₂ a f b = a := by
    intro a f b
    have hf : f = fun _ ↦ .unit := funext fun _ ↦ rfl
    subst hf
    exact d.unit_ιT_s₂ a b
  refine MonadicDirectedDistributiveLaw.ext hu₁ hu₂ ?_ ?_
  · intro _ _ _ _
    rfl
  · intro a f b p
    have hf : f = fun _ ↦ .unit := funext fun _ ↦ rfl
    have hq : b ≍ (hu₁ a f ▸ b) := (MonadicContainer.eqRec_heq (hu₁ a f) b).symm
    have hstep : d.v₂ b p ≍ b := by
      subst hf
      exact d.unit_ιT_p₂ b p
    exact hstep.trans hq

/-! ### 3. Functional monoid actions -/

/-- A functional monoid action `α : (A → B) → A → A` of the function monoid `A → B` on a monoid
`A` (Section 6, `mainmatter/mixed-distr-laws.tex:89–98`). -/
@[ext]
structure FunctionalMonoidAction (A B : Type u) [Monoid A] [Monoid B] where
  /-- Action map `α : (A → B) → A → A`. -/
  α : (A → B) → A → A
  /-- Unit preservation in `A`: `α f 1 = 1`. -/
  α_one (f : A → B) : α f 1 = 1
  /-- Twisted multiplicativity in `A`: `α f (a * a') = α f a * α (fun x ↦ f (α f a * x)) a'`. -/
  α_mul (f : A → B) (a a' : A) :
    α f (a * a') = α f a * α (fun x ↦ f (α f a * x)) a'
  /-- Action identity on constant `1`: `α (fun _ ↦ 1) a = a`. -/
  α_act_one (a : A) : α (fun _ ↦ 1) a = a
  /-- Action composition law: `α (fun x ↦ f x * g x) a = α f (α (fun x ↦ g (α f x)) a)`. -/
  α_act_mul (f g : A → B) (a : A) :
    α (fun x ↦ f x * g x) a = α f (α (fun x ↦ g (α f x)) a)

/-- Bijection between functional monoid actions `(A → B) → A → A` and monadic-directed
distributive laws of `writerMonadicContainer B` over `readerDirectedContainer A`
(Section 6, `mainmatter/mixed-distr-laws.tex:89–98`). -/
@[expose]
def functionalMonoidActionEquivMonadicDirectedDistrLaw (A B : Type u) [Monoid A] [Monoid B] :
    FunctionalMonoidAction A B ≃
      MonadicDirectedDistributiveLaw (writerMonadicContainer B) (readerDirectedContainer A) where
  toFun act :=
    { u₁ _ f := f 1
      u₂ _ _ _ := .unit
      v₁ {s f} _ a := act.α f a
      v₂ _ _ := .unit
      unit_oS_s _ _ := rfl
      unit_oS_p₁ {s f} _ := act.α_one f
      unit_oS_p₂ _ := HEq.rfl
      mul_S_s₃ _ _ _ _ := rfl
      mul_S_p₁ {s f} _ a a' := act.α_mul f a a'
      mul_S_p₂ _ _ _ := HEq.rfl
      unit_ιT_s₂ | .unit, _ => rfl
      unit_ιT_p₁ _ a := heq_of_eq (act.α_act_one a)
      unit_ιT_p₂ _ _ := HEq.rfl
      mul_T_s₂ | .unit, _, _, _ => rfl
      mul_T_p₁ {s f} g _ a := (act.α_act_mul f (fun x ↦ g ⟨x, .unit⟩) a).symm
      mul_T_p₂₁ _ _ _ := HEq.rfl
      mul_T_p₂₂ _ _ _ := HEq.rfl }
  invFun d :=
    { α f a := d.v₁ (s := .unit) (f := f) .unit a
      α_one f := d.unit_oS_p₁ (s := .unit) (f := f) .unit
      α_mul f a a' := d.mul_S_p₁ (s := .unit) (f := f) .unit a a'
      α_act_one a := eq_of_heq (d.unit_ιT_p₁ (s := .unit) .unit a)
      α_act_mul f g a :=
        (d.mul_T_p₁ (s := .unit) (f := f) (fun p ↦ g p.1) .unit a).symm }
  left_inv act := by
    ext f a
    rfl
  right_inv d := by
    refine MonadicDirectedDistributiveLaw.ext ?_ ?_ ?_ ?_
    · intro s f
      exact (d.unit_oS_s s f).symm
    · intro s f q
      cases s; cases d.u₂ .unit f q; rfl
    · intro s f q a
      cases s; cases q
      rfl
    · intro s f q a
      cases d.v₂ q a
      exact HEq.rfl

@[simp]
lemma functionalMonoidActionEquivMonadicDirectedDistrLaw_apply (A B : Type u)
    [Monoid A] [Monoid B] (act : FunctionalMonoidAction A B) :
    functionalMonoidActionEquivMonadicDirectedDistrLaw A B act =
      { u₁ _ f := f 1
        u₂ _ _ _ := .unit
        v₁ {_ f} _ a := act.α f a
        v₂ _ _ := .unit
        unit_oS_s _ _ := rfl
        unit_oS_p₁ {_ f} _ := act.α_one f
        unit_oS_p₂ _ := HEq.rfl
        mul_S_s₃ _ _ _ _ := rfl
        mul_S_p₁ {_ f} _ a a' := act.α_mul f a a'
        mul_S_p₂ _ _ _ := HEq.rfl
        unit_ιT_s₂ | .unit, _ => rfl
        unit_ιT_p₁ _ a := heq_of_eq (act.α_act_one a)
        unit_ιT_p₂ _ _ := HEq.rfl
        mul_T_s₂ | .unit, _, _, _ => rfl
        mul_T_p₁ {_ f} g _ a := (act.α_act_mul f (fun x ↦ g ⟨x, .unit⟩) a).symm
        mul_T_p₂₁ _ _ _ := HEq.rfl
        mul_T_p₂₂ _ _ _ := HEq.rfl } :=
  rfl

@[simp]
lemma functionalMonoidActionEquivMonadicDirectedDistrLaw_symm_apply (A B : Type u)
    [Monoid A] [Monoid B]
    (d : MonadicDirectedDistributiveLaw (writerMonadicContainer B)
      (readerDirectedContainer A)) :
    (functionalMonoidActionEquivMonadicDirectedDistrLaw A B).symm d =
      { α f a := d.v₁ (s := .unit) (f := f) .unit a
        α_one f := d.unit_oS_p₁ (s := .unit) (f := f) .unit
        α_mul f a a' := d.mul_S_p₁ (s := .unit) (f := f) .unit a a'
        α_act_one a := eq_of_heq (d.unit_ιT_p₁ (s := .unit) .unit a)
        α_act_mul f g a :=
          (d.mul_T_p₁ (s := .unit) (f := f) (fun p ↦ g p.1) .unit a).symm } :=
  rfl

/-- Non-vacuity witness for `FunctionalMonoidAction`: on `(Bool, &&, true)`, the map
`α f a := a || !f false` defines a functional monoid action that depends non-trivially on `f`
away from `1 = true`. -/
theorem functionalMonoidAction_bool_nontrivial :
    ∃ (inst : Monoid Bool) (act : @FunctionalMonoidAction Bool Bool inst inst),
      inst.one = true ∧ inst.mul true false = false ∧
        act.α _root_.id false ≠ false ∧ act.α (fun _ ↦ true) false = false := by
  let inst : Monoid Bool :=
    { mul := (· && ·)
      mul_assoc := Bool.and_assoc
      one := true
      one_mul := Bool.true_and
      mul_one := Bool.and_true }
  have hmul : ∀ x y : Bool, @HMul.hMul Bool Bool Bool (@instHMul Bool inst.toMul) x y =
      (x && y) := fun _ _ ↦ rfl
  let act : @FunctionalMonoidAction Bool Bool inst inst :=
    { α f a := a || !f false
      α_one _ := rfl
      α_mul f a a' := by
        simp only [hmul]
        cases a <;> cases a' <;> cases hf : f false <;> simp [hf]
      α_act_one a := by cases a <;> rfl
      α_act_mul f g a := by
        simp only [hmul]
        cases a
        · cases hf : f false
          · simp
          · cases hg : g false <;> simp [hg]
        · simp }
  exact ⟨inst, act, rfl, rfl, by dsimp [act]; decide, rfl⟩

/-- Non-vacuity witness for `MonadicDirectedDistributiveLaw`: transporting
`functionalMonoidAction_bool_nontrivial` along
`functionalMonoidActionEquivMonadicDirectedDistrLaw` yields a non-trivial monadic-directed
distributive law of `writerMonadicContainer Bool` over `readerDirectedContainer Bool`. -/
theorem monadicDirectedDistributiveLaw_bool_nontrivial :
    ∃ (inst : Monoid Bool)
      (d : MonadicDirectedDistributiveLaw
        (@writerMonadicContainer Bool inst) (@readerDirectedContainer Bool inst)),
      d.u₁ .unit _root_.id = true ∧ d.u₁ .unit (fun _ ↦ false) = false ∧
        d.v₁ (s := .unit) (f := _root_.id) .unit false ≠ false ∧
        d.v₁ (s := .unit) (f := fun _ ↦ true) .unit false = false := by
  obtain ⟨inst, act, h_one, _, hα₁, hα₂⟩ := functionalMonoidAction_bool_nontrivial
  refine ⟨inst, @functionalMonoidActionEquivMonadicDirectedDistrLaw Bool Bool inst inst act,
    h_one, rfl, hα₁, hα₂⟩

/-! ### 4. Directed-monadic distributive laws and matching pairs -/

/-- A directed-monadic container distributive law of a directed container `(C_T, D_T)` over a
monadic container `(C_S, M_S)` (Definition `cm-cont-distr-law` in
`mainmatter/mixed-distr-laws.tex:39`). -/
structure DirectedMonadicDistributiveLaw {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    (M_S : MonadicContainer C_S) (D_T : DirectedContainer C_T) where
  /-- Outer shape map `u₁ : ∀ s : S, (P s → T) → T`. -/
  u₁ : ∀ s : C_S.A, (C_S.B s → C_T.A) → C_T.A
  /-- Inner shape map `u₂ : ∀ (s : S) (f : P s → T), Q (u₁ s f) → S`. -/
  u₂ : ∀ (s : C_S.A) (f : C_S.B s → C_T.A), C_T.B (u₁ s f) → C_S.A
  /-- First position map `v₁ : ∀ {s f} (q : Q (u₁ s f)), P (u₂ s f q) → P s`. -/
  v₁ : ∀ {s : C_S.A} {f : C_S.B s → C_T.A} (q : C_T.B (u₁ s f)), C_S.B (u₂ s f q) → C_S.B s
  /-- Second position map `v₂ : ∀ {s f} (q : Q (u₁ s f)) (p : P (u₂ s f q)), Q (f (v₁ q p))`. -/
  v₂ : ∀ {s : C_S.A} {f : C_S.B s → C_T.A} (q : C_T.B (u₁ s f)) (p : C_S.B (u₂ s f q)),
    C_T.B (f (v₁ q p))
  /-- Unit law `unit-ιS-s₁`. -/
  unit_ιS_s₁ (t : C_T.A) : u₁ M_S.ι (fun _ ↦ t) = t
  /-- Unit law `unit-ιS-s₂`. -/
  unit_ιS_s₂ (t : C_T.A) (q : C_T.B (u₁ M_S.ι (fun _ ↦ t))) :
    u₂ M_S.ι (fun _ ↦ t) q = M_S.ι
  /-- Unit law `unit-ιS-p₁`. -/
  unit_ιS_p₁ {t : C_T.A} (q : C_T.B (u₁ M_S.ι (fun _ ↦ t))) (p : C_S.B (u₂ M_S.ι (fun _ ↦ t) q)) :
    v₁ q p ≍ p
  /-- Unit law `unit-ιS-p₂`. -/
  unit_ιS_p₂ {t : C_T.A} (q : C_T.B (u₁ M_S.ι (fun _ ↦ t))) (p : C_S.B (u₂ M_S.ι (fun _ ↦ t) q)) :
    v₂ q p ≍ q
  /-- Multiplication law `mul-S-s₁`. -/
  mul_S_s₁ (s : C_S.A) (f : C_S.B s → C_S.A) (g : (Σ p : C_S.B s, C_S.B (f p)) → C_T.A) :
    u₁ (M_S.σ s f) (g ∘ M_S.pr) = u₁ s (fun p ↦ u₁ (f p) (fun p' ↦ g ⟨p, p'⟩))
  /-- Multiplication law `mul-S-s₂`. -/
  mul_S_s₂ (s : C_S.A) (f : C_S.B s → C_S.A) (g : (Σ p : C_S.B s, C_S.B (f p)) → C_T.A)
      (q : C_T.B (u₁ (M_S.σ s f) (g ∘ M_S.pr))) :
    u₂ (M_S.σ s f) (g ∘ M_S.pr) q =
      M_S.σ (u₂ s (fun p ↦ u₁ (f p) (fun p' ↦ g ⟨p, p'⟩)) (mul_S_s₁ s f g ▸ q))
        (fun p ↦ u₂ (f (v₁ (mul_S_s₁ s f g ▸ q) p)) (fun p' ↦ g ⟨v₁ (mul_S_s₁ s f g ▸ q) p, p'⟩)
          (v₂ (mul_S_s₁ s f g ▸ q) p))
  /-- Multiplication law `mul-S-p₁`. -/
  mul_S_p₁ {s : C_S.A} {f : C_S.B s → C_S.A} {g : (Σ p : C_S.B s, C_S.B (f p)) → C_T.A}
      (q : C_T.B (u₁ (M_S.σ s f) (g ∘ M_S.pr))) (p : C_S.B (u₂ (M_S.σ s f) (g ∘ M_S.pr) q)) :
    (M_S.pr (v₁ q p)).1 = v₁ (mul_S_s₁ s f g ▸ q) (M_S.pr (mul_S_s₂ s f g q ▸ p)).1
  /-- Multiplication law `mul-S-p₂₁`. -/
  mul_S_p₂₁ {s : C_S.A} {f : C_S.B s → C_S.A} {g : (Σ p : C_S.B s, C_S.B (f p)) → C_T.A}
      (q : C_T.B (u₁ (M_S.σ s f) (g ∘ M_S.pr))) (p : C_S.B (u₂ (M_S.σ s f) (g ∘ M_S.pr) q)) :
    (M_S.pr (v₁ q p)).2 ≍
      v₁ (v₂ (mul_S_s₁ s f g ▸ q) (M_S.pr (mul_S_s₂ s f g q ▸ p)).1)
        (M_S.pr (mul_S_s₂ s f g q ▸ p)).2
  /-- Multiplication law `mul-S-p₂₂`. -/
  mul_S_p₂₂ {s : C_S.A} {f : C_S.B s → C_S.A} {g : (Σ p : C_S.B s, C_S.B (f p)) → C_T.A}
      (q : C_T.B (u₁ (M_S.σ s f) (g ∘ M_S.pr))) (p : C_S.B (u₂ (M_S.σ s f) (g ∘ M_S.pr) q)) :
    v₂ q p ≍
      v₂ (v₂ (mul_S_s₁ s f g ▸ q) (M_S.pr (mul_S_s₂ s f g q ▸ p)).1)
        (M_S.pr (mul_S_s₂ s f g q ▸ p)).2
  /-- Directed root shape law `unit-oT-s`. -/
  unit_oT_s (s : C_S.A) (f : C_S.B s → C_T.A) :
    u₂ s f D_T.o = s
  /-- Directed root first position law `unit-oT-p₁`. -/
  unit_oT_p₁ {s : C_S.A} {f : C_S.B s → C_T.A} (p : C_S.B (u₂ s f D_T.o)) :
    v₁ D_T.o p ≍ p
  /-- Directed root second position law `unit-oT-p₂`. -/
  unit_oT_p₂ {s : C_S.A} {f : C_S.B s → C_T.A} (p : C_S.B (u₂ s f D_T.o)) :
    v₂ D_T.o p = D_T.o
  /-- Directed subshape law `mul-T-s₁`. -/
  mul_T_s₁ (s : C_S.A) (f : C_S.B s → C_T.A) (q : C_T.B (u₁ s f)) :
    D_T.subshape (u₁ s f) q =
      u₁ (u₂ s f q) (fun p ↦ D_T.subshape (f (v₁ q p)) (v₂ q p))
  /-- Directed subshape law `mul-T-s₂`. -/
  mul_T_s₂ (s : C_S.A) (f : C_S.B s → C_T.A) (q : C_T.B (u₁ s f))
      (q' : C_T.B (D_T.subshape (u₁ s f) q)) :
    u₂ s f (D_T.compPos q q') =
      u₂ (u₂ s f q) (fun p ↦ D_T.subshape (f (v₁ q p)) (v₂ q p)) (mul_T_s₁ s f q ▸ q')
  /-- Directed position composition law `mul-T-p₁`. -/
  mul_T_p₁ {s : C_S.A} {f : C_S.B s → C_T.A} (q : C_T.B (u₁ s f))
      (q' : C_T.B (D_T.subshape (u₁ s f) q)) (p : C_S.B (u₂ s f (D_T.compPos q q'))) :
    v₁ q (v₁ (mul_T_s₁ s f q ▸ q') (mul_T_s₂ s f q q' ▸ p)) = v₁ (D_T.compPos q q') p
  /-- Directed position composition law `mul-T-p₂`. -/
  mul_T_p₂ {s : C_S.A} {f : C_S.B s → C_T.A} (q : C_T.B (u₁ s f))
      (q' : C_T.B (D_T.subshape (u₁ s f) q)) (p : C_S.B (u₂ s f (D_T.compPos q q'))) :
    D_T.compPos (v₂ q (v₁ (mul_T_s₁ s f q ▸ q') (mul_T_s₂ s f q q' ▸ p)))
      (v₂ (mul_T_s₁ s f q ▸ q') (mul_T_s₂ s f q q' ▸ p)) ≍
    v₂ (D_T.compPos q q') p

namespace DirectedMonadicDistributiveLaw

/-- Extensionality for directed-monadic container distributive laws. -/
lemma ext {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {D_T : DirectedContainer C_T}
    {d₁ d₂ : DirectedMonadicDistributiveLaw M_S D_T}
    (hu₁ : ∀ s f, d₁.u₁ s f = d₂.u₁ s f)
    (hu₂ : ∀ s f (q : C_T.B (d₁.u₁ s f)), d₁.u₂ s f q = d₂.u₂ s f (hu₁ s f ▸ q))
    (hv₁ : ∀ s f (q : C_T.B (d₁.u₁ s f)) (p : C_S.B (d₁.u₂ s f q)),
      d₁.v₁ q p = d₂.v₁ (hu₁ s f ▸ q) (hu₂ s f q ▸ p))
    (hv₂ : ∀ s f (q : C_T.B (d₁.u₁ s f)) (p : C_S.B (d₁.u₂ s f q)),
      d₁.v₂ q p ≍ d₂.v₂ (f := f) (hu₁ s f ▸ q) (hu₂ s f q ▸ p)) :
    d₁ = d₂ := by
  cases d₁ with
  | mk u1₁ u2₁ v1₁ v2₁ a1 b1 c1 d1' e1 f1 g1 h1 i1 j1 k1 l1 m1 n1 o1 p1 =>
  cases d₂ with
  | mk u1₂ u2₂ v1₂ v2₂ a2 b2 c2 d2' e2 f2 g2 h2 i2 j2 k2 l2 m2 n2 o2 p2 =>
  dsimp at hu₁ hu₂ hv₁ hv₂
  have hu₁_eq : u1₁ = u1₂ := funext fun s ↦ funext fun f ↦ hu₁ s f
  subst hu₁_eq
  have hu₂_eq : u2₁ = u2₂ := funext fun s ↦ funext fun f ↦ funext fun q ↦ hu₂ s f q
  subst hu₂_eq
  dsimp at hv₁ hv₂
  have hv₁_eq : @v1₁ = @v1₂ := by
    funext s f q p
    exact hv₁ s f q p
  subst hv₁_eq
  have hv₂_eq : @v2₁ = @v2₂ := by
    funext s f q p
    exact eq_of_heq (hv₂ s f q p)
  subst hv₂_eq
  rfl

/-- Action composition law for `α` extracted from a directed-monadic distributive law of
`readerDirectedContainer A` over `writerMonadicContainer B`. -/
lemma writerReader_α_act_mul {A B : Type u} [Monoid A] [Monoid B]
    (d : DirectedMonadicDistributiveLaw (writerMonadicContainer B) (readerDirectedContainer A))
    (b₁ b₂ : Bᵐᵒᵖ) (a : A) :
    d.v₂ (s := (b₁ * b₂).unop) (f := fun _ ↦ .unit) a .unit =
      d.v₂ (s := b₁.unop) (f := fun _ ↦ .unit)
        (d.v₂ (s := b₂.unop) (f := fun _ ↦ .unit) a .unit) .unit := by
  have h := eq_of_heq
    (d.mul_S_p₂₂ (s := b₂.unop) (f := fun _ ↦ b₁.unop) (g := fun _ ↦ .unit) a .unit)
  have h1 : d.u₁ b₁.unop (fun _ ↦ PUnit.unit) = PUnit.unit := Subsingleton.elim _ _
  have h4 :
      d.v₂ (s := b₂.unop) (f := fun _ ↦ d.u₁ b₁.unop (fun _ ↦ PUnit.unit)) a PUnit.unit =
      d.v₂ (s := b₂.unop) (f := fun _ ↦ PUnit.unit) a PUnit.unit := by
    revert h1
    generalize d.u₁ b₁.unop (fun _ ↦ PUnit.unit) = u₀
    intro h1
    subst h1
    rfl
  have h5 :
      d.v₂ (s := b₁.unop) (f := fun _ ↦ PUnit.unit)
        (d.v₂ (s := b₂.unop) (f := fun _ ↦ d.u₁ b₁.unop (fun _ ↦ PUnit.unit)) a PUnit.unit)
        PUnit.unit =
      d.v₂ (s := b₁.unop) (f := fun _ ↦ PUnit.unit)
        (d.v₂ (s := b₂.unop) (f := fun _ ↦ PUnit.unit) a PUnit.unit) PUnit.unit :=
    congrArg (fun x ↦ d.v₂ (s := b₁.unop) (f := fun _ ↦ PUnit.unit) x PUnit.unit) h4
  exact h.trans h5

/-- Twisted multiplicativity for `β` extracted from a directed-monadic distributive law of
`readerDirectedContainer A` over `writerMonadicContainer B`. -/
lemma writerReader_β_mul {A B : Type u} [Monoid A] [Monoid B]
    (d : DirectedMonadicDistributiveLaw (writerMonadicContainer B) (readerDirectedContainer A))
    (b₁ b₂ : Bᵐᵒᵖ) (a : A) :
    MulOpposite.op (d.u₂ (b₁ * b₂).unop (fun _ ↦ .unit) a) =
      MulOpposite.op (d.u₂ b₁.unop (fun _ ↦ .unit)
        (d.v₂ (s := b₂.unop) (f := fun _ ↦ .unit) a .unit)) *
      MulOpposite.op (d.u₂ b₂.unop (fun _ ↦ .unit) a) := by
  have h := d.mul_S_s₂ b₂.unop (fun _ ↦ b₁.unop) (fun _ ↦ .unit) a
  have h1 : d.u₁ b₁.unop (fun _ ↦ PUnit.unit) = PUnit.unit := Subsingleton.elim _ _
  have h4 :
      d.u₂ b₂.unop (fun _ ↦ d.u₁ b₁.unop (fun _ ↦ PUnit.unit)) a =
      d.u₂ b₂.unop (fun _ ↦ PUnit.unit) a := by
    revert h1
    generalize d.u₁ b₁.unop (fun _ ↦ PUnit.unit) = u₀
    intro h1
    subst h1
    rfl
  have h5 :
      d.v₂ (s := b₂.unop) (f := fun _ ↦ d.u₁ b₁.unop (fun _ ↦ PUnit.unit)) a PUnit.unit =
      d.v₂ (s := b₂.unop) (f := fun _ ↦ PUnit.unit) a PUnit.unit := by
    revert h1
    generalize d.u₁ b₁.unop (fun _ ↦ PUnit.unit) = u₀
    intro h1
    subst h1
    rfl
  exact congrArg MulOpposite.op
    (h.trans (congrArg₂ (fun x y ↦ x * y) h4
      (congrArg (d.u₂ b₁.unop (fun _ ↦ PUnit.unit)) h5)))

end DirectedMonadicDistributiveLaw

/-- Bijection between matching pairs of monoid actions for `(A, Bᵐᵒᵖ)` and directed-monadic
distributive laws of `readerDirectedContainer A` over `writerMonadicContainer B`
(Section 6, `mainmatter/mixed-distr-laws.tex:100–113`). -/
@[expose]
def matchedPairEquivDirectedMonadicDistrLaw (A B : Type u) [Monoid A] [Monoid B] :
    MatchedPairMonoidActions A Bᵐᵒᵖ ≃
      DirectedMonadicDistributiveLaw (writerMonadicContainer B) (readerDirectedContainer A) where
  toFun mp :=
    { u₁ _ _ := .unit
      u₂ b _ a := (mp.β (.op b) a).unop
      v₁ _ _ := .unit
      v₂ {b _} a _ := mp.α (.op b) a
      unit_ιS_s₁ | .unit => rfl
      unit_ιS_s₂ _ a := congrArg MulOpposite.unop (mp.β_one a)
      unit_ιS_p₁ _ _ := HEq.rfl
      unit_ιS_p₂ {_} a _ := heq_of_eq (mp.α_act_one a)
      mul_S_s₁ _ _ _ := rfl
      mul_S_s₂ b _ _ a := congrArg MulOpposite.unop (mp.β_mul (.op _) (.op b) a)
      mul_S_p₁ _ _ := rfl
      mul_S_p₂₁ _ _ := HEq.rfl
      mul_S_p₂₂ {b₁ f _} a _ :=
        heq_of_eq (mp.α_act_mul (.op (f .unit)) (.op b₁) a)
      unit_oT_s b _ := congrArg MulOpposite.unop (mp.β_act_one (.op b))
      unit_oT_p₁ _ := HEq.rfl
      unit_oT_p₂ {b _} _ := mp.α_one (.op b)
      mul_T_s₁ _ _ _ := rfl
      mul_T_s₂ b _ a₁ a₂ := congrArg MulOpposite.unop (mp.β_act_mul (.op b) a₁ a₂)
      mul_T_p₁ _ _ _ := rfl
      mul_T_p₂ {b _} a₁ a₂ _ :=
        heq_of_eq (mp.α_mul (.op b) a₁ a₂).symm }
  invFun d :=
    { α b a := d.v₂ (s := b.unop) (f := fun _ ↦ .unit) a .unit
      β b a := .op (d.u₂ b.unop (fun _ ↦ .unit) a)
      α_one b := d.unit_oT_p₂ (s := b.unop) (f := fun _ ↦ .unit) .unit
      α_mul b a₁ a₂ :=
        (eq_of_heq (d.mul_T_p₂ (s := b.unop) (f := fun _ ↦ .unit) a₁ a₂ .unit)).symm
      α_act_one a := eq_of_heq (d.unit_ιS_p₂ (t := .unit) a .unit)
      α_act_mul b₁ b₂ a := DirectedMonadicDistributiveLaw.writerReader_α_act_mul d b₁ b₂ a
      β_one a := congrArg MulOpposite.op (d.unit_ιS_s₂ .unit a)
      β_mul b₁ b₂ a := DirectedMonadicDistributiveLaw.writerReader_β_mul d b₁ b₂ a
      β_act_one b := congrArg MulOpposite.op (d.unit_oT_s b.unop (fun _ ↦ .unit))
      β_act_mul b a₁ a₂ :=
        congrArg MulOpposite.op (d.mul_T_s₂ b.unop (fun _ ↦ .unit) a₁ a₂) }
  left_inv mp := by
    ext <;> rfl
  right_inv d := by
    refine DirectedMonadicDistributiveLaw.ext ?_ ?_ ?_ ?_
    · intro b f
      cases d.u₁ b f; rfl
    · intro b f a
      have hf : f = fun _ ↦ .unit := funext fun _ ↦ rfl
      subst hf
      rfl
    · intro b f a p
      cases p; rfl
    · intro b f a p
      have hf : f = fun _ ↦ .unit := funext fun _ ↦ rfl
      subst hf
      cases p
      exact HEq.rfl

@[simp]
lemma matchedPairEquivDirectedMonadicDistrLaw_apply (A B : Type u) [Monoid A] [Monoid B]
    (mp : MatchedPairMonoidActions A Bᵐᵒᵖ) :
    matchedPairEquivDirectedMonadicDistrLaw A B mp =
      { u₁ _ _ := .unit
        u₂ b _ a := (mp.β (.op b) a).unop
        v₁ _ _ := .unit
        v₂ {b _} a _ := mp.α (.op b) a
        unit_ιS_s₁ | .unit => rfl
        unit_ιS_s₂ _ a := congrArg MulOpposite.unop (mp.β_one a)
        unit_ιS_p₁ _ _ := HEq.rfl
        unit_ιS_p₂ {_} a _ := heq_of_eq (mp.α_act_one a)
        mul_S_s₁ _ _ _ := rfl
        mul_S_s₂ b _ _ a := congrArg MulOpposite.unop (mp.β_mul (.op _) (.op b) a)
        mul_S_p₁ _ _ := rfl
        mul_S_p₂₁ _ _ := HEq.rfl
        mul_S_p₂₂ {b₁ f _} a _ :=
          heq_of_eq (mp.α_act_mul (.op (f .unit)) (.op b₁) a)
        unit_oT_s b _ := congrArg MulOpposite.unop (mp.β_act_one (.op b))
        unit_oT_p₁ _ := HEq.rfl
        unit_oT_p₂ {b _} _ := mp.α_one (.op b)
        mul_T_s₁ _ _ _ := rfl
        mul_T_s₂ b _ a₁ a₂ := congrArg MulOpposite.unop (mp.β_act_mul (.op b) a₁ a₂)
        mul_T_p₁ _ _ _ := rfl
        mul_T_p₂ {b _} a₁ a₂ _ :=
          heq_of_eq (mp.α_mul (.op b) a₁ a₂).symm } :=
  rfl

@[simp]
lemma matchedPairEquivDirectedMonadicDistrLaw_symm_apply (A B : Type u) [Monoid A] [Monoid B]
    (d : DirectedMonadicDistributiveLaw (writerMonadicContainer B)
      (readerDirectedContainer A)) :
    (matchedPairEquivDirectedMonadicDistrLaw A B).symm d =
      { α b a := d.v₂ (s := b.unop) (f := fun _ ↦ .unit) a .unit
        β b a := .op (d.u₂ b.unop (fun _ ↦ .unit) a)
        α_one b := d.unit_oT_p₂ (s := b.unop) (f := fun _ ↦ .unit) .unit
        α_mul b a₁ a₂ :=
          (eq_of_heq (d.mul_T_p₂ (s := b.unop) (f := fun _ ↦ .unit) a₁ a₂ .unit)).symm
        α_act_one a := eq_of_heq (d.unit_ιS_p₂ (t := .unit) a .unit)
        α_act_mul b₁ b₂ a := DirectedMonadicDistributiveLaw.writerReader_α_act_mul d b₁ b₂ a
        β_one a := congrArg MulOpposite.op (d.unit_ιS_s₂ .unit a)
        β_mul b₁ b₂ a := DirectedMonadicDistributiveLaw.writerReader_β_mul d b₁ b₂ a
        β_act_one b := congrArg MulOpposite.op (d.unit_oT_s b.unop (fun _ ↦ .unit))
        β_act_mul b a₁ a₂ :=
          congrArg MulOpposite.op (d.mul_T_s₂ b.unop (fun _ ↦ .unit) a₁ a₂) } :=
  rfl

/-- Non-vacuity witness for `DirectedMonadicDistributiveLaw`: transporting a non-trivial matched
pair `(α, β)` on `(Bool, &&, true)` along `matchedPairEquivDirectedMonadicDistrLaw` yields a
non-trivial directed-monadic distributive law of `readerDirectedContainer Bool` over
`writerMonadicContainer Bool`. -/
theorem directedMonadicDistributiveLaw_bool_nontrivial :
    ∃ (inst : Monoid Bool)
      (d : DirectedMonadicDistributiveLaw
        (@writerMonadicContainer Bool inst) (@readerDirectedContainer Bool inst)),
      d.u₂ false (fun _ ↦ .unit) true ≠ true ∧
        d.v₂ (s := false) (f := fun _ ↦ .unit) false .unit ≠ false ∧
        d.v₂ (s := true) (f := fun _ ↦ .unit) false .unit = false := by
  let inst : Monoid Bool :=
    { mul := (· && ·)
      mul_assoc := Bool.and_assoc
      one := true
      one_mul := Bool.true_and
      mul_one := Bool.and_true }
  let instOp : Monoid Boolᵐᵒᵖ := @MulOpposite.instMonoid Bool inst
  let mp : @MatchedPairMonoidActions Bool Boolᵐᵒᵖ inst instOp :=
    { α b a := !b.unop || a
      β b _ := b
      α_one b := by cases b.unop <;> rfl
      α_mul b a₁ a₂ := by cases b.unop <;> cases a₁ <;> cases a₂ <;> rfl
      α_act_one a := by cases a <;> rfl
      α_act_mul b₁ b₂ a := by
        rcases b₁ with ⟨x₁⟩
        rcases b₂ with ⟨x₂⟩
        cases x₁ <;> cases x₂ <;> cases a <;> rfl
      β_one _ := rfl
      β_mul _ _ _ := rfl
      β_act_one _ := rfl
      β_act_mul _ _ _ := rfl }
  refine ⟨inst, @matchedPairEquivDirectedMonadicDistrLaw Bool Bool inst inst mp,
    by decide, by decide, rfl⟩

end Papers.arxiv_2503_17191

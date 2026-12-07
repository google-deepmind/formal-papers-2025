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

public import PaperLib.CategoryTheory.Monad.DistributiveLaw
public import Papers.arxiv_2503_17191.Examples

/-!
# Distributive Laws of Monadic Containers

Formalization of Section 4 (`mainmatter/distr-laws.tex`) of Chris Purdy
and Stefania Damato, *"Distributive Laws of Monadic Containers"* (`arXiv:2503.17191v2`),
characterizing distributive laws between monadic containers and establishing their correspondence
with Beck monad distributive laws, uniqueness results for coproduct and reader distributive laws,
and the bijection with matching pairs of monoid actions for writer monadic containers.

## Main declarations

- `Papers.arxiv_2503_17191.MonadicDistributiveLaw`: distributive law `(u₁, u₂, v₁, v₂)` of a
  monadic container `M_T` over `M_S` (Beck's convention; Definition 4.2 in
  `mainmatter/distr-laws.tex:24–26`).
- `Papers.arxiv_2503_17191.MonadicDistributiveLaw.toCatDistributiveLaw`,
  `Papers.arxiv_2503_17191.MonadicDistributiveLaw.equivCatDistributiveLaw`: bijection between
  monadic container distributive laws of `M_T` over `M_S` and Beck monad distributive laws
  `CategoryTheory.Monad.DistributiveLaw M_S.toMonad M_T.toMonad` (under
  `[Subsingleton (C_S.B M_S.ι)]` and `[Subsingleton (C_T.B M_T.ι)]`, with counterexample
  `MonadicDistributiveLaw.toCatDistributiveLaw_not_surjective`).
- `Papers.arxiv_2503_17191.coprodDistrLaw`,
  `Papers.arxiv_2503_17191.unique_coprodDistrLaw`: canonical distributive law of any monadic
  container over the coproduct monadic container and its uniqueness.
- `Papers.arxiv_2503_17191.readerDistrLaw`,
  `Papers.arxiv_2503_17191.unique_readerDistrLaw`: canonical distributive law of the reader
  monadic container over any monadic container and its uniqueness.
- `Papers.arxiv_2503_17191.MatchedPairMonoidActions`,
  `Papers.arxiv_2503_17191.matchedPairEquivWriterDistrLaw`: bijection between matching pairs of
  monoid actions and distributive laws between writer monadic containers.

## Source correspondence

- `mainmatter/distr-laws.tex`:
  - Categorical distributive law (Definition 4.1, `mainmatter/distr-laws.tex:7`):
    `CategoryTheory.Monad.DistributiveLaw`.
  - Monadic container distributive law (Definition 4.2,
    `mainmatter/distr-laws.tex:24–26`, with categorical correspondence at
    `mainmatter/distr-laws.tex:20–22`): `MonadicDistributiveLaw`,
    `MonadicDistributiveLaw.equivCatDistributiveLaw`.
  - Coproduct distributive law & uniqueness (Example 4.3 & Lemma 4.4,
    `mainmatter/distr-laws.tex:75,86`): `coprodDistrLaw`,
    `unique_coprodDistrLaw`.
  - Reader distributive law & uniqueness (Example 4.5 & Lemma 4.6,
    `mainmatter/distr-laws.tex:93,101`): `readerDistrLaw`,
    `unique_readerDistrLaw`.
  - Writer monoids & matching pairs (Example 4.7,
    `mainmatter/distr-laws.tex:110`): `MatchedPairMonoidActions`,
    `matchedPairEquivWriterDistrLaw`.

## Formalization notes

In v2, `mainmatter/distr-laws.tex:26` adopted Beck's convention so `MonadicDistributiveLaw M_S M_T`
is a distributive law of `M_T` over `M_S` (matching `mainmatter/composite-monad-cont.tex:25`),
while `mainmatter/distr-laws.tex:20–22` omits the subsingleton unit-position hypotheses
`[Subsingleton (C_S.B M_S.ι)]` and `[Subsingleton (C_T.B M_T.ι)]` required for
`MonadicDistributiveLaw.ofCatDistributiveLaw` and `MonadicDistributiveLaw.equivCatDistributiveLaw`
(witnessed by `MonadicDistributiveLaw.toCatDistributiveLaw_not_surjective`); see
`Papers/arxiv_2503_17191/README.md` `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2503_17191

open CategoryTheory

universe u uA₁ uB₁ uA₂ uB₂

/-! ### 1. Monadic container distributive laws -/

/-- A monadic container distributive law of `(C_T, M_T)` over `(C_S, M_S)` (Beck's convention;
Definition `m-cont-distr-law` in `mainmatter/distr-laws.tex:24–26`), given by shape maps
`(u₁, u₂)` and position maps `(v₁, v₂)` satisfying the 18 unit and multiplication equations. -/
structure MonadicDistributiveLaw {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T) where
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
  /-- Unit law `unit-ιT-s₁`. -/
  unit_ιT_s₁ (s : C_S.A) : u₁ s (fun _ ↦ M_T.ι) = M_T.ι
  /-- Unit law `unit-ιT-s₂`. -/
  unit_ιT_s₂ (s : C_S.A) (q : C_T.B (u₁ s (fun _ ↦ M_T.ι))) :
    u₂ s (fun _ ↦ M_T.ι) q = s
  /-- Unit law `unit-ιT-p₁`. -/
  unit_ιT_p₁ {s : C_S.A} (q : C_T.B (u₁ s (fun _ ↦ M_T.ι))) (p : C_S.B (u₂ s (fun _ ↦ M_T.ι) q)) :
    v₁ q p ≍ p
  /-- Unit law `unit-ιT-p₂`. -/
  unit_ιT_p₂ {s : C_S.A} (q : C_T.B (u₁ s (fun _ ↦ M_T.ι))) (p : C_S.B (u₂ s (fun _ ↦ M_T.ι) q)) :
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
  /-- Multiplication law `mul-T-s₁`. -/
  mul_T_s₁ (s : C_S.A) (f : C_S.B s → C_T.A) (g : (Σ p : C_S.B s, C_T.B (f p)) → C_T.A) :
    u₁ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)) =
      M_T.σ (u₁ s f) (fun q ↦ u₁ (u₂ s f q) (fun p ↦ g ⟨v₁ q p, v₂ q p⟩))
  /-- Multiplication law `mul-T-s₂`. -/
  mul_T_s₂ (s : C_S.A) (f : C_S.B s → C_T.A) (g : (Σ p : C_S.B s, C_T.B (f p)) → C_T.A)
      (q : C_T.B (u₁ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)))) :
    u₂ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)) q =
      u₂ (u₂ s f (M_T.pr (mul_T_s₁ s f g ▸ q)).1)
        (fun p ↦ g ⟨v₁ (M_T.pr (mul_T_s₁ s f g ▸ q)).1 p, v₂ (M_T.pr (mul_T_s₁ s f g ▸ q)).1 p⟩)
        (M_T.pr (mul_T_s₁ s f g ▸ q)).2
  /-- Multiplication law `mul-T-p₁`. -/
  mul_T_p₁ {s : C_S.A} {f : C_S.B s → C_T.A} {g : (Σ p : C_S.B s, C_T.B (f p)) → C_T.A}
      (q : C_T.B (u₁ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩))))
      (p : C_S.B (u₂ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)) q)) :
    v₁ (M_T.pr (mul_T_s₁ s f g ▸ q)).1
        (v₁ (M_T.pr (mul_T_s₁ s f g ▸ q)).2 (mul_T_s₂ s f g q ▸ p)) =
      v₁ q p
  /-- Multiplication law `mul-T-p₂₁`. -/
  mul_T_p₂₁ {s : C_S.A} {f : C_S.B s → C_T.A} {g : (Σ p : C_S.B s, C_T.B (f p)) → C_T.A}
      (q : C_T.B (u₁ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩))))
      (p : C_S.B (u₂ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)) q)) :
    v₂ (M_T.pr (mul_T_s₁ s f g ▸ q)).1
        (v₁ (M_T.pr (mul_T_s₁ s f g ▸ q)).2 (mul_T_s₂ s f g q ▸ p)) ≍
      (M_T.pr (v₂ q p)).1
  /-- Multiplication law `mul-T-p₂₂`. -/
  mul_T_p₂₂ {s : C_S.A} {f : C_S.B s → C_T.A} {g : (Σ p : C_S.B s, C_T.B (f p)) → C_T.A}
      (q : C_T.B (u₁ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩))))
      (p : C_S.B (u₂ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)) q)) :
    v₂ (M_T.pr (mul_T_s₁ s f g ▸ q)).2 (mul_T_s₂ s f g q ▸ p) ≍
      (M_T.pr (v₂ q p)).2

namespace MonadicDistributiveLaw

/-- Extensionality for monadic container distributive laws. -/
lemma ext {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d₁ d₂ : MonadicDistributiveLaw M_S M_T}
    (hu₁ : ∀ s f, d₁.u₁ s f = d₂.u₁ s f)
    (hu₂ : ∀ s f (q : C_T.B (d₁.u₁ s f)), d₁.u₂ s f q = d₂.u₂ s f (hu₁ s f ▸ q))
    (hv₁ : ∀ s f (q : C_T.B (d₁.u₁ s f)) (p : C_S.B (d₁.u₂ s f q)),
      d₁.v₁ q p = d₂.v₁ (hu₁ s f ▸ q) (hu₂ s f q ▸ p))
    (hv₂ : ∀ s f (q : C_T.B (d₁.u₁ s f)) (p : C_S.B (d₁.u₂ s f q)),
      d₁.v₂ q p ≍ d₂.v₂ (f := f) (hu₁ s f ▸ q) (hu₂ s f q ▸ p)) :
    d₁ = d₂ := by
  cases d₁ with
  | mk u1₁ u2₁ v1₁ v2₁ a1 b1 c1 d1' e1 f1 g1 h1 i1 j1 k1 l1 m1 n1 o1 p1 q1 r1 =>
  cases d₂ with
  | mk u1₂ u2₂ v1₂ v2₂ a2 b2 c2 d2' e2 f2 g2 h2 i2 j2 k2 l2 m2 n2 o2 p2 q2 r2 =>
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

/-- Bundled shape map `u s f := ⟨u₁ s f, u₂ s f⟩`. -/
def u {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_S M_T) (s : C_S.A) (f : C_S.B s → C_T.A) :
    C_T.Obj C_S.A :=
  .mk (d.u₁ s f) (d.u₂ s f)

/-- Bundled position map `v q p := ⟨v₁ q p, v₂ q p⟩`. -/
def v {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_S M_T) {s : C_S.A} {f : C_S.B s → C_T.A}
    (q : C_T.B (d.u₁ s f)) (p : C_S.B (d.u₂ s f q)) :
    Σ p' : C_S.B s, C_T.B (f p') :=
  ⟨d.v₁ q p, d.v₂ q p⟩

/-! ### 2. Correspondence with Beck monad distributive laws -/

/-- The Beck monad distributive law `CategoryTheory.Monad.DistributiveLaw M_S.toMonad M_T.toMonad`
(of `M_T.toMonad` over `M_S.toMonad`) induced by `d : MonadicDistributiveLaw M_S M_T`. -/
@[expose]
def toCatDistributiveLaw {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_S M_T) :
    CategoryTheory.Monad.DistributiveLaw M_S.toMonad M_T.toMonad where
  app X := ↾fun x ↦
    .mk (d.u₁ x.1 (fun p ↦ (x.2 p).1))
      (fun q ↦ .mk (d.u₂ x.1 (fun p ↦ (x.2 p).1) q) (fun p ↦ (x.2 (d.v₁ q p)).2 (d.v₂ q p)))
  naturality _ _ _ := rfl
  unit_left X := by
    ext ⟨t, g⟩
    change PFunctor.Obj.mk (d.u₁ M_S.ι (fun _ ↦ t))
        (fun q ↦ PFunctor.Obj.mk (d.u₂ M_S.ι (fun _ ↦ t) q) (fun p ↦ g (d.v₂ q p))) =
      (PFunctor.Obj.mk t (fun q ↦ PFunctor.Obj.mk M_S.ι (fun _ ↦ g q)) : C_T.Obj (C_S.Obj X))
    let h := d.unit_ιS_s₁ t
    refine MonadicContainer.mk_eq_of_heq h ?_
    intro q₁ q₂ hq
    have hq₂ : q₂ = h ▸ q₁ := eq_of_heq (hq.symm.trans (MonadicContainer.eqRec_heq h q₁).symm)
    subst hq₂
    refine MonadicContainer.mk_eq_of_heq (d.unit_ιS_s₂ t q₁) ?_
    intro p₁ _ _
    exact congrArg g
      (eq_of_heq ((d.unit_ιS_p₂ q₁ p₁).trans (MonadicContainer.eqRec_heq h q₁).symm))
  unit_right X := by
    ext ⟨s, g⟩
    change PFunctor.Obj.mk (d.u₁ s (fun _ ↦ M_T.ι))
        (fun q ↦ PFunctor.Obj.mk (d.u₂ s (fun _ ↦ M_T.ι) q) (fun p ↦ g (d.v₁ q p))) =
      (PFunctor.Obj.mk M_T.ι (fun _ ↦ PFunctor.Obj.mk s g) : C_T.Obj (C_S.Obj X))
    refine MonadicContainer.mk_eq_of_heq (d.unit_ιT_s₁ s) ?_
    intro q₁ _ _
    refine MonadicContainer.mk_eq_of_heq (d.unit_ιT_s₂ s q₁) ?_
    intro p₁ p₂ hp
    exact congrArg g (eq_of_heq ((d.unit_ιT_p₁ q₁ p₁).trans hp))
  mul_left X := by
    ext ⟨s, f⟩
    change PFunctor.Obj.mk (d.u₁ (M_S.σ s (fun p ↦ (f p).1))
          (fun q ↦ ((f (M_S.pr q).1).2 (M_S.pr q).2).1))
        (fun q ↦ PFunctor.Obj.mk
          (d.u₂ (M_S.σ s (fun p ↦ (f p).1)) (fun q ↦ ((f (M_S.pr q).1).2 (M_S.pr q).2).1) q)
          (fun p ↦ ((f (M_S.pr (d.v₁ q p)).1).2 (M_S.pr (d.v₁ q p)).2).2 (d.v₂ q p))) =
      (PFunctor.Obj.mk
        (d.u₁ s (fun p ↦ d.u₁ (f p).1 (fun p' ↦ ((f p).2 p').1)))
        (fun q ↦ PFunctor.Obj.mk
          (M_S.σ (d.u₂ s (fun p ↦ d.u₁ (f p).1 (fun p' ↦ ((f p).2 p').1)) q)
            (fun p ↦ d.u₂ (f (d.v₁ q p)).1 (fun p' ↦ ((f (d.v₁ q p)).2 p').1) (d.v₂ q p)))
          (fun p ↦ ((f (d.v₁ q (M_S.pr p).1)).2 (d.v₁ (d.v₂ q (M_S.pr p).1) (M_S.pr p).2)).2
            (d.v₂ (d.v₂ q (M_S.pr p).1) (M_S.pr p).2))) : C_T.Obj (C_S.Obj X))
    let f' : C_S.B s → C_S.A := fun p ↦ (f p).1
    let g' : (Σ p : C_S.B s, C_S.B (f' p)) → C_T.A := fun pq ↦ ((f pq.1).2 pq.2).1
    let hs₁ := d.mul_S_s₁ s f' g'
    refine MonadicContainer.mk_eq_of_heq hs₁ ?_
    intro q₁ q₂ hq
    have hq₂ : q₂ = hs₁ ▸ q₁ := eq_of_heq (hq.symm.trans (MonadicContainer.eqRec_heq hs₁ q₁).symm)
    subst hq₂
    let hs₂ := d.mul_S_s₂ s f' g' q₁
    refine MonadicContainer.mk_eq_of_heq hs₂ ?_
    intro p₁ p₂ hp
    have hp₂ : p₂ = hs₂ ▸ p₁ := eq_of_heq (hp.symm.trans (MonadicContainer.eqRec_heq hs₂ p₁).symm)
    subst hp₂
    have hp1 := d.mul_S_p₁ (f := f') (g := g') q₁ p₁
    have hp21 := d.mul_S_p₂₁ (f := f') (g := g') q₁ p₁
    have hp22 := d.mul_S_p₂₂ (f := f') (g := g') q₁ p₁
    exact MonadicContainer.app_snd_eq_of_heq
      (fun (ab : Σ a : C_S.B s, C_S.B (f a).1) (c : C_T.B ((f ab.1).2 ab.2).1) ↦
        ((f ab.1).2 ab.2).2 c)
      (Sigma.ext hp1 hp21) hp22
  mul_right X := by
    ext ⟨s, f⟩
    change PFunctor.Obj.mk
        (d.u₁ s (fun p ↦ M_T.σ (f p).1 (fun q' ↦ ((f p).2 q').1)))
        (fun q ↦ PFunctor.Obj.mk
          (d.u₂ s (fun p ↦ M_T.σ (f p).1 (fun q' ↦ ((f p).2 q').1)) q)
          (fun p ↦ ((f (d.v₁ q p)).2 (M_T.pr (d.v₂ q p)).1).2 (M_T.pr (d.v₂ q p)).2)) =
      (PFunctor.Obj.mk
        (M_T.σ (d.u₁ s (fun p ↦ (f p).1))
          (fun q ↦ d.u₁ (d.u₂ s (fun p ↦ (f p).1) q)
            (fun p ↦ ((f (d.v₁ q p)).2 (d.v₂ q p)).1)))
        (fun q ↦ PFunctor.Obj.mk
          (d.u₂ (d.u₂ s (fun p ↦ (f p).1) (M_T.pr q).1)
            (fun p ↦ ((f (d.v₁ (M_T.pr q).1 p)).2 (d.v₂ (M_T.pr q).1 p)).1) (M_T.pr q).2)
          (fun p ↦
            ((f (d.v₁ (M_T.pr q).1 (d.v₁ (M_T.pr q).2 p))).2
              (d.v₂ (M_T.pr q).1 (d.v₁ (M_T.pr q).2 p))).2
            (d.v₂ (M_T.pr q).2 p))) : C_T.Obj (C_S.Obj X))
    let f' : C_S.B s → C_T.A := fun p ↦ (f p).1
    let g' : (Σ p : C_S.B s, C_T.B (f' p)) → C_T.A := fun pq ↦ ((f pq.1).2 pq.2).1
    let hs₁ := d.mul_T_s₁ s f' g'
    refine MonadicContainer.mk_eq_of_heq hs₁ ?_
    intro q₁ q₂ hq
    have hq₂ : q₂ = hs₁ ▸ q₁ := eq_of_heq (hq.symm.trans (MonadicContainer.eqRec_heq hs₁ q₁).symm)
    subst hq₂
    let hs₂ := d.mul_T_s₂ s f' g' q₁
    refine MonadicContainer.mk_eq_of_heq hs₂ ?_
    intro p₁ p₂ hp
    have hp₂ : p₂ = hs₂ ▸ p₁ := eq_of_heq (hp.symm.trans (MonadicContainer.eqRec_heq hs₂ p₁).symm)
    subst hp₂
    have hp1 := d.mul_T_p₁ (f := f') (g := g') q₁ p₁
    have hp21 := d.mul_T_p₂₁ (f := f') (g := g') q₁ p₁
    have hp22 := d.mul_T_p₂₂ (f := f') (g := g') q₁ p₁
    exact MonadicContainer.app_snd_eq_of_heq
      (fun (ab : Σ a : C_S.B s, C_T.B (f a).1) (c : C_T.B ((f ab.1).2 ab.2).1) ↦
        ((f ab.1).2 ab.2).2 c)
      (Sigma.ext hp1.symm hp21.symm) hp22.symm

/-- Helper extracting shape and position equalities from an equality in `C_T.Obj (C_S.Obj Y)`. -/
private lemma pfunctor_comp_mk_inj {C_T C_S : PFunctor.{u, u}} {Y : Type u}
    {s₁ s₁' : C_T.A} {s₂ : C_T.B s₁ → C_S.A} {s₂' : C_T.B s₁' → C_S.A}
    {f : ∀ q, C_S.B (s₂ q) → Y} {f' : ∀ q', C_S.B (s₂' q') → Y}
    (h : (PFunctor.Obj.mk s₁ (fun q ↦ PFunctor.Obj.mk (s₂ q) (fun p ↦ f q p)) :
          C_T.Obj (C_S.Obj Y)) =
        .mk s₁' (fun q' ↦ .mk (s₂' q') (fun p' ↦ f' q' p'))) :
    ∃ (hs₁ : s₁ = s₁'),
      ∀ (q : C_T.B s₁),
        ∃ (hs₂ : s₂ q = s₂' (hs₁ ▸ q)),
          ∀ (p : C_S.B (s₂ q)),
            f q p = f' (hs₁ ▸ q) (hs₂ ▸ p) := by
  have hs₁ : s₁ = s₁' := congrArg PFunctor.Obj.fst h
  subst hs₁
  refine ⟨rfl, fun q ↦ ?_⟩
  have hfun : (fun q ↦ PFunctor.Obj.mk (s₂ q) (fun p ↦ f q p)) =
      (fun q' ↦ (PFunctor.Obj.mk (s₂' q') (fun p' ↦ f' q' p') : C_S.Obj Y)) :=
    eq_of_heq (Sigma.mk.inj_iff.mp h |>.2)
  have hq := congrFun hfun q
  obtain ⟨hs₂, hfun₂⟩ := Sigma.mk.inj_iff.mp hq
  refine ⟨hs₂, fun p ↦ ?_⟩
  exact congr_heq hfun₂ (MonadicContainer.eqRec_heq hs₂ p).symm

/-- Extract heterogeneous equality of second components from heterogeneous equality of dependent
`Sigma` pairs whose index types are propositionally equal. -/
private lemma sigma_dep_heq_snd {α : Type u} {γ : α → Type u} {δ : ∀ a, γ a → Type u}
    {a₁ a₂ : α} (ha : a₁ = a₂) {b₁ : γ a₁} {b₂ : γ a₂} {c₁ : δ a₁ b₁} {c₂ : δ a₂ b₂}
    (h : (⟨b₁, c₁⟩ : Σ b : γ a₁, δ a₁ b) ≍ (⟨b₂, c₂⟩ : Σ b : γ a₂, δ a₂ b)) :
    c₁ ≍ c₂ := by
  subst ha
  have hb : b₁ = b₂ := congrArg Sigma.fst (eq_of_heq h)
  subst hb
  exact Sigma.mk.inj_iff.mp (eq_of_heq h) |>.2

/-- Naturality expansion of a Beck monad distributive law `γ` on an arbitrary element of
`C_S.Obj (C_T.Obj X)`. -/
private lemma catDistributiveLaw_app_eq {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (γ : CategoryTheory.Monad.DistributiveLaw M_S.toMonad M_T.toMonad)
    {X : Type u} (s : C_S.A) (f : C_S.B s → C_T.A)
    (g : ∀ p : C_S.B s, C_T.B (f p) → X) :
    (γ.app X).hom'.toFun (.mk s (fun p ↦ .mk (f p) (fun q' ↦ g p q'))) =
      (PFunctor.Obj.mk
        ((γ.app (Σ p : C_S.B s, C_T.B (f p))).hom'.toFun
          (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))).1
        (fun q ↦
          PFunctor.Obj.mk
            (((γ.app (Σ p : C_S.B s, C_T.B (f p))).hom'.toFun
              (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))).2 q).1
            (fun p ↦
              let pq := (((γ.app (Σ p : C_S.B s, C_T.B (f p))).hom'.toFun
                (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))).2 q).2 p
              g pq.1 pq.2)) : C_T.Obj (C_S.Obj X)) := by
  let h : (Σ p : C_S.B s, C_T.B (f p)) → X := fun pq ↦ g pq.1 pq.2
  have hnat := congrFun (congrArg (fun k ↦ k.hom'.toFun) (γ.naturality (↾h)))
    (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))
  change (γ.app X).hom'.toFun (.mk s (fun p ↦ .mk (f p) (fun q' ↦ g p q'))) =
      (PFunctor.Obj.mk
        ((γ.app (Σ p : C_S.B s, C_T.B (f p))).hom'.toFun
          (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))).1
        (fun q ↦
          PFunctor.Obj.mk
            (((γ.app (Σ p : C_S.B s, C_T.B (f p))).hom'.toFun
              (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))).2 q).1
            (fun p ↦
              let pq := (((γ.app (Σ p : C_S.B s, C_T.B (f p))).hom'.toFun
                (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))).2 q).2 p
              g pq.1 pq.2)) : C_T.Obj (C_S.Obj X)) at hnat
  exact hnat

/-- Multiplication compatibility on `M_S` extracted from a Beck monad distributive law `γ`. -/
lemma ofCat_mul_S_spec {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (γ : CategoryTheory.Monad.DistributiveLaw M_S.toMonad M_T.toMonad)
    (s : C_S.A) (f : C_S.B s → C_S.A) (g : (Σ p : C_S.B s, C_S.B (f p)) → C_T.A) :
    let u₁ := fun (s : C_S.A) (f : C_S.B s → C_T.A) ↦
      ((γ.app (Σ p : C_S.B s, C_T.B (f p))).hom'.toFun
        (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))).1
    let u₂ := fun (s : C_S.A) (f : C_S.B s → C_T.A) (q : C_T.B (u₁ s f)) ↦
      (((γ.app (Σ p : C_S.B s, C_T.B (f p))).hom'.toFun
        (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))).2 q).1
    let v₁ := fun {s : C_S.A} {f : C_S.B s → C_T.A}
        (q : C_T.B (u₁ s f)) (p : C_S.B (u₂ s f q)) ↦
      ((((γ.app (Σ p' : C_S.B s, C_T.B (f p'))).hom'.toFun
        (.mk s (fun p' ↦ .mk (f p') (fun q' ↦ ⟨p', q'⟩)))).2 q).2 p).1
    let v₂ := fun {s : C_S.A} {f : C_S.B s → C_T.A}
        (q : C_T.B (u₁ s f)) (p : C_S.B (u₂ s f q)) ↦
      ((((γ.app (Σ p' : C_S.B s, C_T.B (f p'))).hom'.toFun
        (.mk s (fun p' ↦ .mk (f p') (fun q' ↦ ⟨p', q'⟩)))).2 q).2 p).2
    ∃ (hs₁ : u₁ (M_S.σ s f) (g ∘ M_S.pr) =
        u₁ s (fun p ↦ u₁ (f p) (fun p' ↦ g ⟨p, p'⟩))),
      ∀ (q : C_T.B (u₁ (M_S.σ s f) (g ∘ M_S.pr))),
        ∃ (hs₂ : u₂ (M_S.σ s f) (g ∘ M_S.pr) q =
            M_S.σ (u₂ s (fun p ↦ u₁ (f p) (fun p' ↦ g ⟨p, p'⟩)) (hs₁ ▸ q))
              (fun p ↦ u₂ (f (v₁ (hs₁ ▸ q) p))
                (fun p' ↦ g ⟨v₁ (hs₁ ▸ q) p, p'⟩) (v₂ (hs₁ ▸ q) p))),
          ∀ (p : C_S.B (u₂ (M_S.σ s f) (g ∘ M_S.pr) q)),
            (M_S.pr (v₁ q p)).1 =
              v₁ (hs₁ ▸ q) (M_S.pr (hs₂ ▸ p)).1 ∧
            (M_S.pr (v₁ q p)).2 ≍
              v₁ (v₂ (hs₁ ▸ q) (M_S.pr (hs₂ ▸ p)).1)
                (M_S.pr (hs₂ ▸ p)).2 ∧
            v₂ q p ≍
              v₂ (v₂ (hs₁ ▸ q) (M_S.pr (hs₂ ▸ p)).1)
                (M_S.pr (hs₂ ▸ p)).2 := by
  intro u₁ u₂ v₁ v₂
  let Y : Type u :=
    Prod.{u, u}
      (Sigma.{u, u} (fun p : C_S.B s ↦ C_S.B (f p)))
      (Sigma.{u, u} (fun p : C_S.B s ↦ Sigma.{u, u} (fun p' : C_S.B (f p) ↦ C_T.B (g ⟨p, p'⟩))))
  have h := congrFun (congrArg (fun k ↦ k.hom'.toFun) (γ.mul_left Y))
    (.mk s (fun p ↦ .mk (f p) (fun p' ↦ .mk (g ⟨p, p'⟩) (fun q' ↦ (⟨p, p'⟩, ⟨p, p', q'⟩)))))
  change (γ.app Y).hom'.toFun
      (.mk (M_S.σ s f) (fun pp ↦ .mk ((g ∘ M_S.pr) pp)
        (fun q' ↦ (M_S.pr pp, ⟨(M_S.pr pp).1, (M_S.pr pp).2, q'⟩)))) =
    (M_T.toMonad.toFunctor.map (M_S.toMonad.μ.app Y)).hom'.toFun
      ((γ.app (M_S.toMonad.obj Y)).hom'.toFun
        ((M_S.toMonad.toFunctor.map (γ.app Y)).hom'.toFun
          (.mk s (fun p ↦ .mk (f p) (fun p' ↦ .mk (g ⟨p, p'⟩)
            (fun q' ↦ (⟨p, p'⟩, ⟨p, p', q'⟩))))))) at h
  have h1 := catDistributiveLaw_app_eq γ (M_S.σ s f) (g ∘ M_S.pr)
    (fun (pp : C_S.B (M_S.σ s f)) (q' : C_T.B ((g ∘ M_S.pr) pp)) ↦
      ((M_S.pr pp, ⟨(M_S.pr pp).1, (M_S.pr pp).2, q'⟩) : Y))
  have h' :
      (PFunctor.Obj.mk
        (u₁ (M_S.σ s f) (g ∘ M_S.pr))
        (fun q ↦ PFunctor.Obj.mk
          (u₂ (M_S.σ s f) (g ∘ M_S.pr) q)
          (fun p ↦ ((M_S.pr (v₁ q p),
            ⟨(M_S.pr (v₁ q p)).1, (M_S.pr (v₁ q p)).2, v₂ q p⟩) : Y))) :
        C_T.Obj (C_S.Obj Y)) =
      .mk
        (u₁ s (fun p ↦ u₁ (f p) (fun p' ↦ g ⟨p, p'⟩)))
        (fun q ↦ PFunctor.Obj.mk
          (M_S.σ (u₂ s (fun p ↦ u₁ (f p) (fun p' ↦ g ⟨p, p'⟩)) q)
            (fun p ↦ u₂ (f (v₁ q p)) (fun p' ↦ g ⟨v₁ q p, p'⟩) (v₂ q p)))
          (fun p ↦ ((⟨v₁ q (M_S.pr p).1, v₁ (v₂ q (M_S.pr p).1) (M_S.pr p).2⟩,
            ⟨v₁ q (M_S.pr p).1, v₁ (v₂ q (M_S.pr p).1) (M_S.pr p).2,
              v₂ (v₂ q (M_S.pr p).1) (M_S.pr p).2⟩) : Y))) := by
    refine h1.symm.trans (h.trans ?_)
    change (M_T.toMonad.toFunctor.map (M_S.toMonad.μ.app Y)).hom'.toFun
        ((γ.app (M_S.toMonad.obj Y)).hom'.toFun
          (.mk s (fun p ↦ (γ.app Y).hom'.toFun
            (.mk (f p) (fun p' ↦ .mk (g ⟨p, p'⟩) (fun q' ↦ (⟨p, p'⟩, ⟨p, p', q'⟩))))))) = _
    have hinner : (fun p : C_S.B s ↦ (γ.app Y).hom'.toFun
        (.mk (f p) (fun p' ↦ .mk (g ⟨p, p'⟩) (fun q' ↦ (⟨p, p'⟩, ⟨p, p', q'⟩))))) =
      fun p ↦ PFunctor.Obj.mk (u₁ (f p) (fun p' ↦ g ⟨p, p'⟩))
        (fun q' ↦ PFunctor.Obj.mk (u₂ (f p) (fun p' ↦ g ⟨p, p'⟩) q')
          (fun p' ↦ ((⟨p, v₁ q' p'⟩, ⟨p, v₁ q' p', v₂ q' p'⟩) : Y))) := by
      funext p
      exact catDistributiveLaw_app_eq γ (f p) (fun p' ↦ g ⟨p, p'⟩)
        (fun p' q' ↦ ((⟨p, p'⟩, ⟨p, p', q'⟩) : Y))
    rw [hinner]
    have houter := catDistributiveLaw_app_eq γ s (fun p ↦ u₁ (f p) (fun p' ↦ g ⟨p, p'⟩))
      (fun p q' ↦ PFunctor.Obj.mk (u₂ (f p) (fun p' ↦ g ⟨p, p'⟩) q')
        (fun p' ↦ ((⟨p, v₁ q' p'⟩, ⟨p, v₁ q' p', v₂ q' p'⟩) : Y)))
    exact (congrArg
      (fun z ↦ (M_T.toMonad.toFunctor.map (M_S.toMonad.μ.app Y)).hom'.toFun z) houter).trans rfl
  obtain ⟨hs₁, hq⟩ := pfunctor_comp_mk_inj h'
  refine ⟨hs₁, fun q ↦ ?_⟩
  obtain ⟨hs₂, hp⟩ := hq q
  refine ⟨hs₂, fun p ↦ ?_⟩
  have hpp := hp p
  have hp1 := congrArg (fun y : Y ↦ y.1.1) hpp
  refine ⟨hp1, ?_, ?_⟩
  · exact Sigma.mk.inj_iff.mp (congrArg Prod.fst hpp) |>.2
  · exact sigma_dep_heq_snd
      (γ := fun a : C_S.B s ↦ C_S.B (f a))
      (δ := fun (a : C_S.B s) (b : C_S.B (f a)) ↦ C_T.B (g ⟨a, b⟩))
      hp1 (Sigma.mk.inj_iff.mp (congrArg Prod.snd hpp) |>.2)

/-- Multiplication compatibility on `M_T` extracted from a Beck monad distributive law `γ`. -/
lemma ofCat_mul_T_spec {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (γ : CategoryTheory.Monad.DistributiveLaw M_S.toMonad M_T.toMonad)
    (s : C_S.A) (f : C_S.B s → C_T.A) (g : (Σ p : C_S.B s, C_T.B (f p)) → C_T.A) :
    let u₁ := fun (s : C_S.A) (f : C_S.B s → C_T.A) ↦
      ((γ.app (Σ p : C_S.B s, C_T.B (f p))).hom'.toFun
        (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))).1
    let u₂ := fun (s : C_S.A) (f : C_S.B s → C_T.A) (q : C_T.B (u₁ s f)) ↦
      (((γ.app (Σ p : C_S.B s, C_T.B (f p))).hom'.toFun
        (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))).2 q).1
    let v₁ := fun {s : C_S.A} {f : C_S.B s → C_T.A}
        (q : C_T.B (u₁ s f)) (p : C_S.B (u₂ s f q)) ↦
      ((((γ.app (Σ p' : C_S.B s, C_T.B (f p'))).hom'.toFun
        (.mk s (fun p' ↦ .mk (f p') (fun q' ↦ ⟨p', q'⟩)))).2 q).2 p).1
    let v₂ := fun {s : C_S.A} {f : C_S.B s → C_T.A}
        (q : C_T.B (u₁ s f)) (p : C_S.B (u₂ s f q)) ↦
      ((((γ.app (Σ p' : C_S.B s, C_T.B (f p'))).hom'.toFun
        (.mk s (fun p' ↦ .mk (f p') (fun q' ↦ ⟨p', q'⟩)))).2 q).2 p).2
    ∃ (hs₁ : u₁ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)) =
        M_T.σ (u₁ s f) (fun q ↦ u₁ (u₂ s f q)
          (fun p ↦ g ⟨v₁ q p, v₂ q p⟩))),
      ∀ (q : C_T.B (u₁ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)))),
        ∃ (hs₂ : u₂ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)) q =
            u₂ (u₂ s f (M_T.pr (hs₁ ▸ q)).1)
              (fun p ↦ g ⟨v₁ (M_T.pr (hs₁ ▸ q)).1 p, v₂ (M_T.pr (hs₁ ▸ q)).1 p⟩)
              (M_T.pr (hs₁ ▸ q)).2),
          ∀ (p : C_S.B (u₂ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)) q)),
            v₁ (M_T.pr (hs₁ ▸ q)).1
                (v₁ (M_T.pr (hs₁ ▸ q)).2 (hs₂ ▸ p)) =
              v₁ q p ∧
            v₂ (M_T.pr (hs₁ ▸ q)).1
                (v₁ (M_T.pr (hs₁ ▸ q)).2 (hs₂ ▸ p)) ≍
              (M_T.pr (v₂ q p)).1 ∧
            v₂ (M_T.pr (hs₁ ▸ q)).2 (hs₂ ▸ p) ≍
              (M_T.pr (v₂ q p)).2 := by
  intro u₁ u₂ v₁ v₂
  let Y : Type u :=
    Prod.{u, u}
      (Sigma.{u, u} (fun p : C_S.B s ↦ C_T.B (f p)))
      (Sigma.{u, u} (fun p : C_S.B s ↦ Sigma.{u, u} (fun q' : C_T.B (f p) ↦ C_T.B (g ⟨p, q'⟩))))
  have h := congrFun (congrArg (fun k ↦ k.hom'.toFun) (γ.mul_right Y))
    (.mk s (fun p ↦ .mk (f p) (fun q' ↦ .mk (g ⟨p, q'⟩) (fun q'' ↦ (⟨p, q'⟩, ⟨p, q', q''⟩)))))
  change (γ.app Y).hom'.toFun
      (.mk s (fun p ↦ .mk (M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩))
        (fun q' ↦ (⟨p, (M_T.pr q').1⟩, ⟨p, (M_T.pr q').1, (M_T.pr q').2⟩)))) =
    (M_T.toMonad.μ.app (M_S.toMonad.obj Y)).hom'.toFun
      ((M_T.toMonad.toFunctor.map (γ.app Y)).hom'.toFun
        ((γ.app (M_T.toMonad.obj Y)).hom'.toFun
          (.mk s (fun p ↦ .mk (f p) (fun q' ↦ .mk (g ⟨p, q'⟩)
            (fun q'' ↦ (⟨p, q'⟩, ⟨p, q', q''⟩))))))) at h
  have h1 := catDistributiveLaw_app_eq γ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩))
    (fun (p : C_S.B s) (q' : C_T.B (M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩))) ↦
      ((⟨p, (M_T.pr q').1⟩, ⟨p, (M_T.pr q').1, (M_T.pr q').2⟩) : Y))
  have h2 := catDistributiveLaw_app_eq γ s f
    (fun p q' ↦ (PFunctor.Obj.mk (g ⟨p, q'⟩) (fun q'' ↦ (⟨p, q'⟩, ⟨p, q', q''⟩)) : C_T.Obj Y))
  have h' :
      (PFunctor.Obj.mk
        (u₁ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)))
        (fun q ↦ PFunctor.Obj.mk
          (u₂ s (fun p ↦ M_T.σ (f p) (fun q' ↦ g ⟨p, q'⟩)) q)
          (fun p ↦ ((⟨v₁ q p, (M_T.pr (v₂ q p)).1⟩,
            ⟨v₁ q p, (M_T.pr (v₂ q p)).1, (M_T.pr (v₂ q p)).2⟩) : Y))) :
        C_T.Obj (C_S.Obj Y)) =
      .mk
        (M_T.σ (u₁ s f) (fun q ↦ u₁ (u₂ s f q) (fun p ↦ g ⟨v₁ q p, v₂ q p⟩)))
        (fun q ↦ PFunctor.Obj.mk
          (u₂ (u₂ s f (M_T.pr q).1)
            (fun p ↦ g ⟨v₁ (M_T.pr q).1 p, v₂ (M_T.pr q).1 p⟩) (M_T.pr q).2)
          (fun p ↦ ((⟨v₁ (M_T.pr q).1 (v₁ (M_T.pr q).2 p),
              v₂ (M_T.pr q).1 (v₁ (M_T.pr q).2 p)⟩,
            ⟨v₁ (M_T.pr q).1 (v₁ (M_T.pr q).2 p),
              v₂ (M_T.pr q).1 (v₁ (M_T.pr q).2 p),
              v₂ (M_T.pr q).2 p⟩) : Y))) := by
    refine h1.symm.trans (h.trans ?_)
    change (M_T.toMonad.μ.app (M_S.toMonad.obj Y)).hom'.toFun
        ((M_T.toMonad.toFunctor.map (γ.app Y)).hom'.toFun
          ((γ.app (C_T Y)).hom'.toFun
            (.mk s (fun p ↦ .mk (f p) (fun q' ↦ .mk (g ⟨p, q'⟩)
              (fun q'' ↦ (⟨p, q'⟩, ⟨p, q', q''⟩))))))) = _
    rw [h2]
    change (M_T.toMonad.μ.app (M_S.toMonad.obj Y)).hom'.toFun
        (.mk (u₁ s f) (fun q ↦ (γ.app Y).hom'.toFun
          (.mk (u₂ s f q) (fun p ↦ .mk (g ⟨v₁ q p, v₂ q p⟩)
            (fun q'' ↦ (⟨v₁ q p, v₂ q p⟩,
              ⟨v₁ q p, v₂ q p, q''⟩)))))) = _
    have hinner : (fun q : C_T.B (u₁ s f) ↦ (γ.app Y).hom'.toFun
        (.mk (u₂ s f q) (fun p ↦ .mk (g ⟨v₁ q p, v₂ q p⟩)
          (fun q'' ↦ (⟨v₁ q p, v₂ q p⟩,
            ⟨v₁ q p, v₂ q p, q''⟩))))) =
      fun q ↦ PFunctor.Obj.mk
        (u₁ (u₂ s f q) (fun p ↦ g ⟨v₁ q p, v₂ q p⟩))
        (fun q'' ↦ PFunctor.Obj.mk
          (u₂ (u₂ s f q) (fun p ↦ g ⟨v₁ q p, v₂ q p⟩) q'')
          (fun p ↦ ((⟨v₁ q (v₁ q'' p), v₂ q (v₁ q'' p)⟩,
            ⟨v₁ q (v₁ q'' p), v₂ q (v₁ q'' p),
              v₂ q'' p⟩) : Y))) := by
      funext q
      exact catDistributiveLaw_app_eq γ (u₂ s f q)
        (fun p ↦ g ⟨v₁ q p, v₂ q p⟩)
        (fun p q'' ↦ ((⟨v₁ q p, v₂ q p⟩, ⟨v₁ q p, v₂ q p, q''⟩) : Y))
    rw [hinner]
    rfl
  obtain ⟨hs₁, hq⟩ := pfunctor_comp_mk_inj h'
  refine ⟨hs₁, fun q ↦ ?_⟩
  obtain ⟨hs₂, hp⟩ := hq q
  refine ⟨hs₂, fun p ↦ ?_⟩
  have hpp := hp p
  have hp1 : v₁ (M_T.pr (hs₁ ▸ q)).1 (v₁ (M_T.pr (hs₁ ▸ q)).2 (hs₂ ▸ p)) = v₁ q p :=
    (congrArg (fun y : Y ↦ y.1.1) hpp).symm
  refine ⟨hp1, ?_, ?_⟩
  · exact (Sigma.mk.inj_iff.mp (congrArg Prod.fst hpp) |>.2).symm
  · exact sigma_dep_heq_snd
      (γ := fun a : C_S.B s ↦ C_T.B (f a))
      (δ := fun (a : C_S.B s) (q' : C_T.B (f a)) ↦ C_T.B (g ⟨a, q'⟩))
      hp1 (Sigma.mk.inj_iff.mp (congrArg Prod.snd hpp) |>.2).symm

/-- The monadic container distributive law (of `M_T` over `M_S`, Beck's convention) induced by a
Beck monad distributive law `γ : CategoryTheory.Monad.DistributiveLaw M_S.toMonad M_T.toMonad`
when `C_S.B M_S.ι` and `C_T.B M_T.ι` are subsingletons (in particular whenever `M_S` and `M_T`
satisfy the singleton property; `mainmatter/distr-laws.tex:20–22` omits these subsingleton
hypotheses — see `toCatDistributiveLaw_not_surjective` and `Papers/arxiv_2503_17191/README.md`
`## Formalization Notes`). -/
@[expose]
def ofCatDistributiveLaw {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (γ : CategoryTheory.Monad.DistributiveLaw M_S.toMonad M_T.toMonad)
    [Subsingleton (C_S.B M_S.ι)] [Subsingleton (C_T.B M_T.ι)] :
    MonadicDistributiveLaw M_S M_T where
  u₁ s f :=
    ((γ.app (Σ p : C_S.B s, C_T.B (f p))).hom'.toFun
      (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))).1
  u₂ s f q :=
    (((γ.app (Σ p : C_S.B s, C_T.B (f p))).hom'.toFun
      (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))).2 q).1
  v₁ {s f} q p :=
    ((((γ.app (Σ p' : C_S.B s, C_T.B (f p'))).hom'.toFun
      (.mk s (fun p' ↦ .mk (f p') (fun q' ↦ ⟨p', q'⟩)))).2 q).2 p).1
  v₂ {s f} q p :=
    ((((γ.app (Σ p' : C_S.B s, C_T.B (f p'))).hom'.toFun
      (.mk s (fun p' ↦ .mk (f p') (fun q' ↦ ⟨p', q'⟩)))).2 q).2 p).2
  unit_ιS_s₁ t := by
    have h' := congrFun (congrArg (fun k ↦ k.hom'.toFun)
      (γ.unit_left (C_T.B t))) (.mk t (fun q ↦ q))
    change (γ.app _).hom'.toFun (.mk M_S.ι (fun _ ↦ .mk t (fun q ↦ q))) =
      (PFunctor.Obj.mk t (fun q ↦ PFunctor.Obj.mk M_S.ι (fun _ ↦ q)) :
        C_T.Obj (C_S.Obj (C_T.B t))) at h'
    rw [catDistributiveLaw_app_eq] at h'
    exact (pfunctor_comp_mk_inj h').1
  unit_ιS_s₂ t q := by
    have h' := congrFun (congrArg (fun k ↦ k.hom'.toFun)
      (γ.unit_left (C_T.B t))) (.mk t (fun q' ↦ q'))
    change (γ.app _).hom'.toFun (.mk M_S.ι (fun _ ↦ .mk t (fun q' ↦ q'))) =
      (PFunctor.Obj.mk t (fun q' ↦ PFunctor.Obj.mk M_S.ι (fun _ ↦ q')) :
        C_T.Obj (C_S.Obj (C_T.B t))) at h'
    rw [catDistributiveLaw_app_eq] at h'
    obtain ⟨_, hq⟩ := pfunctor_comp_mk_inj h'
    exact (hq q).1
  unit_ιS_p₁ {t} q p := by
    have hs₂ : (((γ.app (Σ p : C_S.B M_S.ι, C_T.B t)).hom'.toFun
        (.mk M_S.ι (fun p ↦ .mk t (fun q' ↦ ⟨p, q'⟩)))).2 q).1 = M_S.ι := by
      have h' := congrFun (congrArg (fun k ↦ k.hom'.toFun)
        (γ.unit_left (C_T.B t))) (.mk t (fun q' ↦ q'))
      change (γ.app _).hom'.toFun (.mk M_S.ι (fun _ ↦ .mk t (fun q' ↦ q'))) =
        (PFunctor.Obj.mk t (fun q' ↦ PFunctor.Obj.mk M_S.ι (fun _ ↦ q')) :
          C_T.Obj (C_S.Obj (C_T.B t))) at h'
      rw [catDistributiveLaw_app_eq] at h'
      exact ((pfunctor_comp_mk_inj h').2 q).1
    have hp_eq : ((((γ.app (Σ p' : C_S.B M_S.ι, C_T.B t)).hom'.toFun
        (.mk M_S.ι (fun p' ↦ .mk t (fun q' ↦ ⟨p', q'⟩)))).2 q).2 p).1 = hs₂ ▸ p :=
      Subsingleton.elim _ _
    exact (heq_of_eq hp_eq).trans (MonadicContainer.eqRec_heq hs₂ p)
  unit_ιS_p₂ {t} q p := by
    have h' := congrFun (congrArg (fun k ↦ k.hom'.toFun)
      (γ.unit_left (C_T.B t))) (.mk t (fun q' ↦ q'))
    change (γ.app _).hom'.toFun (.mk M_S.ι (fun _ ↦ .mk t (fun q' ↦ q'))) =
      (PFunctor.Obj.mk t (fun q' ↦ PFunctor.Obj.mk M_S.ι (fun _ ↦ q')) :
        C_T.Obj (C_S.Obj (C_T.B t))) at h'
    rw [catDistributiveLaw_app_eq] at h'
    obtain ⟨hs₁, hq⟩ := pfunctor_comp_mk_inj h'
    obtain ⟨_, hp⟩ := hq q
    have hp_eq : ((((γ.app (Σ p' : C_S.B M_S.ι, C_T.B t)).hom'.toFun
        (.mk M_S.ι (fun p' ↦ .mk t (fun q' ↦ ⟨p', q'⟩)))).2 q).2 p).2 =
        hs₁ ▸ q := hp p
    exact (heq_of_eq hp_eq).trans (MonadicContainer.eqRec_heq hs₁ q)
  unit_ιT_s₁ s := by
    have h' := congrFun (congrArg (fun k ↦ k.hom'.toFun)
      (γ.unit_right (C_S.B s))) (.mk s (fun p' ↦ p'))
    change (γ.app _).hom'.toFun (.mk s (fun p' ↦ .mk M_T.ι (fun _ ↦ p'))) =
      (PFunctor.Obj.mk M_T.ι (fun _ ↦ PFunctor.Obj.mk s (fun p' ↦ p')) :
        C_T.Obj (C_S.Obj (C_S.B s))) at h'
    rw [catDistributiveLaw_app_eq] at h'
    exact (pfunctor_comp_mk_inj h').1
  unit_ιT_s₂ s q := by
    have h' := congrFun (congrArg (fun k ↦ k.hom'.toFun)
      (γ.unit_right (C_S.B s))) (.mk s (fun p' ↦ p'))
    change (γ.app _).hom'.toFun (.mk s (fun p' ↦ .mk M_T.ι (fun _ ↦ p'))) =
      (PFunctor.Obj.mk M_T.ι (fun _ ↦ PFunctor.Obj.mk s (fun p' ↦ p')) :
        C_T.Obj (C_S.Obj (C_S.B s))) at h'
    rw [catDistributiveLaw_app_eq] at h'
    obtain ⟨_, hq⟩ := pfunctor_comp_mk_inj h'
    exact (hq q).1
  unit_ιT_p₁ {s} q p := by
    have h' := congrFun (congrArg (fun k ↦ k.hom'.toFun)
      (γ.unit_right (C_S.B s))) (.mk s (fun p' ↦ p'))
    change (γ.app _).hom'.toFun (.mk s (fun p' ↦ .mk M_T.ι (fun _ ↦ p'))) =
      (PFunctor.Obj.mk M_T.ι (fun _ ↦ PFunctor.Obj.mk s (fun p' ↦ p')) :
        C_T.Obj (C_S.Obj (C_S.B s))) at h'
    rw [catDistributiveLaw_app_eq] at h'
    obtain ⟨_, hq⟩ := pfunctor_comp_mk_inj h'
    obtain ⟨hs₂, hp⟩ := hq q
    have hp_eq : ((((γ.app (Σ p' : C_S.B s, C_T.B ((fun _ ↦ M_T.ι) p'))).hom'.toFun
        (.mk s (fun p' ↦ .mk ((fun _ ↦ M_T.ι) p') (fun q' ↦ ⟨p', q'⟩)))).2 q).2 p).1 =
        hs₂ ▸ p := hp p
    exact (heq_of_eq hp_eq).trans (MonadicContainer.eqRec_heq hs₂ p)
  unit_ιT_p₂ {s} q p := by
    have hs₁ : ((γ.app (Σ p : C_S.B s, C_T.B M_T.ι)).hom'.toFun
        (.mk s (fun p ↦ .mk M_T.ι (fun q' ↦ ⟨p, q'⟩)))).1 = M_T.ι := by
      have h' := congrFun (congrArg (fun k ↦ k.hom'.toFun)
        (γ.unit_right (C_S.B s))) (.mk s (fun p' ↦ p'))
      change (γ.app _).hom'.toFun (.mk s (fun p' ↦ .mk M_T.ι (fun _ ↦ p'))) =
        (PFunctor.Obj.mk M_T.ι (fun _ ↦ PFunctor.Obj.mk s (fun p' ↦ p')) :
          C_T.Obj (C_S.Obj (C_S.B s))) at h'
      rw [catDistributiveLaw_app_eq] at h'
      exact (pfunctor_comp_mk_inj h').1
    have hp_eq : ((((γ.app (Σ p' : C_S.B s, C_T.B M_T.ι)).hom'.toFun
        (.mk s (fun p' ↦ .mk M_T.ι (fun q' ↦ ⟨p', q'⟩)))).2 q).2 p).2 = hs₁ ▸ q :=
      Subsingleton.elim _ _
    exact (heq_of_eq hp_eq).trans (MonadicContainer.eqRec_heq hs₁ q)
  mul_S_s₁ s f g := (ofCat_mul_S_spec γ s f g).1
  mul_S_s₂ s f g q := ((ofCat_mul_S_spec γ s f g).2 q).1
  mul_S_p₁ {s f g} q p := (((ofCat_mul_S_spec γ s f g).2 q).2 p).1
  mul_S_p₂₁ {s f g} q p := (((ofCat_mul_S_spec γ s f g).2 q).2 p).2.1
  mul_S_p₂₂ {s f g} q p := (((ofCat_mul_S_spec γ s f g).2 q).2 p).2.2
  mul_T_s₁ s f g := (ofCat_mul_T_spec γ s f g).1
  mul_T_s₂ s f g q := ((ofCat_mul_T_spec γ s f g).2 q).1
  mul_T_p₁ {s f g} q p := (((ofCat_mul_T_spec γ s f g).2 q).2 p).1
  mul_T_p₂₁ {s f g} q p := (((ofCat_mul_T_spec γ s f g).2 q).2 p).2.1
  mul_T_p₂₂ {s f g} q p := (((ofCat_mul_T_spec γ s f g).2 q).2 p).2.2

/-- Injectivity of `toCatDistributiveLaw` for arbitrary monadic containers. -/
theorem toCatDistributiveLaw_injective {C_S C_T : PFunctor.{u, u}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T} :
    Function.Injective (toCatDistributiveLaw (M_S := M_S) (M_T := M_T)) := by
  intro d₁ d₂ h
  refine MonadicDistributiveLaw.ext ?_ ?_ ?_ ?_
  · intro s f
    have hx := congrFun (congrArg (fun k ↦ k.hom'.toFun)
      (congrArg (fun γ ↦ γ.app (Σ p : C_S.B s, C_T.B (f p))) h))
      (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))
    exact congrArg PFunctor.Obj.fst hx
  · intro s f q
    have hx := congrFun (congrArg (fun k ↦ k.hom'.toFun)
      (congrArg (fun γ ↦ γ.app (Σ p : C_S.B s, C_T.B (f p))) h))
      (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))
    obtain ⟨_, hq⟩ := pfunctor_comp_mk_inj hx
    exact (hq q).1
  · intro s f q p
    have hx := congrFun (congrArg (fun k ↦ k.hom'.toFun)
      (congrArg (fun γ ↦ γ.app (Σ p : C_S.B s, C_T.B (f p))) h))
      (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))
    obtain ⟨_, hq⟩ := pfunctor_comp_mk_inj hx
    obtain ⟨_, hp⟩ := hq q
    exact congrArg Sigma.fst (hp p)
  · intro s f q p
    have hx := congrFun (congrArg (fun k ↦ k.hom'.toFun)
      (congrArg (fun γ ↦ γ.app (Σ p : C_S.B s, C_T.B (f p))) h))
      (.mk s (fun p ↦ .mk (f p) (fun q' ↦ ⟨p, q'⟩)))
    obtain ⟨_, hq⟩ := pfunctor_comp_mk_inj hx
    obtain ⟨_, hp⟩ := hq q
    exact Sigma.mk.inj_iff.mp (hp p) |>.2

/-- Bijection between monadic container distributive laws of `M_T` over `M_S` (Beck's
convention) and Beck monad distributive laws
`CategoryTheory.Monad.DistributiveLaw M_S.toMonad M_T.toMonad` when `C_S.B M_S.ι` and
`C_T.B M_T.ι` are subsingletons (`mainmatter/distr-laws.tex:20–26`; see
`Papers/arxiv_2503_17191/README.md` `## Formalization Notes`). -/
@[expose]
def equivCatDistributiveLaw {C_S C_T : PFunctor.{u, u}}
    (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T)
    [Subsingleton (C_S.B M_S.ι)] [Subsingleton (C_T.B M_T.ι)] :
    MonadicDistributiveLaw M_S M_T ≃
      CategoryTheory.Monad.DistributiveLaw M_S.toMonad M_T.toMonad where
  toFun := toCatDistributiveLaw
  invFun γ := ofCatDistributiveLaw γ
  left_inv d := toCatDistributiveLaw_injective (by
    ext X x
    obtain ⟨s, g⟩ := x
    have hg : (fun p ↦ PFunctor.Obj.mk (g p).1 (g p).2) = g :=
      funext fun p ↦ by cases g p; rfl
    have h := catDistributiveLaw_app_eq (toCatDistributiveLaw d) s
      (fun p ↦ (g p).1) (fun p q' ↦ (g p).2 q')
    rw [hg] at h
    exact h.symm)
  right_inv γ := by
    ext X x
    obtain ⟨s, g⟩ := x
    have hg : (fun p ↦ PFunctor.Obj.mk (g p).1 (g p).2) = g :=
      funext fun p ↦ by cases g p; rfl
    have h := catDistributiveLaw_app_eq γ s (fun p ↦ (g p).1) (fun p q' ↦ (g p).2 q')
    rw [hg] at h
    exact h.symm

@[simp]
lemma equivCatDistributiveLaw_apply {C_S C_T : PFunctor.{u, u}}
    (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T)
    [Subsingleton (C_S.B M_S.ι)] [Subsingleton (C_T.B M_T.ι)]
    (d : MonadicDistributiveLaw M_S M_T) :
    equivCatDistributiveLaw M_S M_T d = toCatDistributiveLaw d :=
  rfl

@[simp]
lemma equivCatDistributiveLaw_symm_apply {C_S C_T : PFunctor.{u, u}}
    (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T)
    [Subsingleton (C_S.B M_S.ι)] [Subsingleton (C_T.B M_T.ι)]
    (γ : CategoryTheory.Monad.DistributiveLaw M_S.toMonad M_T.toMonad) :
    (equivCatDistributiveLaw M_S M_T).symm γ = ofCatDistributiveLaw γ :=
  rfl

/-- Necessity of `[Subsingleton (C_T.B M_T.ι)]` in `ofCatDistributiveLaw` and
`equivCatDistributiveLaw`: taking `M_S := writerMonadicContainer Bool` (with `(true, &&)`) and
`M_T := readerMonadicContainer Bool`, `C_S.B M_S.ι = PUnit` is a subsingleton whereas
`C_T.B M_T.ι = Bool` is not, and there is a Beck distributive law of `M_S.toMonad` over
`M_T.toMonad` outside the image of `toCatDistributiveLaw`. -/
theorem toCatDistributiveLaw_not_surjective :
    ∃ (C_S C_T : PFunctor.{0, 0}) (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T),
      Subsingleton (C_S.B M_S.ι) ∧ ¬ Subsingleton (C_T.B M_T.ι) ∧
        ∃ γ : CategoryTheory.Monad.DistributiveLaw M_S.toMonad M_T.toMonad,
          ∀ d : MonadicDistributiveLaw M_S M_T, toCatDistributiveLaw d ≠ γ := by
  let inst : Monoid Bool :=
    { mul := (· && ·)
      mul_assoc := Bool.and_assoc
      one := true
      one_mul := Bool.true_and
      mul_one := Bool.and_true }
  let M_S := @writerMonadicContainer Bool inst
  let M_T := readerMonadicContainer Bool
  refine ⟨constPUnitContainer Bool, readerContainer Bool, M_S, M_T,
    inferInstance, fun h ↦ Bool.false_ne_true (@Subsingleton.elim Bool h false true), ?_⟩
  let γ : CategoryTheory.Monad.DistributiveLaw M_S.toMonad M_T.toMonad :=
    { app X := ↾fun x ↦
        .mk .unit (fun q ↦ .mk x.1 (fun _ ↦ (x.2 .unit).2 (cond x.1 q true)))
      naturality _ _ _ := rfl
      unit_left _ := rfl
      unit_right _ := by
        ext ⟨s, g⟩
        rfl
      mul_left X := by
        ext ⟨s₁, f⟩
        have hf : f = fun _ ↦ f .unit := funext fun | .unit => rfl
        rw [hf]
        rcases f .unit with ⟨s₂, g⟩
        change (PFunctor.Obj.mk PUnit.unit (fun q ↦
            PFunctor.Obj.mk (s₁ && s₂) (fun _ ↦ (g .unit).2 (cond (s₁ && s₂) q true))) :
            (readerContainer Bool).Obj ((constPUnitContainer Bool).Obj X)) =
          PFunctor.Obj.mk PUnit.unit (fun q ↦
            PFunctor.Obj.mk (s₁ && s₂) (fun _ ↦ (g .unit).2 (cond s₂ (cond s₁ q true) true)))
        congr 1
        funext q
        cases s₁ <;> cases s₂ <;> cases q <;> rfl
      mul_right _ := rfl }
  refine ⟨γ, fun d hd ↦ ?_⟩
  let x₀ : M_S.toMonad.obj (M_T.toMonad.obj Bool) :=
    .mk false (fun _ ↦ .mk .unit _root_.id)
  have heval := congrArg
    (fun k : CategoryTheory.Monad.DistributiveLaw M_S.toMonad M_T.toMonad ↦
      (((k.app Bool).hom'.toFun x₀).2 false).2 .unit) hd
  have hv2 : d.v₂ (s := false) (f := fun _ ↦ M_T.ι) false .unit = false :=
    eq_of_heq (d.unit_ιT_p₂ (s := false) false .unit)
  change d.v₂ (s := false) (f := fun _ ↦ M_T.ι) false .unit = true at heval
  exact Bool.false_ne_true (hv2.symm.trans heval)

end MonadicDistributiveLaw

/-! ### 3. Coproduct and reader distributive laws and uniqueness -/

/-- Canonical distributive law of any monadic container `(C, M)` over the coproduct monadic
container `(⊤ + E) ◁ Tr` (Beck's convention; Example `coprod-distr-law` in
`mainmatter/distr-laws.tex:75`). -/
@[expose]
def coprodDistrLaw {C : PFunctor.{u, u}} (M : MonadicContainer C) (E : Type u) :
    MonadicDistributiveLaw (coprodMonadicContainer E) M where
  u₁
    | .inl _, f => f .unit
    | .inr _, _ => M.ι
  u₂
    | .inl _, _, _ => .inl .unit
    | .inr e, _, _ => .inr e
  v₁ {s _} _ p :=
    match s with
    | .inl _ => .unit
    | .inr _ => PEmpty.elim p
  v₂ {s _} p q :=
    match s with
    | .inl _ =>
      match (q : PUnit.{u + 1}) with
      | .unit => p
    | .inr _ => PEmpty.elim q
  unit_ιS_s₁ _ := rfl
  unit_ιS_s₂ _ _ := rfl
  unit_ιS_p₁ _ _ := HEq.rfl
  unit_ιS_p₂ _ _ := HEq.rfl
  unit_ιT_s₁
    | .inl _ => rfl
    | .inr _ => rfl
  unit_ιT_s₂
    | .inl _, _ => rfl
    | .inr _, _ => rfl
  unit_ιT_p₁ {s} _ p :=
    match s with
    | .inl _ => HEq.rfl
    | .inr _ => PEmpty.elim p
  unit_ιT_p₂ {s} _ q :=
    match s with
    | .inl _ =>
      match (q : PUnit.{u + 1}) with
      | .unit => HEq.rfl
    | .inr _ => PEmpty.elim q
  mul_S_s₁
    | .inl _, _, _ => rfl
    | .inr _, _, _ => rfl
  mul_S_s₂
    | .inl _, _, _, _ => rfl
    | .inr _, _, _, _ => rfl
  mul_S_p₁ {s _ _} _ p :=
    match s with
    | .inl _ => rfl
    | .inr _ => PEmpty.elim p
  mul_S_p₂₁ {s _ _} _ p :=
    match s with
    | .inl _ => HEq.rfl
    | .inr _ => PEmpty.elim p
  mul_S_p₂₂ {s f g} p q := by
    cases s with
    | inl u =>
      cases u
      simp only [coprodMonadicContainer_σ_inl] at p q ⊢
      have hf : f = fun _ ↦ f .unit := funext fun _ ↦ rfl
      revert g p q
      rw [hf]
      clear hf
      dsimp only
      cases f .unit with
      | inl _ => intro _ _ q; cases q; exact HEq.rfl
      | inr _ => intro _ _ q; exact PEmpty.elim q
    | inr _ => exact PEmpty.elim q
  mul_T_s₁
    | .inl _, _, _ => rfl
    | .inr _, _, _ => (M.right_unit_shape M.ι).symm
  mul_T_s₂
    | .inl _, _, _, _ => rfl
    | .inr _, _, _, _ => rfl
  mul_T_p₁ {s _ _} _ p :=
    match s with
    | .inl _ => rfl
    | .inr _ => PEmpty.elim p
  mul_T_p₂₁ {s _ _} _ p :=
    match s with
    | .inl _ => HEq.rfl
    | .inr _ => PEmpty.elim p
  mul_T_p₂₂ {s _ _} _ r := by
    cases s with
    | inl _ => cases r; exact HEq.rfl
    | inr _ => exact PEmpty.elim r

@[simp]
lemma coprodDistrLaw_u₁_inl {C : PFunctor.{u, u}} (M : MonadicContainer C) (E : Type u)
    (u : PUnit.{u + 1}) (f : PUnit.{u + 1} → C.A) :
    (coprodDistrLaw M E).u₁ (.inl u) f = f .unit :=
  rfl

@[simp]
lemma coprodDistrLaw_u₁_inr {C : PFunctor.{u, u}} (M : MonadicContainer C) (E : Type u)
    (e : E) (f : PEmpty.{u + 1} → C.A) :
    (coprodDistrLaw M E).u₁ (.inr e) f = M.ι :=
  rfl

@[simp]
lemma coprodDistrLaw_u₂_inl {C : PFunctor.{u, u}} (M : MonadicContainer C) (E : Type u)
    (u : PUnit.{u + 1}) (f : PUnit.{u + 1} → C.A) (q : C.B (f .unit)) :
    (coprodDistrLaw M E).u₂ (.inl u) f q = .inl .unit :=
  rfl

@[simp]
lemma coprodDistrLaw_u₂_inr {C : PFunctor.{u, u}} (M : MonadicContainer C) (E : Type u)
    (e : E) (f : PEmpty.{u + 1} → C.A) (q : C.B M.ι) :
    (coprodDistrLaw M E).u₂ (.inr e) f q = .inr e :=
  rfl

@[simp]
lemma coprodDistrLaw_v₁_inl {C : PFunctor.{u, u}} (M : MonadicContainer C) (E : Type u)
    (u : PUnit.{u + 1}) (f : PUnit.{u + 1} → C.A) (p : C.B (f .unit)) (q : PUnit.{u + 1}) :
    (coprodDistrLaw M E).v₁ (s := .inl u) (f := f) p q = .unit :=
  rfl

@[simp]
lemma coprodDistrLaw_v₂_inl {C : PFunctor.{u, u}} (M : MonadicContainer C) (E : Type u)
    (u : PUnit.{u + 1}) (f : PUnit.{u + 1} → C.A) (p : C.B (f .unit)) :
    (coprodDistrLaw M E).v₂ (s := .inl u) (f := f) p .unit = p :=
  rfl

/-- Uniqueness of the distributive law of any monadic container `(C, M)` over `(⊤ + E) ◁ Tr`
(Lemma `unique-coprod-distr-law` in `mainmatter/distr-laws.tex:86`). -/
theorem unique_coprodDistrLaw {C : PFunctor.{u, u}} (M : MonadicContainer C) (E : Type u)
    (d : MonadicDistributiveLaw (coprodMonadicContainer E) M) :
    d = coprodDistrLaw M E := by
  have hu₁ : ∀ (s : (coprodContainer E).A) (f : (coprodContainer E).B s → C.A),
      d.u₁ s f = (coprodDistrLaw M E).u₁ s f := by
    intro s f
    cases s with
    | inl u =>
      cases u
      generalize hx : f .unit = x
      have hf : f = fun _ ↦ x := funext fun | .unit => hx
      subst hf
      exact d.unit_ιS_s₁ x
    | inr e =>
      have hf : f = fun _ ↦ M.ι := funext fun p ↦ PEmpty.elim p
      subst hf
      exact d.unit_ιT_s₁ (.inr e)
  have hu₂ : ∀ (s : (coprodContainer E).A) (f : (coprodContainer E).B s → C.A)
      (q : C.B (d.u₁ s f)), d.u₂ s f q = (coprodDistrLaw M E).u₂ s f (hu₁ s f ▸ q) := by
    intro s f q
    cases s with
    | inl u =>
      cases u
      generalize hx : f .unit = x
      have hf : f = fun _ ↦ x := funext fun | .unit => hx
      subst hf
      exact d.unit_ιS_s₂ x q
    | inr e =>
      have hf : f = fun _ ↦ M.ι := funext fun p ↦ PEmpty.elim p
      subst hf
      exact d.unit_ιT_s₂ (.inr e) q
  refine MonadicDistributiveLaw.ext hu₁ hu₂ ?_ ?_
  · intro s f q p
    cases s with
    | inl u =>
      cases u
      cases d.v₁ q p
      rfl
    | inr e =>
      have hp_empty : IsEmpty ((coprodContainer E).B (d.u₂ (.inr e) f q)) := by
        rw [hu₂ (.inr e) f q]
        exact ⟨fun x ↦ PEmpty.elim x⟩
      exact hp_empty.elim p
  · intro s f q p
    cases s with
    | inl u =>
      cases u
      let x := f .unit
      have hf : f = fun _ ↦ x := funext fun | .unit => rfl
      have hp_unit : p ≍ (PUnit.unit : PUnit.{u + 1}) := by
        have hu := hu₂ (.inl .unit) f q
        generalize d.u₂ (.inl .unit) f q = s₂ at hu p
        subst hu
        cases p
        exact HEq.rfl
      have hp_eq :
          @Eq.rec (coprodContainer E).A (d.u₂ (.inl .unit) f q)
            (fun s' _ ↦ (coprodContainer E).B s') p _ (hu₂ (.inl .unit) f q) =
          PUnit.unit := by
        cases @Eq.rec (coprodContainer E).A (d.u₂ (.inl .unit) f q)
          (fun s' _ ↦ (coprodContainer E).B s') p _ (hu₂ (.inl .unit) f q)
        rfl
      have hv₂_q : ∀ (g : PUnit.{u + 1} → C.A) (hg : g = fun _ ↦ x)
          (q' : C.B (d.u₁ (.inl .unit) g))
          (p' : (coprodContainer E).B (d.u₂ (.inl .unit) g q')),
          d.v₂ q' p' ≍ q' := by
        intro g hg q' p'
        subst hg
        exact d.unit_ιS_p₂ q' p'
      have h_eq : d.v₂ q p ≍ (coprodDistrLaw M E).v₂ (hu₁ (.inl .unit) f ▸ q) PUnit.unit :=
        (hv₂_q f hf q p).trans (MonadicContainer.eqRec_heq _ q).symm
      rw [hp_eq]
      exact h_eq
    | inr e =>
      have hp_empty : IsEmpty ((coprodContainer E).B (d.u₂ (.inr e) f q)) := by
        rw [hu₂ (.inr e) f q]
        exact ⟨fun x ↦ PEmpty.elim x⟩
      exact hp_empty.elim p

/-- Canonical distributive law of the reader monadic container `⊤ ◁ (λ_. A)` over any monadic
container `(C, M)` (Beck's convention; Example `reader-distr` in
`mainmatter/distr-laws.tex:93`). -/
@[expose]
def readerDistrLaw (A : Type u) {C : PFunctor.{u, u}} (M : MonadicContainer C) :
    MonadicDistributiveLaw M (readerMonadicContainer A) where
  u₁ _ _ := .unit
  u₂ s _ _ := s
  v₁ _ p := p
  v₂ a _ := a
  unit_ιS_s₁ | .unit => rfl
  unit_ιS_s₂ _ _ := rfl
  unit_ιS_p₁ _ _ := HEq.rfl
  unit_ιS_p₂ _ _ := HEq.rfl
  unit_ιT_s₁ _ := rfl
  unit_ιT_s₂ _ _ := rfl
  unit_ιT_p₁ _ _ := HEq.rfl
  unit_ιT_p₂ _ _ := HEq.rfl
  mul_S_s₁ _ _ _ := rfl
  mul_S_s₂ _ _ _ _ := rfl
  mul_S_p₁ _ _ := rfl
  mul_S_p₂₁ _ _ := HEq.rfl
  mul_S_p₂₂ _ _ := HEq.rfl
  mul_T_s₁ _ _ _ := rfl
  mul_T_s₂ _ _ _ _ := rfl
  mul_T_p₁ _ _ := rfl
  mul_T_p₂₁ _ _ := HEq.rfl
  mul_T_p₂₂ _ _ := HEq.rfl

/-- Uniqueness of the distributive law of the reader monadic container `⊤ ◁ (λ_. A)` over any
monadic container `(C, M)` (Beck's convention; Lemma `reader-distr-unique` in
`mainmatter/distr-laws.tex:101`). -/
theorem unique_readerDistrLaw (A : Type u) {C : PFunctor.{u, u}} (M : MonadicContainer C)
    (d : MonadicDistributiveLaw M (readerMonadicContainer A)) :
    d = readerDistrLaw A M := by
  have hu₁ : ∀ (s : C.A) (f : C.B s → PUnit.{u + 1}), d.u₁ s f = .unit := fun _ _ ↦ rfl
  have hu₂ : ∀ (s : C.A) (f : C.B s → PUnit.{u + 1}) (q : A),
      d.u₂ s f q = s := by
    intro s f q
    have hf : f = fun _ ↦ .unit := funext fun _ ↦ rfl
    subst hf
    exact d.unit_ιT_s₂ s q
  refine MonadicDistributiveLaw.ext hu₁ hu₂ ?_ ?_
  · intro s f q p
    have hf : f = fun _ ↦ .unit := funext fun _ ↦ rfl
    have hp : hu₂ s f q ▸ p ≍ p := MonadicContainer.eqRec_heq _ p
    have hstep : d.v₁ q p ≍ p := by
      subst hf
      exact d.unit_ιT_p₁ q p
    exact eq_of_heq (hstep.trans hp.symm)
  · intro s f q p
    have hf : f = fun _ ↦ .unit := funext fun _ ↦ rfl
    have hq : q ≍ hu₁ s f ▸ q := (MonadicContainer.eqRec_heq (hu₁ s f) q).symm
    have hstep : d.v₂ q p ≍ q := by
      subst hf
      exact d.unit_ιT_p₂ q p
    exact hstep.trans hq

/-! ### 4. Matching pairs of monoid actions and writer distributive laws -/

/-- A matching pair of monoid actions `(α : B → A → A, β : B → A → B)` between monoids `A` and
`B` (Zappa–Szép matched pair data, Example `writer-monoid-d-law` in
`mainmatter/distr-laws.tex:110`). -/
@[ext]
structure MatchedPairMonoidActions (A B : Type u) [Monoid A] [Monoid B] where
  /-- Left action `α : B → A → A` of `B` on `A`. -/
  α : B → A → A
  /-- Right action `β : B → A → B` of `A` on `B`. -/
  β : B → A → B
  /-- Unit preservation `α b 1 = 1`. -/
  α_one (b : B) : α b 1 = 1
  /-- Multiplicative twisted law `α b (a₁ * a₂) = α b a₁ * α (β b a₁) a₂`. -/
  α_mul (b : B) (a₁ a₂ : A) : α b (a₁ * a₂) = α b a₁ * α (β b a₁) a₂
  /-- Action identity `α 1 a = a`. -/
  α_act_one (a : A) : α 1 a = a
  /-- Action compatibility `α (b₁ * b₂) a = α b₁ (α b₂ a)`. -/
  α_act_mul (b₁ b₂ : B) (a : A) : α (b₁ * b₂) a = α b₁ (α b₂ a)
  /-- Unit preservation `β 1 a = 1`. -/
  β_one (a : A) : β 1 a = 1
  /-- Multiplicative twisted law `β (b₁ * b₂) a = β b₁ (α b₂ a) * β b₂ a`. -/
  β_mul (b₁ b₂ : B) (a : A) : β (b₁ * b₂) a = β b₁ (α b₂ a) * β b₂ a
  /-- Action identity `β b 1 = b`. -/
  β_act_one (b : B) : β b 1 = b
  /-- Action compatibility `β b (a₁ * a₂) = β (β b a₁) a₂`. -/
  β_act_mul (b : B) (a₁ a₂ : A) : β b (a₁ * a₂) = β (β b a₁) a₂

/-- Bijection between matching pairs of monoid actions for `(A, B)` and monadic container
distributive laws of `writerMonadicContainer A` over `writerMonadicContainer B` (Beck's
convention; Example `writer-monoid-d-law` in `mainmatter/distr-laws.tex:110` with `(A, B)`
roles swapped). -/
@[expose]
def matchedPairEquivWriterDistrLaw (A B : Type u) [Monoid A] [Monoid B] :
    MatchedPairMonoidActions A B ≃
      MonadicDistributiveLaw (writerMonadicContainer B) (writerMonadicContainer A) where
  toFun mp :=
    { u₁ b f := mp.α b (f .unit)
      u₂ b f _ := mp.β b (f .unit)
      v₁ _ _ := .unit
      v₂ _ _ := .unit
      unit_ιS_s₁ a := mp.α_act_one a
      unit_ιS_s₂ a _ := mp.β_one a
      unit_ιS_p₁ _ _ := HEq.rfl
      unit_ιS_p₂ _ _ := HEq.rfl
      unit_ιT_s₁ b := mp.α_one b
      unit_ιT_s₂ b _ := mp.β_act_one b
      unit_ιT_p₁ _ _ := HEq.rfl
      unit_ιT_p₂ _ _ := HEq.rfl
      mul_S_s₁ b f g := mp.α_act_mul b (f .unit) (g ⟨.unit, .unit⟩)
      mul_S_s₂ b f g _ := mp.β_mul b (f .unit) (g ⟨.unit, .unit⟩)
      mul_S_p₁ _ _ := rfl
      mul_S_p₂₁ _ _ := HEq.rfl
      mul_S_p₂₂ _ _ := HEq.rfl
      mul_T_s₁ b f g := mp.α_mul b (f .unit) (g ⟨.unit, .unit⟩)
      mul_T_s₂ b f g _ := mp.β_act_mul b (f .unit) (g ⟨.unit, .unit⟩)
      mul_T_p₁ _ _ := rfl
      mul_T_p₂₁ _ _ := HEq.rfl
      mul_T_p₂₂ _ _ := HEq.rfl }
  invFun d :=
    { α b a := d.u₁ b (fun _ ↦ a)
      β b a := d.u₂ b (fun _ ↦ a) .unit
      α_one b := d.unit_ιT_s₁ b
      α_mul b a₁ a₂ := d.mul_T_s₁ b (fun _ ↦ a₁) (fun _ ↦ a₂)
      α_act_one a := d.unit_ιS_s₁ a
      α_act_mul b₁ b₂ a := d.mul_S_s₁ b₁ (fun _ ↦ b₂) (fun _ ↦ a)
      β_one a := d.unit_ιS_s₂ a .unit
      β_mul b₁ b₂ a := d.mul_S_s₂ b₁ (fun _ ↦ b₂) (fun _ ↦ a) .unit
      β_act_one b := d.unit_ιT_s₂ b .unit
      β_act_mul b a₁ a₂ := d.mul_T_s₂ b (fun _ ↦ a₁) (fun _ ↦ a₂) .unit }
  left_inv mp := by
    ext <;> rfl
  right_inv d := by
    refine MonadicDistributiveLaw.ext ?_ ?_ ?_ ?_
    · intro b f
      have hf : f = fun _ ↦ f .unit := funext fun | .unit => rfl
      rw [hf]
    · intro b f q
      have hf : f = fun _ ↦ f .unit := funext fun | .unit => rfl
      rw [hf] at q ⊢
    · intro b f q p
      cases p
      rfl
    · intro b f q p
      cases d.v₂ q p
      exact HEq.rfl

@[simp]
lemma matchedPairEquivWriterDistrLaw_apply (A B : Type u) [Monoid A] [Monoid B]
    (mp : MatchedPairMonoidActions A B) :
    matchedPairEquivWriterDistrLaw A B mp =
      { u₁ b f := mp.α b (f .unit)
        u₂ b f _ := mp.β b (f .unit)
        v₁ _ _ := .unit
        v₂ _ _ := .unit
        unit_ιS_s₁ a := mp.α_act_one a
        unit_ιS_s₂ a _ := mp.β_one a
        unit_ιS_p₁ _ _ := HEq.rfl
        unit_ιS_p₂ _ _ := HEq.rfl
        unit_ιT_s₁ b := mp.α_one b
        unit_ιT_s₂ b _ := mp.β_act_one b
        unit_ιT_p₁ _ _ := HEq.rfl
        unit_ιT_p₂ _ _ := HEq.rfl
        mul_S_s₁ b f g := mp.α_act_mul b (f .unit) (g ⟨.unit, .unit⟩)
        mul_S_s₂ b f g _ := mp.β_mul b (f .unit) (g ⟨.unit, .unit⟩)
        mul_S_p₁ _ _ := rfl
        mul_S_p₂₁ _ _ := HEq.rfl
        mul_S_p₂₂ _ _ := HEq.rfl
        mul_T_s₁ b f g := mp.α_mul b (f .unit) (g ⟨.unit, .unit⟩)
        mul_T_s₂ b f g _ := mp.β_act_mul b (f .unit) (g ⟨.unit, .unit⟩)
        mul_T_p₁ _ _ := rfl
        mul_T_p₂₁ _ _ := HEq.rfl
        mul_T_p₂₂ _ _ := HEq.rfl } :=
  rfl

@[simp]
lemma matchedPairEquivWriterDistrLaw_symm_apply (A B : Type u) [Monoid A] [Monoid B]
    (d : MonadicDistributiveLaw (writerMonadicContainer B) (writerMonadicContainer A)) :
    (matchedPairEquivWriterDistrLaw A B).symm d =
      { α b a := d.u₁ b (fun _ ↦ a)
        β b a := d.u₂ b (fun _ ↦ a) .unit
        α_one b := d.unit_ιT_s₁ b
        α_mul b a₁ a₂ := d.mul_T_s₁ b (fun _ ↦ a₁) (fun _ ↦ a₂)
        α_act_one a := d.unit_ιS_s₁ a
        α_act_mul b₁ b₂ a := d.mul_S_s₁ b₁ (fun _ ↦ b₂) (fun _ ↦ a)
        β_one a := d.unit_ιS_s₂ a .unit
        β_mul b₁ b₂ a := d.mul_S_s₂ b₁ (fun _ ↦ b₂) (fun _ ↦ a) .unit
        β_act_one b := d.unit_ιT_s₂ b .unit
        β_act_mul b a₁ a₂ := d.mul_T_s₂ b (fun _ ↦ a₁) (fun _ ↦ a₂) .unit } :=
  rfl

/-- Non-vacuity witness for `MatchedPairMonoidActions`: the Boolean semidirect-product monoid
`(Bool, &&, true)` admits a non-trivial matched pair `(α, β)` with `α b a = !b || a` and
`β b a = b`. -/
theorem matchedPairMonoidActions_nontrivial :
    ∃ (inst : Monoid Bool) (mp : @MatchedPairMonoidActions Bool Bool inst inst),
      inst.one = true ∧ inst.mul true false = false ∧
        mp.α false false ≠ false ∧ mp.β false true ≠ true := by
  let inst : Monoid Bool :=
    { mul := (· && ·)
      mul_assoc := Bool.and_assoc
      one := true
      one_mul := Bool.true_and
      mul_one := Bool.and_true }
  refine ⟨inst,
    { α b a := !b || a
      β b _ := b
      α_one := by intro b; cases b <;> rfl
      α_mul := by intro b a₁ a₂; cases b <;> cases a₁ <;> cases a₂ <;> rfl
      α_act_one := by intro a; cases a <;> rfl
      α_act_mul := by intro b₁ b₂ a; cases b₁ <;> cases b₂ <;> cases a <;> rfl
      β_one := by intro a; rfl
      β_mul := by intro b₁ b₂ a; rfl
      β_act_one := by intro b; rfl
      β_act_mul := by intro b a₁ a₂; rfl }, rfl, rfl, by decide, by decide⟩

/-- Non-vacuity witness for `MonadicDistributiveLaw` on writer containers over `(Bool, &&, true)`
with non-trivial `u₁` and `u₂`. -/
theorem monadicDistributiveLaw_writer_bool_nontrivial :
    ∃ (inst : Monoid Bool)
      (d : MonadicDistributiveLaw
        (@writerMonadicContainer Bool inst) (@writerMonadicContainer Bool inst)),
      d.u₁ false (fun _ ↦ false) ≠ false ∧ d.u₂ false (fun _ ↦ true) .unit ≠ true := by
  obtain ⟨inst, mp, _, _, hα, hβ⟩ := matchedPairMonoidActions_nontrivial
  refine ⟨inst, @matchedPairEquivWriterDistrLaw Bool Bool inst inst mp, hα, hβ⟩

/-- Non-vacuity witness for `MonadicDistributiveLaw` on non-singleton containers
`(⊤ + Bool) ◁ Tr` and `ℕ ◁ Fin`. -/
theorem monadicDistributiveLaw_coprod_list_nontrivial :
    (coprodDistrLaw listMonadicContainer Bool).u₁ (.inl .unit) (fun _ ↦ 3) = 3 ∧
      (coprodDistrLaw listMonadicContainer Bool).u₁ (.inr true)
        (fun p ↦ PEmpty.elim p) = 1 :=
  ⟨rfl, rfl⟩

end Papers.arxiv_2503_17191
